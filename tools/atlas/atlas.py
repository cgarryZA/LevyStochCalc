#!/usr/bin/env python3
"""An interactive map of a Lean project: every declaration a point, every use an edge.

    python3 tools/atlas/atlas.py --out atlas.html            # in a built Lake project

It compiles `AtlasProbe.lean` against the project (`lake env lean`), which writes one record per
declaration: its kind, module, source lines, signature, docstring and the constants its statement
and its value mention. From those it computes, with the standard library only,

* the graph of the declarations someone wrote (a compiler-generated constant such as
  `foo._proof_1` or a structure's constructor stands for the declaration it belongs to);
* clusters, from the module names;
* for each declaration: what it uses and what uses it, the longest chain beneath it, the shortest
  chain from a headline theorem, everything it depends on and everything that depends on it;
* a position for each declaration;

and writes them into `viewer.html` as one self-contained page.

A library that builds on another whose map is published can say so (`--neighbour`): its page
then offers to show that map beside its own, joined by the uses from one to the other, which
are recorded by name. `--compose` writes a page of several published maps side by side.

Dependencies are the constants Lean's terms mention. They say nothing about whether a declaration
states what a paper states.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import re
import subprocess
import sys
import tempfile
from collections import Counter, defaultdict, deque
from pathlib import Path

HERE = Path(__file__).resolve().parent
GENERATED = re.compile(r"^(_.*|(eq|match|proof|simp|omega|grind)_\d+(_\d+)*)$")
PRIVATE = re.compile(r"^_private\.(.+?)\.0\.(.+)$")
FOLDED_KINDS = {"constructor", "projection", "recursor"}
WORD = re.compile(r"[A-Z]+[0-9]*(?![a-z])|[A-Z][a-z0-9]*|[a-z0-9]+")


def unit(name: str, salt: str = "") -> float:
    """A number in [0, 1) fixed by a name: the layout's only randomness, so that a declaration
    keeps its place from one build to the next."""
    h = hashlib.sha256((salt + "\0" + name).encode()).digest()
    return int.from_bytes(h[:6], "big") / 2 ** 48


# ---------------------------------------------------------------------------------------------
# The project and the probe


def glob_modules(root: Path, src: str, glob: str) -> list[str]:
    """The modules a Lake glob names: `A` is that module, `A.*` it and every module under it,
    `A.+` every module under it."""
    if not glob.endswith((".*", ".+")):
        return [glob]
    base, here = glob[:-2], root / src
    own = glob.endswith(".*") and (here / (base.replace(".", "/") + ".lean")).exists()
    under = sorted(".".join(f.relative_to(here).with_suffix("").parts)
                   for f in (here / base.replace(".", "/")).rglob("*.lean"))
    return [base] * own + under


def lake_libraries(root: Path, only: list[str] | None = None) -> list[tuple[list[str], str]]:
    """Each `lean_lib` of `lakefile.toml` (those named in `only`, when given): the modules to
    import for it and its source directory. The modules are those of its `globs`, when it has
    them, since a root module need not import every module Lake builds; else its roots."""
    text = (root / "lakefile.toml").read_text()
    libs = []
    for block in text.split("[[lean_lib]]")[1:]:
        block = block.split("[[")[0]
        name = re.search(r'^name\s*=\s*"([^"]+)"', block, re.M).group(1)
        if only and name not in only:
            continue

        def strings(key):
            found = re.search(rf"^{key}\s*=\s*\[(.*?)\]", block, re.M | re.S)
            return re.findall(r'"([^"]+)"', found.group(1)) if found else []

        src = re.search(r'^srcDir\s*=\s*"([^"]+)"', block, re.M)
        src = src.group(1) if src else "."
        modules = [m for g in strings("globs") for m in glob_modules(root, src, g)]
        libs.append((modules or strings("roots") or [name], src))
    if not libs:
        sys.exit("atlas: lakefile.toml has no such lean_lib" if only
                 else "atlas: lakefile.toml has no lean_lib")
    return libs


def run_probe(root: Path, libs, out: Path, near: list[str]) -> None:
    imports = [m for roots, _ in libs for m in roots]
    with tempfile.TemporaryDirectory() as tmp:
        probe = Path(tmp) / "AtlasProbe.lean"
        # `import Lean` first: a project need not import it, and the probe is written in it.
        probe.write_text("import Lean\n" + "".join(f"import {m}\n" for m in imports)
                         + (HERE / "AtlasProbe.lean").read_text())
        env = dict(os.environ, ATLAS_OUT=str(out), ATLAS_NEAR=",".join(near),
                   ATLAS_ROOTS=",".join(sorted({m.split(".")[0] for m in imports})))
        subprocess.run(["lake", "env", "lean", str(probe)], cwd=root, env=env, check=True)


def git(root: Path, *args: str) -> str:
    try:
        return subprocess.run(["git", *args], cwd=root, capture_output=True, text=True,
                              check=True).stdout.strip()
    except (subprocess.CalledProcessError, FileNotFoundError):
        return ""


# ---------------------------------------------------------------------------------------------
# From constants to the declarations someone wrote


def public(name: str) -> str:
    m = PRIVATE.match(name)
    return m.group(2) if m else name


def is_written(d: dict) -> bool:
    if d["line"] is None or d["kind"] in FOLDED_KINDS:
        return False
    return not any(GENERATED.match(c) for c in public(d["name"]).split("."))


def near_owners(near: list[dict]) -> dict[str, str]:
    """For each constant of a library this one builds on, the declaration someone wrote that it
    is or belongs to, by the rule `fold` uses within the project."""
    written = {d["name"] for d in near if is_written(d)}
    out = {}
    for d in near:
        parts = d["name"].split(".")
        for k in range(len(parts), 0, -1):
            if ".".join(parts[:k]) in written:
                out[d["name"]] = ".".join(parts[:k])
                break
    return out


def fold(decls: list[dict], theirs: dict[str, str]):
    """The written declarations, and for each the written declarations its statement and its
    value use, then the declarations of the libraries near it (`theirs`, from `near_owners`)
    that they use. A constant that is not written belongs to the nearest written declaration
    its name extends (`foo._proof_1` to `foo`, `Foo.mk` to `Foo`); one that belongs to none is
    looked through."""
    by_name = {d["name"]: d for d in decls}
    nodes = [d for d in decls if is_written(d)]
    index = {d["name"]: i for i, d in enumerate(nodes)}

    def owner(name: str):
        parts = name.split(".")
        for k in range(len(parts) - 1, 0, -1):
            i = index.get(".".join(parts[:k]))
            if i is not None:
                return i
        return None

    owners = {d["name"]: owner(d["name"]) for d in decls if d["name"] not in index}
    memo: dict[str, frozenset] = {}

    def resolve(name: str, stack=()) -> frozenset:
        if name in index:
            return frozenset((index[name],))
        if name in memo:
            return memo[name]
        if owners.get(name) is not None:
            out = frozenset((owners[name],))
        elif name in stack or name not in by_name:
            return frozenset()
        else:
            d = by_name[name]
            out = frozenset().union(*(resolve(c, stack + (name,))
                                      for c in d["statement_uses"] + d["value_uses"]))
        memo[name] = out
        return out

    def near(d: dict, key: str) -> set[str]:
        return {theirs[c] for c in d.get(key, ()) if c in theirs}

    st = [set() for _ in nodes]
    va = [set() for _ in nodes]
    near_st = [near(d, "statement_near") for d in nodes]
    near_va = [near(d, "value_near") for d in nodes]
    for i, d in enumerate(nodes):
        for c in d["statement_uses"]:
            st[i] |= resolve(c)
        for c in d["value_uses"]:
            va[i] |= resolve(c)
    for name, i in owners.items():
        if i is None:
            continue
        d = by_name[name]
        # A structure's fields are part of its statement; a proof's auxiliary lemmas of its proof.
        folded = d["kind"] in FOLDED_KINDS
        for c in d["statement_uses"] + d["value_uses"]:
            (st if folded else va)[i] |= resolve(c)
        (near_st if folded else near_va)[i] |= near(d, "statement_near") | near(d, "value_near")
        nodes[i]["sorry"] = nodes[i]["sorry"] or d["sorry"]
    for i in range(len(nodes)):
        st[i].discard(i)
        va[i] -= st[i] | {i}
        near_va[i] -= near_st[i]
    return nodes, st, va, near_st, near_va


# ---------------------------------------------------------------------------------------------
# Clusters, from module names


def module_words(module: str, strip: str | None) -> list[str]:
    """A module name as the levels a cluster may be cut at: its path, with the file name
    split into its words (`Ito.JumpFormulaClosure` gives `Ito`, `Jump`, `Formula`, `Closure`)."""
    parts = module.split(".")
    if strip and parts[0] == strip and len(parts) > 1:
        parts = parts[1:]
    return parts[:-1] + (WORD.findall(parts[-1]) or [parts[-1]])


def clusters_of(nodes: list[dict], links: list[list[int]], strip: str | None, target: int,
                smallest: int):
    """About `target` clusters, and each one's key (its levels, with `…` last when it is what
    a cut left of its parent). Start from the whole project and keep cutting the largest
    cluster at its next level, until there are `target` of them and none holds more than a
    twelfth of the declarations (or there are a third as many again). What a cut leaves too
    small to stand stays with its parent. The first cut keeps at most two thirds of `target`,
    so that a project of many small families still has clusters to spend on its large ones;
    each family it leaves joins the cluster it shares the most uses (`links`) with."""
    words = [module_words(d["module"], strip) for d in nodes]
    groups: dict[tuple, list[int]] = {(): list(range(len(nodes)))}
    done: set[tuple] = set()
    while True:
        open_ = [k for k in groups if k not in done]
        if not open_ or len(groups) >= target * 4 // 3:
            break
        key = max(open_, key=lambda k: (len(groups[k]), k))
        if len(groups) >= target and len(groups[key]) * 12 <= len(nodes):
            break
        members = groups[key]
        depth = len(key) if not key or key[-1] != "…" else None
        if depth is None or len(members) < 2 * smallest:
            done.add(key)
            continue
        parts: dict[tuple, list[int]] = defaultdict(list)
        for i in members:
            parts[tuple(words[i][:depth + 1])].append(i)
        if len(parts) == 1:
            (only,) = parts
            if only == key:
                done.add(key)
            else:
                del groups[key]
                groups[only] = members
            continue
        big = {k: v for k, v in parts.items() if len(v) >= smallest and k != key}
        if not key:
            keep = sorted(big, key=lambda k: (-len(big[k]), k))[:target * 2 // 3]
            big = {k: big[k] for k in keep}
        if not big:
            done.add(key)
            continue
        rest = [i for k, v in parts.items() if k not in big for i in v]
        del groups[key]
        groups.update(big)
        if rest:
            # What is left keeps the parent's name and is not cut again.
            groups[key + ("…",)] = rest
            done.add(key + ("…",))
    home = {i: k for k, members in groups.items() if k != ("…",) for i in members}
    families: dict[str, list[int]] = defaultdict(list)
    for i in groups.pop(("…",), []):
        families[words[i][0]].append(i)
    for _, members in sorted(families.items()):
        ties = Counter(home[j] for i in members for j in links[i] if j in home)
        best = max(ties, key=lambda k: (ties[k], k)) if ties else ("…",)
        groups.setdefault(best, []).extend(members)
    order = sorted(groups, key=lambda k: (-len(groups[k]), k))
    cluster = [0] * len(nodes)
    for c, key in enumerate(order):
        for i in groups[key]:
            cluster[i] = c
    return cluster, order


# ---------------------------------------------------------------------------------------------
# The graph


def components(n: int, uses: list[list[int]]):
    """Strongly connected components (Tarjan, iterative), in an order where a component comes
    after everything it uses."""
    idx = [-1] * n
    low = [0] * n
    on = [False] * n
    comp = [-1] * n
    stack, order, counter = [], [], 0
    for s in range(n):
        if idx[s] != -1:
            continue
        work = [(s, 0)]
        while work:
            v, k = work.pop()
            if k == 0:
                idx[v] = low[v] = counter
                counter += 1
                stack.append(v)
                on[v] = True
            if k < len(uses[v]):
                work.append((v, k + 1))
                w = uses[v][k]
                if idx[w] == -1:
                    work.append((w, 0))
                elif on[w]:
                    low[v] = min(low[v], idx[w])
                continue
            for w in uses[v]:
                if comp[w] == -1 and on[w]:
                    low[v] = min(low[v], low[w])
            if low[v] == idx[v]:
                members = []
                while True:
                    w = stack.pop()
                    on[w] = False
                    comp[w] = len(order)
                    members.append(w)
                    if w == v:
                        break
                order.append(members)
    return comp, order


def measure(n: int, uses: list[list[int]], users: list[list[int]]):
    """For each declaration: the longest chain beneath it, how many declarations it depends on
    and how many depend on it. Declarations that use one another count as one step."""
    comp, order = components(n, uses)
    height = [0] * n
    for c, members in enumerate(order):
        h = max((height[w] + 1 for v in members for w in uses[v] if comp[w] != c), default=0)
        for v in members:
            height[v] = h
    below = [0] * len(order)   # bit sets over declarations
    member_bits = [sum(1 << v for v in members) for members in order]
    for c, members in enumerate(order):
        bits = 0
        for v in members:
            for w in uses[v]:
                if comp[w] != c:
                    bits |= below[comp[w]] | member_bits[comp[w]]
        below[c] = bits
    above = [0] * len(order)
    for c in range(len(order) - 1, -1, -1):
        bits = 0
        for v in order[c]:
            for w in users[v]:
                if comp[w] != c:
                    bits |= above[comp[w]] | member_bits[comp[w]]
        above[c] = bits
    needs = [(below[comp[v]] | member_bits[comp[v]]).bit_count() - 1 for v in range(n)]
    breaks = [(above[comp[v]] | member_bits[comp[v]]).bit_count() - 1 for v in range(n)]
    return height, needs, breaks, comp


def distances(n: int, uses: list[list[int]], sources: list[int]) -> list[int]:
    dist = [-1] * n
    queue = deque()
    for s in sources:
        dist[s] = 0
        queue.append(s)
    while queue:
        v = queue.popleft()
        for w in uses[v]:
            if dist[w] == -1:
                dist[w] = dist[v] + 1
                queue.append(w)
    return dist


# ---------------------------------------------------------------------------------------------
# Positions


ROOT_STEP, CHAIN_STEP, BRANCH_STEP, BRANCH_GROW, CONE_MAX = 0.42, 0.55, 0.75, 0.5, 1.3
# How much of the circle a cluster's trees fan over (1 is all of it): less makes a comet.
FAN = 0.5
# Two arrangements of the same bursts. Together: clusters that use one another are drawn close,
# and their outer branches cross. Apart: every cluster has room, for finding one's way. Each is
# (how far apart clusters stand, the pull to the middle across and down the page, the pull
# between clusters that use one another); the pull to the middle is stronger down the page,
# since most screens are wider than tall.
TOGETHER = (1.3, 0.003, 0.0055, 0.02)
APART = (1.5, 0.0025, 0.0045, 0.006)


def layout(nodes, uses, users, cluster, n_clusters, height):
    """Each cluster is a burst. A declaration hangs from one declaration of its cluster that
    uses it (the most immediate one); those nothing in the cluster uses make the cluster's
    head, and what they rest on fans out from them to one side, a chain in a line. The bursts
    are placed twice, together and apart; a burst keeps its shape and its turn in both, so
    that going from one to the other only moves it."""
    n = len(nodes)
    name = [d["name"] for d in nodes]
    parent = [-1] * n
    for v in range(n):
        same = [u for u in users[v] if cluster[u] == cluster[v] and height[u] > height[v]]
        if same:
            parent[v] = min(same, key=lambda u: (height[u], len(users[u]), name[u]))
    children = [[] for _ in range(n)]
    for v, p in enumerate(parent):
        if p != -1:
            children[p].append(v)
    size = [1] * n
    for v in sorted(range(n), key=lambda v: height[v]):   # leaves first
        if parent[v] != -1:
            size[parent[v]] += size[v]
    members = [[] for _ in range(n_clusters)]
    for v in range(n):
        members[cluster[v]].append(v)
    x = [0.0] * n
    y = [0.0] * n
    golden = math.pi * (3 - math.sqrt(5))
    for c in range(n_clusters):
        roots = sorted((v for v in members[c] if parent[v] == -1), key=lambda v: (size[v], name[v]))
        spin = 2 * math.pi * unit(str(c), "spin")
        stack = []
        for k, r in enumerate(roots):
            # The roots fill a disc, the head: single declarations make its core and the large
            # trees stand at its rim. Every tree leans towards the cluster's one direction.
            rad = ROOT_STEP * math.sqrt(k + 0.35)
            ang = spin + k * golden
            x[r], y[r] = rad * math.cos(ang), rad * math.sin(ang)
            stack.append((r, FAN * math.remainder(ang, 2 * math.pi)))
        while stack:
            p, direction = stack.pop()
            kids = sorted(children[p], key=lambda v: (-size[v], name[v]))
            if not kids:
                continue
            k = len(kids)
            cone = 0.0 if k == 1 else min(CONE_MAX, 0.22 + 0.2 * math.sqrt(k))
            # The largest subtrees take the middle of the cone, smaller ones alternate outwards.
            slots = sorted(range(k), key=lambda s: abs(s - (k - 1) / 2))
            for rank, v in enumerate(kids):
                off = 0.0 if k == 1 else cone * (slots[rank] / (k - 1) - 0.5)
                wobble = (unit(name[v], "angle") - 0.5) * (0.4 if k == 1 else 0.5 * cone / k)
                a = direction + off + wobble
                reach = CHAIN_STEP if k == 1 else BRANCH_STEP + BRANCH_GROW * math.log1p(size[v])
                length = reach * (0.75 + 0.5 * unit(name[v], "len"))
                x[v] = x[p] + length * math.cos(a)
                y[v] = y[p] + length * math.sin(a)
                stack.append((v, a))
    # Centre each cluster on its centre of mass and measure how far it reaches.
    radius = []
    for ms in members:
        mx, my = sum(x[v] for v in ms) / len(ms), sum(y[v] for v in ms) / len(ms)
        for v in ms:
            x[v] -= mx
            y[v] -= my
        rs = sorted(math.hypot(x[v], y[v]) for v in ms)
        radius.append(max(1.5, rs[int(0.95 * (len(rs) - 1))]))
    # Where the clusters go: those that use one another attract, and none may crowd another.
    weight = Counter()
    for v in range(n):
        for w in uses[v]:
            if cluster[v] != cluster[w]:
                weight[tuple(sorted((cluster[v], cluster[w])))] += 1
    top = max(weight.values(), default=1)

    def settle(cx, cy, steps, spread, gravity_x, gravity_y, pull_by):
        cx, cy = list(cx), list(cy)
        for step in range(steps):
            cool = 1 - step / steps
            fx = [0.0] * n_clusters
            fy = [0.0] * n_clusters
            for (a, b), wt in weight.items():
                dx, dy = cx[b] - cx[a], cy[b] - cy[a]
                d = math.hypot(dx, dy) or 1e-9
                pull = pull_by * (wt / top) ** 0.5 * max(0.0, d - spread * (radius[a] + radius[b]))
                fx[a] += pull * dx / d; fy[a] += pull * dy / d
                fx[b] -= pull * dx / d; fy[b] -= pull * dy / d
            for a in range(n_clusters):
                fx[a] -= gravity_x * cx[a]
                fy[a] -= gravity_y * cy[a]
                for b in range(a + 1, n_clusters):
                    dx, dy = cx[b] - cx[a], cy[b] - cy[a]
                    d = math.hypot(dx, dy) or 1e-9
                    gap = spread * (radius[a] + radius[b]) - d
                    if gap > 0:
                        push = 0.5 * gap
                        fx[a] -= push * dx / d; fy[a] -= push * dy / d
                        fx[b] += push * dx / d; fy[b] += push * dy / d
            for c in range(n_clusters):
                cx[c] += fx[c] * (0.35 + 0.65 * cool)
                cy[c] += fy[c] * (0.35 + 0.65 * cool)
        return cx, cy

    scale = sum(radius) / max(1, n_clusters)
    start = [1.9 * scale * math.sqrt(c) for c in range(n_clusters)]   # clusters come largest first
    near = settle([r * math.cos(c * golden) for c, r in enumerate(start)],
                  [r * math.sin(c * golden) for c, r in enumerate(start)], 700, *TOGETHER)
    # Apart starts from together, pushed outwards, so that the clusters keep their neighbours.
    far = settle([1.35 * v for v in near[0]], [1.35 * v for v in near[1]], 500, *APART)
    # Turn each cluster to point away from the middle of the map, with a lean of its own.
    x2 = [0.0] * n
    y2 = [0.0] * n
    for c, ms in enumerate(members):
        turn = math.atan2(near[1][c], near[0][c]) + (unit(str(c), "lean") - 0.5) * 1.5
        cos, sin = math.cos(turn), math.sin(turn)
        for v in ms:
            rx, ry = x[v] * cos - y[v] * sin, x[v] * sin + y[v] * cos
            x[v], y[v] = near[0][c] + rx, near[1][c] + ry
            x2[v], y2[v] = far[0][c] + rx, far[1][c] + ry
    return (x, y), (x2, y2), near, far, radius, parent


# ---------------------------------------------------------------------------------------------
# Colours


def oklch(l: float, c: float, h: float) -> str:
    a, b = c * math.cos(math.radians(h)), c * math.sin(math.radians(h))
    l_, m_, s_ = l + 0.3963377774 * a + 0.2158037573 * b, l - 0.1055613458 * a - 0.0638541728 * b, \
        l - 0.0894841775 * a - 1.2914855480 * b
    l3, m3, s3 = l_ ** 3, m_ ** 3, s_ ** 3
    rgb = (4.0767416621 * l3 - 3.3077115913 * m3 + 0.2309699292 * s3,
           -1.2684380046 * l3 + 2.6097574011 * m3 - 0.3413193965 * s3,
           -0.0041960863 * l3 - 0.7034186147 * m3 + 1.7076147010 * s3)
    out = []
    for u in rgb:
        u = max(0.0, min(1.0, u))
        u = 12.92 * u if u <= 0.0031308 else 1.055 * u ** (1 / 2.4) - 0.055
        out.append(round(255 * max(0.0, min(1.0, u))))
    return "#%02x%02x%02x" % tuple(out)


# Hues of cut stones: sapphire, teal, amethyst, emerald, garnet, topaz, rose, lapis, peridot,
# amber, violet, aquamarine.
JEWELS = (255, 195, 305, 155, 25, 80, 350, 230, 125, 55, 285, 175)


def palette(labels: list[str], dark: bool) -> list[str]:
    """A colour for each cluster. Clusters of one family share a stone's hue and differ a
    little in hue and in depth, so that the map has a few families of colour, not a rainbow.
    A family is a first-level directory, or a second-level one where one directory holds more
    than half the clusters."""
    parts = [label.split(" · ") for label in labels]
    depth = 1
    if labels and max(Counter(p[0] for p in parts).values()) * 2 > len(labels):
        depth = 2
    family: dict[tuple, int] = {}
    met = Counter()
    out = []
    for p in parts:
        head = tuple(p[:depth])
        f = family.setdefault(head, len(family))
        j = met[head]
        met[head] += 1
        hue = (JEWELS[f % len(JEWELS)] + ((j * 2) % 5 - 2) * 8) % 360
        if dark:
            out.append(oklch((0.78, 0.70, 0.85)[j % 3], (0.105, 0.12, 0.08)[j % 3], hue))
        else:
            out.append(oklch((0.55, 0.46, 0.63)[j % 3], (0.12, 0.13, 0.10)[j % 3], hue))
    return out


# ---------------------------------------------------------------------------------------------


def build(root: Path, libs, decls: list[dict], headline: list[str], title: str | None,
          target: int, neighbours: list[tuple[str, str]]) -> dict:
    theirs = [d for d in decls if d.get("near")]
    decls = [d for d in decls if not d.get("near")]
    nodes, st, va, near_st, near_va = fold(decls, near_owners(theirs))
    n = len(nodes)
    # The declarations of neighbouring libraries that this one uses, by name: a page that shows
    # both maps joins them on these.
    root_of = {d["name"]: d["module"].split(".")[0] for d in theirs}
    near_names = sorted(set().union(*near_st, *near_va))
    near_roots = sorted({root_of[nm] for nm in near_names})
    near_index = {nm: k for k, nm in enumerate(near_names)}
    uses = [sorted(st[i] | va[i]) for i in range(n)]
    users = [[] for _ in range(n)]
    for i, us in enumerate(uses):
        for j in us:
            users[j].append(i)
    main_root = libs[0][0][0].split(".")[0]
    cluster, labels = labelled_clusters(nodes, [u + v for u, v in zip(uses, users)], main_root,
                                        target)
    height, needs, breaks, comp = measure(n, uses, users)

    names = [d["name"] for d in nodes]
    shown = [public(nm) for nm in names]
    heads: list[int] = []
    for h in headline:
        found = [i for i, nm in enumerate(shown) if nm == h or nm.endswith("." + h)]
        if not found:
            print(f"atlas: no declaration named {h}", file=sys.stderr)
        # A statement and its proof may share a last name: the proof, which rests on more.
        found.sort(key=lambda i: (nodes[i]["kind"] != "theorem", -needs[i], names[i]))
        heads += [i for i in found if i not in heads][:1]
    if not heads:
        # With none named: the theorems nothing uses that rest on the most.
        tops = [i for i in range(n) if not users[i] and nodes[i]["kind"] == "theorem"]
        heads = sorted(tops, key=lambda i: (-needs[i], names[i]))[:5]
    dist = distances(n, uses, heads)
    star = heads[0]
    chain = [star]
    while True:
        nxt = [w for w in uses[chain[-1]] if comp[w] != comp[chain[-1]]]
        if not nxt:
            break
        chain.append(max(nxt, key=lambda w: (height[w], names[w])))

    (x, y), (x2, y2), near, far, radius, parent = layout(nodes, uses, users, cluster, len(labels),
                                                         height)

    src_of = {}
    for d in nodes:
        m = d["module"]
        if m not in src_of:
            rel = m.replace(".", "/") + ".lean"
            src_of[m] = next((str(Path(s) / rel).lstrip("./") for _, s in libs
                              if (root / s / rel).exists()), rel)
    modules = sorted(src_of)
    mod_index = {m: i for i, m in enumerate(modules)}
    kinds = sorted({d["kind"] for d in nodes})
    remote = git(root, "remote", "get-url", "origin")
    remote = re.sub(r"^git@github\.com:", "https://github.com/", remote)
    remote = re.sub(r"(\.git)?/?$", "", remote)
    used = [dist[i] != -1 for i in range(n)]
    sizes = Counter(cluster)
    used_in = Counter(c for c, u in zip(cluster, used) if u)
    return {
        "schema": "atlas-prototype@1",
        "title": title or main_root,
        "project": main_root,
        "roots": sorted({d["module"].split(".")[0] for d in nodes}),
        "neighbours": [{"root": r, "url": u} for r, u in neighbours],
        "outside": {"roots": near_roots,
                    "names": [public(nm) for nm in near_names],
                    "of": [near_roots.index(root_of[nm]) for nm in near_names],
                    "uses": [[i, sorted(near_index[nm] for nm in near_st[i] | near_va[i]),
                              sorted(near_index[nm] for nm in near_st[i])]
                             for i in range(n) if near_st[i] or near_va[i]]},
        "repo": {"url": remote if remote.startswith("https://") else "",
                 "sha": git(root, "rev-parse", "HEAD")},
        "counts": {"declarations": n, "dependencies": sum(len(u) for u in uses),
                   "constants": len(decls), "used": sum(used), "unused": n - sum(used),
                   "max_height": max(height, default=0), "max_dist": max(dist, default=0)},
        "headline": heads, "star": star, "chain": chain,
        "kinds": kinds, "modules": modules, "sources": [src_of[m] for m in modules],
        "clusters": [{"label": labels[c], "size": sizes[c], "used": used_in[c],
                      "lx": round(near[0][c], 2), "ly": round(near[1][c], 2),
                      "lx2": round(far[0][c], 2), "ly2": round(far[1][c], 2),
                      "r": round(radius[c], 2)}
                     for c in range(len(labels))],
        "palette": {"light": palette(labels, False), "dark": palette(labels, True)},
        "name": shown,
        "private": [1 if nm != names[i] else 0 for i, nm in enumerate(shown)],
        "kind": [kinds.index(d["kind"]) for d in nodes],
        "module": [mod_index[d["module"]] for d in nodes],
        "line": [d["line"] for d in nodes], "end": [d["end_line"] for d in nodes],
        "cluster": cluster,
        "x": [round(v, 2) for v in x], "y": [round(v, 2) for v in y],
        "x2": [round(v, 2) for v in x2], "y2": [round(v, 2) for v in y2],
        "height": height, "dist": dist, "needs": needs, "breaks": breaks,
        "external": [d["statement_external"] + d["value_external"] for d in nodes],
        "sorry": [i for i, d in enumerate(nodes) if d["sorry"]],
        "tree": parent,
        "uses": uses,
        "statement_uses": [sorted(s) for s in st],
        "sig": [d["sig"] for d in nodes], "doc": [d["doc"] for d in nodes],
    }


def labelled_clusters(nodes, links, strip, target):
    """The clusters and a label for each: directories apart, the words of a file name together
    (`Ito · JumpFormula`). A label names the family a cluster was cut as, not the small
    families that joined it."""
    smallest = max(12, len(nodes) // 140)
    dir_levels = []
    for d in nodes:
        parts = d["module"].split(".")
        if strip and parts[0] == strip and len(parts) > 1:
            parts = parts[1:]
        dir_levels.append(len(parts) - 1)
    cluster, keys = clusters_of(nodes, links, strip, target, smallest)
    words = [module_words(d["module"], strip) for d in nodes]
    members = [[] for _ in keys]
    for i, c in enumerate(cluster):
        members[c].append(i)
    labels = []
    for key, ms in zip(keys, members):
        rest = key[-1:] == ("…",)
        levels = list(key[:-1] if rest else key)
        own = [i for i in ms if words[i][:len(levels)] == levels] or ms
        if not rest:
            # What the members' names share may say more than the level the cut was made at
            # (`MarkStep` where the cut was at `Mark`).
            shared = []
            for level in zip(*(words[i] for i in own)):
                if len(set(level)) != 1:
                    break
                shared.append(level[0])
            levels = shared if len(shared) > len(levels) else levels
        dirs = min(min(dir_levels[i] for i in own), len(levels))
        head, tail = levels[:dirs], "".join(levels[dirs:])
        if tail and head and tail == head[-1]:
            tail += "…"     # files of `Ito/` whose names start with `Ito`
        label = " · ".join(head + ([tail] if tail else []))
        if rest:
            label = f"{label} · other" if label else "Other"
        labels.append(label or "(top level)")
    return cluster, labels


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--project", type=Path, default=Path.cwd(), help="the Lake project")
    ap.add_argument("--out", type=Path, default=Path("atlas.html"))
    ap.add_argument("--decls", type=Path, help="reuse a probe result instead of running Lean")
    ap.add_argument("--keep-decls", type=Path, help="also keep the probe result here")
    ap.add_argument("--data", type=Path, help="also write the atlas data as JSON")
    ap.add_argument("--headline", action="append", default=[],
                    help="a headline theorem (repeat; the first is starred)")
    ap.add_argument("--title")
    ap.add_argument("--lib", action="append", default=[],
                    help="map only this lean_lib (repeat; all of them when not given)")
    ap.add_argument("--clusters", type=int, default=28)
    ap.add_argument("--neighbour", action="append", default=[], metavar="ROOT=URL",
                    help="a library this one builds on, by the first component of its module "
                         "names, and where its atlas data is published (repeat); the page can "
                         "then show that library's map beside this one")
    ap.add_argument("--compose", action="append", default=[], metavar="URL",
                    help="write a page of several published maps side by side, from the "
                         "address of each one's atlas data (repeat); no project is read")
    a = ap.parse_args()
    if a.compose:
        data = {"schema": "atlas-compose@1", "title": a.title or "Atlas", "project": "Combined",
                "compose": a.compose}
        write_page(a.out, data)
        print(f"atlas: {len(a.compose)} maps side by side -> {a.out}")
        return
    neighbours = [tuple(nb.split("=", 1)) for nb in a.neighbour]
    if any(len(nb) != 2 for nb in neighbours):
        sys.exit("atlas: --neighbour takes ROOT=URL")
    root = a.project.resolve()
    libs = lake_libraries(root, a.lib)
    if a.decls:
        path = a.decls
    else:
        path = a.keep_decls or Path(tempfile.mkstemp(suffix=".jsonl")[1])
        run_probe(root, libs, path, [r for r, _ in neighbours])
    decls = [json.loads(line) for line in path.read_text().splitlines() if line.strip()]
    data = build(root, libs, decls, a.headline, a.title, a.clusters, neighbours)
    if a.data:
        a.data.write_text(json.dumps(data, ensure_ascii=False, separators=(",", ":")))
    write_page(a.out, data)
    c = data["counts"]
    print(f"atlas: {c['declarations']} declarations, {c['dependencies']} dependencies, "
          f"{len(data['clusters'])} clusters, {c['unused']} unused by the headline theorems, "
          f"{len(data['outside']['names'])} declarations of neighbouring libraries used "
          f"-> {a.out}")


def write_page(out: Path, data: dict) -> None:
    """`viewer.html` with the data written into it, as a whole document."""
    text = json.dumps(data, ensure_ascii=False, separators=(",", ":"))
    page = (HERE / "viewer.html").read_text()
    marker = "/*ATLAS_DATA*/null"
    if marker not in page:
        sys.exit("viewer.html has no data marker")
    page = page.replace("<title>Lean Atlas</title>", f"<title>{data['project']} Atlas</title>", 1)
    out.write_text(
        '<!doctype html>\n<html lang="en">\n<head>\n<meta charset="utf-8">\n'
        '<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">\n'
        "</head>\n<body>\n" + page.replace(marker, text.replace("</", "<\\/"), 1)
        + "</body>\n</html>\n")


if __name__ == "__main__":
    main()
