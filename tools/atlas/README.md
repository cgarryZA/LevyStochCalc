# Atlas (prototype)

An interactive map of this library: every declaration is a point, every use is an edge.

```sh
lake build && lake build LevyStochCalcExamples
python3 tools/atlas/atlas.py --out atlas.html \
  --title "Lévy stochastic calculus in Lean" \
  --headline itoLevyFormula_general --headline exists_unique_solvesBSDEJ \
  --headline exists_predictable_jointIntegral \
  --headline itoIsometry_compensated_unified_existence --headline itoLevyIsometry
```

`atlas.html` is one self-contained page (it loads the drawing library and its fonts from a
CDN). The first `--headline` is starred; with none, the theorems nothing uses that rest on the
most are taken.

The `Atlas` workflow (`.github/workflows/atlas.yml`) runs the same command after CI has passed
on `master` and publishes the page with GitHub Pages at
<https://cgarryza.github.io/LevyStochCalc/>. On any other branch a change under `tools/atlas/`
builds the page and keeps it as an artifact of the run.

This is a prototype, kept here because this library is the first it maps. It is meant to move
into MachineChecked: the plan and its tickets are
[cgarryZA/MachineChecked#810](https://github.com/cgarryZA/MachineChecked/issues/810), and the
website's side is
[cgarryZA/machinechecked.org#68](https://github.com/cgarryZA/machinechecked.org/issues/68).

## How it works

| File | What |
|---|---|
| `AtlasProbe.lean` | compiled against the built project with `lake env lean`; writes one JSON line for every constant of the project's libraries: kind, module, source lines, signature, docstring, and the project constants its statement and its value mention |
| `atlas.py` | standard library only: folds compiler-generated constants into the declarations they belong to, makes the clusters, computes the measures and the positions, and writes the page |
| `viewer.html` | the page: a WebGL map (deck.gl) with search, three colourings, and a card for the chosen declaration |

**Declarations.** A constant counts as a declaration when it has source lines of its own and
its name is not a generated one. `foo._proof_1`, `foo.eq_1`, `Foo.mk`, `Foo.rec` and a
structure's projections stand for `foo` and `Foo`: what they use is counted as used by their
owner. A generated constant that belongs to no declaration is looked through.

**Clusters** come from module names: directories first, then the words of a file name
(`Ito/JumpFormulaClosure.lean` is in `Ito · JumpFormula`). The largest cluster is cut at its
next level until there are about 28 and none holds more than a twelfth of the declarations.

**Measures**, per declaration: what it uses (and which of those appear in its statement) and
what uses it; *depth*, the longest chain of dependencies beneath it; the number of steps from
the nearest headline theorem; everything it depends on; everything that depends on it.
Declarations that use one another count as one step.

**Positions.** Each cluster is a burst. A declaration hangs from the declaration of its cluster
that uses it most immediately; the declarations nothing in the cluster uses sit around the
cluster's centre, and what they rest on fans outwards, a chain in a line. Clusters that use one
another lie near one another. The only randomness is a hash of each declaration's name, so a
declaration keeps its place from one build to the next unless its neighbourhood changes.

## What it does not say

An edge means that Lean's term for one declaration mentions the other. It does not say that a
declaration states what a paper states, and "unused by every headline theorem" is not "dead":
a library's other results, its examples and its API are unused by any five theorems.

## Known limits

- `lakefile.toml` only, read with regular expressions; `lakefile.lean` is not read.
- The probe prints every signature, which takes a few minutes on a cold file cache.
- Everything is sent to the browser in one file: fine for thousands of declarations, not for
  hundreds of thousands.
- Docstrings are shown as text: `code` and `**bold**` are rendered, mathematics is not.
