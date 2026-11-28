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
most are taken. `--lib NAME` (repeatable) maps only those libraries of the
lakefile; `--project DIR` maps another Lake project, which is how the papers built on this
library get their maps from this copy of the tool.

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
| `poster.cjs` | a still image of the map, for a paper, a talk or a web page (needs Playwright) |

**Declarations.** A constant counts as a declaration when it has source lines of its own and
its name is not a generated one. `foo._proof_1`, `foo.eq_1`, `Foo.mk`, `Foo.rec` and a
structure's projections stand for `foo` and `Foo`: what they use is counted as used by their
owner. A generated constant that belongs to no declaration is looked through.

**Clusters** come from module names: directories first, then the words of a file name
(`Ito/JumpFormulaClosure.lean` is in `Ito · JumpFormula`). The largest cluster is cut at its
next level until there are about 28 and none holds more than a twelfth of the declarations.
The first cut keeps at most two thirds of that number, the largest; a family of files too small
to stand as a cluster joins the cluster it shares the most uses with. So where one directory
holds many small files, a label names most of its cluster, not all of it; the card of a
declaration always gives its own file.

**Measures**, per declaration: what it uses (and which of those appear in its statement) and
what uses it; *depth*, the longest chain of dependencies beneath it; the number of steps from
the nearest headline theorem; everything it depends on; everything that depends on it.
Declarations that use one another count as one step.

**Positions.** Each cluster is a burst. A declaration hangs from the declaration of its cluster
that uses it most immediately; the declarations nothing in the cluster uses make the cluster's
head, and what they rest on fans out from them to one side, a chain in a line, the whole turned
to point away from the middle of the map. The bursts are placed twice. *Together*, the normal
view, draws clusters that use one another close, with their outer branches crossing: it is the
picture. *Apart* gives every cluster room, for finding one's way; it starts from the first
arrangement pushed outwards, so each cluster keeps its neighbours, its shape and its turn, and
going from one view to the other only moves it. The only randomness is a hash of each
declaration's name, so a declaration keeps its place from one build to the next unless its
neighbourhood changes.

## The look

The page is a night sky. Declarations are small translucent points whose light adds up where
they crowd; each one's thread to the declaration it hangs from draws the bursts, and every
other use is a much fainter thread, which is what ties the clusters together. Colours are a few
families of jewel tones, one per directory, not one hue per cluster. Labels are small type laid
over the map, placed in order of importance: the starred theorem, then clusters by size, then,
once the reader has zoomed in, the names of the declarations in view. The title has no frame;
search, the colourings and the list of clusters open from the row of tools under it.

Brightness follows the zoom. The opacities were chosen with the map at about 7.5 pixels to a
unit; seen from further off (a phone, or zoomed out) the same marks share fewer pixels and
their light would pile up into white, so threads, points and halos are each dimmed by how much
they crowd, and fewer cluster labels are shown when the map itself is small.

- `E`, or the arrows button, spreads the clusters apart and brings them back. The bursts, the
  labels and the view move together; the faint threads between clusters fade out for the move
  and back in after it, since there are too many to move every frame.
- The download button saves the map as a PDF: the whole map as it is now (arrangement,
  colouring, theme, what is highlighted) drawn as geometry, every thread a line and every
  declaration a disc, so it is sharp at any size. The page is the map at 8 points to a unit
  with the caption; all cluster labels that fit and the headline theorems are named. The page
  writes the file itself, with no library: under a megabyte for this library.
- `P`, or the frame button, shows only the map with a caption; `Esc` brings the tools back.
  `/` opens the search.
- `?present` in the address opens the page that way, `?present=bare` without the caption,
  `?view=apart` with the clusters spread, and `?theme=light` in the light variant.
- `node tools/atlas/poster.cjs atlas.html poster.png` saves that view as a 3200 × 1800 image
  (`--width`, `--height`, `--scale`, `--theme light`, `--bare`, `--apart`).

## What it does not say

An edge means that Lean's term for one declaration mentions the other. It does not say that a
declaration states what a paper states, and "unused by every headline theorem" is not "dead":
a library's other results, its examples and its API are unused by any five theorems.

## Known limits

- `lakefile.toml` only, read with regular expressions; `lakefile.lean` is not read. A library's
  `globs` (`A`, `A.*`, `A.+`) are followed, so modules its root does not import are mapped too.
- The probe prints every signature, which takes a few minutes on a cold file cache.
- Everything is sent to the browser in one file: fine for thousands of declarations, not for
  hundreds of thousands.
- Docstrings are shown as text: `code` and `**bold**` are rendered, mathematics is not.
