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
<https://cgarryza.github.io/LevyStochCalc/>, with the map's data beside it as
`atlas-data.json` (`--data`). On any other branch a change under `tools/atlas/` builds the
page and keeps it as an artifact of the run.

## Several libraries

Every library has a map of its own, made in its own repository. A library that builds on
another names it:

```sh
python3 atlas.py --lib MVFBSDEJ --out index.html --data atlas-data.json \
  --neighbour LevyStochCalc=https://cgarryza.github.io/LevyStochCalc/atlas-data.json
```

`LevyStochCalc` is the first component of the other library's module names, and the address
is where that library publishes its map's data. The page then has a libraries button: it
fetches the other map and shows it beside this one, whole, as that library's own page shows it,
with a thread for every use from one library to the other. Each map can be hidden again. A
library met this way may name libraries of its own, which the button then offers too.
`?with=all` in the address (or `?with=` and names) opens the page with them shown.

```sh
python3 atlas.py --compose URL --compose URL --compose URL --title "…" --out index.html
```

writes a page of several published maps side by side, each as much the page's own as the
others. It reads no project and needs no Lean: it is the viewer and a list of addresses.

That page is explored from the libraries down. A library seen from far off is one thing: its
declarations take one colour, and only its name, its size and its starred theorem are
written. As it comes to fill the screen it takes its clusters' colours and their names
appear, then its declarations'. A library's name, on the map or in the libraries panel, goes
to it and opens its card: what it holds, its headline theorems, the libraries it builds on
and those built on it, each with the number of declarations used and of uses, and its
repository at the commit the map was made from. (On a library's own page, with a neighbour
shown beside it, both keep their clusters' colours; the names and the cards work the same.)

- **How the maps are joined.** The probe names, for each declaration, the declarations of the
  neighbouring libraries it mentions (folded by the rule used within a library), and the page
  looks each name up in the other map. The two maps are made separately, so they may be of
  different revisions: a name the other map does not have gets no thread, and the libraries
  panel says how many there are. Nothing is joined to a library whose map is not on the page.
- **Where a map goes.** The page's own map stays where it is. Each further one is put against
  a map that is there, clear of the others, as near the first as there is room; the second
  goes to the left.
- **What is counted across libraries.** What a declaration uses and what uses it, everything
  it depends on and everything that depends on it, and the steps from a headline theorem: with
  a library shown beside the page's own, steps are counted from the page's own headline
  theorems, so *Grey unused* shows how far those theorems reach into the other library.
  *Depth* stays the longest chain within a declaration's own library.
- **What does not change.** A library's map is drawn the same with another beside it: the
  sizes of its points and the faintness of its threads count the uses within the library.

This is a prototype, kept here because this library is the first it maps. It is meant to move
into MachineChecked: the plan and its tickets are
[cgarryZA/MachineChecked#810](https://github.com/cgarryZA/MachineChecked/issues/810), and the
website's side is
[cgarryZA/machinechecked.org#68](https://github.com/cgarryZA/machinechecked.org/issues/68).

## How it works

| File | What |
|---|---|
| `AtlasProbe.lean` | compiled against the built project with `lake env lean`; writes one JSON line for every constant of the project's libraries: kind, module, source lines, signature, docstring, and the project constants its statement and its value mention (and, for the libraries named as neighbours, which of their constants) |
| `atlas.py` | standard library only: folds compiler-generated constants into the declarations they belong to, makes the clusters, computes the measures and the positions, and writes the page |
| `viewer.html` | the page: a WebGL map (deck.gl) with search, three colourings, a card for the chosen declaration, and the maps of neighbouring libraries on request |
| `poster.cjs` | a still image of the map, for a paper, a talk or a web page (needs Playwright) |

**Declarations.** A constant counts as a declaration when it has source lines of its own and
its name is not a generated one. `foo._proof_1`, `foo.eq_1`, `Foo.mk`, `Foo.rec` and a
structure's fields, whether they hold data or proofs, stand for `foo` and `Foo`: what they use
is counted as used by their owner. A generated constant that belongs to no declaration is
looked through.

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
unit; seen from further off (a phone, zoomed out, or several libraries at once) the same marks
share fewer pixels and their light would pile up into white, so threads, points and halos are
each dimmed by how much they crowd, and fewer cluster labels are shown when the map itself is
small. A thread from one library to another is long and one of thousands, so it is drawn
fainter still, by its length and by how much the declaration it ends at is used.

- `E`, or the arrows button, spreads the clusters apart and brings them back. The bursts, the
  labels and the view move together; the faint threads between clusters fade out for the move
  and back in after it, since there are too many to move every frame.
- The download button saves the map as a PDF: the whole map as it is now (arrangement,
  colouring, theme, what is highlighted, the libraries shown) drawn as geometry, every thread
  a line and every declaration a disc, so it is sharp at any size. The page is the map at 8
  points to a unit with the caption; all cluster labels that fit and the headline theorems
  are named. The page writes the file itself, with no library: under a megabyte for this
  library.
- The picture button saves the same page as a PNG image, at three pixels to a point (about
  3,000 pixels across for this library) or as many as keep it under nine million pixels. Light
  adds up in it as it does on the screen, which a PDF's blending only approximates, and the
  type is in the page's own faces. It takes a few seconds and the file is several megabytes.
- `P`, or the frame button, shows only the map with a caption; `Esc` brings the tools back.
  `/` opens the search.
- `?present` in the address opens the page that way, `?present=bare` without the caption,
  `?view=apart` with the clusters spread, and `?theme=light` in the light variant.
- `node tools/atlas/poster.cjs atlas.html poster.png` saves that view as a 3200 × 1800 image
  (`--width`, `--height`, `--scale`, `--theme light`, `--bare`, `--apart`, `--with all`).

## What it does not say

An edge means that Lean's term for one declaration mentions the other. It does not say that a
declaration states what a paper states, and "unused by every headline theorem" is not "dead":
a library's other results, its examples and its API are unused by any five theorems.

## Known limits

- The probe is run on Lean 4.24 and 4.32, in a project that imports nothing and in one that
  imports Mathlib. It is not tried on anything older.
- `lakefile.toml` only, read with regular expressions; `lakefile.lean` is not read. A library's
  `globs` (`A`, `A.*`, `A.+`) are followed, so modules its root does not import are mapped too.
- The probe prints every signature, which takes a few minutes on a cold file cache.
- Everything is sent to the browser in one file: fine for thousands of declarations, not for
  hundreds of thousands. A page of several maps fetches all of them when it opens and draws
  every declaration of every one, however far off: fine for a handful of libraries, not for a
  map of every library there is, which needs an index of libraries first and each map only
  when the reader comes near it.
- A map is joined to another by name, across revisions that may differ; the page counts the
  names it could not find and does not say which revision either map is of.
- Docstrings are shown as text: `code` and `**bold**` are rendered, mathematics is not.
