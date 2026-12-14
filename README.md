# LevyStochCalc

A Lean 4 + Mathlib formalization of Lévy-driven stochastic calculus, with
emphasis on:

* L² Itô integrals against Brownian motion and compensated Poisson random
  measures (the Itô-Lévy isometry).
* The Itô-Lévy formula for `C^{1,2}` functions of jump diffusions
  (Applebaum 2009 Thm 4.4.7), in an L² form: `itoLevyFormula_general_c12` assumes the derived
  integrands `(∇u)ᵀσ` and `u(x + γ) − u(x)` have finite energy along the path and the
  compensator drift is integrable, so every stochastic integral in it is an L² integral; the
  local-martingale formulation without these conditions is not formalised.
* Strong existence and uniqueness for the jump-diffusion SDE (Applebaum 2009
  Thm 6.2.9), and the solution predicate for backward SDEs with jumps.

It is the continuous-time stochastic-calculus substrate of the author's Lean formalisations of
fully coupled McKean–Vlasov FBSDEs with jumps, such as
[mvfbsdej-well-posedness-lean](https://github.com/cgarryZA/mvfbsdej-well-posedness-lean),
which depend on it by pinned commit.

## Install and use LevyStochCalc

LevyStochCalc is indexed on [Reservoir](https://reservoir.lean-lang.org/@cgarryZA/LevyStochCalc).
The following quickstart targets the tagged release [v0.1.1](https://github.com/cgarryZA/LevyStochCalc/releases/tag/v0.1.1)
(commit `465d19c284ee54e58620695f554c52c8b02aa16d`), rather than a moving branch or an unqualified
version selection. Install [Elan](https://lean-lang.org/install/) and Git first.

### 1. Create a downstream project

Create an empty directory and place the following three files in it. For an existing
project, merge the `[[require]]` entries into its existing Lake configuration rather than
replacing the whole file.

`lean-toolchain`:

```text
leanprover/lean4:v4.32.0
```

`lakefile.toml`:

```toml
name = "levyQuickstart"
defaultTargets = ["Quickstart"]

[[require]]
name = "LevyStochCalc"
scope = "cgarryZA"
rev = "v0.1.1"

[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "81a5d257c8e410db227a6665ed08f64fea08e997"

[[lean_lib]]
name = "Quickstart"
```

Here `scope` tells Lake to resolve the package through Reservoir, while
`rev` selects the exact Git tag. In a Lean-format Lake configuration the equivalent
dependency declaration is `require "cgarryZA" / "LevyStochCalc" @ git "v0.1.1"`.
If Reservoir is unavailable, replace the LevyStochCalc `scope` line with
`git = "https://github.com/cgarryZA/LevyStochCalc.git"` and keep the same `rev`.

### 2. Keep the dependencies compatible

The release uses Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997`,
BrownianMotion at `4d52fa776130a29d4ad7d6eda2035a919c0b4696` and
MathFin at `784a8311f75a1519a23717856df9982bd6a9a370`. The latter two are transitive dependencies;
there is no need to declare them directly for this example. If your project already
requires them, use these same revisions and keep Mathlib last among the requires,
as in the library's own Lake configuration. Lake uses a single resolved revision of
each package in the workspace; a conflicting pin can break compilation. Check
`lake-manifest.json` after updating and commit it alongside `lean-toolchain` and
your Lake configuration to reproduce the resolved dependency graph.

### 3. Prove an Itô–Lévy isometry in your project

Save the following as `Quickstart.lean`. Given a Poisson random measure and a
jointly measurable, marked progressively measurable integrand with finite energy
on every positive horizon, the theorem identifies the second moment of its
compensated stochastic integral with the expected integrated squared norm.
The assumptions are supplied by the downstream caller; this is a theorem
application, not a numerical simulation.

```lean
import LevyStochCalc

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v} [MeasurableSpace E]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {ν : Measure E} [SigmaFinite ν]

example
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure P ν)
    (φ : Ω → ℝ → E → ℝ)
    (h_meas : Measurable (fun (p : Ω × ℝ × E) => φ p.1 p.2.1 p.2.2))
    (h_progMeas : LevyStochCalc.Probability.MarkedProgressivelyMeasurable
      (LevyStochCalc.Poisson.naturalFiltration N) φ)
    (h_sq_int_global : ∀ T : ℝ, 0 < T →
      ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ e,
        (‖φ ω s e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤)
    (T : ℝ) (hT : 0 < T) :
    ∫⁻ ω, (‖LevyStochCalc.Poisson.Compensated.stochasticIntegral N
            (LevyStochCalc.Poisson.naturalFiltration N)
            (LevyStochCalc.Poisson.isPoissonFiltration_natural N) φ
            h_meas h_progMeas h_sq_int_global T ω‖₊
        : ℝ≥0∞) ^ 2 ∂P =
      ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ e,
        ((‖φ ω s e‖₊ : ℝ≥0∞)) ^ 2 ∂ν ∂volume ∂P :=
  LevyStochCalc.Poisson.L2Isometry.itoLevyIsometry N
    (LevyStochCalc.Poisson.naturalFiltration N)
    (LevyStochCalc.Poisson.isPoissonFiltration_natural N) φ
    h_meas h_progMeas h_sq_int_global T hT
```

### 4. Resolve and build

From that directory, run:

```sh
lake update
lake exe cache get
lake build
```

The cache command downloads Mathlib build artifacts when available; if it fails,
you can try `lake build` directly, but a source build of Mathlib and the other
dependencies may require substantial time and disk space. The library's own
GitHub CI is separate from Reservoir's build metadata.

A copy of this project is in [examples/downstream](https://github.com/cgarryZA/LevyStochCalc/tree/master/examples/downstream).
See the [downstream build workflow](https://github.com/cgarryZA/LevyStochCalc/actions/workflows/downstream.yml)
for the result of testing the recipe in a fresh directory, and
[examples/ItoLevyIsometryUsage.lean](https://github.com/cgarryZA/LevyStochCalc/blob/v0.1.1/examples/ItoLevyIsometryUsage.lean)
for the original library example.

## Used in other projects

- Hongru Zhao’s Lean proof of a dimension-free Poincaré bound for the KLS conjecture [applies `itoFormula_of_unbounded`](https://github.com/HongruZhao/KLS15/blob/a83ea1f7d04dbddd881b853b43f5b6a18258b059/lean_14/KLS/DiffusionUnboundedIto.lean#L85) to its diffusion. The related [human-ai-mathematics KLS project](https://github.com/human-ai-mathematics/kls-lean/blob/50e91b7a4d60cde1674420078131d0db52d54141/formalization/vendor/README.md#L13) records the 196 modules it took from LevyStochCalc at commit `984dbf0`.
- [MathFin’s reference index](https://formal-applied-math.github.io/formal-mathfin/references.html) credits LevyStochCalc on four results about compensated Poisson integration, including the Itô–Lévy isometry for simple integrands and its `L²` formulation.
- The [Prove2Me formalisation of Chapter 2 of Kyprianou’s *Introductory Lectures on Fluctuations of Lévy Processes*](https://prove2.me/missions/Kyprianou_%282006%29%2C_Chapter_2%3A_L%C3%A9vy%E2%80%93It%C3%B4_Decomposition_and_Path_Structure) lists LevyStochCalc as a source for Brownian and Poisson calculus.
- [MindFormal](https://github.com/anoopmenon9/mindformal/blob/v1.0.0/README.md#L112-L117), Anoop R. Menon’s Lean formalisation of *One Mind*, credits LevyStochCalc for the matrix Itô formula and [includes 181 files from the library](https://github.com/anoopmenon9/mindformal/blob/v1.0.0/NOTICE#L60-L69).
- Ripple adapts the [proof of Doob’s continuous-time `L²` maximal inequality](https://github.com/zinan-huang/Ripple/blob/85f97e208ba315cff72bf97f2e7de6a97876f558/Ripple/Stochastic/DoobContinuous.lean#L1-L18) and [uses `martingale_compMono`](https://github.com/zinan-huang/Ripple/blob/85f97e208ba315cff72bf97f2e7de6a97876f558/Ripple/Stochastic/KnightTerminalValue.lean#L77-L87) to sample a martingale at integer times in its work on Knight’s theorem.

## Supporting LevyStochCalc

If you find LevyStochCalc useful, please consider starring the repository to help others discover it.

If you use the library in your own research or formalisation project, I’d love to hear about it.
Please [open an issue](https://github.com/cgarryZA/LevyStochCalc/issues/new) with a link to your work so I can include it in the list above.

## Cite this software

Christian Garry (2026). *LevyStochCalc* (version 0.1.1) [Lean 4 software]. [v0.1.1 source release](https://github.com/cgarryZA/LevyStochCalc/releases/tag/v0.1.1).

GitHub’s **Cite this repository** button provides BibTeX and APA citations from [CITATION.cff](CITATION.cff). For a proof that uses a particular revision, include the release version or the full commit hash used in the build.

## What is and is not established

`tools/cited_axioms.md` is the ledger of record for every result this library cites rather than
proves; nothing in this README overrides it. Its current state:

* **No cited axiom is live, and there is no `axiom` declaration in the repository** (since
  2026-09-15). The last entry, #16 `Ito.JumpFormula.itoLevyFormula_jumpResidual_canonical_axiom`
  (Applebaum 2009 Thm 4.4.10 + Thm 4.4.7 step II), was deleted because its statement could not
  be proved: it asserted the formula at an arbitrary filtration unrelated to the solution's.
  The result it stood for — the Itô–Lévy formula for a `C²` function of a jump diffusion with
  no bound on the derivatives — is the theorem `Ito.JumpFormula.itoLevyFormula_general`
  (`Ito/ItoLevyFormulaGeneral.lean`, the same day), on the three standard axioms, stated at the
  solution's own filtration with the hypotheses ledger entry `Resolved #16` records; the
  downstream formalisations use that theorem. `itoLevyFormula_general_c12`
  (`Ito/ItoLevyFormulaGeneralC12.lean`) proves the same statement for `u` of class `C^{1,2}`
  (`Ito/C12.lean`), a strictly larger class, and `itoLevyFormula_general_of_c12` recovers the
  jointly `C²` form from it. The bounded-derivative case of `itoLevyFormula_general`,
  `itoLevyFormula_of_boundedDerivs` (`Ito/ItoLevyBoundedDerivsSolution.lean`), is the milestone
  the proof is built on.
* **No `sorry`-carrying declaration.** `tools/sorry_baseline.txt` is empty since 2026-09-15
  (its last entry, the canonical assembly `itoLevyFormula_jumpResidual_canonical`, was deleted
  with `Ito/JumpFormulaAssembled.lean` when `itoLevyFormula_general` superseded it). No
  `#print axioms` report names `sorryAx`, and `sorry`/`admit` occur in the `.lean` sources only
  as words inside docstrings and comments.
* **Four entries were retired as unsound statements**, not proved and not weakened: BSDEJ
  existence (#9), BSDEJ path regularity (#10), the predictable representation property (#13a)
  and the continuous-semimartingale Itô formula (#15). The first three were refutable as
  written and the fourth trivially satisfiable; the declarations were deleted on 2026-09-06.
  Of these, BSDEJ existence and uniqueness returned on 2026-09-15 as the theorem
  `BSDEJ.Solves.exists_unique_solvesBSDEJ` (`BSDEJ/ExistenceUniqueness.lean`, ledger entry
  `Resolved #9`): over the augmented joint filtration of a Lévy driver, for a generator Lipschitz
  in `(y, z, u)` with the `L²(ν)` distance in the jump variable and a square integrable terminal
  datum, by the Picard scheme (`BSDEJ/PicardStep.lean` … `BSDEJ/PicardLimit.lean`) and the
  contraction in an exponentially weighted norm (`BSDEJ/PicardContraction.lean`), with the bridge
  `isBSDEJSolution_of_solvesBSDEJ` back to the earlier predicate. Path regularity (#10) and the
  single-driver PRP (#13a) remain statements to prove — `Plan.md` A7 and B5 — with the hypotheses
  the literature assumes; #15's content is #16's.

A `#print axioms` report of `{propext, Classical.choice, Quot.sound}` certifies the logical
trust base only. It is not evidence that a Lean statement is a faithful rendering of the result
it cites — that question is the subject of the per-entry statement audits in
`tools/cited_axioms.md`, several of which found statements that type-checked and said the wrong
thing.

## Build

```
lake build
bash tools/lint.sh                    # build + `#print axioms` audit
bash tools/verify_import_contract.sh  # checks the downstream import contract
                                      # (paths from tools/import_contract.md)
```

Lean toolchain: `leanprover/lean4:v4.32.0` (see `lean-toolchain`). Mathlib pin:
`81a5d257c8e410db227a6665ed08f64fea08e997`; the `BrownianMotion` and `MathFin` requires are
pinned by commit in `lakefile.toml` to revisions that resolve to the same Mathlib.

## Layout

```
LevyStochCalc/
├── Basic.lean         — common imports + L² bridge lemmas
├── Analysis/          — Gronwall, sorted grids, scaled trigonometric bounds
├── Probability/       — filtrations, progressive measurability, conditional
│                        expectation limits, independence, transport
├── Brownian/          — Brownian motion, its filtration, the L² Itô integral
│                        and its algebra, Itô's formula, the Brownian PRP
├── Poisson/           — Poisson random measures, the compensated L² Itô-Lévy
│                        integral, mark-step calculus, MathFin bridge
├── Martingale/        — right-continuity, càdlàg modification, BDG, compensators
├── Driver/            — the joint Lévy driver (W, N): existence, germ
│                        independence, the càdlàg conditional-expectation martingale
├── Ito/               — the jump-diffusion setting, the Itô-Lévy formula
│                        (JumpFormula.lean holds the integrand vocabulary; the
│                        formula at bounded derivatives is ItoLevyBoundedDerivsSolution.lean),
│                        and the Picard well-posedness chain
└── BSDEJ/             — the BSDEJ data and solution predicate, the Picard map,
                         interval time-averages, the conditional-expectation
                         bridge to the PRP
```

Module-level detail is in each file's docstring; `tools/import_contract.md` lists the 17
modules and 41 symbols downstream formalisations pin.

## Scope (deliberate omissions)

P3 F7-F9, P8, P9 F1-F2 (red-team 2nd audit 2026-05-23): documented
out-of-scope items so downstream readers don't expect content the
library doesn't claim.

* **`BSDEJData` is scalar-Y, Lipschitz-driver only.** Vector-Y BSDEJ
  (FBSDEJ couples, multi-Y systems), quadratic-growth drivers
  (Becherer 2006 utility hedging), and reflected/constrained BSDEJ
  are NOT covered. The current scope matches Tang-Li 1994 + AGPP 2025
  + Delong 2013 + Bouchard-Elie 2008 exactly.
* **`X` in `IsBSDEJSolution` is exogenous.** The predicate takes `X`
  as a bare jointly-measurable function without requiring it to be
  the strong solution of any forward SDE. Decoupled FBSDEJ structure
  (where `X` solves a forward jump-SDE driven by the SAME `(W, N)`)
  is delivered separately by the `JumpDiffusion W N coeffs x₀`
  structure and `JumpDiffusion.exists_unique`; combining them into a
  single FBSDEJ predicate is a downstream extension.
* **No Lévy-process structure.** `PoissonRandomMeasure` is the
  underlying building block; the Lévy-measure integrability condition
  `∫(1 ∧ |x|²) ν(dx) < ∞` is NOT required (we only need σ-finite ν
  per Applebaum 2.3.1). Specific Lévy processes (α-stable, variance-
  gamma, CGMY, etc.) are not constructed — they are downstream
  applications of the PRM + compensated-integral toolkit.
* **No numerical code.** Solvers for these equations, including deep-BSDE training code,
  live outside this library and are out of its scope.
* **`Classical.choose` in one integral.** The Brownian `stochasticIntegral` is a genuine
  construction (`stochasticIntegralBrownian`, the L² limit of the simple integrals). The
  compensated-Poisson `stochasticIntegral` is `Classical.choose` of `exists_cadlag_modification`
  — a proved theorem, not an axiom, but a choice all the same (as is the stage sequence of
  approximants beneath it, `Poisson/CompensatedApprox.lean`) — so it is `noncomputable` and its
  API is the `choose_spec` lemmas. A numerical extraction layer would have to wrap it in a
  separate computable approximation.
* **Non-vacuity witnesses are the `LevyStochCalcExamples` library** (`examples/`, 18 files,
  built by CI and by every local gate run). For each of the 14 cited results and the 41 pinned
  symbols of `tools/import_contract.md` a file applies the theorem by name to a concrete model
  (`d ∈ {1, 2}`, mark intensity `δ₁`, drivers from `LevyDriver.exists`) and exhibits a
  non-degenerate conclusion (a specific nonzero moment, a σ-algebra other than `⊥`, a solution
  that is not almost surely `0`). The models are finite-activity; the caveats each file states
  (the Kolmogorov constant is `𝔼[Z⁴]` rather than the literal `3`, the representing pair of
  `W_1` has nonzero energy but its Itô/marked split is not claimed, the separated cell-average
  rate is an upper bound) are listed in `Plan.md` C1.

## Lint

`tools/lint.sh` runs `lake build`, then `_audit.lean` (`#print axioms` over every load-bearing
declaration, written to `audit_output.txt`), and fails on any `sorryAx`-tainted theorem beyond
`tools/sorry_baseline.txt` (empty). The script is authoritative for what it enforces:
it fails on a failed audit run, an axiom outside `tools/axiom_allowlist.txt`, an audit target
with no report, and prose whose quoted pins or counts disagree with the tree
(`tools/check_docs.sh`). Wire into pre-commit via:

```
cp tools/lint.sh .git/hooks/pre-commit
```

## License

Apache 2.0 — see [LICENSE](LICENSE).

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md).

## Status

Current state is whatever `lake build` and `bash tools/lint.sh` report; the per-result state is
`tools/cited_axioms.md`, and `GOAL.md` §1 is the definition of done.

## Authors

Christian Garry.
