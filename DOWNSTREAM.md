# Downstream uses of LevyStochCalc

[Back to the README](README.md) · [Mathematical applications](#mathematical-applications) · [Formalisation infrastructure](#formalisation-infrastructure) · [Benchmarks and datasets](#benchmarks-and-datasets) · [References and evaluations](#references-and-evaluations)

Several projects copy Lean modules into their own source trees, so a package dependency search misses them.
The links below show which proofs use LevyStochCalc and where its definitions and proofs are distributed.

## Mathematical applications

### KLS conjecture

Hongru Zhao’s [KLS15 formalisation](https://github.com/HongruZhao/KLS15/blob/a83ea1f7d04dbddd881b853b43f5b6a18258b059/README.md) proves a dimension-free Poincaré bound for isotropic
log-concave measures. The [diffusion argument](https://github.com/HongruZhao/KLS15/blob/a83ea1f7d04dbddd881b853b43f5b6a18258b059/lean_14/KLS/DiffusionUnboundedIto.lean#L63-L91)
applies `itoFormula_of_unbounded` to express the change in a smooth function of the diffusion
as drift, stochastic integral and second-order terms.

The related human-ai-mathematics project [documents its selection of 196 modules](https://github.com/human-ai-mathematics/kls-lean/blob/50e91b7a4d60cde1674420078131d0db52d54141/formalization/vendor/README.md#L9-L33)
from LevyStochCalc at `984dbf0` for the stochastic localisation argument in KLS500.
These include the vector Itô formula, Picard iteration, exit times and the continuous-time Doob inequality.

### Hit-and-Run sampling

The Lean formalisation of Yunbum Kook and Santosh S. Vempala’s
[*Spectral Gaps of Hit-and-Run and Coordinate Hit-and-Run*](https://arxiv.org/abs/2608.16878v1)
uses LevyStochCalc through [KLS15](#kls-conjecture). Its [source manifest](https://github.com/yunbum-kook/hit-and-run-lean/blob/0c2b246c4a12c92938b9f9d72fa352e8f17081d6/vendor/KLS15/PRODUCTION-PROVENANCE.json#L8911)
lists 196 LevyStochCalc modules. The KLS15 diffusion proof [applies `itoFormula_of_unbounded`](https://github.com/yunbum-kook/hit-and-run-lean/blob/0c2b246c4a12c92938b9f9d72fa352e8f17081d6/vendor/KLS15/KLS/DiffusionUnboundedIto.lean#L85-L91).
For the uniform measure on a convex body, the formalisation [bounds the Poincaré constant](https://github.com/yunbum-kook/hit-and-run-lean/blob/0c2b246c4a12c92938b9f9d72fa352e8f17081d6/vendor/ProjectAdapters/KLS15UniformConsumer.lean#L11-L24)
by 15 times the operator norm of the covariance matrix. The proofs use this estimate to [bound the spectral gap and mixing time](https://github.com/yunbum-kook/hit-and-run-lean/blob/0c2b246c4a12c92938b9f9d72fa352e8f17081d6/vendor/ProjectAdapters/MainSourceComplete.lean#L10-L67)
for both samplers.

### MindFormal

Anoop R. Menon’s Lean formalisation of *One Mind* [credits LevyStochCalc for the matrix Itô formula](https://github.com/anoopmenon9/mindformal/blob/v1.0.0/README.md#L112-L117).
Its [third-party notices](https://github.com/anoopmenon9/mindformal/blob/v1.0.0/NOTICE#L60-L69)
record 181 files from `e88d0e4`, including 88 that the project adapted to its Lean and Mathlib versions.
The release retains the [vector Itô formula and its proof](https://github.com/anoopmenon9/mindformal/blob/v1.0.0/vendor/LevyStochCalc/Brownian/VectorItoFormula.lean#L365-L385).

### Ripple

[Ripple](https://github.com/zinan-huang/Ripple/blob/f344d588c690fd68f4ca80751e4ad3265610c530/README.md) adapts [Doob’s continuous-time L² maximal inequality](https://github.com/zinan-huang/Ripple/blob/f344d588c690fd68f4ca80751e4ad3265610c530/Ripple/Stochastic/DoobContinuous.lean#L1-L18)
and uses it to [bound the L² norm of an elementary Itô integral’s path supremum](https://github.com/zinan-huang/Ripple/blob/f344d588c690fd68f4ca80751e4ad3265610c530/Ripple/Stochastic/ContinuousItoElementary.lean#L80-L106)
by twice the L² norm of its terminal value. In its work on Knight’s theorem, Ripple
[applies `martingale_compMono`](https://github.com/zinan-huang/Ripple/blob/f344d588c690fd68f4ca80751e4ad3265610c530/Ripple/Stochastic/KnightTerminalValue.lean#L77-L89)
to prove almost sure convergence along the nonnegative integers for a martingale with uniformly bounded first moments at those times.

- **Strong SDEs.** The [continuous Itô integral estimate](https://github.com/zinan-huang/Ripple/blob/f344d588c690fd68f4ca80751e4ad3265610c530/Ripple/Stochastic/ContinuousItoElementary.lean#L182-L188)
  gives a [Lipschitz bound](https://github.com/zinan-huang/Ripple/blob/f344d588c690fd68f4ca80751e4ad3265610c530/Ripple/Stochastic/StrongSDEConcreteMaps.lean#L314-L328) of $2\sqrt{T} L_i$ for each noise channel with coefficient Lipschitz constant $L_i$.
  Ripple combines these bounds with the drift estimate to [prove that the Picard map has a unique fixed point](https://github.com/zinan-huang/Ripple/blob/f344d588c690fd68f4ca80751e4ad3265610c530/Ripple/Stochastic/StrongSDEConcreteMaps.lean#L516-L543) on sufficiently short time intervals.
- **Gaussian approximation of density-dependent Markov chains.** Ripple [uses `martingale_compMono`](https://github.com/zinan-huang/Ripple/blob/f344d588c690fd68f4ca80751e4ad3265610c530/Ripple/Stochastic/FiniteChannelExponentialLimit.lean#L231-L254)
  to restrict exponential martingales to a finite time interval. The resulting [exponential maximal inequality](https://github.com/zinan-huang/Ripple/blob/f344d588c690fd68f4ca80751e4ad3265610c530/Ripple/Kurtz/StrongApprox/ChannelExponentialDriver.lean#L89-L106)
  controls [a remainder term](https://github.com/zinan-huang/Ripple/blob/f344d588c690fd68f4ca80751e4ad3265610c530/Ripple/Kurtz/StrongApprox/SectionFourRemainderBounds.lean#L234-L250) in the proof of [Kurtz’s Theorem 4.4 (1978)](https://github.com/zinan-huang/Ripple/blob/f344d588c690fd68f4ca80751e4ad3265610c530/Ripple/Kurtz/StrongApprox/KurtzTheoremFourFour.lean#L249-L284).

### Kyprianou on Prove2Me

The formalisation of Andreas Kyprianou’s *Introductory Lectures on Fluctuations of Lévy Processes with Applications*
uses [a copy of the Poisson random measure definition](https://github.com/prove2me/formalpedia/blob/ef790bb145cacdbbc0cf5099ebbe1f52f0795d9e/envs/0df444a/Definitions/hex_92/hex_28/Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure.lean#L1-L17)
from LevyStochCalc via the KLS project.

- [Chapter 2, Lévy–Itô decomposition](https://prove2.me/missions/Kyprianou_%282006%29%2C_Chapter_2%3A_L%C3%A9vy%E2%80%93It%C3%B4_Decomposition_and_Path_Structure) — The [construction of independent Brownian and Poisson drivers](https://github.com/prove2me/formalpedia/blob/ef790bb145cacdbbc0cf5099ebbe1f52f0795d9e/envs/0df444a/Solutions/hex_86/hex_49/Sol_Kyprianou_Ch02_sourceFaithfulLevyItoIndependentDriversV1.lean#L111-L128)
  invokes `BrownianMotion.exists_readable`, a [port of `BrownianMotion.exists`](https://github.com/prove2me/formalpedia/blob/ef790bb145cacdbbc0cf5099ebbe1f52f0795d9e/envs/0df444a/Theorems/hex_d5/hex_2e/Thm_LevyStochCalc_Brownian_BrownianMotion_exists_readable.lean#L33-L46).
  A [separate proof of independence for disjoint Poisson regions](https://github.com/prove2me/formalpedia/blob/ef790bb145cacdbbc0cf5099ebbe1f52f0795d9e/envs/0df444a/Solutions/hex_5d/hex_20/Sol_Kyprianou_ch02PoissonDisjointRegionsIndependentSigma_2.lean#L51-L74)
  uses the random measure’s independence field and two LevyStochCalc lemmas.
- [Chapter 4, storage models and paths of bounded variation](https://prove2.me/missions/Kyprianou_%282006%29%2C_Chapter_4%3A_General_Storage_Models_and_Paths_of_Bounded_Variation) — Corollary 4.6 uses `PoissonRandomMeasure` to state the compensated jump martingale result.
  In [Exercise 4.5](https://github.com/prove2me/formalpedia/blob/ef790bb145cacdbbc0cf5099ebbe1f52f0795d9e/envs/0df444a/Solutions/hex_d8/hex_71/Sol_Kyprianou_Ch04_finiteBandNestedMarkMartingaleV1.lean#L13-L57), the proof fixes time and enlarges the set of marks.
  Independence on disjoint regions gives the martingale property for the resulting sequence of compensated integrals.

### MathFin

MathFin’s [provenance note](https://github.com/formal-applied-math/formal-mathfin/blob/7932a03ef3c9e28446becdf7880b128a779e1891/MathFin/Probability/Jumps/PoissonRandomMeasure.lean#L30-L36) credits LevyStochCalc for the choice of fields in
`PoissonRandomMeasure`. MathFin proves its own isometry results. Its [reference index](https://formal-applied-math.github.io/formal-mathfin/references.html)
cites LevyStochCalc on four results covering the orthogonal martingale measure, the simple-integrand
and L² isometries, and the compensated integral operator.

## Formalisation infrastructure

- **LeanPool** distributes the [KLS development](#kls-conjecture) with [187 LevyStochCalc module imports](https://github.com/LeanPool/lean-pool/blob/fbb27e23342654e4b57c75774aead12609682c8d/LeanPool/KLS/Imports.lean#L499-L685).
  The [proof of Dynkin’s identity](https://github.com/LeanPool/lean-pool/blob/fbb27e23342654e4b57c75774aead12609682c8d/LeanPool/KLS/FunctionalInequalities/Probability/Diffusion/Dynkin.lean#L178-L184) calls `itoFormula_of_unbounded`.
- **Prove2Me** runs a [dedicated LevyStochCalc mission](https://prove2.me/missions/LevyStochCalc%3A_L%C3%A9vy-Driven_Stochastic_Calculus%2C_It%C3%B4%E2%80%93L%C3%A9vy_Formula_and_Jump_SDEs) that also includes declarations from prerequisite libraries.
  The [completed missions list](https://prove2.me/f/stochastic-systems?status=completed) recorded 2,911 theorems in December 2026.
  The mission marks the general Itô–Lévy formula for a jump diffusion as proved.
- **Tengoku** [imports MathFin’s Poisson random measure module](https://github.com/competemath/tengoku/blob/f36978f2651c18f2313d570cf9e6c8172171f38f/Tengoku/FormalMathfin.lean#L238).
  Its copy [retains MathFin’s attribution](https://github.com/competemath/tengoku/blob/f36978f2651c18f2313d570cf9e6c8172171f38f/Tengoku/FormalMathfin/MathFin/Foundations/PoissonRandomMeasure.lean#L27-L33) to LevyStochCalc for the structure design.

## Benchmarks and datasets

**Formalpedia** publishes [Prove2Me definitions, statements and accepted proofs](https://github.com/prove2me/formalpedia/blob/ef790bb145cacdbbc0cf5099ebbe1f52f0795d9e/README.md#L30-L46).
The 6 December 2026 snapshot includes the [Brownian Itô formula](https://github.com/prove2me/formalpedia/blob/ef790bb145cacdbbc0cf5099ebbe1f52f0795d9e/envs/0df444a/Solutions/hex_aa/hex_03/Sol_LevyStochCalc_Brownian_Ito_IsItoVersion_itoFormula.lean)
and the [isometry for simple compensated Poisson integrals](https://github.com/prove2me/formalpedia/blob/ef790bb145cacdbbc0cf5099ebbe1f52f0795d9e/envs/0df444a/Solutions/hex_d0/hex_7f/Sol_LevyStochCalc_Poisson_Compensated_simpleIntegral_sq_lintegral_eq.lean).
The solution files identify both the submitter and the original source author.

**Universal Lean Adapter** samples that snapshot for a Lean version-migration benchmark.
Its [100k tier’s public development list](https://github.com/marwahaha/universal-lean-adapter/blob/9af21089a3d476ebc0beb8963f9fa26f28c2252f/benchmarks/tiers/100k-dev.txt)
contains 20 LevyStochCalc files among 20,000 entries — four definition files, ten theorem statements
and six solutions. The [sampling procedure](https://github.com/marwahaha/universal-lean-adapter/blob/9af21089a3d476ebc0beb8963f9fa26f28c2252f/docs/BENCHMARK.md#L39-L56) selects files by a seeded shuffle.

## References and evaluations

- **Atlas Coelestis** [lists LevyStochCalc as a reference](https://github.com/sherrylixuecheng/atlas-coelestis/blob/1a80852da629b086bc63986e9be9400120765833/docs/libraries.md#L106) for Itô–Lévy calculus and jump SDEs. Its catalogue records no import.
- **Formalization Corpus** [records an inspection of `iIndep_iSup_fiber`](https://github.com/dzackgarza/formalization-corpus/blob/a8e19dac434388c7bd6d451bef388a29d058e2c2/SOURCES.md#L95) at `baf75d5`.
  The same revision of the catalogue lists the library under [pending sources](https://github.com/dzackgarza/formalization-corpus/blob/a8e19dac434388c7bd6d451bef388a29d058e2c2/pending-sources.tsv#L25).

To add a project or correct an entry, [open an issue](https://github.com/cgarryZA/LevyStochCalc/issues/new)
with a link to the relevant proof, import or citation.
