# Changelog

Changes a downstream project can notice: public modules and declarations added, removed or
renamed, changes to a statement, and changes to the toolchain or dependency pins. Internal
refactors and documentation are not listed; git has those.

## Unreleased

### Added

- `BSDEJ/HilbertCell*.lean`: the conditional cell average and cell-projection defect of a
  Hilbert-space-valued process, with first-order rates `cellDefect_le_of_projection` and
  `cellDefect_le_of_projection_variation` for the projection of a family that is Lipschitz, or
  of bounded variation, in time.
- `Poisson/AddOnePoint*.lean`, `Poisson/CountIntegrationByParts.lean`,
  `Poisson/DeterministicKernel.lean`, `Poisson/CompensatedCountPairing.lean`: the add-one-point
  pairing of a Lipschitz function of a compensated Poisson integral with a compensated count.
- `Driver/AddOnePointRepresentation.lean`, `Driver/BrownianIntegrandZero.lean`,
  `BSDEJ/AddOnePointCell.lean`: the jump integrand in the representation of such a functional,
  the vanishing of its Brownian integrand, and the resulting cell identity.
- `BSDEJ/AddOnePointRate.lean`: for the jump integrand `U` of a Lipschitz function of
  `∫∫ γ(s) a(e) Ñ(ds, de)` and nondecreasing weights, the first-order rate
  `cellDefect_smul_fibre_le` of the `L²(ν)`-valued process `c(s) U_s`, and
  `cellDefect_le_of_ae_eq_affine` for an affine function of it. Supporting modules:
  `Probability/L2Class.lean`, `Poisson/IntegrandFibre.lean`, `Poisson/WeightedFibre.lean` (the
  `L²(ν)`-valued process of a marked integrand), `Poisson/ProductKernel.lean`, and
  `BSDEJ/HilbertCellAffine.lean` (the cell-projection defect under affine maps, linear
  isometries and modification).
- `Driver/GaussianShiftRepresentation.lean`, `BSDEJ/GaussianShiftCell.lean`,
  `BSDEJ/GaussianShiftRate.lean`: for the Brownian integrand `Z` of a Lipschitz function `F` of
  `ℓ + ∫ γ(s) σ dW + ∫∫ k dÑ` with deterministic kernels, the identity
  `ae_integral_mul_brownianIntegrand_eq` (`𝔼[G Z_t] = γ(t) σ 𝔼[G F'(L)]`), the first-order rate
  `cellDefect_smul_euclidean_le` of the `ℝ^d`-valued process `c(s) Z_s`,
  `cellDefect_le_of_ae_eq_affine_euclidean` for an affine function of it, and its energy bound.
  `BSDEJ/HilbertCellProjectionBound.lean` and `BSDEJ/AddOnePointEnergy.lean` give the general
  energy bound and the one for the jump integrand. Supporting modules:
  `Probability/GaussianLipschitz.lean` (Gaussian integration by parts for Lipschitz functions),
  `Probability/GaussianPairPairing.lean`, `Brownian/DeterministicIntegrand.lean`,
  `Brownian/DeterministicTrig.lean`, `Brownian/DeterministicCharacter.lean`,
  `Brownian/DeterministicPair.lean` (Itô integrals of deterministic kernels are conditionally
  Gaussian), `Brownian/HorizonPast.lean` and `Brownian/EuclideanFibre.lean`.
- `Driver/Shift/Basic.lean`, `Driver/Shift/Germ.lean`, `Driver/Shift/Integral.lean`: the Lévy
  driver `LevyDriver.shift D s hs` restarted at a time `s ≥ 0`. Its future is independent of the
  augmented past (`indep_initialAug_iSup_shift`), its augmented joint filtration with that past
  as initial σ-algebra is `t ↦ ℱ (s + t⁺)` (`shiftFiltration_initialAug`), and integrals against
  it are increments of integrals against `D` (`stochasticIntegral_shift_W`,
  `stochasticIntegral_shift_N`). Supporting modules: `Probability/ShiftFiltration.lean`,
  `Probability/TimeShiftEnergy.lean`, `Brownian/TimeShift.lean`, `Brownian/ItoTimeShift.lean`,
  `Poisson/TimeShift.lean` and `Poisson/CompensatedTimeShift.lean`.
- `BSDEJ/FrozenCell.lean`: the two integrands on a cell `(p, q]` for a Lipschitz function `F` of a
  random vector `L = ℓ + ∑_i (W^i_q − W^i_p) σ_i + ∫_p^q ∫ a dÑ` of `ℝⁿ`, up to an `L²` error in
  the represented variable. The conditional cell integral of `U` is that of `F(L + a) − F(L)`
  (`lintegral_condExp_cell_sub_addOnePoint_frozen_sq_le`), and that of `Z^j` is that of the finite
  shift `η⁻¹ (F(L + η σ_j) − F(L))` up to an explicit error
  (`lintegral_condExp_cell_sub_shift_frozen_sq_le`). The exact statements are in
  `BSDEJ/AddOnePointVectorCell.lean` and `BSDEJ/GaussianShiftVectorCell.lean`. Supporting
  modules: `Driver/AddOnePointVector.lean`, `Driver/GaussianShiftVector.lean`,
  `Driver/RepresentationStability.lean` (the integrands depend continuously on the represented
  variable), `Poisson/AddOnePointVector.lean`, `Brownian/IncrementVector.lean`,
  `Probability/CondGaussianVector.lean`, `Probability/GaussianShiftEstimate.lean`,
  `Probability/WeightedCharacter.lean` and `BSDEJ/HilbertCellDifference.lean`.
- `Analysis/LipschitzMollify.lean`, `Analysis/RademacherShift.lean`: the convolution of a Lipschitz
  function with a normalised bump function is smooth, keeps the Lipschitz constant and is
  uniformly close (`LipschitzWith.normed_convolution`, `LipschitzWith.dist_normed_convolution_le`),
  its derivative is the average of the almost-everywhere derivative
  (`LipschitzWith.fderiv_normed_convolution`), and one small shift makes the function
  differentiable at a random vector almost surely without decreasing an average below its mean
  (`LipschitzWith.exists_shift_ae_differentiableAt`).
- `BSDEJ/CellOrthogonalMartingale.lean`: for a Lipschitz function `F` of the frozen vector `L` of
  a cell `(p, q]`, the second moment of the part of `F(L)` orthogonal to the constants, the
  Brownian increments and the marks is at most
  `(q − p) ∑_j 𝔼|DF(L) σ_j − z_j|² + (q − p) (2K)² ν(E) 𝔼‖L − ξ‖²`
  (`lintegral_cell_orthogonal_sq_le`, `integral_cell_orthogonal_sq_le`). Supporting modules:
  `Driver/WindowIntegral.lean` (joint integrals over a window and their isometry),
  `BSDEJ/HilbertCellConstant.lean`, `BSDEJ/FrozenCellBrownian.lean`,
  `BSDEJ/FrozenCellJump.lean` and `BSDEJ/CellResidual.lean`.
- `Probability/GaussianAverage.lean`, `Probability/GaussianAverageDeriv.lean`,
  `Probability/GaussianAverageSemigroup.lean`: the average `gaussAvg v F y` of a continuous function
  of linear growth against a centred real Gaussian law, its derivatives `gaussD1` and `gaussD2` in
  `y`, the heat equation in the variance (`hasDerivAt_gaussAvg_var`), joint strict
  differentiability, the semigroup and commutation rules, and sup-norm bounds.
- `Probability/GaussianPoincare.lean`: the Gaussian Poincaré inequality centred at the base point,
  `𝔼 (F(y + w) − F(y))² ≤ v 𝔼 F'(y + w)²` (`integral_sub_sq_gaussianReal_le`).
- `Probability/GaussianTilt.lean`: `𝔼 |1 + κ w| ≤ 1 + 6 κ⁴ v²` (`integral_abs_one_add_mul_le`).
- `Probability/GaussianVariableStep.lean`: a bound of the second derivative of `gaussAvg s₀ u` from
  the size of one averaging step whose variance depends on the point (`gaussD2_sup_le_of_step`).

### Added

Moved from
[mvfbsdej-well-posedness-lean](https://github.com/cgarryZA/mvfbsdej-well-posedness-lean) at
`b24d61d`, with the namespaces of this library:

- Local stochastic integrals along stopping times: `Martingale.LocalIntegral`
  (`IsLocalBrownianIntegral`, `IsLocalCompensatedIntegral`) and `Martingale.LocalWeight`, with
  the Burkholder–Davis–Gundy inequality at `p = 1` (`Martingale.BDGOne`, `Martingale.Lenglart`,
  `Probability.EnergyHitting`, `Probability.PathSup`).
- The compensation formula on the whole mark space and the compensated integral of an integrable
  predictable integrand, as a pathwise integral and as a martingale:
  `Poisson.CompensationFormula`, `Poisson.CompensatedPathwise`, `Poisson.PathwiseMartingale`.
- Linear backward and forward equations with jumps whose drift is a random process, in the
  namespace `BSDEJ.Linear`: `LinearBSDEJ`, `LinearFSDEJ`, their versions `LinearBSDEJInt`,
  `LinearFSDEJInt` with an almost surely integrable drift, linear combinations of solutions, and
  the `L²` estimates, also for `ℝᵐ`-valued `Y` and a jointly measurable drift
  (`BSDEJ.Linear` and the modules `BSDEJ.Linear*`).

### Removed

- The module `LevyStochCalc.Poisson.MathFinBridge` and its three declarations,
  `PoissonRandomMeasure.toMathFin`, `PoissonRandomMeasure.toMathFin_N` and
  `PoissonRandomMeasure.itoLevyIntegralL2_norm`. Nothing in the library used them. A project
  that needs the bridge to formal-mathfin's `PoissonRandomMeasure` can copy the file from
  `v0.1.1`.
- `LevyStochCalc.Probability.comap_prod_eq_sup`. Use Mathlib's `MeasurableSpace.comap_prodMk`,
  which states the same identity. Under `rw` the Mathlib form may not match syntactically;
  `(MeasurableSpace.comap_prodMk _ _).trans` does.

## 0.1.1 — 2026-12-07

First tagged release, and the version indexed on Reservoir.

- Lean `v4.32.0`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`, BrownianMotion
  `4d52fa776130a29d4ad7d6eda2035a919c0b4696`, MathFin `784a8311f75a1519a23717856df9982bd6a9a370`.
- No `sorry` and no `axiom` declaration; every audited declaration reduces to `propext`,
  `Classical.choice` and `Quot.sound`.
