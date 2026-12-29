/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.BSDEJ.FrozenCell
import NonvacuityJumpFibreRate

/-!
# The two integrands on a cell with frozen coefficients, over a driver of infinite activity

Over a Lévy driver whose mark intensity is Lebesgue measure on `ℝ`, let `u = (1, 1) ∈ ℝ²` and

`L = (W_{1/2} − W_{1/4}) u + ∫_{1/4}^{1/2} ∫_ℝ (1 + |e|)^{-1} u Ñ(ds, de)`,

and let `F(x) = 2 x_0 + |x_1|`, which is Lipschitz and not affine. The representation of `F(L)`
satisfies the hypotheses of the one-cell statements with error `0`, and both limits are nonzero:
`F(x + r u) − F(x) ≥ r` for every `x` and every `r ≥ 0`.

## Main statements

* `exists_frozenCell` — some probability space carries such a driver, together with the
  representation and the two one-cell statements.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace LevyStochCalc.Examples.Nonvacuity

open LevyStochCalc.BSDEJ.HilbertCell
open LevyStochCalc.Brownian.Ito LevyStochCalc.Poisson LevyStochCalc.Poisson.Compensated
open LevyStochCalc.Driver LevyStochCalc.Driver.LevyDriver

/-- The direction `(1, 1)`. -/
noncomputable def diagVector : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ => 1

/-- The function `x ↦ 2 x_0 + |x_1|`. -/
noncomputable def kinkedSum (x : EuclideanSpace ℝ (Fin 2)) : ℝ := 2 * x 0 + |x 1|

theorem diagVector_apply (i : Fin 2) : diagVector i = 1 := rfl

theorem lipschitzWith_kinkedSum : LipschitzWith 3 kinkedSum :=
  LipschitzWith.of_dist_le_mul fun x y => by
    have h0 := PiLp.norm_apply_le (x - y) 0
    have h1 := PiLp.norm_apply_le (x - y) 1
    rw [PiLp.sub_apply, Real.norm_eq_abs] at h0 h1
    have h2 := abs_abs_sub_abs_le_abs_sub (x 1) (y 1)
    rw [Real.dist_eq, dist_eq_norm, kinkedSum, kinkedSum]
    push_cast
    rw [abs_le] at h0 h2 ⊢
    constructor <;> linarith [h2.1, h2.2, h0.1, h0.2]

/-- The increment of `x ↦ 2 x_0 + |x_1|` along `(1, 1)` is at least the length of the step. -/
theorem le_kinkedSum_add_sub (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    r ≤ kinkedSum (x + r • diagVector) - kinkedSum x := by
  simp only [kinkedSum, PiLp.add_apply, PiLp.smul_apply, diagVector_apply, smul_eq_mul, mul_one]
  have h := abs_sub_abs_le_abs_sub (x 1) (x 1 + r)
  rw [sub_add_cancel_left, abs_neg, abs_of_nonneg hr] at h
  linarith

/-- **The one-cell statements over a driver of infinite activity.** Some probability space
carries a Lévy driver with Lebesgue mark intensity, a random vector
`L = (W_{1/2} − W_{1/4}) u + ∫_{1/4}^{1/2} ∫ (1 + |e|)^{-1} u dÑ` and a representation of `F(L)`
for which the conditional mean of `∫_{1/4}^{1/2} U_s ds` is that of
`(1/4) (F(L + (1 + |e|)^{-1} u) − F(L))`, and, for every `0 < η ≤ 1/2`, the conditional mean of
`∫_{1/4}^{1/2} Z_s ds` is that of `(1 / (4 η)) (F(L + η u) − F(L)) ≥ 1/4` up to an error of second
moment at most `9 η²`. -/
theorem exists_frozenCell :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver P 1 (volume : Measure ℝ))
      (J : Fin 2 → MarkedHorizonIntegrand P volume (Brownian.augFiltration D.filtration P) 1)
      (U : MarkedHorizonIntegrand P volume (Brownian.augFiltration D.filtration P) 1)
      (Z : Fin 1 → HorizonIntegrand P (Brownian.augFiltration D.filtration P) 1)
      (L : Ω → EuclideanSpace ℝ (Fin 2)) (y : ℝ),
      (∀ i ω s e, (J i).toFun ω s e
        = (Set.Ioc (1 / 4 : ℝ) (1 / 2)).indicator (fun _ => decayMark e) s) ∧
      (∀ i ω, L ω i = ((D.W.W 0).W (1 / 2) ω - (D.W.W 0).W (1 / 4) ω)
        + (J i).integral D.N D.isPoissonFiltration_aug ω) ∧
      ((fun ω => kinkedSum (L ω))
        =ᵐ[P] fun ω => y + jointIntegral (fun k => D.isBrownianFiltration_aug k)
          D.isPoissonFiltration_aug Z U ω) ∧
      (∫⁻ ω, ‖(P[fun ω => ∫ s in Set.Icc (1 / 4 : ℝ) (1 / 2), U.fibre ω s |
            Brownian.augFiltration D.filtration P (1 / 4)]) ω
          - (P[fun ω => (1 / 2 - 1 / 4 : ℝ) •
              addOnePointClass volume kinkedSum (fun e => decayMark e • diagVector) (L ω) |
            Brownian.augFiltration D.filtration P (1 / 4)]) ω‖ₑ ^ 2 ∂P = 0) ∧
      (∀ η : ℝ, 0 < η → η ≤ 1 / 2 →
        ∫⁻ ω, ‖(P[fun ω => ∫ s in Set.Icc (1 / 4 : ℝ) (1 / 2), (Z 0).toFun ω s |
            Brownian.augFiltration D.filtration P (1 / 4)]) ω
          - (1 / 2 - 1 / 4) / η * (P[fun ω => kinkedSum (L ω + η • diagVector) - kinkedSum (L ω) |
            Brownian.augFiltration D.filtration P (1 / 4)]) ω‖ₑ ^ 2 ∂P
        ≤ ENNReal.ofReal (9 * η ^ 2)) ∧
      (∀ η : ℝ, 0 < η → ∀ ω, η ≤ kinkedSum (L ω + η • diagVector) - kinkedSum (L ω)) ∧
      ∀ ω, ∀ᵐ e ∂(volume : Measure ℝ),
        0 < addOnePointClass volume kinkedSum (fun e => decayMark e • diagVector) (L ω) e := by
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ := LevyDriver.exists 1 ℝ (volume : Measure ℝ)
  have ham : Measurable fun e : ℝ => decayMark e • diagVector :=
    measurable_decayMark.smul_const _
  have ha : MemLp (fun e : ℝ => decayMark e • diagVector) 2 volume :=
    (ContinuousLinearMap.toSpanSingleton ℝ diagVector).comp_memLp' memLp_decayMark
  obtain ⟨J, hJ⟩ := exists_windowKernel (T := 1) P (Brownian.augFiltration D.filtration P)
    (p := 1 / 4) (q := 1 / 2) (by norm_num) (by norm_num) ham ha
  set σ : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ => diagVector
  set S : Fin 2 → Ω → ℝ := fun i ω => ((D.W.W 0).W (1 / 2) ω - (D.W.W 0).W (1 / 4) ω)
    + (J i).integral D.N D.isPoissonFiltration_aug ω with hS
  set L : Ω → EuclideanSpace ℝ (Fin 2) := fun ω => WithLp.toLp 2 fun i => S i ω
  have hS2 : ∀ i, MemLp (S i) 2 P := fun i =>
    (memLp_two_increment (D.W.W 0) (by norm_num) (by norm_num)).add
      (MarkedHorizonIntegrand.memLp D.N _ (J i))
  have hSm : ∀ i, AEStronglyMeasurable[Brownian.augFiltration D.filtration P 1] (S i) P := by
    intro i
    have hW : ∀ t : ℝ, t ≤ 1 →
        StronglyMeasurable[Brownian.augFiltration D.filtration P 1] ((D.W.W 0).W t) := fun t ht =>
      (((D.isBrownianFiltration_aug 0).measurable t).mono
        ((Brownian.augFiltration D.filtration P).mono ht) le_rfl).stronglyMeasurable
    exact ((hW _ (by norm_num)).sub (hW _ (by norm_num))).aestronglyMeasurable.add
      (MarkedHorizonIntegrand.aestronglyMeasurable D.N _ (J i))
  have hX2 : MemLp (fun ω => kinkedSum (L ω)) 2 P :=
    ((hS2 0).const_mul 2).add (hS2 1).norm
  have hXm : AEStronglyMeasurable[Brownian.augFiltration D.filtration P 1]
      (fun ω => kinkedSum (L ω)) P := ((hSm 0).const_mul 2).add
        (continuous_abs.comp_aestronglyMeasurable (hSm 1))
  set y : ℝ := ∫ ω, kinkedSum (L ω) ∂P
  obtain ⟨Z, U, -, -, hZU⟩ := D.exists_predictable_jointIntegral one_pos
    (Z := fun ω => kinkedSum (L ω) - y) (hX2.sub (memLp_const y))
    (hXm.sub aestronglyMeasurable_const)
    (by rw [integral_sub (hX2.integrable (by norm_num)) (integrable_const y)]; simp [y])
  have hrep : (fun ω => kinkedSum (L ω))
      =ᵐ[P] fun ω => y + jointIntegral (fun k => D.isBrownianFiltration_aug k)
        D.isPoissonFiltration_aug Z U ω := by
    filter_upwards [hZU] with ω hω
    rw [← hω]
    ring
  have hL : ∀ i, (fun ω => L ω i) =ᵐ[P] fun ω =>
      ((0 : EuclideanSpace ℝ (Fin 2)) + ∑ k : Fin 1,
        ((D.W.W k).W (1 / 2) ω - (D.W.W k).W (1 / 4) ω) • σ k) i
        + (J i).integral D.N D.isPoissonFiltration_aug ω := fun i => ae_of_all _ fun ω => by
    simp [L, hS, σ, diagVector_apply]
  refine ⟨Ω, inferInstance, P, inferInstance, D, J, U, Z, L, y, fun i ω s e => ?_,
    fun _ _ => rfl, hrep, ?_, fun η hη0 hη => ?_, fun η hη ω => le_kinkedSum_add_sub _ hη.le,
    fun ω => ?_⟩
  · rw [hJ]
    simp [diagVector_apply]
  · have h := lintegral_condExp_cell_sub_addOnePoint_frozen_sq_le
      (fun k => D.isBrownianFiltration_aug k) D.isPoissonFiltration_aug D.crossWitness.aug
      (p := 1 / 4) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num) hJ (σ := σ)
      (ℓ := fun _ => 0) aestronglyMeasurable_const (memLp_const 0) hL lipschitzWith_kinkedSum
      aestronglyMeasurable_const (memLp_const y) hrep aestronglyMeasurable_const (memLp_const y)
      hrep
    simpa using h
  · have h := lintegral_condExp_cell_sub_shift_frozen_sq_le
      (fun k => D.isBrownianFiltration_aug k) D.isPoissonFiltration_aug D.crossWitness.aug
      (p := 1 / 4) (q := 1 / 2) (η := η) (by norm_num) (by norm_num) (by norm_num)
      hη0 (by nlinarith) hJ (σ := σ)
      (ℓ := fun _ => 0) aestronglyMeasurable_const (memLp_const 0) hL lipschitzWith_kinkedSum
      aestronglyMeasurable_const (memLp_const y) hrep aestronglyMeasurable_const (memLp_const y)
      hrep 0
    have e2 : (1 / 2 - 1 / 4 : ℝ) * ∑ i, ‖σ i‖ ^ 2 = 1 / 2 := by
      simp only [σ, Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul,
        EuclideanSpace.real_norm_sq_eq, diagVector_apply]
      norm_num
    have e3 : 2 * ENNReal.ofReal ((η * (3 * √(1 / 2))) ^ 2) = ENNReal.ofReal (9 * η ^ 2) := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), mul_pow, mul_pow,
        Real.sq_sqrt (by norm_num)]
      congr 1
      ring
    simp only [e2, sub_self, enorm_zero, NNReal.coe_ofNat, e3] at h
    simpa using h
  · filter_upwards [coeFn_addOnePointClass lipschitzWith_kinkedSum ha (L ω)] with e he
    rw [he]
    exact (decayMark_pos e).trans_le (le_kinkedSum_add_sub _ (decayMark_pos e).le)

end LevyStochCalc.Examples.Nonvacuity
