/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.BSDEJ.AddOnePointEnergy
import LevyStochCalc.BSDEJ.GaussianShiftRate
import LevyStochCalc.Driver.DeterministicItoMeasurable
import NonvacuityJumpFibreRate

/-!
# The cell-projection rate of the Brownian integrand over a driver of infinite activity

Over a Lévy driver with one Brownian coordinate and Lebesgue mark intensity on `ℝ`, let

`L = ∫_0^1 e^{-(1-s)} dW_s + ∫_0^1 ∫_ℝ e^{-(1-s)} (1 + |e|)^{-1} Ñ(ds, de)`,

and let `Z` and `U` be the integrands in the predictable representation of the positive part of
`L`. The positive part is not differentiable at `0`. The process `e^{-(1-s)} Z_s` satisfies the
hypotheses of `cellDefect_smul_euclidean_le_of_jointIntegral` with `K = 1` and
`c(s) = γ(s) = e^{-(1-s)}`, and its cell-projection defect with `N` steps is at most `1 / N`.

## Main statements

* `integral_brownianIntegrand_pos` — the mean of `Z` is positive at almost every time.
* `exists_brownianIntegrand_cellDefect_le` — some probability space carries such a driver, together
  with the kernels, the representation, the rate and the energy bounds of `Z` and `U`.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace LevyStochCalc.Examples.Nonvacuity

open LevyStochCalc.BSDEJ.HilbertCell
open LevyStochCalc.Brownian.Ito LevyStochCalc.Poisson LevyStochCalc.Poisson.Compensated
open LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion
open LevyStochCalc.Driver LevyStochCalc.Driver.LevyDriver

/-- The positive part has derivative `1` at a positive point. -/
theorem deriv_posPart_of_pos {x : ℝ} (hx : 0 < x) : deriv (fun x : ℝ => max x 0) x = 1 := by
  have h : (fun x : ℝ => max x 0) =ᶠ[nhds x] id := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact max_eq_left hy.le
  rw [h.deriv_eq, deriv_id]

/-- The derivative of the positive part is nonnegative. -/
theorem deriv_posPart_nonneg (x : ℝ) : 0 ≤ deriv (fun x : ℝ => max x 0) x :=
  (monotone_id.max monotone_const).deriv_nonneg

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LevyDriver P 1 (volume : Measure ℝ)}

/-- The jump kernel `1_{[0, 1]}(s) e^{-(1-s)} (1 + |e|)^{-1}`. -/
noncomputable def jumpKernel (z : ℝ × ℝ) : ℝ :=
  (Set.Icc (0 : ℝ) 1).indicator expWeight z.1 * decayMark z.2

/-- The jump kernel is a function of the time and the mark only. -/
theorem jumpKernel_deterministic
    {J : MarkedHorizonIntegrand P volume (Brownian.augFiltration D.filtration P) 1}
    (hJ : ∀ ω, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ e, J.toFun ω s e = expWeight s * decayMark e) :
    ∀ ω s e, J.toFun ω s e = jumpKernel (s, e) := by
  intro ω s e
  unfold jumpKernel
  by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
  · simp only [hJ _ s hs, Set.indicator_of_mem hs]
  · simp only [J.vanishing _ s e hs, Set.indicator_of_notMem hs, zero_mul]

/-- The variable `∫ I dW + ∫ J dÑ` is not almost surely zero: its covariance with `W_1` is
`∫_0^1 e^{-(1-s)} ds`. -/
theorem jointIntegral_not_ae_zero
    {I : Fin 1 → HorizonIntegrand P (Brownian.augFiltration D.filtration P) 1}
    {J : MarkedHorizonIntegrand P volume (Brownian.augFiltration D.filtration P) 1}
    (hI : ∀ j ω s, (I j).toFun ω s = (Set.Icc (0 : ℝ) 1).indicator expWeight s) :
    ¬ jointIntegral (fun k => D.isBrownianFiltration_aug k) D.isPoissonFiltration_aug I J
      =ᵐ[P] 0 := by
  intro h0
  obtain ⟨H, hH⟩ : ∃ H : HorizonIntegrand P (Brownian.augFiltration D.filtration P) 1,
      ∀ ω s, H.toFun ω s = (Set.Ioc (0 : ℝ) 1).indicator (fun _ => 1) s :=
    ⟨HorizonIntegrand.ofKernel P _ (measurable_const.indicator measurableSet_Ioc)
      (fun s hs => Set.indicator_of_notMem (fun h => hs (Set.Ioc_subset_Icc_self h)) _)
      ((memLp_const (1 : ℝ)).indicator measurableSet_Ioc), fun _ _ => rfl⟩
  have h1 := integral_mul_integral_mul_jointIntegral (fun k => D.isBrownianFiltration_aug k)
    D.isPoissonFiltration_aug D.crossWitness.aug I J le_rfl zero_lt_one 0 H
    (fun ω s hs => by
      rw [hH]; exact Set.indicator_of_notMem (fun h => absurd h.1 (not_lt.mpr hs)) _)
    (G := fun _ => 1) (Y₀ := fun _ => 0) measurable_const (M := 1) (fun _ => by simp)
    aestronglyMeasurable_const (memLp_const 0)
  rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (by
    filter_upwards [h0] with ω hω
    rw [hω]
    simp), integral_zero] at h1
  have h2 : ∀ ω, ∫ s in Set.Icc (0 : ℝ) 1, (1 : ℝ) * (H.toFun ω s * (I 0).toFun ω s)
      = ∫ s in Set.Ioc (0 : ℝ) 1, expWeight s := fun ω => by
    rw [integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    simp only [hH, hI, one_mul, Set.indicator_of_mem hs,
      Set.indicator_of_mem (Set.Ioc_subset_Icc_self hs)]
  simp only [h2, integral_const, probReal_univ, one_smul] at h1
  have hcont : Continuous expWeight := by
    unfold expWeight
    fun_prop
  have h3 : 0 < ∫ s in (0 : ℝ)..1, expWeight s :=
    intervalIntegral.intervalIntegral_pos_of_pos (hcont.intervalIntegrable _ _)
      expWeight_pos zero_lt_one
  rw [intervalIntegral.integral_of_le zero_le_one] at h3
  exact h3.ne h1

/-- The splitting of the joint integral used for the Brownian integrand. -/
theorem jointIntegral_eq_add
    (I : Fin 1 → HorizonIntegrand P (Brownian.augFiltration D.filtration P) 1)
    (J : MarkedHorizonIntegrand P volume (Brownian.augFiltration D.filtration P) 1) (ω : Ω) :
    jointIntegral (fun k => D.isBrownianFiltration_aug k) D.isPoissonFiltration_aug I J ω
      = (0 + J.integral D.N D.isPoissonFiltration_aug ω)
        + vectorIntegral D.W (fun k => D.isBrownianFiltration_aug k) I ω := by
  simp only [jointIntegral]
  ring

/-- A centred square-integrable variable that is not almost surely zero is positive with positive
probability, so the derivative of the positive part has positive mean along it. -/
theorem integral_deriv_posPart_pos {L : Ω → ℝ} (hL2 : MemLp L 2 P) (hmean : ∫ ω, L ω ∂P = 0)
    (hne : ¬ L =ᵐ[P] 0) : 0 < ∫ ω, deriv (fun x : ℝ => max x 0) (L ω) ∂P := by
  have hdi : Integrable (fun ω => deriv (fun x : ℝ => max x 0) (L ω)) P :=
    Integrable.of_bound ((measurable_deriv _).comp_aemeasurable
      hL2.1.aemeasurable).aestronglyMeasurable 1
      (ae_of_all _ fun ω => abs_deriv_le_of_lipschitz lipschitzWith_posPart _)
  refine lt_of_le_of_ne (integral_nonneg fun ω => deriv_posPart_nonneg _) fun h0 => hne ?_
  have hle : ∀ᵐ ω ∂P, L ω ≤ 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω => deriv_posPart_nonneg _)
      hdi).mp h0.symm] with ω hω
    by_contra hlt
    rw [Pi.zero_apply, deriv_posPart_of_pos (not_le.mp hlt)] at hω
    exact one_ne_zero hω
  have hz : ∫ ω, -L ω ∂P = 0 := by rw [integral_neg, hmean, neg_zero]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (hle.mono fun ω hω => neg_nonneg.mpr hω)
    (hL2.integrable one_le_two).neg).mp hz] with ω hω
  simpa using hω

/-- The joint integral has mean zero. -/
theorem integral_jointIntegral_eq_zero
    (I : Fin 1 → HorizonIntegrand P (Brownian.augFiltration D.filtration P) 1)
    (J : MarkedHorizonIntegrand P volume (Brownian.augFiltration D.filtration P) 1) :
    ∫ ω, jointIntegral (fun k => D.isBrownianFiltration_aug k) D.isPoissonFiltration_aug I J ω ∂P
      = 0 := by
  have hI2 := HorizonIntegrand.memLp (D.W.W 0) (D.isBrownianFiltration_aug 0) (I 0)
  have hJ2 := MarkedHorizonIntegrand.memLp D.N D.isPoissonFiltration_aug J
  simp only [jointIntegral, vectorIntegral, Fin.sum_univ_one]
  rw [integral_add (hI2.integrable one_le_two) (hJ2.integrable one_le_two),
    MarkedHorizonIntegrand.integral_mean_zero D.N D.isPoissonFiltration_aug zero_le_one J,
    HorizonIntegrand.integral_mean_zero (D.W.W 0) (D.isBrownianFiltration_aug 0) zero_le_one (I 0),
    add_zero]

/-- The joint integral is square integrable. -/
theorem memLp_jointIntegral_one
    (I : Fin 1 → HorizonIntegrand P (Brownian.augFiltration D.filtration P) 1)
    (J : MarkedHorizonIntegrand P volume (Brownian.augFiltration D.filtration P) 1) :
    MemLp (jointIntegral (fun k => D.isBrownianFiltration_aug k) D.isPoissonFiltration_aug I J)
      2 P :=
  (memLp_vectorIntegral D.W _ I).add (MarkedHorizonIntegrand.memLp D.N _ J)

/-- **The Brownian integrand of the positive part has positive mean** at almost every time: it is
`e^{-(1-t)} P(L > 0)`, and `L`, centred and not almost surely zero, is positive with positive
probability. -/
theorem integral_brownianIntegrand_pos
    {I Z : Fin 1 → HorizonIntegrand P (Brownian.augFiltration D.filtration P) 1}
    {J U : MarkedHorizonIntegrand P volume (Brownian.augFiltration D.filtration P) 1}
    (hI : ∀ j ω s, (I j).toFun ω s = (Set.Icc (0 : ℝ) 1).indicator expWeight s)
    (hJ : ∀ ω, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ e, J.toFun ω s e = expWeight s * decayMark e)
    {L : Ω → ℝ} (hL : L = jointIntegral (fun k => D.isBrownianFiltration_aug k)
      D.isPoissonFiltration_aug I J) {y : ℝ} (hrep : (fun ω => max (L ω) 0)
      =ᵐ[P] fun ω => y + jointIntegral (fun k => D.isBrownianFiltration_aug k)
        D.isPoissonFiltration_aug Z U ω) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), 0 < ∫ ω, (Z 0).toFun ω t ∂P := by
  have hpos : 0 < ∫ ω, deriv (fun x : ℝ => max x 0) (L ω) ∂P := by
    refine integral_deriv_posPart_pos ?_ ?_ ?_ <;> rw [hL]
    · exact memLp_jointIntegral_one I J
    · exact integral_jointIntegral_eq_zero I J
    · exact jointIntegral_not_ae_zero hI
  have hℓ := aestronglyMeasurable_add_integral_deterministic D.isPoissonFiltration_aug
    D.crossWitness.aug one_pos J (jumpKernel_deterministic hJ) (ℓ := fun _ => 0)
    aestronglyMeasurable_const
  have hℓ2 : MemLp (fun ω => 0 + J.integral D.N D.isPoissonFiltration_aug ω) 2 P :=
    (memLp_const (0 : ℝ)).add (MarkedHorizonIntegrand.memLp D.N _ J)
  have hLe : L =ᵐ[P] fun ω => (0 + J.integral D.N D.isPoissonFiltration_aug ω)
      + vectorIntegral D.W (fun k => D.isBrownianFiltration_aug k) I ω :=
    ae_of_all _ fun ω => by rw [hL]; exact jointIntegral_eq_add I J ω
  have h := ae_integral_mul_brownianIntegrand_eq _ _ D.crossWitness.aug hI le_rfl hℓ hℓ2 hLe
    lipschitzWith_posPart (Y₀ := fun _ => y) aestronglyMeasurable_const (memLp_const y) hrep
    (G := fun _ => 1) measurable_const (M := 1) (fun _ => by simp) 0
  filter_upwards [h, ae_restrict_mem measurableSet_Ioc] with t ht htm
  simp only [one_mul] at ht
  rw [ht, Set.indicator_of_mem (Set.Ioc_subset_Icc_self htm)]
  exact mul_pos (expWeight_pos t) hpos

/-- The time profile on the horizon as a Brownian integrand. -/
theorem exists_expWeight_integrand :
    ∃ I : Fin 1 → HorizonIntegrand P (Brownian.augFiltration D.filtration P) 1,
      ∀ j ω s, (I j).toFun ω s = (Set.Icc (0 : ℝ) 1).indicator expWeight s := by
  have hem := measurable_indicator_Icc_of_monotoneOn zero_le_one
    (monotone_expWeight.monotoneOn (Set.Icc 0 1))
  have he2 : MemLp ((Set.Icc (0 : ℝ) 1).indicator expWeight) 2
      (volume.restrict (Set.Icc 0 1)) :=
    MemLp.of_bound hem.aestronglyMeasurable 1 (ae_of_all _ fun s => by
      by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hs, Real.norm_of_nonneg (expWeight_pos s).le, ← expWeight_one]
        exact monotone_expWeight hs.2
      · rw [Set.indicator_of_notMem hs, norm_zero]
        exact zero_le_one)
  exact ⟨fun _ => HorizonIntegrand.ofKernel P _ hem
    (fun s hs => Set.indicator_of_notMem hs _) he2, fun _ _ _ => rfl⟩

/-- The predictable representation of the positive part of the joint integral. -/
theorem exists_posPart_representation
    (I : Fin 1 → HorizonIntegrand P (Brownian.augFiltration D.filtration P) 1)
    (J : MarkedHorizonIntegrand P volume (Brownian.augFiltration D.filtration P) 1) :
    ∃ (Z : Fin 1 → HorizonIntegrand P (Brownian.augFiltration D.filtration P) 1)
      (U : MarkedHorizonIntegrand P volume (Brownian.augFiltration D.filtration P) 1) (y : ℝ),
      (fun ω => max (jointIntegral (fun k => D.isBrownianFiltration_aug k)
          D.isPoissonFiltration_aug I J ω) 0)
        =ᵐ[P] fun ω => y + jointIntegral (fun k => D.isBrownianFiltration_aug k)
          D.isPoissonFiltration_aug Z U ω := by
  have hL2 := memLp_jointIntegral_one I J
  have hLm : AEStronglyMeasurable[Brownian.augFiltration D.filtration P 1]
      (jointIntegral (fun k => D.isBrownianFiltration_aug k) D.isPoissonFiltration_aug I J) P := by
    have h1 := HorizonIntegrand.aestronglyMeasurable (D.W.W 0) (D.isBrownianFiltration_aug 0) (I 0)
    refine (h1.add (MarkedHorizonIntegrand.aestronglyMeasurable D.N
      D.isPoissonFiltration_aug J)).congr (ae_of_all _ fun ω => ?_)
    simp only [jointIntegral, vectorIntegral, Fin.sum_univ_one, Pi.add_apply]
  generalize jointIntegral (fun k => D.isBrownianFiltration_aug k)
    D.isPoissonFiltration_aug I J = L at hL2 hLm ⊢
  have hX2 : MemLp (fun ω => max (L ω) 0) 2 P :=
    memLp_two_comp_lipschitz lipschitzWith_posPart hL2
  obtain ⟨Z, U, -, -, hZU⟩ := D.exists_predictable_jointIntegral one_pos
    (Z := fun ω => max (L ω) 0 - ∫ ω, max (L ω) 0 ∂P) (hX2.sub (memLp_const _))
    ((lipschitzWith_posPart.continuous.comp_aestronglyMeasurable hLm).sub
      aestronglyMeasurable_const)
    (by rw [integral_sub (hX2.integrable (by norm_num)) (integrable_const _)]; simp)
  refine ⟨Z, U, ∫ ω, max (L ω) 0 ∂P, ?_⟩
  filter_upwards [hZU] with ω hω
  rw [← hω]
  ring

/-- The rate and the energy bounds for the representation of the positive part. -/
theorem posPart_bounds
    {I Z : Fin 1 → HorizonIntegrand P (Brownian.augFiltration D.filtration P) 1}
    {J U : MarkedHorizonIntegrand P volume (Brownian.augFiltration D.filtration P) 1}
    (hI : ∀ j ω s, (I j).toFun ω s = (Set.Icc (0 : ℝ) 1).indicator expWeight s)
    (hJ : ∀ ω, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ e, J.toFun ω s e = expWeight s * decayMark e)
    {L : Ω → ℝ} (hL : L = jointIntegral (fun k => D.isBrownianFiltration_aug k)
      D.isPoissonFiltration_aug I J) {y : ℝ} (hrep : (fun ω => max (L ω) 0)
      =ᵐ[P] fun ω => y + jointIntegral (fun k => D.isBrownianFiltration_aug k)
        D.isPoissonFiltration_aug Z U ω) :
    (∀ N, cellDefect (Brownian.augFiltration D.filtration P) P 1 N
        (fun ω s => expWeight s • HorizonIntegrand.euclidean Z ω s)
      ≤ ENNReal.ofReal (1 / N)) ∧
    ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
      ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖expWeight s • HorizonIntegrand.euclidean Z ω s‖ₑ ^ 2
          ∂volume ∂P ≤ ENNReal.ofReal (b - a) ∧
      ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖expWeight s • U.fibre ω s‖ₑ ^ 2 ∂volume ∂P
        ≤ ENNReal.ofReal (‖memLp_decayMark.toLp decayMark‖ ^ 2 * (b - a)) := by
  have hmono : MonotoneOn expWeight (Set.Icc 0 1) := monotone_expWeight.monotoneOn _
  have he0 := (expWeight_pos 0).le
  have hσ : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))‖ = 1 := by simp
  have hIσ : ∀ j ω, ∀ s ∈ Set.Icc (0 : ℝ) 1, (I j).toFun ω s
      = expWeight s * (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) j :=
    fun j ω s hs => by
      rw [hI j ω s, Set.indicator_of_mem hs, Subsingleton.elim j 0]
      simp
  have hL0 : L =ᵐ[P] fun ω => (0 : ℝ) + jointIntegral (fun k => D.isBrownianFiltration_aug k)
      D.isPoissonFiltration_aug I J ω := ae_of_all _ fun ω => by simp only [hL, zero_add]
  have hℓ := aestronglyMeasurable_add_integral_deterministic D.isPoissonFiltration_aug
    D.crossWitness.aug one_pos J (jumpKernel_deterministic hJ) (ℓ := fun _ => 0)
    aestronglyMeasurable_const
  have hℓ2 : MemLp (fun ω => 0 + J.integral D.N D.isPoissonFiltration_aug ω) 2 P :=
    (memLp_const (0 : ℝ)).add (MarkedHorizonIntegrand.memLp D.N _ J)
  have hLe : L =ᵐ[P] fun ω => (0 + J.integral D.N D.isPoissonFiltration_aug ω)
      + vectorIntegral D.W (fun k => D.isBrownianFiltration_aug k) I ω :=
    ae_of_all _ fun ω => by rw [hL]; exact jointIntegral_eq_add I J ω
  have hLu : L =ᵐ[P] fun ω => vectorIntegral D.W (fun k => D.isBrownianFiltration_aug k) I ω
      + J.integral D.N D.isPoissonFiltration_aug ω :=
    ae_of_all _ fun ω => by rw [hL]; simp only [jointIntegral]
  refine ⟨fun N => ?_, fun a b ha hab hb => ⟨?_, ?_⟩⟩
  · have h := cellDefect_smul_euclidean_le_of_jointIntegral _ _ D.crossWitness.aug one_pos hIσ
      (k := fun z => expWeight z.1 * decayMark z.2) hJ (ℓ := fun _ => 0)
      aestronglyMeasurable_const (memLp_const 0) hL0 lipschitzWith_posPart (Y₀ := fun _ => y)
      aestronglyMeasurable_const (memLp_const y) hrep he0 hmono he0 hmono N
    simpa only [expWeight_one, hσ, NNReal.coe_one, mul_one, one_pow, one_mul] using h
  · have h := lintegral_smul_euclidean_sq_le _ _ D.crossWitness.aug one_pos hIσ hℓ hℓ2 hLe
      lipschitzWith_posPart (Y₀ := fun _ => y) aestronglyMeasurable_const (memLp_const y) hrep he0
      hmono he0 hmono ha hab hb
    simpa only [expWeight_one, hσ, NNReal.coe_one, mul_one, one_pow, one_mul] using h
  · have h := lintegral_smul_fibre_sq_le _ _ D.crossWitness.aug one_pos memLp_decayMark hJ
      (aestronglyMeasurable_vectorIntegral_deterministic D.crossWitness.aug one_pos
        (fun k => D.isBrownianFiltration_aug k) I hI)
      (memLp_vectorIntegral D.W _ I) hLu lipschitzWith_posPart (Y₀ := fun _ => y)
      aestronglyMeasurable_const (memLp_const y) hrep he0 hmono he0 hmono ha hab hb
    simpa only [expWeight_one, NNReal.coe_one, mul_one, one_mul] using h

/-- **The cell-projection rate of the Brownian integrand over a driver of infinite activity.**
Some probability space carries a Lévy driver with one Brownian coordinate and Lebesgue mark
intensity, with almost surely infinitely many jumps in `(0, 1] × ℝ`, the kernels `e^{-(1-s)}` and
`e^{-(1-s)} (1 + |e|)^{-1}` as integrands `I` and `J`, and a representation of the positive part of
`∫ I dW + ∫ J dÑ` whose Brownian integrand `Z` has positive mean at almost every time, for which
`e^{-(1-s)} Z_s` has cell-projection defect at most `1 / N`, and for which the energies of
`e^{-(1-s)} Z_s` and `e^{-(1-s)} U_s` on `[a, b]` are at most `b − a` and `‖m‖² (b − a)`, with
`m(e) = (1 + |e|)^{-1}`. -/
theorem exists_brownianIntegrand_cellDefect_le :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver P 1 (volume : Measure ℝ))
      (I Z : Fin 1 → HorizonIntegrand P (Brownian.augFiltration D.filtration P) 1)
      (J U : MarkedHorizonIntegrand P volume (Brownian.augFiltration D.filtration P) 1) (y : ℝ),
      (∀ᵐ ω ∂P, D.N.N ω stepRegion = ⊤) ∧
      (∀ j ω, ∀ s ∈ Set.Icc (0 : ℝ) 1, (I j).toFun ω s = expWeight s) ∧
      (∀ ω, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ e, J.toFun ω s e = expWeight s * decayMark e) ∧
      ((fun ω => max (jointIntegral (fun k => D.isBrownianFiltration_aug k)
          D.isPoissonFiltration_aug I J ω) 0)
        =ᵐ[P] fun ω => y + jointIntegral (fun k => D.isBrownianFiltration_aug k)
          D.isPoissonFiltration_aug Z U ω) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), 0 < ∫ ω, (Z 0).toFun ω t ∂P) ∧
      (∀ N, cellDefect (Brownian.augFiltration D.filtration P) P 1 N
          (fun ω s => expWeight s • HorizonIntegrand.euclidean Z ω s)
        ≤ ENNReal.ofReal (1 / N)) ∧
      ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
        ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖expWeight s • HorizonIntegrand.euclidean Z ω s‖ₑ ^ 2
            ∂volume ∂P ≤ ENNReal.ofReal (b - a) ∧
        ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖expWeight s • U.fibre ω s‖ₑ ^ 2 ∂volume ∂P
          ≤ ENNReal.ofReal (‖memLp_decayMark.toLp decayMark‖ ^ 2 * (b - a)) := by
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ := LevyDriver.exists 1 ℝ (volume : Measure ℝ)
  obtain ⟨J, hJ⟩ := MarkedHorizonIntegrand.exists_eq_mul P
    (Brownian.augFiltration D.filtration P) zero_le_one (expWeight_pos 0).le
    (monotone_expWeight.monotoneOn _) measurable_decayMark memLp_decayMark
  obtain ⟨I, hI⟩ := exists_expWeight_integrand (P := P) (D := D)
  obtain ⟨Z, U, y, hrep⟩ := exists_posPart_representation I J
  obtain ⟨h1, h2⟩ := posPart_bounds hI hJ rfl hrep
  exact ⟨Ω, inferInstance, P, inferInstance, D, I, Z, J, U, y, count_stepRegion_ae_eq_top D.N,
    fun j ω s hs => (hI j ω s).trans (Set.indicator_of_mem hs _), hJ, hrep,
    integral_brownianIntegrand_pos hI hJ rfl hrep, h1, h2⟩

end LevyStochCalc.Examples.Nonvacuity
