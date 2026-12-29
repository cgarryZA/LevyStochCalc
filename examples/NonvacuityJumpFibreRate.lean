/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.BSDEJ.AddOnePointRate
import LevyStochCalc.Driver.Existence
import LevyStochCalc.Driver.PredictableRepresentation
import NonvacuityInfiniteActivity
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# The cell-projection rate over a driver of infinite activity

Over a Lévy driver whose mark intensity is Lebesgue measure on `ℝ`, let

`L = ∫_0^1 ∫_ℝ e^{-(1-s)} (1 + |e|)^{-1} Ñ(ds, de)`,

whose kernel is square integrable and nowhere zero on `[0, 1] × ℝ`, and let `U` be the jump
integrand in the predictable representation of the positive part of `L`. The weighted process
`e^{-(1-s)} U_s` satisfies the hypotheses of `cellDefect_smul_fibre_le` with `K = 1` and
`c(s) = γ(s) = e^{-(1-s)}`, and its cell-projection defect with `N` steps is at most `‖a‖² / N`
for `a(e) = (1 + |e|)^{-1}`.

## Main statements

* `integral_jumpIntegrand_pos` — the mean of `U` is positive at almost every time and mark.
* `exists_jumpIntegrand_cellDefect_le` — some probability space carries such a driver, together
  with the kernel, the representation and the rate, for the weighted process and for an affine
  function of it.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace LevyStochCalc.Examples.Nonvacuity

open LevyStochCalc.BSDEJ.HilbertCell
open LevyStochCalc.Brownian.Ito LevyStochCalc.Poisson LevyStochCalc.Poisson.Compensated
open LevyStochCalc.Driver LevyStochCalc.Driver.LevyDriver

/-- The mark profile `a(e) = (1 + |e|)^{-1}`. -/
noncomputable def decayMark (e : ℝ) : ℝ := (1 + |e|)⁻¹

/-- The time profile `e^{-(1-s)}`. -/
noncomputable def expWeight (s : ℝ) : ℝ := Real.exp (-(1 - s))

theorem decayMark_pos (e : ℝ) : 0 < decayMark e := by
  unfold decayMark
  positivity

theorem measurable_decayMark : Measurable decayMark :=
  (measurable_const.add measurable_id.abs).inv

/-- The mark profile is square integrable for Lebesgue measure. -/
theorem memLp_decayMark : MemLp decayMark 2 (volume : Measure ℝ) := by
  refine (memLp_two_iff_integrable_sq measurable_decayMark.aestronglyMeasurable).mpr ?_
  have h : Integrable (fun e : ℝ => (1 + ‖e‖) ^ (-2 : ℝ)) volume :=
    integrable_one_add_norm (by simp)
  refine h.congr (ae_of_all _ fun e => ?_)
  have h0 : (0 : ℝ) ≤ 1 + |e| := by positivity
  simp only [decayMark, Real.norm_eq_abs]
  rw [Real.rpow_neg h0, inv_pow]
  norm_num

theorem expWeight_pos (s : ℝ) : 0 < expWeight s := Real.exp_pos _

theorem expWeight_one : expWeight 1 = 1 := by simp [expWeight]

theorem monotone_expWeight : Monotone expWeight := fun s t hst =>
  Real.exp_le_exp.mpr (by linarith)

/-- The positive part is `1`-Lipschitz. -/
theorem lipschitzWith_posPart : LipschitzWith 1 fun x : ℝ => max x 0 :=
  LipschitzWith.id.max_const 0

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LevyDriver P 1 (volume : Measure ℝ)}

/-- **The jump integrand of the positive part has positive mean** at almost every time and mark:
the positive part of `L` would otherwise be insensitive to an additional positive jump, and `L`
would be almost surely negative. -/
theorem integral_jumpIntegrand_pos
    {J U : MarkedHorizonIntegrand P volume (Brownian.augFiltration D.filtration P) 1}
    {Z : Fin 1 → HorizonIntegrand P (Brownian.augFiltration D.filtration P) 1}
    (hJ : ∀ ω, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ e, J.toFun ω s e = expWeight s * decayMark e)
    {y : ℝ} (hrep : (fun ω => max (J.integral D.N D.isPoissonFiltration_aug ω) 0)
      =ᵐ[P] fun ω => y + jointIntegral (fun k => D.isBrownianFiltration_aug k)
        D.isPoissonFiltration_aug Z U ω) :
    ∀ᵐ z ∂((referenceIntensity (volume : Measure ℝ)).restrict (Set.Ioc 0 1 ×ˢ Set.univ)),
      0 < ∫ ω, U.toFun ω z.1 z.2 ∂P := by
  set L := J.integral D.N D.isPoissonFiltration_aug
  have hL2 : MemLp L 2 P := MarkedHorizonIntegrand.memLp D.N _ J
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hJk : ∀ ω s e, J.toFun ω s e = (fun z : ℝ × ℝ => J.toFun ω₀ z.1 z.2) (s, e) := by
    intro ω s e
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · simp only [hJ _ s hs]
    · simp only [J.vanishing _ s e hs]
  have h := ae_integral_mul_jumpIntegrand_eq (fun k => D.isBrownianFiltration_aug k)
    D.isPoissonFiltration_aug D.crossWitness.aug one_pos (k := fun z => J.toFun ω₀ z.1 z.2) hJk
    le_rfl zero_le_one (ℓ := fun _ => 0) (L := L) aestronglyMeasurable_const (memLp_const 0)
    (ae_of_all _ fun ω => (zero_add _).symm) lipschitzWith_posPart
    aestronglyMeasurable_const (memLp_const y) hrep (G := fun _ => 1) measurable_const
    (M := 1) (fun _ => by simp)
  filter_upwards [h, ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with z hz hzC
  simp only [one_mul] at hz
  rw [hz, hJ ω₀ z.1 (Set.Ioc_subset_Icc_self hzC.1)]
  set x : ℝ := expWeight z.1 * decayMark z.2
  have hx : 0 < x := mul_pos (expWeight_pos _) (decayMark_pos _)
  have hnn : 0 ≤ fun ω => max (L ω + x) 0 - max (L ω) 0 := fun ω =>
    sub_nonneg.mpr (max_le_max (by linarith) le_rfl)
  have hi : Integrable (fun ω => max (L ω + x) 0 - max (L ω) 0) P :=
    ((memLp_two_comp_lipschitz lipschitzWith_posPart (hL2.add (memLp_const x))).sub
      (memLp_two_comp_lipschitz lipschitzWith_posPart hL2)).integrable (by norm_num)
  refine lt_of_le_of_ne (integral_nonneg hnn) fun h0 => ?_
  have hneg : ∀ᵐ ω ∂P, L ω ≤ -x := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg hnn hi).mp h0.symm] with ω hω
    simp only [Pi.zero_apply] at hω
    by_contra hlt
    rcases le_total (L ω) 0 with hl | hl
    · rw [max_eq_right hl, max_eq_left (by linarith)] at hω
      linarith
    · rw [max_eq_left hl, max_eq_left (by linarith)] at hω
      linarith
  have hm := integral_mono_ae (hL2.integrable (by norm_num)) (integrable_const (-x)) hneg
  rw [MarkedHorizonIntegrand.integral_mean_zero D.N _ zero_le_one J] at hm
  simp at hm
  linarith

/-- **The cell-projection rate over a driver of infinite activity.** Some probability space
carries a Lévy driver with Lebesgue mark intensity, with almost surely infinitely many jumps in
`(0, 1] × ℝ`, the kernel `e^{-(1-s)} (1 + |e|)^{-1}` as a marked integrand `J`, and a
representation of the positive part of `∫ J dÑ` whose Brownian integrand vanishes, whose jump
integrand `U` has positive mean at almost every time and mark, and for which `e^{-(1-s)} U_s`
has cell-projection defect at most `‖a‖² / N`, and `(a − e^{-(1-s)} U_s) / 2` a quarter of it. -/
theorem exists_jumpIntegrand_cellDefect_le :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver P 1 (volume : Measure ℝ))
      (J U : MarkedHorizonIntegrand P volume (Brownian.augFiltration D.filtration P) 1)
      (Z : Fin 1 → HorizonIntegrand P (Brownian.augFiltration D.filtration P) 1) (y : ℝ),
      (∀ᵐ ω ∂P, D.N.N ω stepRegion = ⊤) ∧
      (∀ ω, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ e, J.toFun ω s e = expWeight s * decayMark e) ∧
      ((fun ω => max (J.integral D.N D.isPoissonFiltration_aug ω) 0)
        =ᵐ[P] fun ω => y + jointIntegral (fun k => D.isBrownianFiltration_aug k)
          D.isPoissonFiltration_aug Z U ω) ∧
      (∀ᵐ z ∂((referenceIntensity (volume : Measure ℝ)).restrict (Set.Ioc 0 1 ×ˢ Set.univ)),
        0 < ∫ ω, U.toFun ω z.1 z.2 ∂P) ∧
      (∀ i, ∀ᵐ q ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) 1))), (Z i).toFun q.1 q.2 = 0) ∧
      (∀ N, cellDefect (Brownian.augFiltration D.filtration P) P 1 N
          (fun ω s => expWeight s • U.fibre ω s)
        ≤ ENNReal.ofReal (‖memLp_decayMark.toLp decayMark‖ ^ 2 * (1 / N))) ∧
      ∀ N, cellDefect (Brownian.augFiltration D.filtration P) P 1 N
          (fun ω s => (-(1 / 2) : ℝ) • (expWeight s • U.fibre ω s)
            + (1 / 2 : ℝ) • memLp_decayMark.toLp decayMark)
        ≤ ENNReal.ofReal (1 / 4 * (‖memLp_decayMark.toLp decayMark‖ ^ 2 * (1 / N))) := by
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ := LevyDriver.exists 1 ℝ (volume : Measure ℝ)
  have hmono : MonotoneOn expWeight (Set.Icc 0 1) := monotone_expWeight.monotoneOn _
  obtain ⟨J, hJ⟩ := MarkedHorizonIntegrand.exists_eq_mul P
    (Brownian.augFiltration D.filtration P) zero_le_one (expWeight_pos 0).le hmono
    measurable_decayMark memLp_decayMark
  set L := J.integral D.N D.isPoissonFiltration_aug
  have hL2 : MemLp L 2 P := MarkedHorizonIntegrand.memLp D.N _ J
  have hX2 : MemLp (fun ω => max (L ω) 0) 2 P :=
    memLp_two_comp_lipschitz lipschitzWith_posPart hL2
  set y : ℝ := ∫ ω, max (L ω) 0 ∂P
  obtain ⟨Z, U, -, -, hZU⟩ := D.exists_predictable_jointIntegral one_pos
    (Z := fun ω => max (L ω) 0 - y) (hX2.sub (memLp_const y))
    ((lipschitzWith_posPart.continuous.comp_aestronglyMeasurable
      (MarkedHorizonIntegrand.aestronglyMeasurable D.N _ J)).sub aestronglyMeasurable_const)
    (by rw [integral_sub (hX2.integrable (by norm_num)) (integrable_const y)]; simp [y])
  have hrep : (fun ω => max (L ω) 0)
      =ᵐ[P] fun ω => y + jointIntegral (fun k => D.isBrownianFiltration_aug k)
        D.isPoissonFiltration_aug Z U ω := by
    filter_upwards [hZU] with ω hω
    rw [← hω]
    ring
  have hL : L =ᵐ[P] fun ω => (0 : ℝ) + J.integral D.N D.isPoissonFiltration_aug ω :=
    ae_of_all _ fun ω => (zero_add _).symm
  refine ⟨Ω, inferInstance, P, inferInstance, D, J, U, Z, y, count_stepRegion_ae_eq_top D.N,
    hJ, hrep, integral_jumpIntegrand_pos hJ hrep, fun i => ?_, fun N => ?_, fun N => ?_⟩
  · obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
    refine brownianIntegrand_ae_eq_zero_of_comp (fun k => D.isBrownianFiltration_aug k)
      D.isPoissonFiltration_aug D.crossWitness.aug one_pos (J := J)
      (k := fun z => J.toFun ω₀ z.1 z.2) (fun ω s e => ?_) (ℓ := fun _ => 0)
      aestronglyMeasurable_const (memLp_const 0) hL lipschitzWith_posPart
      aestronglyMeasurable_const (memLp_const y) hrep i
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · simp only [hJ _ s hs]
    · simp only [J.vanishing _ s e hs]
  · refine (cellDefect_smul_fibre_le (fun k => D.isBrownianFiltration_aug k)
      D.isPoissonFiltration_aug D.crossWitness.aug one_pos memLp_decayMark hJ (ℓ := fun _ => 0)
      aestronglyMeasurable_const (memLp_const 0) hL lipschitzWith_posPart
      aestronglyMeasurable_const (memLp_const y) hrep (expWeight_pos 0).le hmono
      (expWeight_pos 0).le hmono N).trans (le_of_eq ?_)
    simp [expWeight_one]
  · refine (cellDefect_le_of_ae_eq_affine (fun k => D.isBrownianFiltration_aug k)
      D.isPoissonFiltration_aug D.crossWitness.aug one_pos memLp_decayMark hJ (ℓ := fun _ => 0)
      aestronglyMeasurable_const (memLp_const 0) hL lipschitzWith_posPart
      aestronglyMeasurable_const (memLp_const y) hrep (expWeight_pos 0).le hmono
      (expWeight_pos 0).le hmono (r := -(1 / 2))
      (w := (1 / 2 : ℝ) • memLp_decayMark.toLp decayMark) ?_ N).trans (le_of_eq ?_)
    · filter_upwards [U.ae_fibre_eq] with ω hω
      filter_upwards [hω] with s hs
      filter_upwards [hs, Lp.coeFn_add ((-(1 / 2) : ℝ) • (expWeight s • U.fibre ω s))
          ((1 / 2 : ℝ) • memLp_decayMark.toLp decayMark),
        Lp.coeFn_smul (-(1 / 2) : ℝ) (expWeight s • U.fibre ω s),
        Lp.coeFn_smul (expWeight s) (U.fibre ω s)] with e e1 e2 e3 e4
      rw [e2, Pi.add_apply, e3, Pi.smul_apply, e4, Pi.smul_apply, e1, smul_eq_mul, smul_eq_mul]
    · simp only [expWeight_one, NNReal.coe_one, mul_one, one_mul]
      norm_num

end LevyStochCalc.Examples.Nonvacuity
