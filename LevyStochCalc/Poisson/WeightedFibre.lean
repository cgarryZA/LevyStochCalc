/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Poisson.IntegrandFibre

/-!
# The fibre process of a marked integrand with a deterministic weight

For a marked integrand `U` admissible on `[0, T]` and a weight `c : ℝ → ℝ` monotone on `[0, T]`,
the `L²(ν)`-valued process `(ω, s) ↦ c(s) U_s(ω, ·)` is jointly strongly measurable,
progressively measurable and of finite energy on `[0, T]`. Nothing is assumed of `c` off
`[0, T]`, where the process vanishes.

## Main statements

* `measurable_indicator_Icc_of_monotoneOn` — a function that is monotone on `[0, T]` is
  measurable once extended by `0`.
* `MarkedHorizonIntegrand.stronglyMeasurable_smul_fibre`,
  `MarkedHorizonIntegrand.progressivelyMeasurable_smul_fibre`,
  `MarkedHorizonIntegrand.lintegral_smul_fibre_sq_lt_top` — measurability and finite energy of
  `c(s) U_s`.
-/

open MeasureTheory
open scoped ENNReal

namespace LevyStochCalc.Poisson.Compensated

open LevyStochCalc.Probability

/-- A function that is monotone on `[0, T]` is measurable once extended by `0`. -/
theorem measurable_indicator_Icc_of_monotoneOn {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : MonotoneOn f (Set.Icc 0 T)) : Measurable ((Set.Icc 0 T).indicator f) := by
  have hm : Monotone (Set.IccExtend hT ((Set.Icc 0 T).restrict f)) :=
    Monotone.IccExtend _ fun x y hxy => hf x.2 y.2 hxy
  have h : (Set.Icc 0 T).indicator f
      = (Set.Icc 0 T).indicator (Set.IccExtend hT ((Set.Icc 0 T).restrict f)) := by
    refine Set.indicator_congr fun s hs => ?_
    rw [Set.IccExtend_of_mem hT _ hs, Set.restrict_apply]
  rw [h]
  exact hm.measurable.indicator measurableSet_Icc

namespace MarkedHorizonIntegrand

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {E : Type*} [MeasurableSpace E]
  {P : Measure Ω} {ν : Measure E} {ℱ : Filtration ℝ mΩ} {T : ℝ} {c : ℝ → ℝ}

/-- The values of the weight off the horizon do not matter. -/
theorem indicator_smul_fibre (U : MarkedHorizonIntegrand P ν ℱ T) (c : ℝ → ℝ) :
    (fun ω s => (Set.Icc 0 T).indicator c s • U.fibre ω s) = fun ω s => c s • U.fibre ω s := by
  funext ω s
  by_cases hs : s ∈ Set.Icc 0 T
  · rw [Set.indicator_of_mem hs]
  · rw [U.fibre_eq_zero ω hs, smul_zero, smul_zero]

/-- The weighted fibre process has finite energy on the horizon. -/
theorem lintegral_smul_fibre_sq_lt_top (U : MarkedHorizonIntegrand P ν ℱ T)
    (hc : MonotoneOn c (Set.Icc 0 T)) :
    ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖c s • U.fibre ω s‖ₑ ^ 2 ∂volume ∂P < ⊤ := by
  set M : ℝ := max |c 0| |c T|
  have hM : ‖M‖ₑ ^ 2 ≠ ⊤ := by simp
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hM.lt_top U.lintegral_fibre_sq_lt_top)
  rw [← lintegral_const_mul' _ _ hM]
  refine lintegral_mono fun ω => ?_
  rw [← lintegral_const_mul' _ _ hM]
  refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
  have hT : 0 ≤ T := hs.1.trans hs.2
  have hb : ‖c s‖ₑ ≤ ‖M‖ₑ := enorm_le_iff_norm_le.mpr
    ((abs_le_max_abs_abs (hc ⟨le_rfl, hT⟩ hs hs.1) (hc hs ⟨hT, le_rfl⟩ hs.2)).trans
      (le_abs_self _))
  rw [enorm_smul, mul_pow]
  gcongr

variable [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]

/-- The weighted fibre process is jointly strongly measurable. -/
theorem stronglyMeasurable_smul_fibre (U : MarkedHorizonIntegrand P ν ℱ T) (hT : 0 ≤ T)
    (hc : MonotoneOn c (Set.Icc 0 T)) :
    StronglyMeasurable (Function.uncurry fun ω s => c s • U.fibre ω s) := by
  rw [← U.indicator_smul_fibre c]
  exact ((measurable_indicator_Icc_of_monotoneOn hT hc).comp
    measurable_snd).stronglyMeasurable.smul U.stronglyMeasurable_fibre

/-- The weighted fibre process is progressively measurable. -/
theorem progressivelyMeasurable_smul_fibre (U : MarkedHorizonIntegrand P ν ℱ T) (hT : 0 ≤ T)
    (hc : MonotoneOn c (Set.Icc 0 T)) :
    ProgressivelyMeasurable ℱ fun ω s => c s • U.fibre ω s := by
  rw [← U.indicator_smul_fibre c]
  intro t
  have heq : (fun p : Ω × ℝ => (Set.Iic t).indicator
        (fun s => (Set.Icc 0 T).indicator c s • U.fibre p.1 s) p.2)
      = fun p => (Set.Icc 0 T).indicator c p.2 • (Set.Iic t).indicator (U.fibre p.1) p.2 := by
    funext p
    exact Set.indicator_smul_apply _ _ _ _
  rw [heq]
  have hm : @StronglyMeasurable (Ω × ℝ) ℝ _ (@Prod.instMeasurableSpace Ω ℝ (ℱ t) inferInstance)
      fun p => (Set.Icc 0 T).indicator c p.2 :=
    (measurable_indicator_Icc_of_monotoneOn hT hc).stronglyMeasurable.comp_measurable
      (@measurable_snd Ω ℝ (ℱ t) _)
  exact hm.smul (U.progressivelyMeasurable_fibre t)

end MarkedHorizonIntegrand

end LevyStochCalc.Poisson.Compensated
