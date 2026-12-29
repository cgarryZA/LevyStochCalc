/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Poisson.CompensatedRange
import LevyStochCalc.Probability.L2Class

/-!
# The `L²(ν)`-valued process of a marked integrand

A marked integrand `U` admissible on `[0, T]` satisfies `𝔼 ∫_0^T ∫_E U_s(e)² ν(de) ds < ∞`, so
that `U_s(ω, ·) ∈ L²(ν)` for almost every `(ω, s)`. Its fibre process
`(ω, s) ↦ U_s(ω, ·) ∈ L²(ν)`, set to `0` where `U_s(ω, ·)` is not square integrable, is jointly
strongly measurable, progressively measurable and of finite energy on `[0, T]`, when `ν` is
σ-finite and the σ-algebra of the mark space is countably generated.

## Main definitions

* `MarkedHorizonIntegrand.fibre` — the `L²(ν)`-valued process of a marked integrand.

## Main statements

* `progressivelyMeasurable_l2Class` — the same for any marked progressively measurable process.
* `MarkedHorizonIntegrand.stronglyMeasurable_fibre`,
  `MarkedHorizonIntegrand.progressivelyMeasurable_fibre`,
  `MarkedHorizonIntegrand.lintegral_fibre_sq_lt_top` — measurability and finite energy.
* `MarkedHorizonIntegrand.ae_fibre_eq` — the fibre process is represented by the integrand.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace LevyStochCalc.Poisson.Compensated

open LevyStochCalc.Probability

/-- **The `L²(ν)`-valued process of a marked progressively measurable process is progressively
measurable.** -/
theorem progressivelyMeasurable_l2Class {Ω : Type*} {mΩ : MeasurableSpace Ω} {E : Type*}
    [MeasurableSpace E] [MeasurableSpace.CountablyGenerated E] {ν : Measure E} [SigmaFinite ν]
    {ℱ : Filtration ℝ mΩ} {φ : Ω → ℝ → E → ℝ} (hφ : MarkedProgressivelyMeasurable ℱ φ) :
    ProgressivelyMeasurable ℱ fun ω s => l2Class ν (φ ω s) := by
  intro t
  letI : MeasurableSpace Ω := ℱ t
  have heq : (fun p : Ω × ℝ => (Set.Iic t).indicator (fun s => l2Class ν (φ p.1 s)) p.2)
      = fun p => l2Class ν fun e => (Set.Iic t).indicator (fun s => φ p.1 s e) p.2 := by
    funext p
    by_cases hp : p.2 ∈ Set.Iic t
    · simp only [Set.indicator_of_mem hp]
    · simp only [Set.indicator_of_notMem hp, l2Class_zero]
  rw [heq]
  exact stronglyMeasurable_l2Class
    (w := fun (p : Ω × ℝ) e => (Set.Iic t).indicator (fun s => φ p.1 s e) p.2)
    ((hφ t).measurable.comp MeasurableEquiv.prodAssoc.measurable)

namespace MarkedHorizonIntegrand

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {E : Type*} [MeasurableSpace E]
  {P : Measure Ω} {ν : Measure E} {ℱ : Filtration ℝ mΩ} {T : ℝ}

/-- The `L²(ν)`-valued process `(ω, s) ↦ U_s(ω, ·)` of a marked integrand, equal to `0` where
`U_s(ω, ·)` is not square integrable. -/
noncomputable def fibre (U : MarkedHorizonIntegrand P ν ℱ T) (ω : Ω) (s : ℝ) : Lp ℝ 2 ν :=
  l2Class ν (U.toFun ω s)

/-- The fibre process vanishes off the horizon. -/
theorem fibre_eq_zero (U : MarkedHorizonIntegrand P ν ℱ T) (ω : Ω) {s : ℝ}
    (hs : s ∉ Set.Icc 0 T) : U.fibre ω s = 0 := by
  have h : U.toFun ω s = fun _ => 0 := funext fun e => U.vanishing ω s e hs
  rw [fibre, h, l2Class_zero]

/-- The fibre process has finite energy on the horizon. -/
theorem lintegral_fibre_sq_lt_top (U : MarkedHorizonIntegrand P ν ℱ T) :
    ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖U.fibre ω s‖ₑ ^ 2 ∂volume ∂P < ⊤ :=
  (lintegral_mono fun _ => lintegral_mono fun _ => enorm_l2Class_sq_le _).trans_lt
    U.energy_ne_top.lt_top

variable [SigmaFinite ν]

/-- **The fibre process is represented by the integrand** at almost every sample point and
time. -/
theorem ae_fibre_eq [SFinite P] (U : MarkedHorizonIntegrand P ν ℱ T) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), U.fibre ω s =ᵐ[ν] U.toFun ω s := by
  have hm : Measurable fun q : Ω × ℝ => ∫⁻ e, ‖U.toFun q.1 q.2 e‖ₑ ^ 2 ∂ν :=
    ((U.measurable_uncurry.enorm.pow_const 2).comp
      MeasurableEquiv.prodAssoc.measurable).lintegral_prod_right'
  filter_upwards [ae_lt_top hm.lintegral_prod_right' U.energy_ne_top] with ω hω
  filter_upwards [ae_lt_top (hm.comp measurable_prodMk_left) hω.ne] with s hs
  refine coeFn_l2Class ⟨(U.measurable_uncurry.comp (measurable_const.prodMk
    (measurable_const.prodMk measurable_id))).aestronglyMeasurable, ?_⟩
  refine (ENNReal.pow_lt_top_iff.mp ?_).resolve_right two_ne_zero
  rw [eLpNorm_two_sq]
  exact hs

variable [MeasurableSpace.CountablyGenerated E]

/-- The fibre process is jointly strongly measurable. -/
theorem stronglyMeasurable_fibre (U : MarkedHorizonIntegrand P ν ℱ T) :
    StronglyMeasurable (Function.uncurry U.fibre) :=
  stronglyMeasurable_l2Class (w := fun q : Ω × ℝ => U.toFun q.1 q.2)
    (U.measurable_uncurry.comp MeasurableEquiv.prodAssoc.measurable)

/-- The fibre process is progressively measurable. -/
theorem progressivelyMeasurable_fibre (U : MarkedHorizonIntegrand P ν ℱ T) :
    ProgressivelyMeasurable ℱ U.fibre :=
  progressivelyMeasurable_l2Class U.progressive

end MarkedHorizonIntegrand

end LevyStochCalc.Poisson.Compensated
