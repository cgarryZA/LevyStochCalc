/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Driver.Shift.Integral
import NonvacuityDrivers

/-!
# Increments of integrals through a restarted driver

For a Lévy driver restarted at `s ≥ 0`, the increments over `(s, s + t]` of the Itô integral of
the constant `1` and of the compensated integral of a mark indicator `1_A` are the integrals of the
same integrands against the restarted driver, and so have second moments `t` and `ν A · t`.

## Main statements

* `lintegral_sq_itoIntegral_one_increment`: the Itô integral.
* `lintegral_sq_itoLevyIntegral_indicator_increment`: the compensated integral.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace LevyStochCalc.Examples.Nonvacuity

open LevyStochCalc.Driver LevyStochCalc.Probability

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}
  (D : LevyDriver.{u, v, w} P d ν)

/-- The increment over `(s, s + t]` of the Itô integral of the constant `1` has second moment
`t`. -/
theorem lintegral_sq_itoIntegral_one_increment (i : Fin d) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    ∫⁻ ω, (‖Brownian.Ito.stochasticIntegralBrownian (D.W.W i) D.filtration
            (D.isBrownianFiltration i) (fun _ _ => (1 : ℝ)) measurable_const
            (progressivelyMeasurable_const _ (1 : ℝ)) (lintegral_sq_one_lt_top P) (s + t) ω
          - Brownian.Ito.stochasticIntegralBrownian (D.W.W i) D.filtration
            (D.isBrownianFiltration i) (fun _ _ => (1 : ℝ)) measurable_const
            (progressivelyMeasurable_const _ (1 : ℝ)) (lintegral_sq_one_lt_top P) s ω‖₊
          : ℝ≥0∞) ^ 2 ∂P = ENNReal.ofReal t := by
  rw [← lintegral_sq_itoIntegral_one ((D.shift s hs).W.W i) (shiftFiltration D.filtration s)
    ((D.isBrownianFiltration i).shift hs) ht]
  refine lintegral_congr_ae ?_
  filter_upwards [stochasticIntegralBrownian_shift (D.W.W i) (D.isBrownianFiltration i) hs rfl
    ((D.isBrownianFiltration i).shift hs) measurable_const (progressivelyMeasurable_const _ (1 : ℝ))
    (lintegral_sq_one_lt_top P) measurable_const (progressivelyMeasurable_const _ (1 : ℝ))
    (lintegral_sq_one_lt_top P) ht.le fun _ _ _ => rfl] with ω hω
  rw [← hω]
  rfl

/-- The increment over `(s, s + t]` of the compensated integral of the mark indicator `1_A` has
second moment `ν A · t`. -/
theorem lintegral_sq_itoLevyIntegral_indicator_increment {A : Set E} (hA : MeasurableSet A)
    (hAν : ν A ≠ ⊤) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    ∫⁻ ω, (‖Poisson.Compensated.stochasticIntegral D.N D.filtration D.isPoissonFiltration
            (fun _ _ e => A.indicator (fun _ => (1 : ℝ)) e) (measurable_indicator_mark hA)
            (markedProgressivelyMeasurable_indicator_mark _ hA)
            (lintegral_sq_indicator_mark_lt_top hA hAν) (s + t) ω
          - Poisson.Compensated.stochasticIntegral D.N D.filtration D.isPoissonFiltration
            (fun _ _ e => A.indicator (fun _ => (1 : ℝ)) e) (measurable_indicator_mark hA)
            (markedProgressivelyMeasurable_indicator_mark _ hA)
            (lintegral_sq_indicator_mark_lt_top hA hAν) s ω‖₊ : ℝ≥0∞) ^ 2 ∂P
      = ν A * ENNReal.ofReal t := by
  rw [← lintegral_sq_itoLevyIntegral_indicator (D.shift s hs).N (shiftFiltration D.filtration s)
    (D.isPoissonFiltration.shift hs) hA hAν ht]
  refine lintegral_congr_ae ?_
  filter_upwards [D.stochasticIntegral_shift_N D.isPoissonFiltration hs rfl
    (D.isPoissonFiltration.shift hs) (measurable_indicator_mark hA)
    (markedProgressivelyMeasurable_indicator_mark _ hA) (lintegral_sq_indicator_mark_lt_top hA hAν)
    (measurable_indicator_mark hA) (markedProgressivelyMeasurable_indicator_mark _ hA)
    (lintegral_sq_indicator_mark_lt_top hA hAν) ht.le fun _ _ _ _ => rfl] with ω hω
  rw [hω]

end LevyStochCalc.Examples.Nonvacuity
