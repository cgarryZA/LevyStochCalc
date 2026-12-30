/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Probability.GaussianPoincare
import LevyStochCalc.Probability.GaussianVariableStep

/-!
# The Gaussian averages of the sine

The hypotheses of the centred Poincaré inequality and of the variable-step second-derivative
bound hold for the sine, the latter with a genuinely varying variance `2 + |sin x|`.

## Main statements

* `integral_sin_add_sub_sq_le` — the Poincaré inequality for the sine.
* `iSup_gaussD2_sin_le` — the variable-step bound for the sine.
-/

open MeasureTheory ProbabilityTheory LevyStochCalc.Probability
open scoped NNReal

namespace LevyStochCalc.Examples.Nonvacuity

/-- The centred Poincaré inequality for the sine. -/
theorem integral_sin_add_sub_sq_le (v : ℝ≥0) (y : ℝ) :
    ∫ w, (Real.sin (y + w) - Real.sin y) ^ 2 ∂gaussianReal 0 v
      ≤ v * ∫ w, Real.cos (y + w) ^ 2 ∂gaussianReal 0 v :=
  integral_sub_sq_gaussianReal_le Real.hasDerivAt_sin Real.continuous_cos Real.abs_cos_le_one v y

/-- The variable-step bound for the sine, with variance `2 + |sin x|`. -/
theorem iSup_gaussD2_sin_le :
    (⨆ x, |gaussD2 1 Real.sin x|) ≤ 32 / 5 * (2 / (1 : ℝ≥0))
      + 21 / 5 * (1 * (⨆ x, |gaussD2 1 Real.sin x|) / √((1 : ℝ≥0) : ℝ)) := by
  have hL : LipschitzWith 1 Real.sin := by
    simpa using lipschitzWith_of_hasDerivAt_abs_le Real.hasDerivAt_sin Real.abs_cos_le_one
  refine gaussD2_sup_le_of_step (s := fun x => 2 + ‖Real.sin x‖₊) (.of_lipschitz hL) one_ne_zero
    (fun x => by simp) (fun x y => ?_) (fun x => ?_)
    (isLUB_abs_gaussD2_of_lipschitz hL one_ne_zero)
  · have h1 := abs_abs_sub_abs_le (Real.sin x) (Real.sin y)
    have h2 := hL.dist_le_mul x y
    simp only [Real.dist_eq, NNReal.coe_one] at h2
    push_cast
    rw [add_sub_add_left_eq_sub, Real.norm_eq_abs, Real.norm_eq_abs]
    exact h1.trans h2
  · have h1 := abs_gaussAvg_le Real.abs_sin_le_one (2 + ‖Real.sin x‖₊) x
    linarith [abs_sub (gaussAvg (2 + ‖Real.sin x‖₊) Real.sin x) (Real.sin x),
      Real.abs_sin_le_one x]

end LevyStochCalc.Examples.Nonvacuity
