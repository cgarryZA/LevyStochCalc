/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Probability.GaussianAverage

/-!
# The absolute mass of a tilted Gaussian law

For the centred Gaussian law of variance `v`, the signed kernel `1 + κ w` has mean one and
absolute mass at most `1 + 6 κ⁴ v²`: the correction is of second order in the variance.

## Main statements

* `integral_abs_one_add_mul_le` — the bound of `∫ |1 + κ w|`.
* `abs_integral_one_add_mul_mul_le` — the resulting maximum principle.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace LevyStochCalc.Probability

/-- The absolute value of `1 + t` exceeds `1 + t` by at most `2 t⁴`. -/
theorem abs_one_add_le (t : ℝ) : |1 + t| ≤ 1 + t + 2 * t ^ 4 := by
  have h4 : 0 ≤ t ^ 4 := by positivity
  rcases le_total 0 (1 + t) with h | h
  · rw [abs_of_nonneg h]
    linarith
  · rw [abs_of_nonpos h]
    nlinarith [sq_nonneg (t ^ 2 - 1), sq_nonneg (t + 1), mul_nonneg_of_nonpos_of_nonpos h h]

/-- **Tilt inequality**: the kernel `1 + κ w` has absolute mass at most `1 + 6 κ⁴ v²`. -/
theorem integral_abs_one_add_mul_le (κ : ℝ) (v : ℝ≥0) :
    ∫ w, |1 + κ * w| ∂gaussianReal 0 v ≤ 1 + 6 * κ ^ 4 * (v : ℝ) ^ 2 := by
  obtain ⟨hi, he⟩ := integral_even_quartic_gaussianReal v 1 0 (2 * κ ^ 4)
  have h1 : Integrable (fun w : ℝ => κ * w) (gaussianReal 0 v) := by
    simpa using (integrable_pow_gaussianReal_zero v 1).const_mul κ
  have h0 : Integrable (fun w : ℝ => 1 + κ * w) (gaussianReal 0 v) := (integrable_const 1).add h1
  refine (integral_mono h0.abs (hi.add h1) fun w => ?_).trans (le_of_eq ?_)
  · refine (abs_one_add_le (κ * w)).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    ring
  · have h := integral_add hi h1
    simp only [Pi.add_apply] at h ⊢
    rw [h, he, integral_const_mul, integral_self_gaussianReal_zero]
    ring

/-- For `|F| ≤ M`, the average of `F(y + w)` against `1 + κ w` is at most
`M (1 + 6 κ⁴ v²)`. -/
theorem abs_integral_one_add_mul_mul_le {F : ℝ → ℝ} {M : ℝ} (hM : ∀ x, |F x| ≤ M) (κ : ℝ)
    (v : ℝ≥0) (y : ℝ) :
    |∫ w, (1 + κ * w) * F (y + w) ∂gaussianReal 0 v| ≤ M * (1 + 6 * κ ^ 4 * (v : ℝ) ^ 2) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have h1 : Integrable (fun w : ℝ => κ * w) (gaussianReal 0 v) := by
    simpa using (integrable_pow_gaussianReal_zero v 1).const_mul κ
  have h0 : Integrable (fun w : ℝ => 1 + κ * w) (gaussianReal 0 v) := (integrable_const 1).add h1
  have h := norm_integral_le_of_norm_le (f := fun w => (1 + κ * w) * F (y + w))
    (h0.abs.const_mul M) (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _))
  rw [integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (integral_abs_one_add_mul_le κ v) hM0)

/-- The average against `1 + κ w` in terms of `gaussAvg` and `gaussD1`. -/
theorem integral_one_add_mul_mul_eq {F : ℝ → ℝ} (hF : HasLinearGrowth F) (κ : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) (y : ℝ) :
    ∫ w, (1 + κ * w) * F (y + w) ∂gaussianReal 0 v
      = gaussAvg v F y + κ * v * gaussD1 v F y := by
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hv
  simp only [add_mul, one_mul, mul_assoc]
  rw [integral_add (hF.integrable_translate v y) ((hF.integrable_id_mul v y).const_mul κ),
    integral_const_mul, gaussAvg, gaussD1]
  field_simp

end LevyStochCalc.Probability
