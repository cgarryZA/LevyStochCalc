/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Probability.GaussianAverage
import LevyStochCalc.Probability.GaussianLipschitz

/-!
# The Gaussian Poincaré inequality centred at the base point

For `F` with a bounded continuous derivative `F'` and `w` centred Gaussian of variance `v`,
`𝔼 (F(y + w) - F(y))² ≤ v 𝔼 F'(y + w)²`. The centre `F(y)` is not the mean, so this is stronger
than the usual variance bound. The proof is one integration by parts, applied to the Lipschitz
function `χ(w) = (F(y + w) - F(y))² / w`.

## Main statements

* `integral_sub_sq_gaussianReal_le` — the inequality centred at `F(y)`.
* `integral_sub_gaussAvg_sq_le` — the variance form.
* `integral_sub_const_sq_le` — the form with an arbitrary centre.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace LevyStochCalc.Probability

/-- If `f` is `K`-Lipschitz and vanishes at `0`, then `f(x)² / x` is `3 K²`-Lipschitz. -/
theorem lipschitzWith_sq_div_self {f : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (h0 : f 0 = 0) : LipschitzWith (3 * K ^ 2) fun x => f x ^ 2 / x := by
  have hb : ∀ x, |f x| ≤ K * |x| := fun x => by
    simpa [Real.dist_eq, h0] using hf.dist_le_mul x 0
  have key : ∀ x y : ℝ, |y| ≤ |x| → |f x ^ 2 / x - f y ^ 2 / y| ≤ 3 * K ^ 2 * |x - y| := by
    intro x y hxy
    have hK := K.coe_nonneg
    rcases eq_or_ne x 0 with rfl | hx
    · have : y = 0 := by simpa using hxy
      simp [this]
    have hx' : 0 < |x| := abs_pos.2 hx
    have h1 : |f x / x| ≤ K := by
      rw [abs_div, div_le_iff₀ hx']
      exact hb x
    have h2 : |f y / x| ≤ K := by
      rw [abs_div, div_le_iff₀ hx']
      exact (hb y).trans (mul_le_mul_of_nonneg_left hxy hK)
    have h3 : |f y / y| ≤ K := by
      rcases eq_or_ne y 0 with rfl | hy
      · simp
      rw [abs_div, div_le_iff₀ (abs_pos.2 hy)]
      exact hb y
    have h4 : |f x - f y| ≤ K * |x - y| := by simpa [Real.dist_eq] using hf.dist_le_mul x y
    have e : f x ^ 2 / x - f y ^ 2 / y
        = f x / x * (f x - f y) + f y / x * (f x - f y) - f y / x * (f y / y) * (x - y) := by
      rcases eq_or_ne y 0 with rfl | hy
      · simp [h0]
        ring
      field_simp
      ring
    have b1 := mul_le_mul h1 h4 (abs_nonneg _) hK
    have b2 := mul_le_mul h2 h4 (abs_nonneg _) hK
    have b3 := mul_le_mul_of_nonneg_right (mul_le_mul h2 h3 (abs_nonneg _) hK)
      (abs_nonneg (x - y))
    rw [← abs_mul] at b1 b2 b3
    rw [← abs_mul] at b3
    rw [e]
    refine (abs_sub _ _).trans ?_
    have := abs_add_le (f x / x * (f x - f y)) (f y / x * (f x - f y))
    linarith
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq]
  push_cast
  rcases le_total |y| |x| with h | h
  · exact key x y h
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact key y x h

variable {F F' : ℝ → ℝ} {K : ℝ}

/-- **Gaussian Poincaré inequality centred at the base point.** -/
theorem integral_sub_sq_gaussianReal_le (hF : ∀ x, HasDerivAt F (F' x) x) (hc : Continuous F')
    (hb : ∀ x, |F' x| ≤ K) (v : ℝ≥0) (y : ℝ) :
    ∫ w, (F (y + w) - F y) ^ 2 ∂gaussianReal 0 v
      ≤ v * ∫ w, F' (y + w) ^ 2 ∂gaussianReal 0 v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  set f : ℝ → ℝ := fun w => F (y + w) - F y with hfd
  have hd : ∀ w, HasDerivAt f (F' (y + w)) w := fun w =>
    ((hF (y + w)).comp_const_add y w).sub_const (F y)
  have hL : LipschitzWith K.toNNReal f :=
    lipschitzWith_of_hasDerivAt_abs_le hd fun w => hb _
  have hχ := lipschitzWith_sq_div_self hL (by simp [hfd])
  have hibp := integral_mul_lipschitz_gaussianReal hχ v 0
  simp only [zero_add] at hibp
  have e1 : ∀ w : ℝ, w * (f w ^ 2 / w) = f w ^ 2 := by
    intro w
    rcases eq_or_ne w 0 with rfl | hw
    · simp [hfd]
    · field_simp
  simp only [e1] at hibp
  change ∫ w, f w ^ 2 ∂gaussianReal 0 v ≤ _
  rw [hibp]
  refine mul_le_mul_of_nonneg_left ?_ v.coe_nonneg
  have hi1 : Integrable (deriv fun x => f x ^ 2 / x) (gaussianReal 0 v) :=
    .of_bound (measurable_deriv _).aestronglyMeasurable _
      (ae_of_all _ fun w => norm_deriv_le_of_lipschitz hχ)
  have hi2 : Integrable (fun w => F' (y + w) ^ 2) (gaussianReal 0 v) :=
    .of_bound (C := K ^ 2) (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb _) 2)
  refine integral_mono_ae hi1 hi2 ?_
  have hna : ∀ᵐ w ∂gaussianReal 0 v, w ≠ 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) hv
    simp [ae_iff]
  filter_upwards [hna] with w hw
  have hdq : deriv (fun x => f x ^ 2 / x) w = _ :=
    (((hd w).pow 2).div (hasDerivAt_id w) hw).deriv
  rw [hdq]
  have e2 : (((2 : ℕ) : ℝ) * f w ^ (2 - 1) * F' (y + w) * id w - (f ^ 2) w * 1) / id w ^ 2
      = F' (y + w) ^ 2 - (F' (y + w) - f w / w) ^ 2 := by
    simp only [id, Pi.pow_apply]
    field_simp
    push_cast
    ring
  rw [e2]
  linarith [sq_nonneg (F' (y + w) - f w / w)]

/-- The second moment about a centre is the variance plus the squared distance to the mean. -/
theorem integral_sub_const_sq_eq (hF : HasLinearGrowth F) (v : ℝ≥0) (y c : ℝ) :
    ∫ w, (F (y + w) - c) ^ 2 ∂gaussianReal 0 v
      = ∫ w, (F (y + w) - gaussAvg v F y) ^ 2 ∂gaussianReal 0 v
        + (gaussAvg v F y - c) ^ 2 := by
  have hi := hF.integrable_translate v y
  set m := gaussAvg v F y with hm
  have hm' : ∫ w, F (y + w) ∂gaussianReal 0 v = m := rfl
  obtain ⟨a, ha, hab⟩ := (hF.sub (.of_bounded (F := fun _ => m) continuous_const
    fun _ => le_rfl)).exists_translate_bound
  have hi2 : Integrable (fun w => (F (y + w) - m) ^ 2) (gaussianReal 0 v) := by
    obtain ⟨hq, -⟩ := integral_even_quartic_gaussianReal v (2 * (a * (1 + |y|)) ^ 2)
      (2 * a ^ 2) 0
    refine hq.mono' ((hi.sub (integrable_const m)).aestronglyMeasurable.pow 2)
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    have h := pow_le_pow_left₀ (abs_nonneg _) (hab y w) 2
    refine h.trans ?_
    have h3 : (a * |w|) ^ 2 = a ^ 2 * w ^ 2 := by rw [mul_pow, sq_abs]
    nlinarith [sq_nonneg (a * (1 + |y|) - a * |w|)]
  have hl0 : Integrable (fun w => 2 * (m - c) * (F (y + w) - m)) (gaussianReal 0 v) :=
    (hi.sub (integrable_const m)).const_mul _
  have hl : Integrable (fun w => 2 * (m - c) * (F (y + w) - m) + (m - c) ^ 2)
      (gaussianReal 0 v) := hl0.add (integrable_const _)
  have e : ∀ w, (F (y + w) - c) ^ 2
      = (F (y + w) - m) ^ 2 + (2 * (m - c) * (F (y + w) - m) + (m - c) ^ 2) := fun w => by ring
  simp only [e]
  rw [integral_add hi2 hl, integral_add hl0 (integrable_const _), integral_const_mul,
    integral_sub hi (integrable_const m), hm']
  simp

/-- **Gaussian Poincaré inequality**, variance form. -/
theorem integral_sub_gaussAvg_sq_le (hF : ∀ x, HasDerivAt F (F' x) x) (hc : Continuous F')
    (hb : ∀ x, |F' x| ≤ K) (v : ℝ≥0) (y : ℝ) :
    ∫ w, (F (y + w) - gaussAvg v F y) ^ 2 ∂gaussianReal 0 v
      ≤ v * ∫ w, F' (y + w) ^ 2 ∂gaussianReal 0 v := by
  have hG := hasLinearGrowth_of_deriv_bounded hF hb
  have h1 := integral_sub_const_sq_eq hG v y (F y)
  have h2 := integral_sub_sq_gaussianReal_le hF hc hb v y
  linarith [sq_nonneg (gaussAvg v F y - F y)]

/-- **Gaussian Poincaré inequality** about an arbitrary centre `c`. -/
theorem integral_sub_const_sq_le (hF : ∀ x, HasDerivAt F (F' x) x) (hc : Continuous F')
    (hb : ∀ x, |F' x| ≤ K) (v : ℝ≥0) (y c : ℝ) :
    ∫ w, (F (y + w) - c) ^ 2 ∂gaussianReal 0 v
      ≤ v * ∫ w, F' (y + w) ^ 2 ∂gaussianReal 0 v + (gaussAvg v F y - c) ^ 2 := by
  rw [integral_sub_const_sq_eq (hasLinearGrowth_of_deriv_bounded hF hb) v y c]
  linarith [integral_sub_gaussAvg_sq_le hF hc hb v y]

end LevyStochCalc.Probability
