/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Probability.GaussianAverageSemigroup

/-!
# A second-derivative bound from one averaging step of variable variance

Let `u` have linear growth and let `s : ℝ → ℝ≥0` be `Λ`-Lipschitz with `s ≥ 2 s₀ > 0`. If one
Gaussian average of `u` with the variable variance `s(x)` moves `u` by at most `k`, then the
supremum `β` of the second derivative of `gaussAvg s₀ u` satisfies
`β ≤ C (k / s₀ + Λ β / √s₀)` with absolute constants. No upper bound on `s` is needed.

With `v = s(y₀)` frozen and `f = gaussAvg v u - u`, the second derivatives of `u` at the variances
`s₀`, `s₀ + v`, `s₀ + 2v` differ by second derivatives of `f`; the last one is compared with the
increment of `t ↦ gaussAvg t u` over `[s₀ + 2v, s₀ + 3v]`.

## Main statements

* `abs_gaussD2_le_of_step` — the pointwise bound, with a term `3 β / 8` still to be absorbed.
* `gaussD2_sup_le_of_step` — the bound of the supremum.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace LevyStochCalc.Probability

variable {u : ℝ → ℝ} {s : ℝ → ℝ≥0} {s₀ : ℝ≥0} {k Λ β : ℝ}

/-- The second derivative at two variances `t ≤ r` with `t - s₀ ≥ 2 d` and `r - t ≤ d` differs by
at most `3 β / 8`, where `β` bounds the second derivative at variance `s₀`. -/
theorem abs_gaussD2_sub_le_of_var (hu : HasLinearGrowth u) (hs₀ : s₀ ≠ 0)
    (hβ : ∀ x, |gaussD2 s₀ u x| ≤ β) {d t r : ℝ≥0} (hd : d ≠ 0) (ht : s₀ + 2 * d ≤ t)
    (htr : t ≤ r) (hr : r ≤ t + d) (y : ℝ) :
    |gaussD2 r u y - gaussD2 t u y| ≤ 3 / 8 * β := by
  have hd0 : (0 : ℝ) < d := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hd)
  have hβ0 : 0 ≤ β := (abs_nonneg _).trans (hβ 0)
  obtain ⟨a, rfl⟩ := exists_add_of_le ((le_add_of_nonneg_right (by positivity)).trans ht :
    s₀ ≤ t)
  obtain ⟨c, rfl⟩ := exists_add_of_le htr
  have ha : 2 * d ≤ a := le_of_add_le_add_left ht
  have hc : c ≤ d := le_of_add_le_add_left hr
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp [hd] at ha
  have hB := hu.gaussD2 hs₀
  have hbd := abs_gaussAvg_sub_gaussAvg_le hB (v := a + c) (β := 3 / 2 * (β / a)) ha0
    (fun x => abs_gaussD2_le ha0 hβ x) (le_add_of_nonneg_right zero_le) le_rfl y
  rw [gaussAvg_gaussD2 hu _ hs₀, gaussAvg_gaussD2 hu _ hs₀, add_comm a s₀,
    show a + c + s₀ = s₀ + a + c by ring] at hbd
  refine hbd.trans ?_
  have ha1 : 2 * (d : ℝ) ≤ a := by exact_mod_cast ha
  have hc1 : (c : ℝ) ≤ d := by exact_mod_cast hc
  have ha2 : (0 : ℝ) < a := by linarith
  have h1 : (c : ℝ) / a ≤ 1 / 2 := by
    rw [div_le_iff₀ ha2]
    linarith
  push_cast
  rw [add_sub_cancel_left, abs_of_nonneg c.coe_nonneg]
  calc 1 / 2 * (c : ℝ) * (3 / 2 * (β / a)) = 3 / 4 * β * (c / a) := by ring
    _ ≤ 3 / 4 * β * (1 / 2) := by gcongr
    _ = _ := by ring

/-- One averaging step with variable variance bounds the second derivative pointwise, up to
`3 β / 8`, where `β` is any uniform bound of it. -/
theorem abs_gaussD2_le_of_step (hu : HasLinearGrowth u) (hs₀ : s₀ ≠ 0)
    (hs : ∀ x, 2 * s₀ ≤ s x) (hsL : ∀ x y, |(s x : ℝ) - s y| ≤ Λ * |x - y|)
    (hk : ∀ x, |gaussAvg (s x) u x - u x| ≤ k) (hβ : ∀ x, |gaussD2 s₀ u x| ≤ β) (y : ℝ) :
    |gaussD2 s₀ u y| ≤ 3 / 8 * β + 4 * (k / s₀) + 21 / 8 * (Λ * β / √s₀) := by
  have hs0 : (0 : ℝ) < s₀ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs₀)
  have hq0 : 0 < √(s₀ : ℝ) := Real.sqrt_pos.2 hs0
  have hβ0 : 0 ≤ β := (abs_nonneg _).trans (hβ 0)
  have hk0 : 0 ≤ k := (abs_nonneg _).trans (hk 0)
  have hΛ : 0 ≤ Λ := by simpa using (abs_nonneg _).trans (hsL 1 0)
  set v := s y with hvd
  have hv1 : 2 * s₀ ≤ v := hs y
  have hv2 : 2 * (s₀ : ℝ) ≤ v := by exact_mod_cast hv1
  have hv0 : (0 : ℝ) < v := by linarith
  have hv : v ≠ 0 := by
    rintro h
    simp [h] at hv0
  have hle : ∀ x, s₀ ≤ s x := fun x => (le_mul_of_one_le_left zero_le one_le_two).trans (hs x)
  -- the frozen increment
  have hf : ∀ w, |gaussAvg v u (y + w) - u (y + w)| ≤ k + 1 / 2 * Λ * β * |w| := by
    intro w
    have h1 := abs_gaussAvg_sub_gaussAvg_le hu hs₀ hβ (hle y) (hle (y + w)) (y + w)
    have h2 := hsL y (y + w)
    rw [show y - (y + w) = -w by ring, abs_neg] at h2
    have h3 := mul_le_mul_of_nonneg_right h2 hβ0
    have h4 := abs_sub_le (gaussAvg v u (y + w)) (gaussAvg (s (y + w)) u (y + w)) (u (y + w))
    linarith [hk (y + w)]
  have hΛβ : 0 ≤ 1 / 2 * Λ * β := by positivity
  have hG := hu.gaussAvg v
  -- two increments of the second derivative
  have step : ∀ t : ℝ≥0, s₀ ≤ t → |gaussD2 (t + v) u y - gaussD2 t u y|
      ≤ 3 / 2 * (k / s₀ + 1 / 2 * Λ * β / √s₀) := by
    intro t ht
    have ht0 : t ≠ 0 := ((pos_iff_ne_zero.2 hs₀).trans_le ht).ne'
    have h := abs_gaussD2_le_of_affine (F := fun x => gaussAvg v u x - u x) ht0 hΛβ hf
    rw [gaussD2_sub hG hu, gaussD2_gaussAvg hu ht0] at h
    refine h.trans ?_
    have ht' : (s₀ : ℝ) ≤ t := by exact_mod_cast ht
    gcongr
  have h0 := step s₀ le_rfl
  have h1 := step (s₀ + v) (le_add_of_nonneg_right zero_le)
  -- the second derivative at the largest variance
  set t₂ := s₀ + v + v with ht₂
  have ht₂0 : t₂ ≠ 0 := by simp [ht₂, hs₀]
  have h2 : |gaussAvg (t₂ + v) u y - gaussAvg t₂ u y| ≤ k + 1 / 2 * Λ * β * √t₂ := by
    have h := abs_gaussAvg_le_of_affine (F := fun x => gaussAvg v u x - u x) (v := t₂) hΛβ hf
    rwa [gaussAvg_sub hG hu, gaussAvg_gaussAvg hu] at h
  obtain ⟨r, hr1, hr2, hr3⟩ := exists_gaussAvg_sub_eq hu (v := t₂ + v) (s := t₂)
    (by simp [ht₂0]) ht₂0 y
  have hle2 : t₂ ≤ t₂ + v := le_add_of_nonneg_right zero_le
  rw [min_eq_right hle2] at hr1
  rw [max_eq_left hle2] at hr2
  have h3 := abs_gaussD2_sub_le_of_var hu hs₀ hβ hv
    (by rw [ht₂, two_mul, add_assoc]) hr1 hr2 y
  have h4 : |gaussD2 r u y| ≤ k / s₀ + 9 / 8 * (Λ * β / √s₀) := by
    have e : |gaussD2 r u y| = 2 / v * |gaussAvg (t₂ + v) u y - gaussAvg t₂ u y| := by
      rw [hr3]
      push_cast
      rw [add_sub_cancel_left, abs_mul,
        abs_of_nonneg (mul_nonneg (by norm_num) hv0.le : 0 ≤ 1 / 2 * (v : ℝ))]
      field_simp
    have h5 : √(t₂ : ℝ) / v ≤ 9 / 8 / √s₀ := by
      rw [div_le_div_iff₀ hv0 hq0, ← Real.sqrt_mul t₂.coe_nonneg]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [ht₂]
      push_cast
      nlinarith
    have h6 : 2 / (v : ℝ) * k ≤ k / s₀ := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hv0 hs0]
      nlinarith
    rw [e]
    calc 2 / (v : ℝ) * |gaussAvg (t₂ + v) u y - gaussAvg t₂ u y|
        ≤ 2 / v * (k + 1 / 2 * Λ * β * √t₂) := by gcongr
      _ = 2 / v * k + Λ * β * (√t₂ / v) := by ring
      _ ≤ k / s₀ + Λ * β * (9 / 8 / √s₀) := by gcongr
      _ = _ := by ring
  -- telescoping
  have e1 : 1 / 2 * Λ * β / √(s₀ : ℝ) = 1 / 2 * (Λ * β / √s₀) := by ring
  rw [e1] at h0 h1
  rw [abs_le] at h0 h1 h3 h4 ⊢
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h3.1, h3.2, h4.1, h4.2]

/-- **Second-derivative bound from one step of variable variance**: the supremum `β` of the second
derivative of `gaussAvg s₀ u` is at most `(32 / 5) k / s₀ + (21 / 5) Λ β / √s₀`. -/
theorem gaussD2_sup_le_of_step (hu : HasLinearGrowth u) (hs₀ : s₀ ≠ 0)
    (hs : ∀ x, 2 * s₀ ≤ s x) (hsL : ∀ x y, |(s x : ℝ) - s y| ≤ Λ * |x - y|)
    (hk : ∀ x, |gaussAvg (s x) u x - u x| ≤ k)
    (hβ : IsLUB (Set.range fun x => |gaussD2 s₀ u x|) β) :
    β ≤ 32 / 5 * (k / s₀) + 21 / 5 * (Λ * β / √s₀) := by
  have h := hβ.2 (Set.forall_mem_range.2 fun y =>
    abs_gaussD2_le_of_step hu hs₀ hs hsL hk (fun x => hβ.1 ⟨x, rfl⟩) y)
  linarith

/-- For a Lipschitz function the second derivative at a positive variance is bounded, so its
supremum is a least upper bound. -/
theorem isLUB_abs_gaussD2_of_lipschitz {K : ℝ≥0} (hu : LipschitzWith K u) (hs₀ : s₀ ≠ 0) :
    IsLUB (Set.range fun x => |gaussD2 s₀ u x|) (⨆ x, |gaussD2 s₀ u x|) := by
  have hG := HasLinearGrowth.of_lipschitz hu
  have h2 : s₀ / 2 ≠ 0 := by positivity
  refine isLUB_ciSup ⟨K / √(s₀ / 2 : ℝ≥0), Set.forall_mem_range.2 fun x => ?_⟩
  have h := gaussD1_gaussD1 hG h2 h2 x
  rw [add_halves] at h
  rw [← h]
  exact abs_gaussD1_le h2 (abs_gaussD1_le_of_lipschitz h2 hu) x

end LevyStochCalc.Probability
