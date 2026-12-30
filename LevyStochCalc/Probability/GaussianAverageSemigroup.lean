/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Probability.GaussianAverageDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The heat semigroup and its derivatives

Commutation of the Gaussian averages `gaussAvg`, `gaussD1`, `gaussD2` with one another, and mean
value estimates in the variance.

## Main statements

* `gaussAvg_gaussD1`, `gaussAvg_gaussD2`, `gaussD1_gaussAvg`, `gaussD2_gaussAvg`,
  `gaussD1_gaussD1` — variances add and orders of differentiation add.
* `gaussD1_eq_gaussAvg_of_deriv`, `gaussD2_eq_gaussD1_of_deriv` — integration by parts.
* `exists_gaussAvg_sub_eq` — the mean value theorem in the variance.
* `abs_gaussD2_le_of_le_var` — a uniform bound of the second derivative at one variance holds at
  every larger variance.
* `abs_gaussAvg_sub_le_of_lipschitz_deriv` — `|gaussAvg v F - F| ≤ ℓ v / 2` when `F'` is
  `ℓ`-Lipschitz.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace LevyStochCalc.Probability

variable {v s : ℝ≥0} {F F' : ℝ → ℝ} {y : ℝ}

/-! ### Linear growth is preserved -/

/-- The Gaussian average of a function of linear growth has linear growth. -/
theorem HasLinearGrowth.gaussAvg (hF : HasLinearGrowth F) (v : ℝ≥0) :
    HasLinearGrowth (gaussAvg v F) := by
  obtain ⟨a, ha, hab⟩ := hF.exists_translate_bound
  have hc : Continuous (Probability.gaussAvg v F) := by
    rcases eq_or_ne v 0 with rfl | hv
    · simpa [funext (gaussAvg_zero F)] using hF.continuous
    · exact continuous_iff_continuousAt.2 fun y => (hasDerivAt_gaussAvg hv hF y).continuousAt
  refine .of_affine (a := a + a * √v) (b := a) hc fun y => ?_
  exact (abs_gaussAvg_le_of_affine ha (hab y)).trans (le_of_eq (by ring))

/-- The first weighted average of a function of linear growth has linear growth. -/
theorem HasLinearGrowth.gaussD1 (hF : HasLinearGrowth F) (hv : v ≠ 0) :
    HasLinearGrowth (gaussD1 v F) := by
  obtain ⟨a, -, hab⟩ := hF.exists_translate_bound
  refine .of_affine (a := a / √v + a) (b := a / √v) (continuous_iff_continuousAt.2 fun y =>
    (hasDerivAt_gaussD1 hv hF y).continuousAt) fun y => ?_
  exact (abs_gaussD1_le_of_affine hv (hab y)).trans (le_of_eq (by ring))

/-- The second weighted average is continuous in the base point. -/
theorem continuous_gaussD2 (hF : HasLinearGrowth F) (hv : v ≠ 0) :
    Continuous (gaussD2 v F) := by
  have hv0 : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  refine continuous_iff_continuousAt.2 fun y => ?_
  have h := ContinuousAt.comp (f := fun y : ℝ => ((v : ℝ), y)) (x := y)
    (continuousAt_gaussD2 hF (p := ((v : ℝ), y)) hv0) (by fun_prop)
  simpa [Function.comp_def] using h

/-- The second weighted average of a function of linear growth has linear growth. -/
theorem HasLinearGrowth.gaussD2 (hF : HasLinearGrowth F) (hv : v ≠ 0) :
    HasLinearGrowth (gaussD2 v F) := by
  obtain ⟨a, ha, hab⟩ := hF.exists_translate_bound
  refine .of_affine (a := 3 / 2 * (a / v + a / √v)) (b := 3 / 2 * (a / v))
    (continuous_gaussD2 hF hv) fun y => ?_
  exact (abs_gaussD2_le_of_affine hv ha (hab y)).trans (le_of_eq (by ring))

/-! ### Integration by parts -/

/-- **Integration by parts**: the first weighted average of `F` is the average of `F'`. -/
theorem gaussD1_eq_gaussAvg_of_deriv (hv : v ≠ 0) (hF : HasLinearGrowth F)
    (hF' : HasLinearGrowth F') (hd : ∀ x, HasDerivAt F (F' x) x) (y : ℝ) :
    gaussD1 v F y = gaussAvg v F' y :=
  (hasDerivAt_gaussAvg hv hF y).unique (hasDerivAt_gaussAvg_of_deriv hF hF' hd v y)

/-- The second weighted average of `F` is the first weighted average of `F'`. -/
theorem gaussD2_eq_gaussD1_of_deriv (hv : v ≠ 0) (hF : HasLinearGrowth F)
    (hF' : HasLinearGrowth F') (hd : ∀ x, HasDerivAt F (F' x) x) (y : ℝ) :
    gaussD2 v F y = gaussD1 v F' y := by
  have h := hasDerivAt_gaussAvg hv hF' y
  rw [← funext (gaussD1_eq_gaussAvg_of_deriv hv hF hF' hd)] at h
  exact (hasDerivAt_gaussD1 hv hF y).unique h

/-! ### Commutation -/

/-- Averaging the first derivative at variance `s` gives it at variance `v + s`. -/
theorem gaussAvg_gaussD1 (hF : HasLinearGrowth F) (v : ℝ≥0) (hs : s ≠ 0) (y : ℝ) :
    gaussAvg v (gaussD1 s F) y = gaussD1 (v + s) F y := by
  have h := hasDerivAt_gaussAvg_of_deriv (hF.gaussAvg s) (hF.gaussD1 hs)
    (hasDerivAt_gaussAvg hs hF) v y
  rw [funext (gaussAvg_gaussAvg hF v s)] at h
  exact h.unique (hasDerivAt_gaussAvg (by simp [hs]) hF y)

/-- Averaging the second derivative at variance `s` gives it at variance `v + s`. -/
theorem gaussAvg_gaussD2 (hF : HasLinearGrowth F) (v : ℝ≥0) (hs : s ≠ 0) (y : ℝ) :
    gaussAvg v (gaussD2 s F) y = gaussD2 (v + s) F y := by
  have h := hasDerivAt_gaussAvg_of_deriv (hF.gaussD1 hs) (hF.gaussD2 hs)
    (hasDerivAt_gaussD1 hs hF) v y
  rw [funext (gaussAvg_gaussD1 hF v hs)] at h
  exact h.unique (hasDerivAt_gaussD1 (by simp [hs]) hF y)

/-- The first derivative at variance `v` of an average of variance `s`. -/
theorem gaussD1_gaussAvg (hF : HasLinearGrowth F) (hv : v ≠ 0) (s : ℝ≥0) (y : ℝ) :
    gaussD1 v (gaussAvg s F) y = gaussD1 (v + s) F y := by
  have h := hasDerivAt_gaussAvg hv (hF.gaussAvg s) y
  rw [funext (gaussAvg_gaussAvg hF v s)] at h
  exact h.unique (hasDerivAt_gaussAvg (by simp [hv]) hF y)

/-- The second derivative at variance `v` of an average of variance `s`. -/
theorem gaussD2_gaussAvg (hF : HasLinearGrowth F) (hv : v ≠ 0) (s : ℝ≥0) (y : ℝ) :
    gaussD2 v (gaussAvg s F) y = gaussD2 (v + s) F y := by
  have h := hasDerivAt_gaussD1 hv (hF.gaussAvg s) y
  rw [funext (gaussD1_gaussAvg hF hv s)] at h
  exact h.unique (hasDerivAt_gaussD1 (by simp [hv]) hF y)

/-- The second derivative as two first derivatives. -/
theorem gaussD1_gaussD1 (hF : HasLinearGrowth F) (hv : v ≠ 0) (hs : s ≠ 0) (y : ℝ) :
    gaussD1 v (gaussD1 s F) y = gaussD2 (v + s) F y := by
  have h := hasDerivAt_gaussAvg hv (hF.gaussD1 hs) y
  rw [funext (gaussAvg_gaussD1 hF v hs)] at h
  exact h.unique (hasDerivAt_gaussD1 (by simp [hv]) hF y)

/-- A uniform bound of the first derivative at variance `s` holds at every variance `v ≥ s`. -/
theorem abs_gaussD1_le_of_le_var (hF : HasLinearGrowth F) (hs : s ≠ 0) {β : ℝ}
    (hβ : ∀ x, |gaussD1 s F x| ≤ β) (h : s ≤ v) (y : ℝ) : |gaussD1 v F y| ≤ β := by
  rw [← tsub_add_cancel_of_le h, ← gaussAvg_gaussD1 hF _ hs]
  exact abs_gaussAvg_le hβ _ y

/-- A uniform bound of the second derivative at variance `s` holds at every variance `v ≥ s`. -/
theorem abs_gaussD2_le_of_le_var (hF : HasLinearGrowth F) (hs : s ≠ 0) {β : ℝ}
    (hβ : ∀ x, |gaussD2 s F x| ≤ β) (h : s ≤ v) (y : ℝ) : |gaussD2 v F y| ≤ β := by
  rw [← tsub_add_cancel_of_le h, ← gaussAvg_gaussD2 hF _ hs]
  exact abs_gaussAvg_le hβ _ y

/-- A uniform bound `β` of the first derivative at variance `s` gives the bound `β / √v` of the
second derivative at variance `v + s`. -/
theorem abs_gaussD2_add_le (hF : HasLinearGrowth F) (hv : v ≠ 0) (hs : s ≠ 0) {β : ℝ}
    (hβ : ∀ x, |gaussD1 s F x| ≤ β) (y : ℝ) : |gaussD2 (v + s) F y| ≤ β / √v := by
  rw [← gaussD1_gaussD1 hF hv hs]
  exact abs_gaussD1_le hv hβ y

/-! ### Mean value estimates in the variance -/

/-- **Mean value theorem in the variance.** -/
theorem exists_gaussAvg_sub_eq (hF : HasLinearGrowth F) (hv : v ≠ 0) (hs : s ≠ 0) (y : ℝ) :
    ∃ t : ℝ≥0, min v s ≤ t ∧ t ≤ max v s ∧
      gaussAvg v F y - gaussAvg s F y = 1 / 2 * ((v : ℝ) - s) * gaussD2 t F y := by
  have key : ∀ {a b : ℝ≥0}, a ≠ 0 → a < b → ∃ t : ℝ≥0, a ≤ t ∧ t ≤ b ∧
      gaussAvg b F y - gaussAvg a F y = 1 / 2 * ((b : ℝ) - a) * gaussD2 t F y := by
    intro a b ha hab
    have ha0 : (0 : ℝ) < a := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ha)
    have hab' : (a : ℝ) < b := NNReal.coe_lt_coe.2 hab
    have hd : ∀ t : ℝ, (a : ℝ) ≤ t → HasDerivAt (fun t : ℝ => gaussAvg t.toNNReal F y)
        (1 / 2 * gaussD2 t.toNNReal F y) t :=
      fun t ht => hasDerivAt_gaussAvg_var (ha0.trans_le ht) hF y
    obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => gaussAvg t.toNNReal F y)
      (fun t => 1 / 2 * gaussD2 t.toNNReal F y) hab'
      (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt) (fun t ht => hd t ht.1.le)
    have hba : (b : ℝ) - a ≠ 0 := (sub_pos.2 hab').ne'
    rw [eq_div_iff hba, Real.toNNReal_coe, Real.toNNReal_coe] at he
    exact ⟨t.toNNReal, NNReal.le_toNNReal_of_coe_le ht.1.le,
      Real.toNNReal_le_iff_le_coe.2 ht.2.le, by rw [← he]; ring⟩
  rcases lt_trichotomy v s with h | rfl | h
  · obtain ⟨t, h1, h2, h3⟩ := key hv h
    exact ⟨t, by simpa [h.le] using h1, by simpa [h.le] using h2, by linear_combination -h3⟩
  · exact ⟨v, by simp, by simp, by simp⟩
  · obtain ⟨t, h1, h2, h3⟩ := key hs h
    exact ⟨t, by simpa [h.le] using h1, by simpa [h.le] using h2, h3⟩

/-- Averages of variances at least `r` differ by at most `β |v - s| / 2`, where `β` bounds the
second derivative at variance `r`. -/
theorem abs_gaussAvg_sub_gaussAvg_le (hF : HasLinearGrowth F) {r : ℝ≥0} (hr : r ≠ 0) {β : ℝ}
    (hβ : ∀ x, |gaussD2 r F x| ≤ β) (hv : r ≤ v) (hs : r ≤ s) (y : ℝ) :
    |gaussAvg v F y - gaussAvg s F y| ≤ 1 / 2 * |(v : ℝ) - s| * β := by
  have h0 : ∀ {t}, r ≤ t → t ≠ 0 := fun h => ((pos_iff_ne_zero.2 hr).trans_le h).ne'
  obtain ⟨t, h1, -, h3⟩ := exists_gaussAvg_sub_eq hF (h0 hv) (h0 hs) y
  rw [h3, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact mul_le_mul_of_nonneg_left (abs_gaussD2_le_of_le_var hF hr hβ ((le_min hv hs).trans h1) y)
    (by positivity)

/-- If `F'` is `ℓ`-Lipschitz the second derivative of every average is at most `ℓ`. -/
theorem abs_gaussD2_le_of_lipschitz_deriv {ℓ : ℝ≥0} (hv : v ≠ 0) (hF : HasLinearGrowth F)
    (hd : ∀ x, HasDerivAt F (F' x) x) (hℓ : LipschitzWith ℓ F') (y : ℝ) :
    |gaussD2 v F y| ≤ ℓ := by
  rw [gaussD2_eq_gaussD1_of_deriv hv hF (.of_lipschitz hℓ) hd]
  exact abs_gaussD1_le_of_lipschitz hv hℓ y

/-- If `F` is Lipschitz with an `ℓ`-Lipschitz derivative, then `|gaussAvg v F - F| ≤ ℓ v / 2`. -/
theorem abs_gaussAvg_sub_le_of_lipschitz_deriv {K ℓ : ℝ≥0} (hF : LipschitzWith K F)
    (hd : ∀ x, HasDerivAt F (F' x) x) (hℓ : LipschitzWith ℓ F') (v : ℝ≥0) (y : ℝ) :
    |gaussAvg v F y - F y| ≤ 1 / 2 * v * ℓ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hG := HasLinearGrowth.of_lipschitz hF
  have hlim : Tendsto (fun r : ℝ≥0 => 1 / 2 * (v : ℝ) * ℓ + K * √(r : ℝ)) (𝓝[>] 0)
      (𝓝 (1 / 2 * v * ℓ)) := by
    have hc : Continuous fun r : ℝ≥0 => 1 / 2 * (v : ℝ) * ℓ + K * √(r : ℝ) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (pos_iff_ne_zero.2 hv)] with r hr
  have h1 := abs_gaussAvg_sub_gaussAvg_le hG hr.1.ne'
    (abs_gaussD2_le_of_lipschitz_deriv hr.1.ne' hG hd hℓ) hr.2.le le_rfl y
  have h2 := abs_gaussAvg_sub_le_of_lipschitz hF r y
  have h3 : |(v : ℝ) - r| ≤ v := by
    rw [abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hr.2.le))]
    linarith [r.coe_nonneg]
  have h4 := mul_le_mul_of_nonneg_right h3 ℓ.coe_nonneg
  have h5 := abs_sub_le (gaussAvg v F y) (gaussAvg r F y) (F y)
  linarith

end LevyStochCalc.Probability
