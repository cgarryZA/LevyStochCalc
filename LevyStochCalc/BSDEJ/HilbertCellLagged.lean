/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Average
import LevyStochCalc.BSDEJ.HilbertCellAverage
import LevyStochCalc.BSDEJ.HilbertCellGrid

/-!
# Lagged cell averages of a bounded path

For a path `f : ℝ → H` and the uniform grid `t_i = i τ`, `τ = T / N`, the lagged cell average on
the `i`-th cell is the average of `f` over the previous cell,

`f̄_i = τ⁻¹ ∫_{t_{i−1}}^{t_i} f`, `i ≥ 1`, and `f̄_0 = 0`.

It depends on `f` only through times up to `t_i`. For a bounded strongly measurable `f` and
`T > 0`, the cell errors vanish:

`∑_{i < N} ∫_{t_i}^{t_{i+1}} ‖f_s − f̄_i‖² ds → 0` as `N → ∞`.

At a time `s ∈ (0, T)` the lagged average of the cell containing `s` is the average of `f` over a
closed ball of radius `τ / 2` whose centre lies within `3 τ / 2` of `s`; by the Lebesgue
differentiation theorem for such non-centred balls it tends to `f_s` at almost every `s`, and
dominated convergence concludes.

## Main definitions

* `lagAvg T N f i` — the lagged cell average `f̄_i`.

## Main statements

* `norm_lagAvg_le` — the lagged average of a path bounded by `M` is bounded by `M`.
* `tendsto_sum_lagAvg` — the cell errors of the lagged averages of a bounded path vanish.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

namespace LevyStochCalc.BSDEJ.HilbertCell

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- The lagged cell average `τ⁻¹ ∫_{t_{i−1}}^{t_i} f` of the path `f` on the `i`-th cell of the
uniform grid with `N` steps on `[0, T]`, and `0` on the first cell. -/
noncomputable def lagAvg (T : ℝ) (N : ℕ) (f : ℝ → H) (i : ℕ) : H :=
  if i = 0 then 0 else (T / N)⁻¹ • ∫ r in Set.Icc (gridPt T N (i - 1)) (gridPt T N i), f r

variable {T M : ℝ} {N i : ℕ} {f : ℝ → H}

theorem gridPt_sub_pred (T : ℝ) (N : ℕ) (hi : i ≠ 0) :
    gridPt T N i - gridPt T N (i - 1) = T / N := by
  have h := gridPt_succ_sub T N (i - 1)
  rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)] at h

omit [CompleteSpace H] in
/-- **The lagged average of a bounded path is bounded**: for `T ≥ 0` and `‖f‖ ≤ M` with
`M ≥ 0`, `‖f̄_i‖ ≤ M`. -/
theorem norm_lagAvg_le (hT : 0 ≤ T) (hM0 : 0 ≤ M) (hM : ∀ s, ‖f s‖ ≤ M) :
    ‖lagAvg T N f i‖ ≤ M := by
  unfold lagAvg
  split_ifs with hi
  · simpa using hM0
  have hτ : 0 ≤ T / N := div_nonneg hT (Nat.cast_nonneg N)
  have hvol : volume.real (Set.Icc (gridPt T N (i - 1)) (gridPt T N i)) = T / N := by
    rw [Real.volume_real_Icc, gridPt_sub_pred T N hi, max_eq_left hτ]
  have hint := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := Set.Icc (gridPt T N (i - 1)) (gridPt T N i)) (by simp [Real.volume_Icc])
    (fun s _ => hM s)
  rw [hvol] at hint
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hτ]
  rcases hτ.eq_or_lt with h0 | hpos
  · rw [← h0, inv_zero, zero_mul]
    exact hM0
  · calc (T / N)⁻¹ * ‖∫ r in Set.Icc (gridPt T N (i - 1)) (gridPt T N i), f r‖
        ≤ (T / N)⁻¹ * (M * (T / N)) := by gcongr
      _ = M := by rw [mul_comm M (T / N), ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

omit [CompleteSpace H] in
/-- **The lagged average is a ball average**: for `τ = T / N > 0` and `i ≥ 1`, `f̄_i` is the
average of `f` over the closed ball of centre `(i − 1/2) τ` and radius `τ / 2`. -/
theorem lagAvg_eq_average (hτ : 0 < T / N) (hi : i ≠ 0) :
    lagAvg T N f i = ⨍ y in closedBall (((i : ℝ) - 1 / 2) * (T / N)) (T / N / 2), f y := by
  have hball : closedBall (((i : ℝ) - 1 / 2) * (T / N)) (T / N / 2)
      = Set.Icc (gridPt T N (i - 1)) (gridPt T N i) := by
    rw [Real.closedBall_eq_Icc, gridPt, gridPt,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hi), Nat.cast_one]
    congr 1 <;> ring
  rw [setAverage_eq, Real.volume_real_closedBall (by positivity), hball, lagAvg, if_neg hi]
  congr 1
  ring

/-- On `[0, N τ)` exactly one cell indicator is active: the one of index `⌊s / τ⌋`. -/
theorem sum_indicator_Ico_eq {τ s : ℝ} (hτ : 0 < τ) (g : ℕ → ℝ → ℝ≥0∞) (hs : 0 ≤ s)
    (hsN : s < N * τ) :
    ∑ j ∈ Finset.range N, (Set.Ico ((j : ℝ) * τ) ((j + 1 : ℕ) * τ)).indicator (g j) s
      = g ⌊s / τ⌋₊ s := by
  have hmem := mem_Ico_floor_div hτ hs
  have hlt : ⌊s / τ⌋₊ < N := by
    rw [Nat.floor_lt (div_nonneg hs hτ.le), div_lt_iff₀ hτ]
    exact hsN
  rw [Finset.sum_eq_single ⌊s / τ⌋₊]
  · exact Set.indicator_of_mem hmem _
  · intro j _ hj
    refine Set.indicator_of_notMem (fun hjs => hj ?_) _
    exact (floor_div_eq_of_mem_Ico hτ hjs).symm
  · intro hn
    exact absurd (Finset.mem_range.mpr hlt) hn

/-- **The lagged averages converge at almost every time**: for `f` locally integrable, at
almost every `s ∈ (0, T)`, `f̄_{⌊s / τ⌋} → f_s` as `N → ∞`, with `τ = T / N`. -/
theorem ae_tendsto_lagAvg (hT : 0 < T) (hf : LocallyIntegrable f volume) :
    ∀ᵐ s ∂(volume.restrict (Set.Ioo 0 T)),
      Tendsto (fun N : ℕ => lagAvg T N f ⌊s / (T / N)⌋₊) atTop (𝓝 (f s)) := by
  filter_upwards [ae_restrict_of_ae (IsUnifLocDoublingMeasure.ae_tendsto_average volume hf 3),
    ae_restrict_mem measurableSet_Ioo] with s hs hsI
  have hτ0 : Tendsto (fun N : ℕ => T / N) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat T
  have hτpos : ∀ᶠ N : ℕ in atTop, 0 < T / N :=
    (eventually_ge_atTop 1).mono fun N hN => div_pos hT (by exact_mod_cast hN)
  have hδ : Tendsto (fun N : ℕ => T / N / 2) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hτpos.mono fun N hN => half_pos hN⟩
    simpa using hτ0.div_const 2
  have hball : ∀ᶠ N : ℕ in atTop,
      s ∈ closedBall ((((⌊s / (T / N)⌋₊ : ℕ) : ℝ) - 1 / 2) * (T / N)) (3 * (T / N / 2)) := by
    filter_upwards [hτpos] with N hN
    have hm := mem_Ico_floor_div hN hsI.1.le
    push_cast at hm
    rw [mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> nlinarith [hm.1, hm.2]
  have hav := hs (fun N : ℕ => (((⌊s / (T / N)⌋₊ : ℕ) : ℝ) - 1 / 2) * (T / N))
    (fun N : ℕ => T / N / 2) hδ hball
  refine hav.congr' ?_
  filter_upwards [hτpos, hτ0.eventually (gt_mem_nhds hsI.1)] with N hN hlt
  have hi : ⌊s / (T / N)⌋₊ ≠ 0 := by
    refine Nat.one_le_iff_ne_zero.mp (Nat.le_floor ?_)
    rw [Nat.cast_one, le_div_iff₀ hN, one_mul]
    exact hlt.le
  exact (lagAvg_eq_average hN hi).symm

/-- **The cell errors of the lagged averages of a bounded path vanish**: for `T > 0` and `f`
strongly measurable with `‖f‖ ≤ M`,
`∑_{i < N} ∫_{t_i}^{t_{i+1}} ‖f_s − f̄_i‖² ds → 0` as `N → ∞`. -/
theorem tendsto_sum_lagAvg (hT : 0 < T) (hf : StronglyMeasurable f) (hM : ∀ s, ‖f s‖ ≤ M) :
    Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N,
      ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)), ‖f s - lagAvg T N f i‖ₑ ^ 2)
      atTop (𝓝 0) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set F : ℕ → ℝ → ℝ≥0∞ := fun N s => ∑ i ∈ Finset.range N,
    (Set.Ico (gridPt T N i) (gridPt T N (i + 1))).indicator
      (fun s => ‖f s - lagAvg T N f i‖ₑ ^ 2) s with hF
  have hg : ∀ N i, Measurable fun s => ‖f s - lagAvg T N f i‖ₑ ^ 2 := fun N i =>
    ((hf.sub stronglyMeasurable_const).enorm).pow_const 2
  have hFm : ∀ N, Measurable (F N) := fun N =>
    Finset.measurable_sum _ fun i _ => (hg N i).indicator measurableSet_Ico
  -- the sum of the cell errors is the integral of `F N` over `(0, T)`
  have hid : ∀ N : ℕ, N ≠ 0 → ∑ i ∈ Finset.range N,
      ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)), ‖f s - lagAvg T N f i‖ₑ ^ 2
        = ∫⁻ s in Set.Ioo 0 T, F N s := by
    intro N hN
    rw [setLIntegral_congr Ioo_ae_eq_Icc, hF,
      lintegral_finsetSum _ fun i _ => (hg N i).indicator measurableSet_Ico]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [setLIntegral_indicator measurableSet_Ico, Set.inter_eq_left.mpr
      (Set.Ico_subset_Icc_self.trans (Icc_gridPt_subset hT.le (Finset.mem_range.mp hi))),
      setLIntegral_congr Ico_ae_eq_Icc]
  -- on `(0, T)` the function `F N` is the error of the cell containing the time
  have hpt : ∀ N : ℕ, N ≠ 0 → ∀ s ∈ Set.Ioo 0 T,
      F N s = ‖f s - lagAvg T N f ⌊s / (T / N)⌋₊‖ₑ ^ 2 := by
    intro N hN s hs
    have hτ : 0 < T / N := div_pos hT (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))
    have hsN : s < N * (T / N) := by
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN)]
      exact hs.2
    exact sum_indicator_Ico_eq hτ (fun i s => ‖f s - lagAvg T N f i‖ₑ ^ 2) hs.1.le hsN
  have hbd : ∀ N, ∀ᵐ s ∂(volume.restrict (Set.Ioo 0 T)),
      F N s ≤ 4 * ENNReal.ofReal M ^ 2 := by
    intro N
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [hF]
    rw [hpt N hN.ne' s hs]
    have hle : ∀ x : H, ‖x‖ ≤ M → ‖x‖ₑ ≤ ENNReal.ofReal M := fun x hx => by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hx
    calc ‖f s - lagAvg T N f ⌊s / (T / N)⌋₊‖ₑ ^ 2
        ≤ 2 * ‖f s‖ₑ ^ 2 + 2 * ‖lagAvg T N f ⌊s / (T / N)⌋₊‖ₑ ^ 2 := enorm_sub_sq_le _ _
      _ ≤ 2 * ENNReal.ofReal M ^ 2 + 2 * ENNReal.ofReal M ^ 2 := by
          gcongr
          · exact hle _ (hM s)
          · exact hle _ (norm_lagAvg_le hT.le hM0 hM)
      _ = 4 * ENNReal.ofReal M ^ 2 := by ring
  have hloc : LocallyIntegrable f volume :=
    (memLp_top_of_bound hf.aestronglyMeasurable M (ae_of_all _ hM)).locallyIntegrable le_top
  have hlim : ∀ᵐ s ∂(volume.restrict (Set.Ioo 0 T)),
      Tendsto (fun N => F N s) atTop (𝓝 0) := by
    filter_upwards [ae_tendsto_lagAvg hT hloc, ae_restrict_mem measurableSet_Ioo] with s hs hsI
    have h0 : Tendsto (fun N : ℕ => ‖f s - lagAvg T N f ⌊s / (T / N)⌋₊‖ₑ ^ 2) atTop
        (𝓝 (‖f s - f s‖ₑ ^ 2)) :=
      ENNReal.Tendsto.pow ((tendsto_const_nhds.sub hs).enorm)
    rw [sub_self, enorm_zero, zero_pow two_ne_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with N hN
    exact (hpt N hN s hsI).symm
  have hdom := tendsto_lintegral_of_dominated_convergence (μ := volume.restrict (Set.Ioo 0 T))
    (fun _ => 4 * ENNReal.ofReal M ^ 2) hFm hbd
    (by simp [lintegral_const, Real.volume_Ioo, ENNReal.mul_eq_top]) hlim
  simp only [lintegral_zero] at hdom
  refine hdom.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  exact (hid N hN).symm

end LevyStochCalc.BSDEJ.HilbertCell
