/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Brownian.ItoDensityDyadicAverages
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Energies of integrands moved in time, and `L²` identification by common approximants

The energy over `[0, s + t]` of a process vanishing before time `0` and moved to start at `s` is
its energy over `[0, t]`. Two random variables with common approximants arbitrarily close to both
in mean square are almost surely equal.

## Main statements

* `LevyStochCalc.Probability.setLIntegral_Icc_comp_sub`: the energy of a process moved in time.
* `LevyStochCalc.Probability.ae_eq_of_forall_lintegral_sq_lt`: identification by common
  approximants.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace LevyStochCalc.Probability

/-- The integral over `[0, s + t]` of a function vanishing before time `0` and moved to start at
`s` is its integral over `[0, t]`. -/
theorem setLIntegral_Icc_comp_sub {s : ℝ} (hs : 0 ≤ s) (t : ℝ) {F : ℝ → ℝ≥0∞}
    (h0 : ∀ r, r < 0 → F r = 0) :
    ∫⁻ r in Set.Icc (0 : ℝ) (s + t), F (r - s) = ∫⁻ r in Set.Icc (0 : ℝ) t, F r := by
  rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
    ← lintegral_sub_right_eq_self (fun r => (Set.Icc (0 : ℝ) t).indicator F r) s]
  refine lintegral_congr fun r => ?_
  by_cases hr : 0 ≤ r - s
  · have hiff : r ∈ Set.Icc (0 : ℝ) (s + t) ↔ r - s ∈ Set.Icc (0 : ℝ) t :=
      ⟨fun h => ⟨hr, by linarith [h.2]⟩, fun h => ⟨by linarith, by linarith [h.2]⟩⟩
    by_cases h : r - s ∈ Set.Icc (0 : ℝ) t
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.2 h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h (hiff.1 h')]
  · rw [Set.indicator_of_notMem fun h : r - s ∈ Set.Icc (0 : ℝ) t => hr h.1]
    simp [Set.indicator, h0 _ (not_le.1 hr)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Two random variables with common approximants arbitrarily close to both in mean square are
almost everywhere equal. -/
theorem ae_eq_of_forall_lintegral_sq_lt {f g : Ω → ℝ} (hf : AEStronglyMeasurable f P)
    (hg : AEStronglyMeasurable g P)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ k : Ω → ℝ, AEStronglyMeasurable k P ∧
      ∫⁻ ω, (‖k ω - f ω‖₊ : ℝ≥0∞) ^ 2 ∂P ≤ ε ∧ ∫⁻ ω, (‖k ω - g ω‖₊ : ℝ≥0∞) ^ 2 ∂P ≤ ε) :
    f =ᵐ[P] g := by
  have hzero : ∫⁻ ω, (‖f ω - g ω‖₊ : ℝ≥0∞) ^ 2 ∂P = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) bot_le
    have hε4 : 0 < ε / 4 := ENNReal.div_pos hε.ne' (by norm_num)
    obtain ⟨k, hk, h1, h2⟩ := h (ε / 4) hε4
    have hm : ∀ {u : Ω → ℝ}, AEStronglyMeasurable u P →
        AEMeasurable (fun ω => (‖k ω - u ω‖₊ : ℝ≥0∞) ^ 2) P := fun hu =>
      ((hk.sub hu).aemeasurable.nnnorm.coe_nnreal_ennreal).pow_const 2
    calc ∫⁻ ω, (‖f ω - g ω‖₊ : ℝ≥0∞) ^ 2 ∂P
        ≤ ∫⁻ ω, 2 * ((‖k ω - f ω‖₊ : ℝ≥0∞) ^ 2 + (‖k ω - g ω‖₊ : ℝ≥0∞) ^ 2) ∂P := by
          refine lintegral_mono fun ω => ?_
          have h3 := Brownian.Ito.sq_nnnorm_add_le_two_mul_brownian (-(k ω - f ω)) (k ω - g ω)
          rw [nnnorm_neg] at h3
          rwa [show f ω - g ω = -(k ω - f ω) + (k ω - g ω) by ring]
      _ = 2 * (∫⁻ ω, (‖k ω - f ω‖₊ : ℝ≥0∞) ^ 2 ∂P + ∫⁻ ω, (‖k ω - g ω‖₊ : ℝ≥0∞) ^ 2 ∂P) := by
          rw [← lintegral_add_left' (hm hf)]
          exact lintegral_const_mul'' 2 ((hm hf).add (hm hg))
      _ ≤ 2 * (ε / 4 + ε / 4) := by gcongr
      _ = 0 + ε := by
          rw [zero_add, ← two_mul, ← mul_assoc, show (2 : ℝ≥0∞) * 2 = 4 by norm_num,
            ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  have hae : AEMeasurable (fun ω => (‖f ω - g ω‖₊ : ℝ≥0∞) ^ 2) P :=
    ((hf.sub hg).aemeasurable.nnnorm.coe_nnreal_ennreal).pow_const 2
  filter_upwards [(lintegral_eq_zero_iff' hae).1 hzero] with ω hω
  have h1 : (‖f ω - g ω‖₊ : ℝ≥0∞) = 0 := (pow_eq_zero_iff two_ne_zero).1 hω
  exact sub_eq_zero.1 (by simpa using h1)

end LevyStochCalc.Probability
