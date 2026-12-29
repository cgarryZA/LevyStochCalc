/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.BSDEJ.HilbertCellRateVariation
import Mathlib.Probability.Distributions.Uniform

/-!
# The cell-projection rate for a coin revealed at time `1/2`

Let `ξ` be a centred random variable with `|ξ| ≤ 1`, revealed at time `1/2`: the filtration is
trivial before time `1/2` and full from then on. For a vector `h` of a real Hilbert space the
family `Ψ_t = (1 + max t 0) ξ h` is Lipschitz in time and not adapted, and the process
`V_t = 1_{t ≥ 1/2} (1 + max t 0) ξ h` has the same conditional cell integrals. It satisfies the
hypotheses of `cellDefect_le_of_projection` on `[0, 1]` with `B = 2 ‖h‖`, `K = ‖h‖`, and those of
`cellDefect_le_of_projection_variation` with `B = ‖h‖`, `g(t) = ‖h‖ t`.

## Main statements

* `cellDefect_revealed_le`, `cellDefect_revealed_le_variation` — the rate for `V`, with
  constants `12 ‖h‖²` and `4 ‖h‖²`.
* `exists_nonconstant_cellDefect_le` — a fair coin and `h ≠ 0` give a process whose paths and
  whose values at time `1` are not constant.
-/

open MeasureTheory
open scoped ENNReal

namespace LevyStochCalc.Examples.Nonvacuity

open LevyStochCalc.BSDEJ.HilbertCell
open LevyStochCalc.Probability (ProgressivelyMeasurable)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {P : Measure Ω}

/-- The filtration that is trivial before time `1/2` and full from time `1/2` on. -/
noncomputable def revealFiltration (mΩ : MeasurableSpace Ω) : Filtration ℝ mΩ where
  seq t := if t < 1 / 2 then ⊥ else mΩ
  mono' s t hst := by
    dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exact bot_le
    · linarith
    · exact le_rfl
  le' t := by
    split_ifs
    · exact bot_le
    · exact le_rfl

/-- The family `Ψ_t = (1 + max t 0) ξ h`. -/
noncomputable def coinFamily (ξ : Ω → ℝ) (h : H) (ω : Ω) (t : ℝ) : H :=
  ((1 + max t 0) * ξ ω) • h

/-- The process `V_t = 1_{t ≥ 1/2} (1 + max t 0) ξ h`. -/
noncomputable def revealedProcess (ξ : Ω → ℝ) (h : H) (ω : Ω) : ℝ → H :=
  (Set.Ici (1 / 2)).indicator (coinFamily ξ h ω)

omit [CompleteSpace H] in
theorem stronglyMeasurable_coinFamily {ξ : Ω → ℝ} (hξ : Measurable ξ) (h : H) :
    StronglyMeasurable (Function.uncurry (coinFamily ξ h)) :=
  (((measurable_const.add (measurable_snd.max measurable_const)).mul
    (hξ.comp measurable_fst)).stronglyMeasurable).smul_const h

omit [CompleteSpace H] in
theorem uncurry_revealedProcess (ξ : Ω → ℝ) (h : H) :
    Function.uncurry (revealedProcess ξ h)
      = (Prod.snd ⁻¹' Set.Ici (1 / 2)).indicator (Function.uncurry (coinFamily ξ h)) := by
  funext p
  exact Set.indicator_comp_right (g := Function.uncurry (coinFamily ξ h))
    (s := Prod.snd ⁻¹' Set.Ici (1 / 2)) (fun s => (p.1, s)) (x := p.2)

omit [CompleteSpace H] in
theorem stronglyMeasurable_revealedProcess {ξ : Ω → ℝ} (hξ : Measurable ξ) (h : H) :
    StronglyMeasurable (Function.uncurry (revealedProcess ξ h)) := by
  rw [uncurry_revealedProcess]
  exact (stronglyMeasurable_coinFamily hξ h).indicator (measurable_snd measurableSet_Ici)

omit [CompleteSpace H] in
/-- The revealed process is progressively measurable. -/
theorem progressivelyMeasurable_revealedProcess {ξ : Ω → ℝ} (hξ : Measurable ξ) (h : H) :
    ProgressivelyMeasurable (revealFiltration mΩ) (revealedProcess ξ h) := by
  intro t
  rcases lt_or_ge t (1 / 2) with ht | ht
  · have h0 : (fun p : Ω × ℝ => (Set.Iic t).indicator (revealedProcess ξ h p.1) p.2)
        = fun _ => 0 := by
      funext p
      by_cases hp : p.2 ∈ Set.Iic t
      · rw [Set.indicator_of_mem hp]
        exact Set.indicator_of_notMem (fun hq => by
          have h1 := Set.mem_Ici.mp hq
          have h2 := Set.mem_Iic.mp hp
          linarith) _
      · exact Set.indicator_of_notMem hp _
    rw [h0]
    exact stronglyMeasurable_const
  · have hℱ : (revealFiltration mΩ : ℝ → MeasurableSpace Ω) t = mΩ := if_neg (not_lt.mpr ht)
    rw [hℱ]
    have heq : (fun p : Ω × ℝ => (Set.Iic t).indicator (revealedProcess ξ h p.1) p.2)
        = (Prod.snd ⁻¹' Set.Iic t).indicator (Function.uncurry (revealedProcess ξ h)) := by
      funext p
      exact Set.indicator_comp_right (g := Function.uncurry (revealedProcess ξ h))
        (s := Prod.snd ⁻¹' Set.Iic t) (fun s => (p.1, s)) (x := p.2)
    rw [heq]
    exact (stronglyMeasurable_revealedProcess hξ h).indicator (measurable_snd measurableSet_Iic)

omit [CompleteSpace H] in
theorem enorm_smul_sq_le {c C : ℝ} (hc : |c| ≤ C) (h : H) :
    ‖c • h‖ₑ ^ 2 ≤ ENNReal.ofReal ((C * ‖h‖) ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_smul, Real.norm_eq_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  gcongr

/-- The integral of a deterministic multiple of `ξ h`. -/
theorem integral_smul_centred {ξ : Ω → ℝ} (hξ0 : ∫ ω, ξ ω ∂P = 0) (x : H) :
    ∫ ω, ξ ω • x ∂P = 0 := by
  rw [integral_smul_const, hξ0, zero_smul]

/-- The conditional cell integrals of `V` and `Ψ` agree. -/
theorem condExp_cell_revealedProcess [IsProbabilityMeasure P] {ξ : Ω → ℝ}
    (hξ0 : ∫ ω, ξ ω ∂P = 0) (h : H) (p q : ℝ) :
    P[fun ω => ∫ s in Set.Icc p q, revealedProcess ξ h ω s | revealFiltration mΩ p]
      =ᵐ[P] P[fun ω => ∫ s in Set.Icc p q, coinFamily ξ h ω s | revealFiltration mΩ p] := by
  rcases lt_or_ge p (1 / 2) with hp | hp
  · have hℱ : (revealFiltration mΩ : ℝ → MeasurableSpace Ω) p = ⊥ := if_pos hp
    have h1 : ∀ ω, ∫ s in Set.Icc p q, coinFamily ξ h ω s
        = ξ ω • ∫ s in Set.Icc p q, (1 + max s 0) • h := fun ω => by
      rw [← integral_smul]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      simp only [coinFamily, smul_smul, mul_comm]
    have h2 : ∀ ω, ∫ s in Set.Icc p q, revealedProcess ξ h ω s
        = ξ ω • ∫ s in Set.Icc p q, (Set.Ici (1 / 2)).indicator (fun s => (1 + max s 0) • h) s :=
      fun ω => by
      rw [← integral_smul]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      by_cases hs : s ∈ Set.Ici (1 / 2 : ℝ)
      · simp only [revealedProcess, Set.indicator_of_mem hs, coinFamily, smul_smul, mul_comm]
      · simp only [revealedProcess, Set.indicator_of_notMem hs, smul_zero]
    simp_rw [h1, h2]
    rw [hℱ, condExp_bot, condExp_bot, integral_smul_centred hξ0, integral_smul_centred hξ0]
  · have he : (fun ω => ∫ s in Set.Icc p q, revealedProcess ξ h ω s)
        = fun ω => ∫ s in Set.Icc p q, coinFamily ξ h ω s := by
      funext ω
      refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
      exact Set.indicator_of_mem (Set.mem_Ici.mpr (hp.trans hs.1)) _
    rw [he]

omit [CompleteSpace H] in
/-- The family is bounded in mean square. -/
theorem lintegral_coinFamily_sq_le [IsProbabilityMeasure P] {ξ : Ω → ℝ}
    (hξ1 : ∀ ω, |ξ ω| ≤ 1) (h : H) {t C : ℝ} (ht : 0 ≤ t) (hC : 1 + t ≤ C) :
    ∫⁻ ω, ‖coinFamily ξ h ω t‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal ((C * ‖h‖) ^ 2) := by
  have hb : ∀ ω, ‖coinFamily ξ h ω t‖ₑ ^ 2 ≤ ENNReal.ofReal ((C * ‖h‖) ^ 2) := by
    intro ω
    refine enorm_smul_sq_le ?_ h
    rw [max_eq_left ht, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + t)]
    nlinarith [hξ1 ω, abs_nonneg (ξ ω)]
  exact (lintegral_mono hb).trans (by simp)

omit [CompleteSpace H] in
/-- The family is Lipschitz in mean square. -/
theorem lintegral_coinFamily_sub_sq_le [IsProbabilityMeasure P] {ξ : Ω → ℝ}
    (hξ1 : ∀ ω, |ξ ω| ≤ 1) (h : H) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫⁻ ω, ‖coinFamily ξ h ω t - coinFamily ξ h ω s‖ₑ ^ 2 ∂P
      ≤ ENNReal.ofReal ((‖h‖ * (t - s)) ^ 2) := by
  have hpt : ∀ ω, ‖coinFamily ξ h ω t - coinFamily ξ h ω s‖ₑ ^ 2
      ≤ ENNReal.ofReal ((‖h‖ * (t - s)) ^ 2) := fun ω => by
    rw [coinFamily, coinFamily, ← sub_smul, mul_comm ‖h‖]
    refine enorm_smul_sq_le ?_ h
    rw [max_eq_left (hs.trans hst), max_eq_left hs, ← sub_mul, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ 1 + t - (1 + s))]
    nlinarith [hξ1 ω, abs_nonneg (ξ ω)]
  exact (lintegral_mono hpt).trans (by simp)

omit [CompleteSpace H] in
/-- The revealed process has finite energy on `[0, 1]`. -/
theorem lintegral_revealedProcess_lt_top [IsProbabilityMeasure P] {ξ : Ω → ℝ}
    (hξ : Measurable ξ) (hξ1 : ∀ ω, |ξ ω| ≤ 1) (h : H) :
    ∫⁻ ω, ∫⁻ s in Set.Icc 0 1, ‖revealedProcess ξ h ω s‖ₑ ^ 2 ∂volume ∂P < ⊤ :=
  (lintegral_mono fun ω => lintegral_mono fun s =>
    pow_le_pow_left' (enorm_indicator_le_enorm_self _ _) 2).trans_lt
    ((lintegral_cell_le_of_forall_le (stronglyMeasurable_coinFamily hξ h) zero_le_one
      fun t ht => lintegral_coinFamily_sq_le hξ1 h (C := 2) ht.1 (by linarith [ht.2])).trans_lt
      ENNReal.ofReal_lt_top)

/-- **The rate for the revealed process, Lipschitz form**: the cell defect on `[0, 1]` with `N`
steps is at most `12 ‖h‖² / N`. -/
theorem cellDefect_revealed_le [IsProbabilityMeasure P] {ξ : Ω → ℝ} (hξ : Measurable ξ)
    (hξ1 : ∀ ω, |ξ ω| ≤ 1) (hξ0 : ∫ ω, ξ ω ∂P = 0) (h : H) (N : ℕ) :
    cellDefect (revealFiltration mΩ) P 1 N (revealedProcess ξ h)
      ≤ ENNReal.ofReal (12 * ‖h‖ ^ 2 * (1 / N)) := by
  refine (cellDefect_le_of_projection (Ψ := coinFamily ξ h) (B := 2 * ‖h‖) (K := ‖h‖) one_pos
    (by positivity) (norm_nonneg h) (stronglyMeasurable_revealedProcess hξ h)
    (progressivelyMeasurable_revealedProcess hξ h) (lintegral_revealedProcess_lt_top hξ hξ1 h)
    (stronglyMeasurable_coinFamily hξ h)
    (fun t ht => lintegral_coinFamily_sq_le hξ1 h ht.1 (by linarith [ht.2]))
    (fun s t hs hst _ => lintegral_coinFamily_sub_sq_le hξ1 h hs hst)
    (fun p q _ _ _ => condExp_cell_revealedProcess hξ0 h p q) N).trans (le_of_eq ?_)
  congr 1
  ring

/-- **The rate for the revealed process, bounded-variation form**: the cell defect on `[0, 1]`
with `N` steps is at most `4 ‖h‖² / N`. -/
theorem cellDefect_revealed_le_variation [IsProbabilityMeasure P] {ξ : Ω → ℝ}
    (hξ : Measurable ξ) (hξ1 : ∀ ω, |ξ ω| ≤ 1) (hξ0 : ∫ ω, ξ ω ∂P = 0) (h : H) (N : ℕ) :
    cellDefect (revealFiltration mΩ) P 1 N (revealedProcess ξ h)
      ≤ ENNReal.ofReal (4 * ‖h‖ ^ 2 * (1 / N)) := by
  refine (cellDefect_le_of_projection_variation (Ψ := coinFamily ξ h) (B := 1 * ‖h‖)
    (g := fun t => ‖h‖ * t) one_pos (by positivity) (stronglyMeasurable_revealedProcess hξ h)
    (progressivelyMeasurable_revealedProcess hξ h) (lintegral_revealedProcess_lt_top hξ hξ1 h)
    (stronglyMeasurable_coinFamily hξ h)
    (lintegral_coinFamily_sq_le hξ1 h le_rfl (by norm_num))
    (fun s _ t _ hst => mul_le_mul_of_nonneg_left hst (norm_nonneg h))
    (fun s t hs hst _ => ?_)
    (fun p q _ _ _ => condExp_cell_revealedProcess hξ0 h p q) N).trans (le_of_eq ?_)
  · rw [← mul_sub]
    exact lintegral_coinFamily_sub_sq_le hξ1 h hs hst
  · congr 1
    ring

/-- **A process with non-constant paths and non-constant values obeying the rate**, with values
in any nontrivial real Hilbert space, over a fair coin. -/
theorem exists_nonconstant_cellDefect_le {h : H} (hh : h ≠ 0) :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (ℱ : Filtration ℝ (⊤ : MeasurableSpace Bool))
      (V : Bool → ℝ → H), V true 0 ≠ V true 1 ∧ V true 1 ≠ V false 1
        ∧ ProgressivelyMeasurable ℱ V
        ∧ ∀ N : ℕ, cellDefect ℱ P 1 N V ≤ ENNReal.ofReal (4 * ‖h‖ ^ 2 * (1 / N)) := by
  set ξ : Bool → ℝ := fun ω => if ω then 1 else -1 with hξ
  have hm : Measurable ξ := measurable_of_countable _
  have h1 : (1 : ℝ) ∈ Set.Ici (1 / 2 : ℝ) := Set.mem_Ici.mpr (by norm_num)
  have h0 : (0 : ℝ) ∉ Set.Ici (1 / 2 : ℝ) := by simp
  have hc : ∫ ω, ξ ω ∂(PMF.uniformOfFintype Bool).toMeasure = 0 := by
    rw [integral_fintype (Integrable.of_finite)]
    simp [hξ, measureReal_def]
  refine ⟨(PMF.uniformOfFintype Bool).toMeasure, inferInstance, revealFiltration _,
    revealedProcess ξ h, ?_, ?_, progressivelyMeasurable_revealedProcess hm h,
    cellDefect_revealed_le_variation hm (fun ω => ?_) hc h⟩
  · rw [revealedProcess, Set.indicator_of_notMem h0, Set.indicator_of_mem h1]
    exact (smul_ne_zero (by norm_num [hξ]) hh).symm
  · rw [revealedProcess, revealedProcess, Set.indicator_of_mem h1, Set.indicator_of_mem h1]
    simp only [coinFamily, hξ]
    intro he
    have := smul_left_injective ℝ hh he
    norm_num at this
  · rcases ω <;> simp [hξ]

end LevyStochCalc.Examples.Nonvacuity
