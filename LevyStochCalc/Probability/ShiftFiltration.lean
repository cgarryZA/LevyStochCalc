/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Probability.Predictable
import LevyStochCalc.Probability.MarkedPredictable

/-!
# A filtration restarted at a deterministic time

For a filtration `ℱ` indexed by `ℝ` and a time `s`, the filtration `shiftFiltration ℱ s` is
`t ↦ ℱ (s + t⁺)`: its clock starts at `s`, and it is constant on the nonpositive times. A process
progressively measurable for `ℱ`, read from the time `s` on and set to zero before it, is
progressively measurable for the restarted filtration, and a process of the restarted filtration
vanishing before time `0`, moved to start at `s`, is progressively measurable for `ℱ`. The same
holds for predictable processes and for marked ones.

## Main definitions

* `LevyStochCalc.Probability.shiftFiltration`: the filtration `t ↦ ℱ (s + t⁺)`.

## Main statements

* `LevyStochCalc.Probability.ProgressivelyMeasurable.restart`,
  `LevyStochCalc.Probability.MarkedProgressivelyMeasurable.restart`: restarting an integrand.
* `LevyStochCalc.Probability.ProgressivelyMeasurable.unshift`,
  `LevyStochCalc.Probability.MarkedProgressivelyMeasurable.unshift`: moving it back.
* `LevyStochCalc.Probability.Predictable.restart`,
  `LevyStochCalc.Probability.MarkedPredictable.restart`: the predictable cases.
-/

open MeasureTheory

namespace LevyStochCalc.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The filtration `ℱ` restarted at the time `s`: `t ↦ ℱ (s + t⁺)`. -/
def shiftFiltration (ℱ : Filtration ℝ mΩ) (s : ℝ) : Filtration ℝ mΩ where
  seq t := ℱ (s + max t 0)
  mono' _ _ h := ℱ.mono (add_le_add_right (max_le_max h le_rfl) s)
  le' _ := ℱ.le _

theorem shiftFiltration_apply (ℱ : Filtration ℝ mΩ) (s t : ℝ) :
    shiftFiltration ℱ s t = ℱ (s + max t 0) := rfl

theorem shiftFiltration_of_nonneg (ℱ : Filtration ℝ mΩ) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    shiftFiltration ℱ s t = ℱ (s + t) := by
  rw [shiftFiltration_apply, max_eq_left ht]

theorem shiftFiltration_of_nonpos (ℱ : Filtration ℝ mΩ) (s : ℝ) {t : ℝ} (ht : t ≤ 0) :
    shiftFiltration ℱ s t = ℱ s := by
  rw [shiftFiltration_apply, max_eq_right ht, add_zero]

/-- Restarting twice is restarting once at the later time. -/
theorem shiftFiltration_shiftFiltration (ℱ : Filtration ℝ mΩ) (s : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    shiftFiltration (shiftFiltration ℱ s) r = shiftFiltration ℱ (s + r) := by
  ext1
  funext t
  rw [shiftFiltration_apply, shiftFiltration_apply, shiftFiltration_apply,
    max_eq_left (add_nonneg hr (le_max_right t 0)), add_assoc]

section Progressive

variable {F : Type*} [TopologicalSpace F] [Zero F] {ℱ : Filtration ℝ mΩ} {s : ℝ}

/-- A progressively measurable process, read from the time `s` on and set to zero before it, is
progressively measurable for the filtration restarted at `s`. -/
theorem ProgressivelyMeasurable.restart {H : Ω → ℝ → F} (h : ProgressivelyMeasurable ℱ H) :
    ProgressivelyMeasurable (shiftFiltration ℱ s)
      fun ω => (Set.Ici (0 : ℝ)).indicator fun r => H ω (s + r) := by
  intro t
  letI : MeasurableSpace Ω := shiftFiltration ℱ s t
  have hφ : Measurable fun p : Ω × ℝ => ((p.1, s + p.2) : Ω × ℝ) := by fun_prop
  have h1 := ((h (s + max t 0)).comp_measurable hφ).indicator
    (s := {p : Ω × ℝ | p.2 ∈ Set.Iic t ∩ Set.Ici (0 : ℝ)})
    (measurable_snd (measurableSet_Iic.inter measurableSet_Ici))
  convert h1 using 1
  funext p
  by_cases h2 : p.2 ≤ t <;> by_cases h3 : 0 ≤ p.2 <;>
    simp [Set.indicator, h2, h3]

/-- A progressively measurable process of the restarted filtration that vanishes before time `0`,
moved to start at `s`, is progressively measurable for the original filtration. -/
theorem ProgressivelyMeasurable.unshift {G : Ω → ℝ → F}
    (h : ProgressivelyMeasurable (shiftFiltration ℱ s) G) (h0 : ∀ ω r, r < 0 → G ω r = 0) :
    ProgressivelyMeasurable ℱ fun ω r => G ω (r - s) := by
  intro t
  rcases lt_or_ge t s with hts | hst
  · have hz : (fun p : Ω × ℝ => (Set.Iic t).indicator (fun r => G p.1 (r - s)) p.2)
        = fun _ => (0 : F) := by
      funext p
      by_cases hp : p.2 ∈ Set.Iic t
      · rw [Set.indicator_of_mem hp, h0 _ _ (by linarith [Set.mem_Iic.1 hp])]
      · rw [Set.indicator_of_notMem hp]
    rw [hz]
    exact stronglyMeasurable_const
  · have hF : shiftFiltration ℱ s (t - s) = ℱ t := by
      rw [shiftFiltration_of_nonneg ℱ s (sub_nonneg.2 hst), add_sub_cancel]
    have hG := h (t - s)
    rw [hF] at hG
    letI : MeasurableSpace Ω := ℱ t
    have hφ : Measurable fun p : Ω × ℝ => ((p.1, p.2 - s) : Ω × ℝ) := by fun_prop
    convert hG.comp_measurable hφ using 1
    funext p
    simp only [Function.comp_apply, Set.indicator, Set.mem_Iic, sub_le_sub_iff_right]

variable {E : Type*} [MeasurableSpace E]

/-- A marked progressively measurable process, read from the time `s` on and set to zero before
it, is marked progressively measurable for the filtration restarted at `s`. -/
theorem MarkedProgressivelyMeasurable.restart {φ : Ω → ℝ → E → F}
    (h : MarkedProgressivelyMeasurable ℱ φ) :
    MarkedProgressivelyMeasurable (shiftFiltration ℱ s)
      fun ω r e => (Set.Ici (0 : ℝ)).indicator (fun r => φ ω (s + r) e) r := by
  intro t
  letI : MeasurableSpace Ω := shiftFiltration ℱ s t
  have hφ : Measurable fun p : Ω × ℝ × E => ((p.1, s + p.2.1, p.2.2) : Ω × ℝ × E) := by fun_prop
  have h1 := ((h (s + max t 0)).comp_measurable hφ).indicator
    (s := {p : Ω × ℝ × E | p.2.1 ∈ Set.Iic t ∩ Set.Ici (0 : ℝ)})
    ((measurable_fst.comp measurable_snd) (measurableSet_Iic.inter measurableSet_Ici))
  convert h1 using 1
  funext p
  by_cases h2 : p.2.1 ≤ t <;> by_cases h3 : 0 ≤ p.2.1 <;>
    simp [Set.indicator, h2, h3]

/-- A marked progressively measurable process of the restarted filtration that vanishes before
time `0`, moved to start at `s`, is marked progressively measurable for the original
filtration. -/
theorem MarkedProgressivelyMeasurable.unshift {ψ : Ω → ℝ → E → F}
    (h : MarkedProgressivelyMeasurable (shiftFiltration ℱ s) ψ)
    (h0 : ∀ ω r e, r < 0 → ψ ω r e = 0) :
    MarkedProgressivelyMeasurable ℱ fun ω r e => ψ ω (r - s) e := by
  intro t
  rcases lt_or_ge t s with hts | hst
  · have hz : (fun p : Ω × ℝ × E => (Set.Iic t).indicator (fun r => ψ p.1 (r - s) p.2.2) p.2.1)
        = fun _ => (0 : F) := by
      funext p
      by_cases hp : p.2.1 ∈ Set.Iic t
      · rw [Set.indicator_of_mem hp, h0 _ _ _ (by linarith [Set.mem_Iic.1 hp])]
      · rw [Set.indicator_of_notMem hp]
    rw [hz]
    exact stronglyMeasurable_const
  · have hF : shiftFiltration ℱ s (t - s) = ℱ t := by
      rw [shiftFiltration_of_nonneg ℱ s (sub_nonneg.2 hst), add_sub_cancel]
    have hG := h (t - s)
    rw [hF] at hG
    letI : MeasurableSpace Ω := ℱ t
    have hφ : Measurable fun p : Ω × ℝ × E => ((p.1, p.2.1 - s, p.2.2) : Ω × ℝ × E) := by
      fun_prop
    convert hG.comp_measurable hφ using 1
    funext p
    simp only [Function.comp_apply, Set.indicator, Set.mem_Iic, sub_le_sub_iff_right]

end Progressive

section Predictable

variable {ℱ : Filtration ℝ mΩ} {s : ℝ}

/-- Moving the time forward by `s ≥ 0` is measurable from the predictable σ-algebra of the
restarted filtration to the predictable σ-algebra, on the positive times. -/
theorem measurableSet_predictable_restart (hs : 0 ≤ s) {S : Set (ℝ × Ω)}
    (hS : MeasurableSet[predictableSigma ℱ] S) :
    MeasurableSet[predictableSigma (shiftFiltration ℱ s)]
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ ∩ (fun p : ℝ × Ω => (s + p.1, p.2)) ⁻¹' S) := by
  letI : MeasurableSpace (ℝ × Ω) := predictableSigma (shiftFiltration ℱ s)
  have hpos : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set Ω)) :=
    measurableSet_predictableSigma_Ioi_prod (@MeasurableSet.univ Ω _)
  induction S, hS using MeasurableSpace.generateFrom_induction with
  | hC S hS _ =>
    rcases hS with ⟨A, hA, rfl⟩ | ⟨r, A, hA, rfl⟩
    · have he : Set.Ioi (0 : ℝ) ×ˢ Set.univ
          ∩ (fun p : ℝ × Ω => (s + p.1, p.2)) ⁻¹' (Set.Iic (0 : ℝ) ×ˢ A) = ∅ := by
        ext p
        simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioi, Set.mem_preimage, Set.mem_Iic,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨h1, -⟩, h2, -⟩
        linarith
      rw [he]
      exact MeasurableSet.empty
    · have he : Set.Ioi (0 : ℝ) ×ˢ Set.univ
          ∩ (fun p : ℝ × Ω => (s + p.1, p.2)) ⁻¹' (Set.Ioi r ×ˢ A)
          = Set.Ioi (max (r - s) 0) ×ˢ A := by
        ext p
        simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioi, Set.mem_preimage, Set.mem_univ,
          and_true, max_lt_iff, sub_lt_iff_lt_add']
        tauto
      rw [he]
      refine measurableSet_predictableSigma_Ioi_prod ?_
      rw [shiftFiltration_apply]
      refine ℱ.mono ?_ _ hA
      have := le_max_left (r - s) 0
      have h2 := le_max_left (max (r - s) 0) 0
      linarith
  | empty => simp
  | compl S _ ih =>
    have he : Set.Ioi (0 : ℝ) ×ˢ Set.univ ∩ (fun p : ℝ × Ω => (s + p.1, p.2)) ⁻¹' Sᶜ
        = Set.Ioi (0 : ℝ) ×ˢ Set.univ
          \ (Set.Ioi (0 : ℝ) ×ˢ Set.univ ∩ (fun p : ℝ × Ω => (s + p.1, p.2)) ⁻¹' S) := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_sdiff]
      tauto
    rw [he]
    exact hpos.diff ih
  | iUnion f _ ih =>
    rw [Set.preimage_iUnion, Set.inter_iUnion]
    exact MeasurableSet.iUnion ih

/-- A real predictable process, read from the time `s ≥ 0` on and set to zero at the nonpositive
times, is predictable for the filtration restarted at `s`. -/
theorem Predictable.restart {H : Ω → ℝ → ℝ} (h : Predictable ℱ H) (hs : 0 ≤ s) :
    Predictable (shiftFiltration ℱ s)
      fun ω => (Set.Ioi (0 : ℝ)).indicator fun r => H ω (s + r) := by
  letI : MeasurableSpace (ℝ × Ω) := predictableSigma (shiftFiltration ℱ s)
  refine Measurable.stronglyMeasurable ?_
  have hpos : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set Ω)) :=
    measurableSet_predictableSigma_Ioi_prod (@MeasurableSet.univ Ω _)
  intro B hB
  have hpre : (fun p : ℝ × Ω => (Set.Ioi (0 : ℝ)).indicator (fun r => H p.2 (s + r)) p.1) ⁻¹' B
      = (Set.Ioi (0 : ℝ) ×ˢ Set.univ ∩ (fun p : ℝ × Ω => (s + p.1, p.2)) ⁻¹'
          ((fun p : ℝ × Ω => H p.2 p.1) ⁻¹' B))
        ∪ ((Set.Ioi (0 : ℝ) ×ˢ Set.univ)ᶜ ∩ {_p | (0 : ℝ) ∈ B}) := by
    ext p
    by_cases hp : 0 < p.1 <;> simp [Set.indicator, hp]
  rw [hpre]
  exact (measurableSet_predictable_restart hs (h.measurable hB)).union
    (hpos.compl.inter (MeasurableSet.const _))

variable {E : Type*} [MeasurableSpace E] {ν : Measure E}

/-- The marked predictable σ-algebra is carried to that of the restarted filtration by moving the
time forward by `s`, on the positive times. -/
theorem measurable_markedPredictable_restart :
    @Measurable (Ω × ℝ × E) (Ω × ℝ × E) (markedPredictableSigma (shiftFiltration ℱ s) ν)
      (markedPredictableSigma ℱ ν) fun p => (p.1, if 0 < p.2.1 then s + p.2.1 else 0, p.2.2) := by
  refine @measurable_generateFrom _ _ (markedPredictableSigma (shiftFiltration ℱ s) ν) _ _ ?_
  rintro _ ⟨r, q, F, B, hr, hF, hB, hBν, rfl⟩
  have he : (fun p : Ω × ℝ × E => (p.1, if 0 < p.2.1 then s + p.2.1 else 0, p.2.2)) ⁻¹'
      (F ×ˢ (Set.Ioc r q ×ˢ B)) = F ×ˢ (Set.Ioc (max (r - s) 0) (q - s) ×ˢ B) := by
    ext p
    by_cases hp : 0 < p.2.1
    · simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioc, max_lt_iff,
        sub_lt_iff_lt_add', le_sub_iff_add_le', hp, and_true, if_true]
    · simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioc, max_lt_iff, hp,
        and_false, false_and, not_lt.2 hr, if_false]
  rw [he]
  refine MeasurableSpace.measurableSet_generateFrom
    ⟨max (r - s) 0, q - s, F, B, le_max_right _ _, ?_, hB, hBν, rfl⟩
  rw [shiftFiltration_apply]
  refine ℱ.mono ?_ _ hF
  have := le_max_left (r - s) 0
  have h2 := le_max_left (max (r - s) 0) 0
  linarith

/-- A marked predictable process that vanishes at time `0`, read from the time `s` on and set
to zero at the nonpositive times, is marked predictable for the filtration restarted at `s`. -/
theorem MarkedPredictable.restart {φ : Ω → ℝ → E → ℝ} (h : MarkedPredictable ℱ ν φ)
    (h0 : ∀ ω e, φ ω 0 e = 0) :
    MarkedPredictable (shiftFiltration ℱ s) ν
      fun ω r e => (Set.Ioi (0 : ℝ)).indicator (fun r => φ ω (s + r) e) r := by
  have hc := @Measurable.comp _ _ _ (markedPredictableSigma (shiftFiltration ℱ s) ν)
    (markedPredictableSigma ℱ ν) _ _ _ h (measurable_markedPredictable_restart (ν := ν))
  unfold MarkedPredictable
  convert hc using 1
  funext p
  by_cases hp : 0 < p.2.1 <;> simp [Set.indicator, hp, h0]

end Predictable

end LevyStochCalc.Probability
