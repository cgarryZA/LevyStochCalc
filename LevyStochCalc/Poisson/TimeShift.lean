/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Poisson.Filtered
import LevyStochCalc.Probability.ShiftFiltration

/-!
# A Poisson random measure restarted at a deterministic time

For a Poisson random measure `N` on `[0, ∞) × E` and a time `s ≥ 0`, the atoms of `N` after `s`,
with their times measured from `s`, form a Poisson random measure of the same intensity: it counts
on `B` what `N` counts on `{(t, e) : s < t, (t − s, e) ∈ B}`. If `N` is a Poisson random measure
for `ℱ` then the restarted measure is one for the filtration `t ↦ ℱ (s + t⁺)`.

## Main definitions

* `LevyStochCalc.Poisson.shiftRegion`: the region `{(t, e) : s < t, (t − s, e) ∈ B}`.
* `LevyStochCalc.Poisson.PoissonRandomMeasure.shift`: the restarted Poisson random measure.

## Main statements

* `LevyStochCalc.Poisson.referenceIntensity_shiftRegion`: the shift preserves the intensity.
* `LevyStochCalc.Poisson.IsPoissonFiltration.shift`: the restarted measure is a Poisson random
  measure for the restarted filtration.
* `LevyStochCalc.Poisson.PoissonRandomMeasure.shift_compensated_Ioc`: compensated masses of the
  restarted measure on a strip.
* `LevyStochCalc.Poisson.PoissonRandomMeasure.shift_shift`: restarting twice is restarting once.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace LevyStochCalc.Poisson

universe u v w

variable {E : Type v}

/-- The region `{(t, e) : s < t, (t − s, e) ∈ B}`. -/
def shiftRegion (s : ℝ) (B : Set (ℝ × E)) : Set (ℝ × E) :=
  (fun p : ℝ × E => (p.1 - s, p.2)) ⁻¹' B ∩ Set.Ioi s ×ˢ Set.univ

/-- A strip after time `0` is moved to the strip `s` later. -/
theorem shiftRegion_Ioc_prod (s : ℝ) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (A : Set E) :
    shiftRegion s (Set.Ioc a b ×ˢ A) = Set.Ioc (s + a) (s + b) ×ˢ A := by
  ext p
  simp only [shiftRegion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_Ioc,
    Set.mem_Ioi, Set.mem_univ, and_true]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨⟨by linarith, by linarith⟩, h3⟩, by linarith⟩

theorem shiftRegion_subset_Iic {s t : ℝ} {B : Set (ℝ × E)} (hB : B ⊆ Set.Iic t ×ˢ Set.univ) :
    shiftRegion s B ⊆ Set.Iic (s + t) ×ˢ Set.univ := fun p hp =>
  ⟨by have := Set.mem_Iic.1 (hB hp.1).1; exact Set.mem_Iic.2 (by linarith), trivial⟩

theorem shiftRegion_subset_Ioi {s r : ℝ} {B : Set (ℝ × E)} (hB : B ⊆ Set.Ioi r ×ˢ Set.univ) :
    shiftRegion s B ⊆ Set.Ioi (s + r) ×ˢ Set.univ := fun p hp =>
  ⟨by have := Set.mem_Ioi.1 (hB hp.1).1; exact Set.mem_Ioi.2 (by linarith), trivial⟩

variable [MeasurableSpace E]

theorem measurable_shiftMap (s : ℝ) : Measurable fun p : ℝ × E => ((p.1 - s, p.2) : ℝ × E) := by
  fun_prop

theorem measurableSet_shiftRegion (s : ℝ) {B : Set (ℝ × E)} (hB : MeasurableSet B) :
    MeasurableSet (shiftRegion s B) :=
  (measurable_shiftMap s hB).inter (measurableSet_Ioi.prod MeasurableSet.univ)

/-- **The shift preserves the intensity.** -/
theorem referenceIntensity_shiftRegion (ν : Measure E) [SigmaFinite ν] {s : ℝ} (hs : 0 ≤ s)
    {B : Set (ℝ × E)} (hB : MeasurableSet B) :
    referenceIntensity ν (shiftRegion s B) = referenceIntensity ν B := by
  have hmp : MeasurePreserving (fun t : ℝ => t - s) (volume.restrict (Set.Ioi s))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have h := (measurePreserving_sub_right (volume : Measure ℝ) s).restrict_preimage
      (measurableSet_Ioi (a := (0 : ℝ)))
    have he : (fun t : ℝ => t - s) ⁻¹' Set.Ioi 0 = Set.Ioi s := by
      ext t; simp
    rwa [he] at h
  have hprod := hmp.prod (MeasurePreserving.id ν)
  have hIci : volume.restrict (Set.Ici (0 : ℝ)) = volume.restrict (Set.Ioi (0 : ℝ)) :=
    (restrict_Ioi_eq_restrict_Ici).symm
  have h1 : (volume.restrict (Set.Ici (0 : ℝ))).restrict (Set.Ioi s)
      = volume.restrict (Set.Ioi s) := by
    rw [Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_eq_self_of_subset_left
        (show Set.Ioi s ⊆ Set.Ici 0 from fun t ht => hs.trans (Set.mem_Ioi.1 ht).le)]
  have h2 : (referenceIntensity ν).restrict (Set.Ioi s ×ˢ Set.univ)
      = (volume.restrict (Set.Ioi s)).prod ν := by
    rw [referenceIntensity, ← Measure.prod_restrict, Measure.restrict_univ, h1]
  rw [shiftRegion, ← Measure.restrict_apply (measurable_shiftMap s hB), h2, referenceIntensity,
    hIci]
  exact hprod.measure_preimage hB.nullMeasurableSet

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : Measure E} [SigmaFinite ν]

/-- The Poisson random measure of the atoms of `N` after the time `s ≥ 0`, with their times
measured from `s`. -/
noncomputable def PoissonRandomMeasure.shift (N : PoissonRandomMeasure.{u, v, w} P ν) (s : ℝ)
    (hs : 0 ≤ s) : PoissonRandomMeasure.{u, v, w} P ν :=
  have key : ∀ (ω : Ω) {B : Set (ℝ × E)}, MeasurableSet B →
      (((N.N ω).restrict (Set.Ioi s ×ˢ Set.univ)).map fun p : ℝ × E => (p.1 - s, p.2)) B
        = N.N ω (shiftRegion s B) := fun ω B hB => by
    rw [Measure.map_apply (measurable_shiftMap s) hB,
      Measure.restrict_apply (measurable_shiftMap s hB)]
    rfl
  { N := fun ω => ((N.N ω).restrict (Set.Ioi s ×ˢ Set.univ)).map fun p => (p.1 - s, p.2)
    measurable_eval := fun hB => by
      simp only [key _ hB]
      exact N.measurable_eval (measurableSet_shiftRegion s hB)
    integer_valued := fun hB hfin => by
      simp only [key _ hB]
      exact N.integer_valued (measurableSet_shiftRegion s hB)
        (by rwa [referenceIntensity_shiftRegion ν hs hB])
    infinite_at_infinite_intensity := fun hB hinf => by
      simp only [key _ hB]
      exact N.infinite_at_infinite_intensity (measurableSet_shiftRegion s hB)
        (by rwa [referenceIntensity_shiftRegion ν hs hB])
    poisson_law := fun hB hfin => by
      simp only [key _ hB]
      rw [N.poisson_law (measurableSet_shiftRegion s hB)
        (by rwa [referenceIntensity_shiftRegion ν hs hB]), referenceIntensity_shiftRegion ν hs hB]
    independent_disjoint := fun B hB hd => by
      simp only [key _ (hB _)]
      exact N.independent_disjoint (fun i => shiftRegion s (B i))
        (fun i => measurableSet_shiftRegion s (hB i))
        fun i j hij => ((hd hij).preimage _).mono Set.inter_subset_left Set.inter_subset_left
    joint_past_future_independent := by
      intro a b ha hab A hA hAν
      simp only [key _ (measurableSet_Ioc.prod hA), shiftRegion_Ioc_prod s ha]
      refine indep_of_indep_of_le_left (N.joint_past_future_independent (add_nonneg hs ha)
        (add_lt_add_right hab s) hA hAν) (iSup₂_le fun B hB => ?_)
      simp only [key _ hB.2]
      exact le_iSup₂_of_le (shiftRegion s B)
        ⟨shiftRegion_subset_Iic hB.1, measurableSet_shiftRegion s hB.2⟩ le_rfl }

/-- The restarted measure counts on `B` what the original counts on the shifted region. -/
theorem PoissonRandomMeasure.shift_apply (N : PoissonRandomMeasure.{u, v, w} P ν) {s : ℝ}
    (hs : 0 ≤ s) {B : Set (ℝ × E)} (hB : MeasurableSet B) (ω : Ω) :
    (N.shift s hs).N ω B = N.N ω (shiftRegion s B) := by
  change (((N.N ω).restrict (Set.Ioi s ×ˢ Set.univ)).map fun p : ℝ × E => (p.1 - s, p.2)) B = _
  rw [Measure.map_apply (measurable_shiftMap s) hB,
    Measure.restrict_apply (measurable_shiftMap s hB)]
  rfl

theorem PoissonRandomMeasure.shift_compensated (N : PoissonRandomMeasure.{u, v, w} P ν) {s : ℝ}
    (hs : 0 ≤ s) {B : Set (ℝ × E)} (hB : MeasurableSet B) (ω : Ω) :
    (N.shift s hs).compensated B ω = N.compensated (shiftRegion s B) ω := by
  rw [compensated, compensated, N.shift_apply hs hB, referenceIntensity_shiftRegion ν hs hB]

/-- The compensated mass the restarted measure gives to a strip after time `0` is the compensated
mass of the strip `s` later. -/
theorem PoissonRandomMeasure.shift_compensated_Ioc (N : PoissonRandomMeasure.{u, v, w} P ν)
    {s : ℝ} (hs : 0 ≤ s) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {A : Set E} (hA : MeasurableSet A) (ω : Ω) :
    (N.shift s hs).compensated (Set.Ioc a b ×ˢ A) ω
      = N.compensated (Set.Ioc (s + a) (s + b) ×ˢ A) ω := by
  rw [N.shift_compensated hs (measurableSet_Ioc.prod hA), shiftRegion_Ioc_prod s ha]

theorem PoissonRandomMeasure.ext_measure {N N' : PoissonRandomMeasure.{u, v, w} P ν}
    (h : N.N = N'.N) : N = N' := by
  cases N
  cases N'
  subst h
  rfl

/-- Restarting at `s` and then at `r` is restarting at `s + r`. -/
theorem PoissonRandomMeasure.shift_shift (N : PoissonRandomMeasure.{u, v, w} P ν) {s r : ℝ}
    (hs : 0 ≤ s) (hr : 0 ≤ r) :
    (N.shift s hs).shift r hr = N.shift (s + r) (add_nonneg hs hr) := by
  refine ext_measure (funext fun ω => Measure.ext fun B hB => ?_)
  rw [shift_apply _ hr hB, shift_apply _ hs (measurableSet_shiftRegion r hB), shift_apply _ _ hB]
  congr 1
  ext p
  simp only [shiftRegion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_Ioi,
    Set.mem_univ, and_true, sub_sub]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, by linarith⟩, by linarith⟩

/-- A Poisson random measure for `ℱ`, restarted at `s`, is a Poisson random measure for `ℱ`
restarted at `s`. -/
theorem IsPoissonFiltration.shift {N : PoissonRandomMeasure.{u, v, w} P ν}
    {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} (h : IsPoissonFiltration N ℱ) {s : ℝ} (hs : 0 ≤ s) :
    IsPoissonFiltration (N.shift s hs) (Probability.shiftFiltration ℱ s) where
  measurable t B hB hBm := by
    simp only [N.shift_apply hs hBm]
    refine h.measurable (shiftRegion_subset_Iic (hB.trans ?_)) (measurableSet_shiftRegion s hBm)
    exact Set.prod_mono_left (Set.Iic_subset_Iic.2 (le_max_left t 0))
  indep_future r hr := by
    rw [Probability.shiftFiltration_of_nonneg ℱ s hr]
    refine indep_of_indep_of_le_right (h.indep_future (add_nonneg hs hr))
      (iSup₂_le fun B hB => ?_)
    simp only [N.shift_apply hs hB.2]
    exact le_iSup₂_of_le (shiftRegion s B)
      ⟨shiftRegion_subset_Ioi hB.1, measurableSet_shiftRegion s hB.2⟩ le_rfl

end LevyStochCalc.Poisson
