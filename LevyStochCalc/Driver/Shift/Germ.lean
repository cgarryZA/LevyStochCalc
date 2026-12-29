/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Driver.Shift.Basic
import LevyStochCalc.Probability.TrivialSigma

/-!
# Restarting a Lévy driver whose filtration carries an independent initial σ-algebra

Let `𝒢₀` be a σ-algebra independent of a Lévy driver `D`, and let
`D.initialFiltration h𝒢₀` be `t ↦ ℱ^D t ⊔ 𝒢₀`, with right-continuous augmentation
`D.initialAug h𝒢₀`. The driver restarted at `s ≥ 0` is independent of the augmented germ field at
`s`; the germ field at `s` adds only null sets to `ℱ^D s ⊔ 𝒢₀`, and at time `0` only null sets to
`𝒢₀`. Consequently the filtration `D.initialAug h𝒢₀` restarted at `s` is the filtration
`(D.shift s).initialAug` whose initial σ-algebra is the past up to `s`.

## Main definitions

* `LevyStochCalc.Driver.LevyDriver.initialFiltration`, `LevyStochCalc.Driver.LevyDriver.initialAug`.

## Main statements

* `LevyStochCalc.Driver.LevyDriver.indep_initialAug_iSup_shift`: independence of the restarted
  driver from the augmented past.
* `LevyStochCalc.Driver.LevyDriver.initialFiltration_rightCont_le_aug`: the germ field at `s`.
* `LevyStochCalc.Driver.LevyDriver.initialAug_zero`: the germ field at `0` is `𝒢₀` up to null
  sets.
* `LevyStochCalc.Driver.LevyDriver.shiftFiltration_initialAug`: the restarted filtration.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology symmDiff

namespace LevyStochCalc.Probability

variable {Ω : Type*} {m m' mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A function almost everywhere equal to one measurable for `m` generates a σ-algebra contained
in the augmentation of `m`. -/
theorem comap_le_aug_of_ae_eq {β : Type*} [MeasurableSpace β]
    {f g : Ω → β} (hf : Measurable f) (hg : Measurable[m] g) (h : f =ᵐ[P] g) :
    MeasurableSpace.comap f inferInstance ≤ aug m mΩ P := by
  rintro _ ⟨B, hB, rfl⟩
  exact ⟨hf hB, g ⁻¹' B, hg hB, measure_symmDiff_eq_zero_iff.2 (h.preimage B)⟩

/-- A σ-algebra with only events of probability `0` and `1` lies in every augmentation by the null
sets. -/
theorem IsTrivialSigma.le_aug [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    (h : IsTrivialSigma P m) : m ≤ aug m' mΩ P := by
  intro A hA
  rcases h A hA with h0 | h1
  · exact measurableSet_aug_of_null (hm A hA) h0
  · refine ⟨hm A hA, Set.univ, MeasurableSet.univ, ?_⟩
    rw [show A ∆ Set.univ = Aᶜ by rw [← Set.top_eq_univ, symmDiff_top]]
    exact (prob_compl_eq_zero_iff (hm A hA)).2 h1

end LevyStochCalc.Probability

namespace LevyStochCalc.Driver

universe u v w

variable {Ω : Type u} {𝒢 𝒢₀ : MeasurableSpace Ω} [MeasurableSpace Ω]
  {E : Type v} [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : Measure E} [SigmaFinite ν] {d : ℕ}

namespace LevyDriver

open LevyStochCalc.Probability

variable (D : LevyDriver.{u, v, w} P d ν)

/-- A σ-algebra containing those of the drivers restarted at the times `s + 1/(n+1)` contains, up
to null sets, that of the driver restarted at `s`. -/
theorem iSup_filtration_shift_le_aug {s : ℝ} (hs : 0 ≤ s) (h𝒢m : 𝒢 ≤ ‹MeasurableSpace Ω›)
    (hle : ∀ (n : ℕ) (t : ℝ), (D.shift (s + 1 / ((n : ℝ) + 1))
      (add_nonneg hs Nat.one_div_pos_of_nat.le)).filtration t ≤ 𝒢) :
    ⨆ t, (D.shift s hs).filtration t ≤ aug 𝒢 ‹MeasurableSpace Ω› P := by
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hδ
  have hδ0 : ∀ n, 0 < δ n := fun n => Nat.one_div_pos_of_nat
  have hδ1 : ∀ n, 0 ≤ s + δ n := fun n => add_nonneg hs (hδ0 n).le
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine iSup_le fun t => ?_
  rw [filtration_apply, (D.shift s hs).W.naturalFiltration_apply]
  refine sup_le (iSup_le fun j => ?_) ?_
  · rw [brownianNaturalFiltration_apply]
    refine iSup₂_le fun u _ => ?_
    have hg : ∀ n, StronglyMeasurable[𝒢] fun ω =>
        ((D.shift (s + δ n) (hδ1 n)).W.W j).W (max u 0) ω := fun n =>
      ((((D.shift (s + δ n) (hδ1 n)).isBrownianFiltration j).measurable (max u 0)).mono
        (hle n _) le_rfl).stronglyMeasurable
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => ((D.shift (s + δ n) (hδ1 n)).W.W j).W (max u 0) ω)
        atTop (𝓝 (((D.shift s hs).W.W j).W u ω)) := by
      filter_upwards [(D.W.W j).continuous_paths] with ω hω
      have h1 : Tendsto (fun n => s + δ n) atTop (𝓝 s) := by
        simpa using hδlim.const_add s
      have h2 : Tendsto (fun n => s + δ n + max (max u 0) 0) atTop (𝓝 (s + max u 0)) := by
        have := h1.add_const (max (max u 0) 0)
        rwa [max_eq_left (le_max_right u 0)] at this ⊢
      exact ((hω.tendsto _).comp h2).sub ((hω.tendsto _).comp h1)
    obtain ⟨g, hgm, hgae⟩ := aestronglyMeasurable_of_tendsto_ae_sub hg hlim
    exact comap_le_aug_of_ae_eq (((D.shift s hs).W.W j).measurable_eval u) hgm.measurable hgae
  · refine le_trans ?_ (le_aug h𝒢m)
    rw [poissonNaturalFiltration_apply]
    refine iSup₂_le fun B hB => ?_
    have hBm := hB.2
    have hmono : Monotone fun n : ℕ => Poisson.shiftRegion s B ∩ Set.Ioi (s + δ n) ×ˢ Set.univ :=
      fun a b hab => Set.inter_subset_inter_right _ (Set.prod_mono_left (Set.Ioi_subset_Ioi
        (add_le_add_right (Nat.one_div_le_one_div hab) s)))
    have hU : ⋃ n : ℕ, Poisson.shiftRegion s B ∩ Set.Ioi (s + δ n) ×ˢ Set.univ
        = Poisson.shiftRegion s B := by
      refine subset_antisymm (Set.iUnion_subset fun n => Set.inter_subset_left) fun p hp => ?_
      have hps : 0 < p.1 - s := sub_pos.2 hp.2.1
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hps
      exact Set.mem_iUnion.2 ⟨n, hp, Set.mem_Ioi.2 (by simp only [hδ]; linarith), trivial⟩
    have hcount : (fun ω => (D.shift s hs).N.N ω B) = fun ω =>
        ⨆ n : ℕ, D.N.N ω (Poisson.shiftRegion s B ∩ Set.Ioi (s + δ n) ×ˢ Set.univ) := by
      funext ω
      rw [shift_N, D.N.shift_apply hs hBm, ← hmono.measure_iUnion, hU]
    refine Measurable.comap_le ?_
    rw [hcount]
    refine Measurable.iSup fun n => ?_
    set B' := (fun p : ℝ × E => (p.1 + δ n, p.2)) ⁻¹' B with hB'
    have hB'm : MeasurableSet B' :=
      (by fun_prop : Measurable fun p : ℝ × E => ((p.1 + δ n, p.2) : ℝ × E)) hBm
    have hreg : Poisson.shiftRegion s B ∩ Set.Ioi (s + δ n) ×ˢ Set.univ
        = Poisson.shiftRegion (s + δ n) B' := by
      ext p
      have he : p.1 - (s + δ n) + δ n = p.1 - s := by ring
      simp only [Poisson.shiftRegion, hB', Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod,
        Set.mem_Ioi, Set.mem_univ, and_true, he]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by linarith [h.2, hδ0 n]⟩, h.2⟩⟩
    have h1 : (fun ω => D.N.N ω (Poisson.shiftRegion s B ∩ Set.Ioi (s + δ n) ×ˢ Set.univ))
        = fun ω => (D.shift (s + δ n) (hδ1 n)).N.N ω B' := by
      funext ω
      rw [hreg, shift_N, D.N.shift_apply (hδ1 n) hB'm]
    rw [h1]
    have hsub : B' ⊆ Set.Iic (t - δ n) ×ˢ Set.univ := fun p hp =>
      ⟨Set.mem_Iic.2 (le_sub_iff_add_le.2 (Set.mem_Iic.1 (hB.1 hp).1)), trivial⟩
    exact ((D.shift (s + δ n) (hδ1 n)).isPoissonFiltration.measurable hsub hB'm).mono
      (hle n _) le_rfl

section Initial

variable (h𝒢₀ : 𝒢₀ ≤ ‹MeasurableSpace Ω›)

/-- The joint filtration of the driver enlarged by an initial σ-algebra `𝒢₀`. -/
noncomputable abbrev initialFiltration : Filtration ℝ ‹MeasurableSpace Ω› :=
  D.filtration ⊔ Filtration.const ℝ 𝒢₀ h𝒢₀

/-- The right-continuous augmentation, constant on the nonpositive times, of the joint filtration
enlarged by `𝒢₀`. -/
noncomputable abbrev initialAug : Filtration ℝ ‹MeasurableSpace Ω› :=
  Brownian.augFiltration (D.initialFiltration h𝒢₀).rightCont P

theorem initialFiltration_apply (t : ℝ) :
    D.initialFiltration h𝒢₀ t = D.filtration t ⊔ 𝒢₀ := by
  rw [initialFiltration, Filtration.coeFn_sup, Pi.sup_apply]
  rfl

theorem initialAug_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    D.initialAug h𝒢₀ t
      = aug ((D.initialFiltration h𝒢₀).rightCont t) ‹MeasurableSpace Ω› P := by
  change aug ((D.initialFiltration h𝒢₀).rightCont (max t 0)) ‹MeasurableSpace Ω› P = _
  rw [max_eq_left ht]

theorem initialFiltration_le_initialAug (t : ℝ) :
    D.initialFiltration h𝒢₀ t ≤ D.initialAug h𝒢₀ t :=
  ((D.initialFiltration h𝒢₀).le_rightCont t).trans (Brownian.le_augFiltration _ P t)

variable {D h𝒢₀}

/-- **The restarted driver is independent of the germ field at `s` of the joint filtration
enlarged by an independent initial σ-algebra.** -/
theorem indep_initialFiltration_rightCont_iSup_shift
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {s : ℝ} (hs : 0 ≤ s) :
    Indep ((D.initialFiltration h𝒢₀).rightCont s) (⨆ t, (D.shift s hs).filtration t) P := by
  have hstep : ∀ {r : ℝ} (hr : 0 ≤ r),
      Indep (D.initialFiltration h𝒢₀ r) (⨆ t, (D.shift r hr).filtration t) P := by
    intro r hr
    rw [initialFiltration_apply]
    refine indep_sup_left_of_indep (D.filtration.le r) h𝒢₀
      (iSup_le fun t => (D.shift r hr).filtration.le t) (D.indep_filtration_iSup_shift hr) ?_
    rwa [← D.iSup_filtration_eq_sup_shift hr]
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => Nat.one_div_pos_of_nat
  have hanti : ∀ {r r' : ℝ} (hr : 0 ≤ r) (h : r ≤ r'),
      ⨆ t, (D.shift r' (hr.trans h)).filtration t ≤ ⨆ t, (D.shift r hr).filtration t := by
    intro r r' hr h
    have he : D.shift r' (hr.trans h) = (D.shift r hr).shift (r' - r) (sub_nonneg.2 h) := by
      rw [D.shift_shift hr (sub_nonneg.2 h)]
      congr 1
      ring
    rw [he, (D.shift r hr).iSup_filtration_eq_sup_shift (sub_nonneg.2 h)]
    exact le_sup_right
  have hlim : Indep (⨆ n : ℕ, ⨆ t, (D.shift (s + 1 / ((n : ℝ) + 1))
      (add_nonneg hs Nat.one_div_pos_of_nat.le)).filtration t)
      ((D.initialFiltration h𝒢₀).rightCont s) P := by
    refine indep_iSup_of_directed_le (fun n => ?_)
      (fun n => iSup_le fun t => (D.shift _ _).filtration.le t)
      ((D.initialFiltration h𝒢₀).rightCont.le s) (directed_of_isDirected_le fun a b hab => ?_)
    · refine indep_of_indep_of_le_right (hstep _).symm ?_
      rw [Filtration.rightCont_eq]
      exact iInf₂_le _ (lt_add_of_pos_right s (hpos n))
    · exact hanti _ (add_le_add_right (Nat.one_div_le_one_div hab) s)
  exact (indep_of_indep_of_le_left (indep_aug P hlim)
    (D.iSup_filtration_shift_le_aug hs
      (iSup₂_le fun n t => (D.shift _ _).filtration.le t) fun n t =>
        le_iSup₂ (f := fun (n : ℕ) (t : ℝ) => (D.shift (s + 1 / ((n : ℝ) + 1))
          (add_nonneg hs Nat.one_div_pos_of_nat.le)).filtration t) n t)).symm

/-- **The restarted driver is independent of the augmented past at `s`.** -/
theorem indep_initialAug_iSup_shift
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {s : ℝ} (hs : 0 ≤ s) :
    Indep (D.initialAug h𝒢₀ s) (⨆ t, (D.shift s hs).filtration t) P := by
  rw [initialAug_of_nonneg D h𝒢₀ hs]
  exact indep_aug P (indep_initialFiltration_rightCont_iSup_shift hind₀ hs)

/-- **The germ field at `s ≥ 0` adds only null sets.** -/
theorem initialFiltration_rightCont_le_aug
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {s : ℝ} (hs : 0 ≤ s) :
    (D.initialFiltration h𝒢₀).rightCont s
      ≤ aug (D.filtration s ⊔ 𝒢₀) ‹MeasurableSpace Ω› P := by
  refine le_aug_of_indep_of_le_sup (sup_le (D.filtration.le s) h𝒢₀)
    (iSup_le fun t => (D.shift s hs).filtration.le t) ?_ ?_
    (indep_initialFiltration_rightCont_iSup_shift hind₀ hs)
  · rw [← D.initialFiltration_apply h𝒢₀]
    exact (D.initialFiltration h𝒢₀).le_rightCont s
  · have h1 : (D.initialFiltration h𝒢₀).rightCont s ≤ D.initialFiltration h𝒢₀ (s + 1) := by
      rw [Filtration.rightCont_eq]
      exact iInf₂_le (s + 1) (by linarith)
    refine h1.trans ?_
    rw [initialFiltration_apply]
    refine sup_le ((D.filtration_le_sup_shift hs zero_le_one).trans
      (sup_le_sup le_sup_left ?_)) (le_sup_right.trans le_sup_left)
    exact le_iSup (fun t => (D.shift s hs).filtration t) 1

/-- The augmented filtration at `s ≥ 0` is the augmentation of `ℱ^D s ⊔ 𝒢₀`. -/
theorem initialAug_eq_aug (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {s : ℝ} (hs : 0 ≤ s) :
    D.initialAug h𝒢₀ s = aug (D.filtration s ⊔ 𝒢₀) ‹MeasurableSpace Ω› P := by
  rw [initialAug_of_nonneg D h𝒢₀ hs]
  refine le_antisymm (aug_le_of_le_aug (initialFiltration_rightCont_le_aug hind₀ hs))
    (aug_mono ?_)
  rw [← D.initialFiltration_apply h𝒢₀]
  exact (D.initialFiltration h𝒢₀).le_rightCont s

/-- **At a nonpositive time the augmented filtration is the initial σ-algebra up to null
sets.** -/
theorem initialAug_zero (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {t : ℝ} (ht : t ≤ 0) :
    D.initialAug h𝒢₀ t = aug 𝒢₀ ‹MeasurableSpace Ω› P := by
  rw [Brownian.augFiltration_of_nonpos _ _ ht, initialAug_eq_aug hind₀ le_rfl]
  refine le_antisymm (aug_le_of_le_aug (sup_le ?_ (le_aug h𝒢₀))) (aug_mono le_sup_right)
  exact (D.filtration.le_rightCont 0).trans
    (D.isTrivialSigma_rightCont_zero.le_aug (D.filtration.rightCont.le 0))

/-- A function strongly measurable for the augmented filtration at a nonpositive time is almost
everywhere equal to one strongly measurable for the initial σ-algebra. -/
theorem aestronglyMeasurable_initial {F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {t : ℝ} (ht : t ≤ 0) {f : Ω → F}
    (hf : StronglyMeasurable[D.initialAug h𝒢₀ t] f) : AEStronglyMeasurable[𝒢₀] f P := by
  rw [initialAug_zero hind₀ ht] at hf
  exact aestronglyMeasurable_of_stronglyMeasurable_aug hf

/-- **Restarting the augmented filtration.** The augmented joint filtration with initial σ-algebra
`𝒢₀`, restarted at `s ≥ 0`, is the augmented joint filtration of the restarted driver whose initial
σ-algebra is the past up to `s`. -/
theorem shiftFiltration_initialAug (hind₀ : Indep 𝒢₀ (⨆ t, D.filtration t) P) {s : ℝ}
    (hs : 0 ≤ s) :
    shiftFiltration (D.initialAug h𝒢₀) s
      = (D.shift s hs).initialAug ((D.initialAug h𝒢₀).le s) := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → D.initialAug h𝒢₀ (s + t)
      = (D.shift s hs).initialAug ((D.initialAug h𝒢₀).le s) t := by
    intro t ht
    rw [initialAug_eq_aug hind₀ (add_nonneg hs ht),
      initialAug_eq_aug (indep_initialAug_iSup_shift hind₀ hs) ht,
      D.filtration_add_eq_sup_shift hs ht]
    refine le_antisymm (aug_mono (sup_le (sup_le ?_ le_sup_left) ?_)) (aug_le_of_le_aug
      (sup_le ((le_sup_of_le_left le_sup_right).trans (le_aug ?_)) ?_))
    · refine le_sup_of_le_right (le_trans ?_ (D.initialFiltration_le_initialAug h𝒢₀ s))
      rw [initialFiltration_apply]
      exact le_sup_left
    · refine le_sup_of_le_right (le_trans ?_ (D.initialFiltration_le_initialAug h𝒢₀ s))
      rw [initialFiltration_apply]
      exact le_sup_right
    · exact sup_le (sup_le (D.filtration.le s) ((D.shift s hs).filtration.le t)) h𝒢₀
    · rw [initialAug_eq_aug hind₀ hs]
      exact aug_mono (sup_le_sup_right le_sup_left _)
  ext1
  funext t
  rw [shiftFiltration_apply, hnonneg _ (le_max_right t 0)]
  change aug _ _ _ = aug _ _ _
  rw [max_eq_left (le_max_right t 0)]

end Initial

end LevyDriver

end LevyStochCalc.Driver
