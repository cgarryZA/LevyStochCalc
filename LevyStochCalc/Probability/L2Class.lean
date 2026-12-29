/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# The class of a function in `L²(ν)`

For a real function `u` on a measure space `(E, ν)`, `l2Class ν u ∈ L²(ν)` is the class of `u`
when `u` is square integrable, and `0` otherwise.

For a family `u(x, ·)` jointly measurable in `(x, e)`, the map `x ↦ l2Class ν (u x)` is strongly
measurable when `ν` is σ-finite and the σ-algebra of `E` is countably generated. Indeed `L²(ν)`
is then separable, and a map into a separable metric space is measurable as soon as its distance
to every point is, which here is Tonelli's theorem.

## Main definitions

* `l2Class` — the class in `L²(ν)` of a function.

## Main statements

* `measurable_of_forall_measurable_dist` — measurability from the distances to points.
* `measurable_eLpNorm_two` — the `L²` seminorm of a jointly measurable family is measurable.
* `stronglyMeasurable_l2Class` — the class of a jointly measurable family is strongly measurable.
-/

open MeasureTheory Filter
open scoped NNReal ENNReal

namespace LevyStochCalc.Probability

/-- **Measurability from distances.** A map into a separable pseudometric space with its Borel
σ-algebra is measurable when its distance to every point is measurable. -/
theorem measurable_of_forall_measurable_dist {α F : Type*} {mα : MeasurableSpace α}
    [PseudoMetricSpace F] [MeasurableSpace F] [BorelSpace F] [TopologicalSpace.SeparableSpace F]
    {f : α → F} (hf : ∀ y, Measurable fun a => dist (f a) y) : Measurable f := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense F
  refine measurable_of_isOpen fun s hs => ?_
  have hpre : f ⁻¹' s = ⋃ y ∈ D, ⋃ q : ℚ, ⋃ (_ : Metric.ball y q ⊆ s),
      {a | dist (f a) y < q} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
    constructor
    · intro ha
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs _ ha
      obtain ⟨y, hyD, hy⟩ := hDd.exists_dist_lt (f a) (half_pos hε)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hy
      refine ⟨y, hyD, q, fun z hz => hball ?_, hq1⟩
      rw [Metric.mem_ball] at hz ⊢
      have := dist_triangle z y (f a)
      rw [dist_comm y] at this
      linarith
    · rintro ⟨y, _, q, hsub, hq⟩
      exact hsub (by rwa [Metric.mem_ball])
  rw [hpre]
  exact MeasurableSet.biUnion hDc fun y _ => MeasurableSet.iUnion fun q =>
    MeasurableSet.iUnion fun _ => measurableSet_lt (hf y) measurable_const

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {u v : E → ℝ}

/-- The class of `u` in `L²(ν)`, and `0` when `u` is not square integrable. -/
noncomputable def l2Class (ν : Measure E) (u : E → ℝ) : Lp ℝ 2 ν := by
  classical exact if h : MemLp u 2 ν then h.toLp u else 0

theorem l2Class_of_memLp (h : MemLp u 2 ν) : l2Class ν u = h.toLp u := by
  rw [l2Class, dif_pos h]

theorem l2Class_of_not_memLp (h : ¬ MemLp u 2 ν) : l2Class ν u = 0 := by
  rw [l2Class, dif_neg h]

/-- The class of a square-integrable function is represented by it. -/
theorem coeFn_l2Class (h : MemLp u 2 ν) : l2Class ν u =ᵐ[ν] u := by
  rw [l2Class_of_memLp h]
  exact h.coeFn_toLp

theorem l2Class_zero (ν : Measure E) : l2Class ν (fun _ => 0) = 0 := by
  rw [l2Class_of_memLp MemLp.zero']
  exact MemLp.toLp_zero _

/-- The class of the difference of two square-integrable functions. -/
theorem l2Class_sub (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) :
    l2Class ν u - l2Class ν v = l2Class ν fun e => u e - v e := by
  rw [l2Class_of_memLp hu, l2Class_of_memLp hv, ← MemLp.toLp_sub]
  exact (l2Class_of_memLp (hu.sub hv)).symm

/-- The norm of the class of a function is at most its `L²` seminorm. -/
theorem enorm_l2Class_le (u : E → ℝ) : ‖l2Class ν u‖ₑ ≤ eLpNorm u 2 ν := by
  by_cases h : MemLp u 2 ν
  · rw [l2Class_of_memLp h, Lp.enorm_toLp]
  · rw [l2Class_of_not_memLp h, enorm_zero]
    exact zero_le

theorem eLpNorm_two_sq (u : E → ℝ) : eLpNorm u 2 ν ^ 2 = ∫⁻ e, ‖u e‖ₑ ^ 2 ∂ν := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp

/-- The squared norm of the class of a function is at most the integral of its square. -/
theorem enorm_l2Class_sq_le (u : E → ℝ) : ‖l2Class ν u‖ₑ ^ 2 ≤ ∫⁻ e, ‖u e‖ₑ ^ 2 ∂ν :=
  (pow_le_pow_left' (enorm_l2Class_le u) 2).trans (eLpNorm_two_sq u).le

/-! ### Measurability -/

variable {α : Type*} {mα : MeasurableSpace α} {w : α → E → ℝ}

/-- The `L²` seminorm of a jointly measurable family is measurable in the parameter. -/
theorem measurable_eLpNorm_two [SFinite ν] (hw : Measurable fun p : α × E => w p.1 p.2) :
    Measurable fun x => eLpNorm (w x) 2 ν := by
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  exact (hw.enorm.pow_const _).lintegral_prod_right'.pow_const _

/-- **The class of a jointly measurable family is strongly measurable** in the parameter, for a
σ-finite measure on a countably generated space. -/
theorem stronglyMeasurable_l2Class [SigmaFinite ν] [MeasurableSpace.CountablyGenerated E]
    (hw : Measurable fun p : α × E => w p.1 p.2) :
    StronglyMeasurable fun x => l2Class ν (w x) := by
  classical
  letI : MeasurableSpace (Lp ℝ 2 ν) := borel _
  haveI : BorelSpace (Lp ℝ 2 ν) := ⟨rfl⟩
  haveI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  set S : Set α := {x | eLpNorm (w x) 2 ν < ⊤}
  have hS : MeasurableSet S := measurableSet_lt (measurable_eLpNorm_two hw) measurable_const
  have hmem : ∀ x, MemLp (w x) 2 ν ↔ x ∈ S := fun x =>
    ⟨fun h => h.2, fun h => ⟨(hw.comp measurable_prodMk_left).aestronglyMeasurable, h⟩⟩
  refine (measurable_of_forall_measurable_dist fun φ => ?_).stronglyMeasurable
  simp_rw [dist_edist]
  refine Measurable.ennreal_toReal ?_
  have heq : (fun x => edist (l2Class ν (w x)) φ)
      = S.piecewise (fun x => eLpNorm (fun e => w x e - φ e) 2 ν)
        (fun _ => edist (0 : Lp ℝ 2 ν) φ) := by
    funext x
    by_cases h : x ∈ S
    · rw [Set.piecewise_eq_of_mem _ _ _ h, Lp.edist_def]
      exact eLpNorm_congr_ae ((coeFn_l2Class ((hmem x).2 h)).sub (ae_eq_refl _))
    · rw [Set.piecewise_eq_of_notMem _ _ _ h, l2Class_of_not_memLp fun h' => h ((hmem x).1 h')]
  rw [heq]
  exact (measurable_eLpNorm_two (hw.sub
    ((Lp.stronglyMeasurable φ).measurable.comp measurable_snd))).piecewise hS measurable_const

end LevyStochCalc.Probability
