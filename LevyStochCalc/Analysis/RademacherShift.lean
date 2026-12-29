/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Analysis.LipschitzMollify

/-!
# Differentiability of a Lipschitz function at a shifted random point

Let `v` be Lipschitz between finite-dimensional real vector spaces and let `X` be a random vector
of arbitrary law. For almost every shift `t`, the function `v` is differentiable at `X − t` almost
surely. The shift can be chosen inside the support of a normalised bump function `ρ` in such a way
that, for a given function `Φ`, the mean of `Φ(X − t)` is at least its average over `ρ`.

## Main statements

* `LipschitzWith.ae_forall_ae_differentiableAt_sub` — differentiability for almost every shift.
* `LipschitzWith.exists_shift_ae_differentiableAt` — the choice of a shift.
-/

open MeasureTheory Filter
open scoped NNReal

namespace LevyStochCalc.Analysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {v : V → G} {K : ℝ≥0} {ρ : ContDiffBump (0 : V)}
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [SFinite P] {X : Ω → V}

/-- **For almost every shift `t`, a Lipschitz function is differentiable at `X − t` almost
surely.** -/
theorem _root_.LipschitzWith.ae_forall_ae_differentiableAt_sub (hv : LipschitzWith K v)
    (hX : AEMeasurable X P) :
    ∀ᵐ t ∂μ, ∀ᵐ ω ∂P, DifferentiableAt ℝ v (X ω - t) := by
  haveI : CompleteSpace G := FiniteDimensional.complete ℝ G
  have hS : MeasurableSet {x | DifferentiableAt ℝ v x} := measurableSet_of_differentiableAt ℝ v
  have hm : MeasurableSet {p : Ω × V | DifferentiableAt ℝ v (hX.mk X p.1 - p.2)} :=
    ((hX.measurable_mk.comp measurable_fst).sub measurable_snd) hS
  have h : ∀ᵐ t ∂μ, ∀ᵐ ω ∂P, DifferentiableAt ℝ v (hX.mk X ω - t) :=
    (Measure.ae_ae_comm hm).mp (ae_of_all _ fun ω => hv.ae_differentiableAt_sub _)
  filter_upwards [h] with t ht
  filter_upwards [ht, hX.ae_eq_mk] with ω h1 h2
  rwa [h2]

/-- **The choice of a shift.** Some `t` in the ball of the outer radius of the bump function `ρ`
makes a Lipschitz function differentiable at `X − t` almost surely, and makes the mean of
`Φ(X − t)` at least its average over `ρ`. -/
theorem _root_.LipschitzWith.exists_shift_ae_differentiableAt (hv : LipschitzWith K v)
    (hX : AEMeasurable X P)
    {Φ : V → ℝ} (hΦ : Integrable (fun p : Ω × V => Φ (X p.1 - p.2)) (P.prod (bumpMeasure ρ μ))) :
    ∃ t ∈ Metric.ball (0 : V) ρ.rOut, (∀ᵐ ω ∂P, DifferentiableAt ℝ v (X ω - t)) ∧
      Integrable (fun ω => Φ (X ω - t)) P ∧
      ∫ ω, ∫ s, Φ (X ω - s) ∂bumpMeasure ρ μ ∂P ≤ ∫ ω, Φ (X ω - t) ∂P := by
  have h := ((ae_bumpMeasure_mem_ball ρ μ).and
    ((bumpMeasure_absolutelyContinuous ρ μ).ae_le (hv.ae_forall_ae_differentiableAt_sub hX))).and
    hΦ.prod_left_ae
  obtain ⟨t, ht, hle⟩ := exists_notMem_null_integral_le hΦ.integral_prod_right (ae_iff.mp h)
  simp only [Set.mem_setOf_eq, not_not] at ht
  refine ⟨t, ht.1.1, ht.1.2, ht.2, ?_⟩
  rwa [integral_integral_swap hΦ]

end LevyStochCalc.Analysis
