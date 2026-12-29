/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Integral

/-!
# Mollification of Lipschitz functions

Let `v : V → G` be `K`-Lipschitz between finite-dimensional real vector spaces, and let `ρ` be a
smooth bump function at `0` with outer radius `r`, normalised to have integral one. The
convolution `ρ ⋆ v` is smooth and `K`-Lipschitz, lies within `K r` of `v`, and its derivative is
the average of the derivative of `v`, which exists almost everywhere:

`D(ρ ⋆ v)(x) = ∫ Dv(x − t) ρ(t) dt`.

Averages against `ρ(t) dt` are written as integrals for a probability measure, so that Jensen's
inequality applies to convex functions of the derivative.

## Main definitions

* `bumpMeasure` — the probability measure `ρ(t) dt`.

## Main statements

* `LipschitzWith.contDiff_normed_convolution`, `LipschitzWith.normed_convolution`,
  `LipschitzWith.dist_normed_convolution_le` — the regularity of the mollification.
* `LipschitzWith.hasFDerivAt_normed_convolution` — its derivative.
* `ConvexOn.map_fderiv_normed_convolution_le` — Jensen's inequality for the derivative.
-/

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ENNReal NNReal Convolution

namespace LevyStochCalc.Analysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {v : V → G} {K : ℝ≥0} {ρ : ContDiffBump (0 : V)}

/-- The probability measure whose density is the normalised bump function. -/
noncomputable def bumpMeasure (ρ : ContDiffBump (0 : V)) (μ : Measure V) : Measure V :=
  μ.withDensity fun x => ENNReal.ofReal (ρ.normed μ x)

omit [μ.IsAddHaarMeasure] in
/-- Integration against the bump measure. -/
theorem integral_bumpMeasure (f : V → G) :
    ∫ t, f t ∂bumpMeasure ρ μ = ∫ t, ρ.normed μ t • f t ∂μ := by
  rw [bumpMeasure, integral_withDensity_eq_integral_toReal_smul
    ρ.continuous_normed.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun t => by
    simp only [ENNReal.toReal_ofReal (ρ.nonneg_normed t)])

instance isProbabilityMeasure_bumpMeasure : IsProbabilityMeasure (bumpMeasure ρ μ) := by
  refine ⟨?_⟩
  rw [bumpMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ρ.integrable_normed
      (ae_of_all _ ρ.nonneg_normed), ρ.integral_normed, ENNReal.ofReal_one]

omit [BorelSpace V] [μ.IsAddHaarMeasure] in
/-- The bump measure is absolutely continuous. -/
theorem bumpMeasure_absolutelyContinuous (ρ : ContDiffBump (0 : V)) (μ : Measure V) :
    bumpMeasure ρ μ ≪ μ :=
  withDensity_absolutelyContinuous _ _

/-- The bump measure is carried by the open ball of the outer radius. -/
theorem ae_bumpMeasure_mem_ball (ρ : ContDiffBump (0 : V)) (μ : Measure V)
    [μ.IsAddHaarMeasure] : ∀ᵐ t ∂bumpMeasure ρ μ, t ∈ Metric.ball (0 : V) ρ.rOut := by
  rw [bumpMeasure, ae_withDensity_iff ρ.continuous_normed.measurable.ennreal_ofReal]
  refine ae_of_all _ fun t ht => ?_
  rw [← ρ.support_normed_eq (μ := μ), Function.mem_support]
  exact fun h => ht (by rw [h, ENNReal.ofReal_zero])

omit [μ.IsAddHaarMeasure] in
/-- The convolution with the normalised bump function is an average of translates. -/
theorem normed_convolution_eq_integral (v : V → G) (x : V) :
    (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] v) x = ∫ t, v (x - t) ∂bumpMeasure ρ μ := by
  rw [integral_bumpMeasure]
  rfl

/-- The mollification of a Lipschitz function is smooth. -/
theorem _root_.LipschitzWith.contDiff_normed_convolution [CompleteSpace G]
    (hv : LipschitzWith K v) {n : ℕ∞} :
    ContDiff ℝ n (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] v) :=
  ρ.hasCompactSupport_normed.contDiff_convolution_left _ ρ.contDiff_normed
    hv.continuous.locallyIntegrable

omit [NormedSpace ℝ G] in
/-- The translates of a Lipschitz function average to an integrable function. -/
theorem _root_.LipschitzWith.integrable_translate_bumpMeasure (hv : LipschitzWith K v) (x : V) :
    Integrable (fun t => v (x - t)) (bumpMeasure ρ μ) := by
  refine (integrable_const (‖v x‖ + K * ρ.rOut)).mono'
    (hv.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable ?_
  filter_upwards [ae_bumpMeasure_mem_ball ρ μ] with t ht
  have h1 := hv.dist_le_mul (x - t) x
  rw [dist_eq_norm, dist_eq_norm, sub_sub_cancel_left, norm_neg] at h1
  have h2 := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp ht).le K.coe_nonneg
  linarith [norm_le_norm_add_norm_sub' (v (x - t)) (v x)]

/-- The mollification of a `K`-Lipschitz function is `K`-Lipschitz. -/
theorem _root_.LipschitzWith.normed_convolution (hv : LipschitzWith K v) :
    LipschitzWith K (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] v) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [normed_convolution_eq_integral, normed_convolution_eq_integral, dist_eq_norm,
    ← integral_sub (hv.integrable_translate_bumpMeasure x) (hv.integrable_translate_bumpMeasure y)]
  refine (norm_integral_le_of_norm_le_const (C := K * dist x y) (ae_of_all _ fun t => ?_)).trans
    (by simp)
  rw [← dist_eq_norm, ← dist_sub_right x y t]
  exact hv.dist_le_mul _ _

/-- The mollification of a `K`-Lipschitz function lies within `K r` of it, for `r` the outer
radius of the bump function. -/
theorem _root_.LipschitzWith.dist_normed_convolution_le [CompleteSpace G]
    (hv : LipschitzWith K v) (x : V) :
    dist ((ρ.normed μ ⋆[lsmul ℝ ℝ, μ] v) x) (v x) ≤ K * ρ.rOut :=
  ContDiffBump.dist_normed_convolution_le hv.continuous.aestronglyMeasurable fun y hy =>
    (hv.dist_le_mul y x).trans
      (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hy).le K.coe_nonneg)

variable [FiniteDimensional ℝ G]

/-- A Lipschitz function is differentiable at almost every point `x - t`, for each `x`. -/
theorem _root_.LipschitzWith.ae_differentiableAt_sub (hv : LipschitzWith K v) (x : V) :
    ∀ᵐ t ∂μ, DifferentiableAt ℝ v (x - t) :=
  (quasiMeasurePreserving_sub_left μ x).ae hv.ae_differentiableAt

/-- **The derivative of a mollification** is the average of the derivative, which exists almost
everywhere. -/
theorem _root_.LipschitzWith.hasFDerivAt_normed_convolution (hv : LipschitzWith K v) (x : V) :
    HasFDerivAt (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] v) (∫ t, fderiv ℝ v (x - t) ∂bumpMeasure ρ μ) x := by
  haveI : CompleteSpace G := FiniteDimensional.complete ℝ G
  borelize G
  have hcomp : ∀ y : V, Continuous fun t => v (y - t) := fun y =>
    hv.continuous.comp (continuous_const.sub continuous_id)
  have h := (hasFDerivAt_integral_of_dominated_loc_of_lip (𝕜 := ℝ) (μ := bumpMeasure ρ μ)
    (F := fun y t => v (y - t)) (F' := fun t => fderiv ℝ v (x - t)) (x₀ := x)
    (bound := fun _ => (K : ℝ)) (s := Set.univ) univ_mem
    (Eventually.of_forall fun y => (hcomp y).aestronglyMeasurable)
    (hv.integrable_translate_bumpMeasure x)
    ((measurable_fderiv ℝ v).comp (measurable_const.sub
      measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun t => ?_) (integrable_const _) ?_).2
  · exact h.congr_of_eventuallyEq (Eventually.of_forall fun y =>
      normed_convolution_eq_integral v y)
  · refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun y z => ?_)
    rw [← dist_sub_right y z t, Real.nnabs_of_nonneg K.coe_nonneg, Real.toNNReal_coe]
    exact hv.dist_le_mul _ _
  · filter_upwards [(bumpMeasure_absolutelyContinuous ρ μ).ae_le (hv.ae_differentiableAt_sub x)]
      with t ht
    have h := (hasFDerivAt_comp_add_right (𝕜 := ℝ) (f := v) (x := x) (-t)
      (f' := fderiv ℝ v (x - t))).mpr
    simp only [← sub_eq_add_neg] at h
    exact h ht.hasFDerivAt

/-- The derivative of a mollification, as an average. -/
theorem _root_.LipschitzWith.fderiv_normed_convolution (hv : LipschitzWith K v) (x : V) :
    fderiv ℝ (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] v) x = ∫ t, fderiv ℝ v (x - t) ∂bumpMeasure ρ μ :=
  (hv.hasFDerivAt_normed_convolution x).fderiv

/-- The translates of the derivative of a Lipschitz function average to an integrable function. -/
theorem _root_.LipschitzWith.integrable_fderiv_translate_bumpMeasure
    (hv : LipschitzWith K v) (x : V) :
    Integrable (fun t => fderiv ℝ v (x - t)) (bumpMeasure ρ μ) := by
  haveI : CompleteSpace G := FiniteDimensional.complete ℝ G
  borelize G
  exact (integrable_const (K : ℝ)).mono' ((measurable_fderiv ℝ v).comp
    (measurable_const.sub measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun _ => norm_fderiv_le_of_lipschitz ℝ hv)

/-- **Jensen's inequality for the derivative of a mollification**: a convex function of the
derivative at `x` is at most the average of its values at the derivatives of `v`. -/
theorem _root_.ConvexOn.map_fderiv_normed_convolution_le
    {s : Set (V →L[ℝ] G)} {Φ : (V →L[ℝ] G) → ℝ} (hΦ : ConvexOn ℝ s Φ) (hΦc : ContinuousOn Φ s)
    (hs : IsClosed s) (hv : LipschitzWith K v) (x : V)
    (hmem : ∀ y, DifferentiableAt ℝ v y → fderiv ℝ v y ∈ s)
    (hint : Integrable (fun t => Φ (fderiv ℝ v (x - t))) (bumpMeasure ρ μ)) :
    Φ (fderiv ℝ (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] v) x)
      ≤ ∫ t, Φ (fderiv ℝ v (x - t)) ∂bumpMeasure ρ μ := by
  haveI : CompleteSpace G := FiniteDimensional.complete ℝ G
  rw [hv.fderiv_normed_convolution x]
  refine hΦ.map_integral_le hΦc hs ?_ (hv.integrable_fderiv_translate_bumpMeasure x) hint
  filter_upwards [(bumpMeasure_absolutelyContinuous ρ μ).ae_le (hv.ae_differentiableAt_sub x)]
    with t ht
  exact hmem _ ht

end LevyStochCalc.Analysis
