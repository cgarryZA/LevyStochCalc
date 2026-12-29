/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian integration by parts for Lipschitz functions

For a Lipschitz function `F` and a centred real Gaussian law of variance `v`,
`𝔼[X F(a + X)] = v 𝔼[F'(a + X)]`, where `F'` is the almost everywhere defined derivative. The
case `v = 0` is included.

## Main statements

* `integral_mul_lipschitz_gaussianReal` — the identity.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace LevyStochCalc.Probability

/-- A Lipschitz function is bounded by an affine function of the absolute value. -/
theorem abs_le_add_mul_abs_of_lipschitz {F : ℝ → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F)
    (a x : ℝ) : |F (a + x)| ≤ |F a| + K * |x| := by
  have h := hF.dist_le_mul (a + x) a
  rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left] at h
  have h2 := abs_sub_abs_le_abs_sub (F (a + x)) (F a)
  linarith

/-- The derivative of the centred Gaussian density. -/
theorem hasDerivAt_gaussianPDFReal_zero (v : ℝ≥0) (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 v) (-(x / v) * gaussianPDFReal 0 v x) x := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [gaussianPDFReal_zero_var, Pi.zero_apply, mul_zero]
    exact hasDerivAt_const x (0 : ℝ)
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have h : HasDerivAt (fun x : ℝ => -(x - 0) ^ 2 / (2 * v)) (-(x / v)) x := by
    have h1 := (((hasDerivAt_id x).sub_const 0).pow 2).neg.div_const (2 * (v : ℝ))
    refine h1.congr_deriv ?_
    simp only [id, sub_zero]
    field_simp
    norm_num
  refine (h.exp.const_mul (√(2 * Real.pi * v))⁻¹).congr_deriv ?_
  rw [gaussianPDFReal]
  ring

/-- The centred Gaussian density against a function of affine growth vanishes at infinity. -/
theorem tendsto_mul_gaussianPDFReal_cocompact {v : ℝ≥0} (hv : v ≠ 0) {f : ℝ → ℝ} {A B : ℝ}
    (hf : ∀ x, |f x| ≤ A + B * |x|) :
    Tendsto (fun x => f x * gaussianPDFReal 0 v x) (cocompact ℝ) (𝓝 0) := by
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hb : (0 : ℝ) < 1 / (2 * v) := by positivity
  have h0 := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact hb 0
  have h1 := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact hb 1
  have hlim := ((h0.const_mul A).add (h1.const_mul B)).const_mul (√(2 * Real.pi * v))⁻¹
  simp only [mul_zero, add_zero] at hlim
  refine squeeze_zero_norm (fun x => ?_) hlim
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 v x)]
  refine (mul_le_mul_of_nonneg_right (hf x) (gaussianPDFReal_nonneg 0 v x)).trans (le_of_eq ?_)
  rw [gaussianPDFReal, sub_zero, Real.rpow_zero, Real.rpow_one,
    show -x ^ 2 / (2 * (v : ℝ)) = -(1 / (2 * v)) * x ^ 2 by ring]
  ring

/-- **Gaussian integration by parts for a Lipschitz function.** -/
theorem integral_mul_lipschitz_gaussianReal {F : ℝ → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F)
    (v : ℝ≥0) (a : ℝ) :
    ∫ x, x * F (a + x) ∂gaussianReal 0 v = v * ∫ x, deriv F (a + x) ∂gaussianReal 0 v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  set p : ℝ → ℝ := gaussianPDFReal 0 v with hp
  set f : ℝ → ℝ := fun x => F (a + x) with hf
  have hfL : LipschitzWith K f := by
    have h := hF.comp ((LipschitzWith.const a).add LipschitzWith.id)
    rw [zero_add, mul_one] at h
    exact h
  have hdf : ∀ x, deriv f x = deriv F (a + x) := fun x => deriv_comp_const_add ..
  have hdp : ∀ x, deriv p x = -(x / v) * p x := fun x => (hasDerivAt_gaussianPDFReal_zero v x).deriv
  have hpi : Integrable p := integrable_gaussianPDFReal 0 v
  have hwd : ∀ {g : ℝ → ℝ}, Integrable g (gaussianReal 0 v) → Integrable fun x => p x * g x := by
    intro g hg
    rw [gaussianReal_of_var_ne_zero 0 hv,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 v)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hg
    simpa [toReal_gaussianPDF] using hg
  have hid : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 v) := memLp_id_gaussianReal' 2 (by simp)
  have hfm : AEStronglyMeasurable f (gaussianReal 0 v) := hfL.continuous.aestronglyMeasurable
  have hf2 : MemLp f 2 (gaussianReal 0 v) := by
    refine ((memLp_const |F a|).add (hid.norm.const_mul (K : ℝ))).mono hfm (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    exact (abs_le_add_mul_abs_of_lipschitz hF a x).trans (le_abs_self _)
  have hi1 : Integrable fun x => p x * (x * f x) := hwd (hid.integrable_mul hf2)
  have hdb : ∀ x, ‖deriv F (a + x)‖ ≤ K := fun x => norm_deriv_le_of_lipschitz hF
  have hdm : Measurable fun x => deriv F (a + x) :=
    (measurable_deriv F).comp (measurable_const.add measurable_id)
  have hi2 : Integrable fun x => p x * deriv F (a + x) :=
    hwd (Integrable.of_bound hdm.aestronglyMeasurable K (ae_of_all _ hdb))
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  have hR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp hR
  have hb := tendsto_mul_gaussianPDFReal_cocompact hv (abs_le_add_mul_abs_of_lipschitz hF a)
  have t1 := intervalIntegral_tendsto_integral hi1 hL hR
  have t2 := intervalIntegral_tendsto_integral hi2 hL hR
  have t3 := (hb.mono_left atTop_le_cocompact).comp hR
  have t4 := (hb.mono_left atBot_le_cocompact).comp hL
  have key : ∀ n : ℕ, ∫ x in (-(n : ℝ))..n, p x * (x * f x)
      = -v * (f n * p n - f (-n) * p (-n)) + v * ∫ x in (-(n : ℝ))..n, p x * deriv F (a + x) := by
    intro n
    have hpc : ContDiff ℝ 1 p := by
      rw [hp]; unfold gaussianPDFReal; fun_prop
    have h := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul
      ((hfL.lipschitzOnWith (s := Set.uIcc (-(n : ℝ)) n)).absolutelyContinuousOnInterval)
      (hpc.contDiffOn.absolutelyContinuousOnInterval (a := -(n : ℝ)) (b := n))
    have e1 : ∫ x in (-(n : ℝ))..n, p x * (x * f x)
        = -v * ∫ x in (-(n : ℝ))..n, f x * deriv p x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [hdp]
      field_simp
    have e2 : ∫ x in (-(n : ℝ))..n, p x * deriv F (a + x)
        = ∫ x in (-(n : ℝ))..n, deriv f x * p x :=
      intervalIntegral.integral_congr fun x _ => by simp only [hdf, mul_comm]
    rw [e1, e2, h]
    ring
  have t5 := ((t3.sub t4).const_mul (-(v : ℝ))).add (t2.const_mul (v : ℝ))
  simp only [sub_zero, mul_zero, zero_add] at t5
  exact tendsto_nhds_unique t1 (t5.congr fun n => (key n).symm)

end LevyStochCalc.Probability
