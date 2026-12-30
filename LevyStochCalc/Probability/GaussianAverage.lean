/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Probability.GaussianMoments
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Group.IntegralConvolution

/-!
# Gaussian averages of functions of linear growth

For `F : ℝ → ℝ` continuous of linear growth and the centred Gaussian law `γ_v` of variance `v`,
the Gaussian average is `gaussAvg v F y = ∫ F(y + w) dγ_v(w)`. The two weighted averages
`gaussD1 v F y = v⁻¹ ∫ w F(y + w) dγ_v(w)` and `gaussD2 v F y = v⁻¹ ∫ (w²/v - 1) F(y + w) dγ_v(w)`
are its first two derivatives when `v ≠ 0`. This file contains the algebra and the elementary
bounds; differentiation is in `LevyStochCalc.Probability.GaussianAverageDeriv`.

## Main definitions

* `HasLinearGrowth` — continuity together with `|F x| ≤ a (1 + |x|)`.
* `gaussAvg`, `gaussD1`, `gaussD2`.

## Main statements

* `abs_gaussAvg_le_of_affine`, `abs_gaussD1_le_of_affine`, `abs_gaussD2_le_of_affine` — bounds at
  one point `y` when `|F(y + w)| ≤ k + Λ |w|`.
* `gaussAvg_gaussAvg` — the semigroup property.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace LevyStochCalc.Probability

/-- Continuous functions on the real line of at most linear growth. -/
structure HasLinearGrowth (F : ℝ → ℝ) : Prop where
  /-- The function is continuous. -/
  continuous : Continuous F
  /-- The function is bounded by a multiple of `1 + |x|`. -/
  bound : ∃ a, ∀ x, |F x| ≤ a * (1 + |x|)

namespace HasLinearGrowth

variable {F G : ℝ → ℝ}

/-- An affine bound in the absolute value gives linear growth. -/
theorem of_affine (hF : Continuous F) {a b : ℝ} (h : ∀ x, |F x| ≤ a + b * |x|) :
    HasLinearGrowth F := by
  refine ⟨hF, |a| + |b|, fun x => (h x).trans ?_⟩
  nlinarith [le_abs_self a, le_abs_self b, abs_nonneg a, abs_nonneg b, abs_nonneg x,
    mul_nonneg (abs_nonneg a) (abs_nonneg x),
    mul_le_mul_of_nonneg_right (le_abs_self b) (abs_nonneg x)]

/-- A bounded continuous function has linear growth. -/
theorem of_bounded (hF : Continuous F) {M : ℝ} (h : ∀ x, |F x| ≤ M) : HasLinearGrowth F :=
  of_affine (b := 0) hF fun x => by simpa using h x

/-- A Lipschitz function has linear growth. -/
theorem of_lipschitz {K : ℝ≥0} (hF : LipschitzWith K F) : HasLinearGrowth F := by
  refine of_affine (a := |F 0|) (b := K) hF.continuous fun x => ?_
  have h := hF.dist_le_mul x 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero] at h
  linarith [abs_sub_abs_le_abs_sub (F x) (F 0)]

/-- The difference of two functions of linear growth has linear growth. -/
theorem sub (hF : HasLinearGrowth F) (hG : HasLinearGrowth G) :
    HasLinearGrowth fun x => F x - G x := by
  obtain ⟨a, ha⟩ := hF.bound
  obtain ⟨b, hb⟩ := hG.bound
  refine ⟨hF.continuous.sub hG.continuous, a + b, fun x => ?_⟩
  linarith [abs_sub (F x) (G x), ha x, hb x]

/-- An affine bound for the translates of a function of linear growth, with nonnegative
constants. -/
theorem exists_translate_bound (hF : HasLinearGrowth F) :
    ∃ a, 0 ≤ a ∧ ∀ y w, |F (y + w)| ≤ a * (1 + |y|) + a * |w| := by
  obtain ⟨a, ha⟩ := hF.bound
  have h0 : 0 ≤ a := by simpa using (abs_nonneg _).trans (ha 0)
  refine ⟨a, h0, fun y w => (ha _).trans ?_⟩
  nlinarith [abs_add_le y w]

end HasLinearGrowth

/-- A function with a derivative bounded by `K` is `K`-Lipschitz. -/
theorem lipschitzWith_of_hasDerivAt_abs_le {F F' : ℝ → ℝ} {K : ℝ}
    (hF : ∀ x, HasDerivAt F (F' x) x) (hb : ∀ x, |F' x| ≤ K) : LipschitzWith K.toNNReal F :=
  lipschitzWith_of_nnnorm_deriv_le (fun x => (hF x).differentiableAt) fun x => by
    rw [(hF x).deriv, ← NNReal.coe_le_coe, coe_nnnorm,
      Real.coe_toNNReal K ((abs_nonneg _).trans (hb 0))]
    exact hb x

/-- A function with a bounded derivative has linear growth. -/
theorem hasLinearGrowth_of_deriv_bounded {F F' : ℝ → ℝ} {K : ℝ}
    (hF : ∀ x, HasDerivAt F (F' x) x) (hb : ∀ x, |F' x| ≤ K) : HasLinearGrowth F :=
  .of_lipschitz (lipschitzWith_of_hasDerivAt_abs_le hF hb)

variable {v s : ℝ≥0} {F G : ℝ → ℝ} {y : ℝ}

/-- The Gaussian average `∫ F(y + w) dγ_v(w)`. -/
noncomputable def gaussAvg (v : ℝ≥0) (F : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ w, F (y + w) ∂gaussianReal 0 v

/-- The first weighted Gaussian average `v⁻¹ ∫ w F(y + w) dγ_v(w)`. -/
noncomputable def gaussD1 (v : ℝ≥0) (F : ℝ → ℝ) (y : ℝ) : ℝ :=
  (∫ w, w * F (y + w) ∂gaussianReal 0 v) / v

/-- The second weighted Gaussian average `v⁻¹ ∫ (w² / v - 1) F(y + w) dγ_v(w)`. -/
noncomputable def gaussD2 (v : ℝ≥0) (F : ℝ → ℝ) (y : ℝ) : ℝ :=
  (∫ w, (w ^ 2 / v - 1) * F (y + w) ∂gaussianReal 0 v) / v

/-! ### Moments -/

/-- The second moment. -/
theorem integral_sq_gaussianReal_zero (v : ℝ≥0) : ∫ w, w ^ 2 ∂gaussianReal 0 v = v := by
  simpa using integral_pow_even_gaussianReal v 1

/-- The fourth moment. -/
theorem integral_pow_four_gaussianReal_zero (v : ℝ≥0) :
    ∫ w, w ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
  have h := integral_pow_even_gaussianReal v 2
  norm_num [Nat.doubleFactorial] at h
  linarith

/-- The first moment. -/
theorem integral_self_gaussianReal_zero (v : ℝ≥0) : ∫ w, w ∂gaussianReal 0 v = 0 := by
  simp

/-- The integral of an even polynomial of degree four. -/
theorem integral_even_quartic_gaussianReal (v : ℝ≥0) (a b c : ℝ) :
    Integrable (fun w : ℝ => a + b * w ^ 2 + c * w ^ 4) (gaussianReal 0 v) ∧
      ∫ w, (a + b * w ^ 2 + c * w ^ 4) ∂gaussianReal 0 v = a + b * v + c * (3 * v ^ 2) := by
  have h2 := (integrable_pow_gaussianReal_zero v 2).const_mul b
  have h4 := (integrable_pow_gaussianReal_zero v 4).const_mul c
  have h0 : Integrable (fun _ : ℝ => a) (gaussianReal 0 v) := integrable_const a
  refine ⟨(h0.add h2).add h4, ?_⟩
  have e1 := integral_add (h0.add h2) h4
  simp only [Pi.add_apply] at e1
  rw [e1, integral_add h0 h2, integral_const_mul, integral_const_mul,
    integral_sq_gaussianReal_zero, integral_pow_four_gaussianReal_zero]
  simp

/-! ### Integrability and linearity -/

/-- Monomials times translates of a function of linear growth are integrable. -/
theorem HasLinearGrowth.integrable_pow_mul (hF : HasLinearGrowth F) (v : ℝ≥0) (y : ℝ) (n : ℕ) :
    Integrable (fun w => w ^ n * F (y + w)) (gaussianReal 0 v) := by
  obtain ⟨a, -, ha⟩ := hF.exists_translate_bound
  have h1 := ((integrable_pow_gaussianReal_zero v n).abs.mul_const (a * (1 + |y|))).add
    ((integrable_pow_gaussianReal_zero v (n + 1)).abs.mul_const a)
  refine h1.mono' (Continuous.aestronglyMeasurable
    ((continuous_id.pow n).mul (hF.continuous.comp (continuous_const.add continuous_id))))
    (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul_of_nonneg_left (ha y w) (abs_nonneg _)).trans (le_of_eq ?_)
  simp only [Pi.add_apply, pow_succ, abs_mul]
  ring

/-- Translates of a function of linear growth are integrable. -/
theorem HasLinearGrowth.integrable_translate (hF : HasLinearGrowth F) (v : ℝ≥0) (y : ℝ) :
    Integrable (fun w => F (y + w)) (gaussianReal 0 v) := by
  simpa using hF.integrable_pow_mul v y 0

/-- The integrand of the first weighted average is integrable. -/
theorem HasLinearGrowth.integrable_id_mul (hF : HasLinearGrowth F) (v : ℝ≥0) (y : ℝ) :
    Integrable (fun w => w * F (y + w)) (gaussianReal 0 v) := by
  simpa using hF.integrable_pow_mul v y 1

/-- The integrand of the second weighted average is integrable. -/
theorem HasLinearGrowth.integrable_quadratic_mul (hF : HasLinearGrowth F) (v : ℝ≥0) (y : ℝ) :
    Integrable (fun w => (w ^ 2 / v - 1) * F (y + w)) (gaussianReal 0 v) := by
  refine (((hF.integrable_pow_mul v y 2).const_mul (v : ℝ)⁻¹).sub
    (hF.integrable_translate v y)).congr (ae_of_all _ fun w => ?_)
  simp only [Pi.sub_apply]
  ring

/-- The Gaussian average of a difference. -/
theorem gaussAvg_sub (hF : HasLinearGrowth F) (hG : HasLinearGrowth G) (v : ℝ≥0) (y : ℝ) :
    gaussAvg v (fun x => F x - G x) y = gaussAvg v F y - gaussAvg v G y :=
  integral_sub (hF.integrable_translate v y) (hG.integrable_translate v y)

/-- The first weighted average of a difference. -/
theorem gaussD1_sub (hF : HasLinearGrowth F) (hG : HasLinearGrowth G) (v : ℝ≥0) (y : ℝ) :
    gaussD1 v (fun x => F x - G x) y = gaussD1 v F y - gaussD1 v G y := by
  simp only [gaussD1, mul_sub]
  rw [integral_sub (hF.integrable_id_mul v y) (hG.integrable_id_mul v y), sub_div]

/-- The second weighted average of a difference. -/
theorem gaussD2_sub (hF : HasLinearGrowth F) (hG : HasLinearGrowth G) (v : ℝ≥0) (y : ℝ) :
    gaussD2 v (fun x => F x - G x) y = gaussD2 v F y - gaussD2 v G y := by
  simp only [gaussD2, mul_sub]
  rw [integral_sub (hF.integrable_quadratic_mul v y) (hG.integrable_quadratic_mul v y), sub_div]

/-- The Gaussian average of a constant. -/
@[simp]
theorem gaussAvg_const (v : ℝ≥0) (c y : ℝ) : gaussAvg v (fun _ => c) y = c := by
  simp [gaussAvg]

/-- The first weighted average of a constant vanishes. -/
@[simp]
theorem gaussD1_const (v : ℝ≥0) (c y : ℝ) : gaussD1 v (fun _ => c) y = 0 := by
  simp only [gaussD1]
  rw [integral_mul_const, integral_self_gaussianReal_zero, zero_mul, zero_div]

/-- With variance zero the Gaussian average is evaluation. -/
@[simp]
theorem gaussAvg_zero (F : ℝ → ℝ) (y : ℝ) : gaussAvg 0 F y = F y := by
  simp [gaussAvg]

/-! ### Pointwise bounds -/

/-- Young's inequality for the absolute value, with weight `√v`. -/
theorem abs_le_sqrt_add_sq_div (hv : v ≠ 0) (w : ℝ) :
    |w| ≤ √v / 2 + (2 * √v)⁻¹ * w ^ 2 := by
  have hs : 0 < √(v : ℝ) := Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv))
  have h : √v / 2 + (2 * √v)⁻¹ * w ^ 2 - |w| = (2 * √v)⁻¹ * (√v - |w|) ^ 2 := by
    rw [← sq_abs w]
    field_simp
    ring
  have : 0 ≤ (2 * √(v : ℝ))⁻¹ * (√v - |w|) ^ 2 := by positivity
  linarith

/-- If `|F(y + w)| ≤ k + Λ |w|` for all `w` then `|gaussAvg v F y| ≤ k + Λ √v`. -/
theorem abs_gaussAvg_le_of_affine {k Λ : ℝ} (hΛ : 0 ≤ Λ) (h : ∀ w, |F (y + w)| ≤ k + Λ * |w|) :
    |gaussAvg v F y| ≤ k + Λ * √v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simpa using h 0
  have hs : 0 < √(v : ℝ) := Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv))
  have hq := Real.sq_sqrt v.coe_nonneg
  obtain ⟨hi, he⟩ :=
    integral_even_quartic_gaussianReal v (k + Λ * (√v / 2)) (Λ * (2 * √v)⁻¹) 0
  have hb := norm_integral_le_of_norm_le (f := fun w => F (y + w)) hi (ae_of_all _ fun w => by
    rw [Real.norm_eq_abs]
    nlinarith [h w, mul_le_mul_of_nonneg_left (abs_le_sqrt_add_sq_div hv w) hΛ])
  rw [he, Real.norm_eq_abs] at hb
  refine hb.trans (le_of_eq ?_)
  nth_rewrite 3 [← hq]
  field_simp
  ring

/-- If `|F(y + w)| ≤ k + Λ |w|` for all `w` then `|gaussD1 v F y| ≤ k / √v + Λ`. -/
theorem abs_gaussD1_le_of_affine {k Λ : ℝ} (hv : v ≠ 0) (h : ∀ w, |F (y + w)| ≤ k + Λ * |w|) :
    |gaussD1 v F y| ≤ k / √v + Λ := by
  have hv0 : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have hs : 0 < √(v : ℝ) := Real.sqrt_pos.2 hv0
  have hq := Real.sq_sqrt v.coe_nonneg
  have hk : 0 ≤ k := by simpa using (abs_nonneg _).trans (h 0)
  obtain ⟨hi, he⟩ :=
    integral_even_quartic_gaussianReal v (k * (√v / 2)) (k * (2 * √v)⁻¹ + Λ) 0
  have hb := norm_integral_le_of_norm_le (f := fun w => w * F (y + w)) hi
    (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := mul_le_mul_of_nonneg_left (h w) (abs_nonneg w)
      have h2 := mul_le_mul_of_nonneg_left (abs_le_sqrt_add_sq_div hv w) hk
      have h3 : |w| * (k + Λ * |w|) = k * |w| + Λ * w ^ 2 := by
        rw [← sq_abs w]
        ring
      linarith)
  rw [he, Real.norm_eq_abs] at hb
  rw [gaussD1, abs_div, abs_of_pos hv0, div_le_iff₀ hv0]
  refine hb.trans (le_of_eq ?_)
  have e : (v : ℝ) = √v ^ 2 := hq.symm
  rw [show (k / √v + Λ) * (v : ℝ) = k / √v * v + Λ * v by ring,
    show k / √v * (v : ℝ) = k * √v by nth_rewrite 2 [e]; field_simp,
    show k * (√v / 2) + (k * (2 * √v)⁻¹ + Λ) * (v : ℝ) + 0 * (3 * (v : ℝ) ^ 2)
      = k * (√v / 2) + k * (2 * √v)⁻¹ * v + Λ * v by ring,
    show k * (2 * √v)⁻¹ * (v : ℝ) = k * √v / 2 by nth_rewrite 2 [e]; field_simp]
  ring

/-- If `|F(y + w)| ≤ k + Λ |w|` for all `w` then
`|gaussD2 v F y| ≤ (3 / 2) (k / v + Λ / √v)`. -/
theorem abs_gaussD2_le_of_affine {k Λ : ℝ} (hv : v ≠ 0) (hΛ : 0 ≤ Λ)
    (h : ∀ w, |F (y + w)| ≤ k + Λ * |w|) :
    |gaussD2 v F y| ≤ 3 / 2 * (k / v + Λ / √v) := by
  have hv0 : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  set q := √(v : ℝ) with hqd
  have hs : 0 < q := Real.sqrt_pos.2 hv0
  have hq : (v : ℝ) = q ^ 2 := (Real.sq_sqrt v.coe_nonneg).symm
  have hk : 0 ≤ k := by simpa using (abs_nonneg _).trans (h 0)
  obtain ⟨hi, he⟩ := integral_even_quartic_gaussianReal v (k + Λ * q / 2)
    (-(k / q ^ 2) - Λ / (2 * q)) (k / (2 * q ^ 4) + Λ / (2 * q ^ 3))
  have hb := norm_integral_le_of_norm_le (f := fun w => (w ^ 2 / v - 1) * F (y + w)) hi
    (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := mul_le_mul_of_nonneg_left (h w) (abs_nonneg (w ^ 2 / v - 1))
      refine h1.trans ?_
      rw [hq]
      set b := |w ^ 2 / q ^ 2 - 1| with hbd
      have hbs : b ^ 2 = (w ^ 2 / q ^ 2 - 1) ^ 2 := sq_abs _
      have h2 : b ≤ (1 + b ^ 2) / 2 := by nlinarith [sq_nonneg (b - 1)]
      have h3 : b * |w| ≤ q / 2 * (w ^ 2 / q ^ 2 + b ^ 2) := by
        have : q / 2 * (w ^ 2 / q ^ 2 + b ^ 2) - b * |w| = q / 2 * (|w| / q - b) ^ 2 := by
          rw [← sq_abs w]
          field_simp
          ring
        have : 0 ≤ q / 2 * (|w| / q - b) ^ 2 := by positivity
        linarith
      have h4 := add_le_add (mul_le_mul_of_nonneg_left h2 hk) (mul_le_mul_of_nonneg_left h3 hΛ)
      calc b * (k + Λ * |w|) = k * b + Λ * (b * |w|) := by ring
        _ ≤ _ := h4
        _ = _ := by
          rw [hbs]
          field_simp
          ring)
  rw [he, Real.norm_eq_abs] at hb
  rw [gaussD2, abs_div, abs_of_pos hv0, div_le_iff₀ hv0]
  refine hb.trans (le_of_eq ?_)
  rw [hq]
  field_simp
  ring

/-- A function bounded by `M` has Gaussian averages bounded by `M`. -/
theorem abs_gaussAvg_le {M : ℝ} (h : ∀ x, |F x| ≤ M) (v : ℝ≥0) (y : ℝ) :
    |gaussAvg v F y| ≤ M := by
  simpa using abs_gaussAvg_le_of_affine (v := v) (y := y) (Λ := 0) le_rfl
    fun w => by simpa using h (y + w)

/-- For `|F| ≤ M`, the first weighted average is at most `M / √v`. -/
theorem abs_gaussD1_le {M : ℝ} (hv : v ≠ 0) (h : ∀ x, |F x| ≤ M) (y : ℝ) :
    |gaussD1 v F y| ≤ M / √v := by
  simpa using abs_gaussD1_le_of_affine (y := y) (Λ := 0) hv fun w => by simpa using h (y + w)

/-- For `|F| ≤ M`, the second weighted average is at most `(3 / 2) M / v`. -/
theorem abs_gaussD2_le {M : ℝ} (hv : v ≠ 0) (h : ∀ x, |F x| ≤ M) (y : ℝ) :
    |gaussD2 v F y| ≤ 3 / 2 * (M / v) := by
  simpa using abs_gaussD2_le_of_affine (y := y) (Λ := 0) hv le_rfl
    fun w => by simpa using h (y + w)

/-- A function with values in `[a, b]` has Gaussian averages in `[a, b]`. -/
theorem gaussAvg_mem_Icc {a b : ℝ} (hF : Continuous F) (h : ∀ x, F x ∈ Set.Icc a b) (v : ℝ≥0)
    (y : ℝ) : gaussAvg v F y ∈ Set.Icc a b := by
  have hG : HasLinearGrowth F := .of_bounded hF fun x =>
    abs_le_max_abs_abs (h x).1 (h x).2
  have hi := hG.integrable_translate v y
  have h1 := integral_mono (integrable_const a) hi fun w => (h (y + w)).1
  have h2 := integral_mono hi (integrable_const b) fun w => (h (y + w)).2
  simp only [integral_const, probReal_univ, one_smul] at h1 h2
  exact ⟨h1, h2⟩

/-- The Gaussian average of a `K`-Lipschitz function is `K`-Lipschitz. -/
theorem lipschitzWith_gaussAvg {K : ℝ≥0} (hF : LipschitzWith K F) (v : ℝ≥0) :
    LipschitzWith K (gaussAvg v F) := by
  have hG := HasLinearGrowth.of_lipschitz hF
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, gaussAvg, gaussAvg,
    ← integral_sub (hG.integrable_translate v x) (hG.integrable_translate v y)]
  have h := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 v)
    (f := fun w => F (x + w) - F (y + w)) (C := K * dist x y) (ae_of_all _ fun w => by
      simpa [Real.dist_eq] using hF.dist_le_mul (x + w) (y + w))
  simpa using h

/-- The Gaussian average of a `K`-Lipschitz function is within `K √v` of the function. -/
theorem abs_gaussAvg_sub_le_of_lipschitz {K : ℝ≥0} (hF : LipschitzWith K F) (v : ℝ≥0) (y : ℝ) :
    |gaussAvg v F y - F y| ≤ K * √v := by
  have hG := HasLinearGrowth.of_lipschitz hF
  have h := abs_gaussAvg_le_of_affine (F := fun x => F x - F y) (v := v) (y := y) (k := 0)
    K.coe_nonneg fun w => by simpa [Real.dist_eq] using hF.dist_le_mul (y + w) y
  rw [gaussAvg_sub hG (.of_bounded continuous_const fun _ => le_rfl), gaussAvg_const] at h
  simpa using h

/-- For a `K`-Lipschitz function the first weighted average is at most `K`. -/
theorem abs_gaussD1_le_of_lipschitz {K : ℝ≥0} (hv : v ≠ 0) (hF : LipschitzWith K F) (y : ℝ) :
    |gaussD1 v F y| ≤ K := by
  have hG := HasLinearGrowth.of_lipschitz hF
  have h := abs_gaussD1_le_of_affine (F := fun x => F x - F y) (y := y) (k := 0) (Λ := K) hv
    fun w => by simpa [Real.dist_eq] using hF.dist_le_mul (y + w) y
  rw [gaussD1_sub hG (.of_bounded continuous_const fun _ => le_rfl), gaussD1_const] at h
  simpa using h

/-! ### The semigroup property -/

/-- **Semigroup property**: averaging with variances `s` and `v` in turn is averaging with
variance `v + s`. -/
theorem gaussAvg_gaussAvg (hF : HasLinearGrowth F) (v s : ℝ≥0) (y : ℝ) :
    gaussAvg v (gaussAvg s F) y = gaussAvg (v + s) F y := by
  have hc : gaussianReal 0 v ∗ gaussianReal 0 s = gaussianReal 0 (v + s) := by
    rw [gaussianReal_conv_gaussianReal, add_zero]
  have hi := hF.integrable_translate (v + s) y
  rw [← hc] at hi
  simp only [gaussAvg]
  rw [← hc, integral_conv hi]
  simp only [add_assoc]

end LevyStochCalc.Probability
