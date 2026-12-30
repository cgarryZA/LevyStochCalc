/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Probability.GaussianAverage
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Derivatives of Gaussian averages

For `F` continuous of linear growth and variance `t > 0`, the Gaussian average
`gaussAvg t F y = ∫ F(y + w) dγ_t(w)` is differentiable in `y` twice, with derivatives `gaussD1`
and `gaussD2`, and differentiable in `t` with derivative `gaussD2 / 2` (the heat equation). All
of them are jointly continuous in `(t, y)`, so the average is strictly differentiable in `(t, y)`.

## Main statements

* `hasDerivAt_gaussAvg`, `hasDerivAt_gaussD1` — the derivatives in `y`.
* `hasDerivAt_gaussAvg_of_deriv` — the average of a derivative, for any variance.
* `hasDerivAt_gaussAvg_var` — the derivative in the variance.
* `continuousAt_gaussAvg`, `continuousAt_gaussD1`, `continuousAt_gaussD2` — joint continuity.
* `hasStrictFDerivAt_gaussAvg`, `hasDerivAt_gaussAvg_comp` — joint strict differentiability and
  the chain rule along a curve `(s(y), y)`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace LevyStochCalc.Probability

variable {v : ℝ≥0} {F F' : ℝ → ℝ} {y t : ℝ}

/-! ### The heat kernel -/

/-- The centred Gaussian density of variance `t` at `z`. -/
noncomputable def heatKernel (t z : ℝ) : ℝ :=
  (√(2 * Real.pi * t))⁻¹ * Real.exp (-z ^ 2 / (2 * t))

/-- The heat kernel is nonnegative. -/
theorem heatKernel_nonneg (t z : ℝ) : 0 ≤ heatKernel t z := by
  unfold heatKernel
  positivity

/-- The derivative of the heat kernel in the space variable. -/
theorem hasDerivAt_heatKernel (ht : 0 < t) (z : ℝ) :
    HasDerivAt (heatKernel t) (-(z / t) * heatKernel t z) z := by
  have h : HasDerivAt (fun z : ℝ => -z ^ 2 / (2 * t)) (-(z / t)) z := by
    refine (((hasDerivAt_id z).pow 2).neg.div_const (2 * t)).congr_deriv ?_
    simp only [id]
    field_simp
    norm_num
  refine (h.exp.const_mul (√(2 * Real.pi * t))⁻¹).congr_deriv ?_
  rw [heatKernel]
  ring

/-- The heat equation for the heat kernel. -/
theorem hasDerivAt_heatKernel_var (ht : 0 < t) (z : ℝ) :
    HasDerivAt (fun t => heatKernel t z) (1 / 2 * ((z ^ 2 / t - 1) / t) * heatKernel t z) t := by
  have hp : 0 < 2 * Real.pi * t := by positivity
  have hs : 0 < √(2 * Real.pi * t) := Real.sqrt_pos.2 hp
  have hq := Real.sq_sqrt hp.le
  have h1 := (((hasDerivAt_id t).const_mul (2 * Real.pi)).sqrt hp.ne').inv hs.ne'
  have h2 := ((((hasDerivAt_id t).const_mul 2).fun_inv (by positivity)).const_mul (-z ^ 2)).exp
  refine (h1.mul h2).congr_deriv ?_
  simp only [id, heatKernel, Pi.inv_apply, mul_one, div_eq_mul_inv]
  rw [hq]
  field_simp
  ring

/-- The heat kernel is jointly continuous at positive times. -/
theorem continuousAt_heatKernel {p : ℝ × ℝ} (hp : 0 < p.1) :
    ContinuousAt (fun p : ℝ × ℝ => heatKernel p.1 p.2) p := by
  unfold heatKernel
  have h1 : √(2 * Real.pi * p.1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h2 : 2 * p.1 ≠ 0 := by positivity
  fun_prop (disch := assumption)

/-- The heat kernel is continuous in the space variable. -/
theorem continuous_heatKernel (t : ℝ) : Continuous (heatKernel t) := by
  unfold heatKernel
  fun_prop

/-- Weighted Gaussian averages as integrals against the heat kernel. -/
theorem integral_mul_gaussianReal_eq_heatKernel (ht : 0 < t) (m F : ℝ → ℝ) (y : ℝ) :
    ∫ w, m w * F (y + w) ∂gaussianReal 0 t.toNNReal
      = ∫ x, m (x - y) * heatKernel t (x - y) * F x := by
  rw [integral_gaussianReal_eq_integral_smul (Real.toNNReal_pos.2 ht).ne',
    ← integral_sub_right_eq_self _ y]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul, gaussianPDFReal, heatKernel, Real.coe_toNNReal t ht.le, sub_zero,
    add_sub_cancel]
  ring

/-- The envelope is integrable. -/
theorem integrable_exp_neg_abs_sub (y : ℝ) : Integrable fun x : ℝ => Real.exp (-|x - y|) := by
  have h : Integrable fun x : ℝ => Real.exp (-|x|) := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    refine IntegrableOn.union ((integrableOn_exp_Iic 0).congr_fun (fun x hx => ?_)
      measurableSet_Iic) ((integrableOn_exp_neg_Ioi 0).congr_fun (fun x hx => ?_)
      measurableSet_Ioi)
    · rw [abs_of_nonpos hx, neg_neg]
    · rw [abs_of_pos hx]
  exact h.comp_sub_right y

/-- A common integrable envelope for the heat kernel, against a quadratic weight and a function
of linear growth, for variances in a compact subset of `(0, ∞)` and centres near `y₀`. -/
theorem exists_heatKernel_envelope (hF : HasLinearGrowth F) {v₁ v₂ : ℝ} (hv₁ : 0 < v₁)
    (hv₂ : v₁ ≤ v₂) {A : ℝ} (hA : 0 ≤ A) (y₀ : ℝ) :
    ∃ C, ∀ t ∈ Set.Icc v₁ v₂, ∀ y, |y - y₀| ≤ 1 → ∀ x m, |m| ≤ A * (1 + |x - y|) ^ 2 →
      ‖m * heatKernel t (x - y) * F x‖ ≤ C * Real.exp (-|x - y₀|) := by
  obtain ⟨a, ha, hab⟩ := hF.exists_translate_bound
  have h2 : 0 < v₂ := hv₁.trans_le hv₂
  refine ⟨A * (√(2 * Real.pi * v₁))⁻¹ * (a * (2 + |y₀|)) * 6 * Real.exp (2 + 2 * v₂),
    fun t ht y hy x m hm => ?_⟩
  have ht0 : 0 < t := hv₁.trans_le ht.1
  set z := |x - y| with hz
  have hz0 : 0 ≤ z := abs_nonneg _
  have hFx : |F x| ≤ a * (2 + |y₀|) * (1 + z) := by
    have h := hab y (x - y)
    rw [add_sub_cancel] at h
    have h3 : |y| ≤ 1 + |y₀| := by linarith [abs_sub_abs_le_abs_sub y y₀]
    have h4 := mul_le_mul_of_nonneg_left h3 ha
    have h5 : 0 ≤ a * (1 + |y₀|) * z := by positivity
    nlinarith
  have hK : heatKernel t (x - y)
      ≤ (√(2 * Real.pi * v₁))⁻¹ * Real.exp (2 * v₂ - 2 * z) := by
    unfold heatKernel
    refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    · exact inv_anti₀ (Real.sqrt_pos.2 (by positivity))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht.1 (by positivity)))
    · rw [← sq_abs (x - y), ← hz, neg_div, neg_le, neg_sub, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (z - 2 * t), mul_nonneg hz0 (sub_nonneg.2 ht.2), ht.2]
  have hp : (1 + z) ^ 3 ≤ 6 * Real.exp (1 + z) := by
    have h := Real.pow_div_factorial_le_exp (1 + z) (by positivity) 3
    rw [div_le_iff₀ (by positivity)] at h
    norm_num [Nat.factorial] at h
    linarith
  have hd : |x - y₀| ≤ z + 1 := by
    have := abs_sub_le x y y₀
    linarith
  have he : Real.exp (2 * v₂ - 2 * z) * Real.exp (1 + z)
      ≤ Real.exp (2 + 2 * v₂) * Real.exp (-|x - y₀|) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (heatKernel_nonneg _ _)]
  calc |m| * heatKernel t (x - y) * |F x|
      ≤ (A * (1 + z) ^ 2) * ((√(2 * Real.pi * v₁))⁻¹ * Real.exp (2 * v₂ - 2 * z))
          * (a * (2 + |y₀|) * (1 + z)) := by
        have := heatKernel_nonneg t (x - y)
        gcongr
    _ = A * (√(2 * Real.pi * v₁))⁻¹ * (a * (2 + |y₀|))
          * (Real.exp (2 * v₂ - 2 * z) * (1 + z) ^ 3) := by ring
    _ ≤ A * (√(2 * Real.pi * v₁))⁻¹ * (a * (2 + |y₀|))
          * (6 * (Real.exp (2 + 2 * v₂) * Real.exp (-|x - y₀|))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc _ ≤ Real.exp (2 * v₂ - 2 * z) * (6 * Real.exp (1 + z)) := by gcongr
          _ = 6 * (Real.exp (2 * v₂ - 2 * z) * Real.exp (1 + z)) := by ring
          _ ≤ _ := by gcongr
    _ = _ := by ring

/-! ### The three averages as heat-kernel integrals -/

/-- The Gaussian average as an integral against the heat kernel. -/
theorem gaussAvg_eq_heatKernel (ht : 0 < t) (F : ℝ → ℝ) (y : ℝ) :
    gaussAvg t.toNNReal F y = ∫ x, 1 * heatKernel t (x - y) * F x := by
  simpa [gaussAvg] using integral_mul_gaussianReal_eq_heatKernel ht (fun _ => 1) F y

/-- The first weighted average as an integral against the heat kernel. -/
theorem gaussD1_eq_heatKernel (ht : 0 < t) (F : ℝ → ℝ) (y : ℝ) :
    gaussD1 t.toNNReal F y = ∫ x, (x - y) / t * heatKernel t (x - y) * F x := by
  rw [gaussD1, integral_mul_gaussianReal_eq_heatKernel ht (fun w => w) F y,
    Real.coe_toNNReal t ht.le, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  ring

/-- The second weighted average as an integral against the heat kernel. -/
theorem gaussD2_eq_heatKernel (ht : 0 < t) (F : ℝ → ℝ) (y : ℝ) :
    gaussD2 t.toNNReal F y
      = ∫ x, ((x - y) ^ 2 / t - 1) / t * heatKernel t (x - y) * F x := by
  rw [gaussD2, integral_mul_gaussianReal_eq_heatKernel ht
    (fun w => w ^ 2 / t.toNNReal - 1) F y, Real.coe_toNNReal t ht.le, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  ring

/-- The weight of the first derivative is at most quadratic. -/
theorem abs_div_le_quadratic {v₁ : ℝ} (hv₁ : 0 < v₁) (ht : v₁ ≤ t) (z : ℝ) :
    |z / t| ≤ (1 + v₁⁻¹) ^ 2 * (1 + |z|) ^ 2 := by
  have ht0 : 0 < t := hv₁.trans_le ht
  have hi : t⁻¹ ≤ v₁⁻¹ := inv_anti₀ hv₁ ht
  have hi0 : 0 < v₁⁻¹ := inv_pos.2 hv₁
  rw [div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.2 ht0)]
  calc |z| * t⁻¹ ≤ (1 + |z|) ^ 2 * (1 + v₁⁻¹) ^ 2 := by
        refine mul_le_mul ?_ ?_ (inv_pos.2 ht0).le (by positivity)
        · nlinarith [abs_nonneg z]
        · nlinarith
    _ = _ := mul_comm _ _

/-- The weight of the second derivative is at most quadratic. -/
theorem abs_sq_div_sub_one_div_le_quadratic {v₁ : ℝ} (hv₁ : 0 < v₁) (ht : v₁ ≤ t) (z : ℝ) :
    |(z ^ 2 / t - 1) / t| ≤ (1 + v₁⁻¹) ^ 2 * (1 + |z|) ^ 2 := by
  have ht0 : 0 < t := hv₁.trans_le ht
  have hi : t⁻¹ ≤ v₁⁻¹ := inv_anti₀ hv₁ ht
  have hi0 : 0 < v₁⁻¹ := inv_pos.2 hv₁
  have ht1 : 0 < t⁻¹ := inv_pos.2 ht0
  rw [div_eq_mul_inv _ t, abs_mul, abs_of_pos ht1]
  have h1 : |z ^ 2 / t - 1| ≤ (1 + |z|) ^ 2 * (1 + v₁⁻¹) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_one, div_eq_mul_inv, abs_mul, abs_of_pos ht1, abs_of_nonneg (sq_nonneg z)]
    have h2 : z ^ 2 * t⁻¹ ≤ z ^ 2 * v₁⁻¹ := mul_le_mul_of_nonneg_left hi (sq_nonneg z)
    have h3 : 0 ≤ |z| * v₁⁻¹ := by positivity
    nlinarith [abs_nonneg z, sq_abs z]
  calc |z ^ 2 / t - 1| * t⁻¹ ≤ (1 + |z|) ^ 2 * (1 + v₁⁻¹) * (1 + v₁⁻¹) :=
        mul_le_mul h1 (by linarith) ht1.le (by positivity)
    _ = _ := by ring

/-! ### Differentiation -/

private theorem hasDerivAt_heatKernel_integral (hF : HasLinearGrowth F) (ht : 0 < t)
    {m m' : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A) (hm : Continuous m) (hm' : Continuous m')
    (hmA : ∀ z, |m z| ≤ A * (1 + |z|) ^ 2) (hmA' : ∀ z, |m' z| ≤ A * (1 + |z|) ^ 2)
    (hd : ∀ z, HasDerivAt (fun z => m z * heatKernel t z) (-(m' z * heatKernel t z)) z) (y : ℝ) :
    HasDerivAt (fun y => ∫ x, m (x - y) * heatKernel t (x - y) * F x)
      (∫ x, m' (x - y) * heatKernel t (x - y) * F x) y := by
  obtain ⟨C, hC⟩ := exists_heatKernel_envelope hF ht le_rfl hA y
  have hKc := continuous_heatKernel t
  have hFc := hF.continuous
  have hbi := (integrable_exp_neg_abs_sub y).const_mul C
  have hme : ∀ (n : ℝ → ℝ) (_ : Continuous n) (y : ℝ),
      AEStronglyMeasurable (fun x => n (x - y) * heatKernel t (x - y) * F x) volume :=
    fun n hn y => Continuous.aestronglyMeasurable (by fun_prop)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.closedBall_mem_nhds y one_pos)
    (F' := fun y x => m' (x - y) * heatKernel t (x - y) * F x)
    (Eventually.of_forall fun y' => hme m hm y') (hbi.mono' (hme m hm y) (ae_of_all _ fun x =>
      hC t ⟨le_rfl, le_rfl⟩ y (by simp) x _ (hmA _))) (hme m' hm' y) (ae_of_all _ fun x y' hy' =>
      hC t ⟨le_rfl, le_rfl⟩ y' (by simpa [Real.dist_eq] using hy') x _ (hmA' _)) hbi
    (ae_of_all _ fun x y' _ => ?_)).2
  have h := ((hd (x - y')).comp y' ((hasDerivAt_id y').const_sub x)).mul_const (F x)
  exact h.congr_deriv (by ring)

/-- The first derivative of the Gaussian average in the base point. -/
theorem hasDerivAt_gaussAvg (hv : v ≠ 0) (hF : HasLinearGrowth F) (y : ℝ) :
    HasDerivAt (gaussAvg v F) (gaussD1 v F y) y := by
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, t.toNNReal = v := ⟨v, Real.toNNReal_coe⟩
  have ht : 0 < t := Real.toNNReal_pos.1 (pos_iff_ne_zero.2 hv)
  rw [gaussD1_eq_heatKernel ht, funext (gaussAvg_eq_heatKernel ht F)]
  have hi : 0 < t⁻¹ := inv_pos.2 ht
  refine hasDerivAt_heatKernel_integral hF ht (A := (1 + t⁻¹) ^ 2) (m := fun _ => 1)
    (m' := fun z => z / t) (by positivity) (by fun_prop) (by fun_prop) (fun z => ?_)
    (abs_div_le_quadratic ht le_rfl) (fun z => ?_) y
  · rw [abs_one]
    have h1 : 1 ≤ (1 + t⁻¹) ^ 2 := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ (1 + |z|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg z])
    nlinarith
  · exact ((hasDerivAt_heatKernel ht z).const_mul 1).congr_deriv (by ring)

/-- The second derivative of the Gaussian average in the base point. -/
theorem hasDerivAt_gaussD1 (hv : v ≠ 0) (hF : HasLinearGrowth F) (y : ℝ) :
    HasDerivAt (gaussD1 v F) (gaussD2 v F y) y := by
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, t.toNNReal = v := ⟨v, Real.toNNReal_coe⟩
  have ht : 0 < t := Real.toNNReal_pos.1 (pos_iff_ne_zero.2 hv)
  rw [gaussD2_eq_heatKernel ht, funext (gaussD1_eq_heatKernel ht F)]
  refine hasDerivAt_heatKernel_integral hF ht (A := (1 + t⁻¹) ^ 2) (m := fun z => z / t)
    (m' := fun z => (z ^ 2 / t - 1) / t) (by positivity) (by fun_prop) (by fun_prop)
    (abs_div_le_quadratic ht le_rfl) (abs_sq_div_sub_one_div_le_quadratic ht le_rfl)
    (fun z => ?_) y
  refine (((hasDerivAt_id z).div_const t).mul (hasDerivAt_heatKernel ht z)).congr_deriv ?_
  simp only [id]
  ring

/-- **Heat equation**: the derivative of the Gaussian average in the variance is half its second
derivative in the base point. -/
theorem hasDerivAt_gaussAvg_var (ht : 0 < t) (hF : HasLinearGrowth F) (y : ℝ) :
    HasDerivAt (fun t : ℝ => gaussAvg t.toNNReal F y) (1 / 2 * gaussD2 t.toNNReal F y) t := by
  have h2 : 0 < t / 2 := by positivity
  obtain ⟨C, hC⟩ := exists_heatKernel_envelope hF h2 (by linarith : t / 2 ≤ 2 * t)
    (A := (1 + (t / 2)⁻¹) ^ 2) (by positivity) y
  have hFc := hF.continuous
  have hbi := (integrable_exp_neg_abs_sub y).const_mul C
  have hs : Set.Icc (t / 2) (2 * t) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hKc := continuous_heatKernel
  have h1A : ∀ z : ℝ, |(1 : ℝ)| ≤ (1 + (t / 2)⁻¹) ^ 2 * (1 + |z|) ^ 2 := fun z => by
    have h0 : 0 < (t / 2)⁻¹ := inv_pos.2 h2
    have h1 : 1 ≤ (1 + (t / 2)⁻¹) ^ 2 := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ (1 + |z|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg z])
    rw [abs_one]
    nlinarith
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (F := fun t x => 1 * heatKernel t (x - y) * F x)
    (F' := fun t x => 1 / 2 * (((x - y) ^ 2 / t - 1) / t * heatKernel t (x - y) * F x))
    (bound := fun x => C * Real.exp (-|x - y|))
    (Eventually.of_forall fun t' => Continuous.aestronglyMeasurable (by
      have := hKc t'
      fun_prop))
    (hbi.mono' (Continuous.aestronglyMeasurable (by have := hKc t; fun_prop))
      (ae_of_all _ fun x => hC t ⟨by linarith, by linarith⟩ y (by simp) x _ (h1A _)))
    (Continuous.aestronglyMeasurable (by have := hKc t; fun_prop))
    (ae_of_all _ fun x t' ht' => ?_) hbi (ae_of_all _ fun x t' ht' => ?_)).2
  · rw [integral_const_mul, ← gaussD2_eq_heatKernel ht] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with t' ht'
    exact gaussAvg_eq_heatKernel ht' F y
  · have := hC t' ht' y (by simp) x _ (abs_sq_div_sub_one_div_le_quadratic h2 ht'.1 (x - y))
    have h0 := norm_nonneg (((x - y) ^ 2 / t' - 1) / t' * heatKernel t' (x - y) * F x)
    have h3 : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
    rw [norm_mul, h3]
    linarith
  · have h := (((hasDerivAt_heatKernel_var (h2.trans_le ht'.1) (x - y)).const_mul 1).mul_const
      (F x))
    exact h.congr_deriv (by ring)

/-- Differentiation under the Gaussian average, for every variance: if `F` has the continuous
derivative `F'` of linear growth, then `gaussAvg v F` has derivative `gaussAvg v F'`. -/
theorem hasDerivAt_gaussAvg_of_deriv (hF : HasLinearGrowth F) (hF' : HasLinearGrowth F')
    (hd : ∀ x, HasDerivAt F (F' x) x) (v : ℝ≥0) (y : ℝ) :
    HasDerivAt (gaussAvg v F) (gaussAvg v F' y) y := by
  obtain ⟨a, ha, hab⟩ := hF'.exists_translate_bound
  have hbi : Integrable (fun w => a * (2 + |y|) + a * |w|) (gaussianReal 0 v) := by
    have h := (integrable_pow_gaussianReal_zero v 1).abs.const_mul a
    simp only [pow_one] at h
    exact (integrable_const _).add h
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.closedBall_mem_nhds y one_pos)
    (F := fun y w => F (y + w)) (F' := fun y w => F' (y + w))
    (Eventually.of_forall fun y' => (hF.integrable_translate v y').aestronglyMeasurable)
    (hF.integrable_translate v y) (hF'.integrable_translate v y).aestronglyMeasurable
    (ae_of_all _ fun w y' hy' => (hab y' w).trans ?_) hbi
    (ae_of_all _ fun w y' _ => (hd (y' + w)).comp_add_const y' w)).2
  rw [Metric.mem_closedBall, Real.dist_eq] at hy'
  have h1 : 1 + |y'| ≤ 2 + |y| := by linarith [abs_sub_abs_le_abs_sub y' y]
  linarith [mul_le_mul_of_nonneg_left h1 ha]

/-! ### Joint continuity and strict differentiability -/

private theorem continuousAt_heatKernel_integral (hF : HasLinearGrowth F) {p : ℝ × ℝ}
    (hp : 0 < p.1) {m : ℝ → ℝ → ℝ} (hm : ∀ q : ℝ × ℝ, 0 < q.1 →
      ContinuousAt (fun q : ℝ × ℝ => m q.1 q.2) q)
    (hmA : ∀ t z, p.1 / 2 ≤ t → |m t z| ≤ (1 + (p.1 / 2)⁻¹) ^ 2 * (1 + |z|) ^ 2) :
    ContinuousAt (fun q : ℝ × ℝ => ∫ x, m q.1 (x - q.2) * heatKernel q.1 (x - q.2) * F x) p := by
  have h2 : 0 < p.1 / 2 := by positivity
  obtain ⟨C, hC⟩ := exists_heatKernel_envelope hF h2 (by linarith : p.1 / 2 ≤ 2 * p.1)
    (A := (1 + (p.1 / 2)⁻¹) ^ 2) (by positivity) p.2
  have hs : ∀ᶠ q in 𝓝 p, q.1 ∈ Set.Icc (p.1 / 2) (2 * p.1) ∧ q.2 ∈ Metric.closedBall p.2 1 :=
    (continuousAt_fst.eventually (Icc_mem_nhds (by linarith) (by linarith))).and
      (continuousAt_snd.eventually (Metric.closedBall_mem_nhds _ one_pos))
  have hc : ∀ (q : ℝ × ℝ) (x : ℝ), 0 < q.1 → ContinuousAt (fun r : (ℝ × ℝ) × ℝ =>
      m r.1.1 (r.2 - r.1.2) * heatKernel r.1.1 (r.2 - r.1.2) * F r.2) (q, x) := by
    intro q x hq
    have hg : ContinuousAt (fun r : (ℝ × ℝ) × ℝ => (r.1.1, r.2 - r.1.2)) (q, x) := by fun_prop
    exact ((ContinuousAt.comp (f := fun r : (ℝ × ℝ) × ℝ => (r.1.1, r.2 - r.1.2))
      (hm (q.1, x - q.2) hq) hg).mul (ContinuousAt.comp
      (f := fun r : (ℝ × ℝ) × ℝ => (r.1.1, r.2 - r.1.2))
      (continuousAt_heatKernel (p := (q.1, x - q.2)) hq) hg)).mul
      (hF.continuous.continuousAt.comp continuousAt_snd)
  refine continuousAt_of_dominated (bound := fun x => C * Real.exp (-|x - p.2|)) ?_ ?_
    ((integrable_exp_neg_abs_sub p.2).const_mul C) (ae_of_all _ fun x => ?_)
  · filter_upwards [hs] with q hq
    refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.2 fun x => ?_)
    exact ContinuousAt.comp (f := fun x : ℝ => (q, x)) (hc q x (h2.trans_le hq.1.1))
      (by fun_prop)
  · filter_upwards [hs] with q hq
    exact ae_of_all _ fun x => hC q.1 hq.1 q.2 (by simpa [Real.dist_eq] using hq.2) x _
      (hmA _ _ hq.1.1)
  · exact ContinuousAt.comp (f := fun q : ℝ × ℝ => (q, x)) (hc p x hp) (by fun_prop)

private theorem continuousAt_congr_pos {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : 0 < p.1)
    (h : ∀ q : ℝ × ℝ, 0 < q.1 → f q = g q) (hg : ContinuousAt g p) : ContinuousAt f p := by
  refine hg.congr ?_
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hp)] with q hq
  exact (h q hq).symm

/-- The first derivative is jointly continuous in the variance and the base point. -/
theorem continuousAt_gaussD1 (hF : HasLinearGrowth F) {p : ℝ × ℝ} (hp : 0 < p.1) :
    ContinuousAt (fun q : ℝ × ℝ => gaussD1 q.1.toNNReal F q.2) p := by
  refine continuousAt_congr_pos hp (fun q hq => gaussD1_eq_heatKernel hq F q.2)
    (continuousAt_heatKernel_integral hF hp (m := fun t z => z / t) (fun q hq => ?_)
      fun t z ht => abs_div_le_quadratic (by positivity) ht z)
  have := hq.ne'
  fun_prop (disch := assumption)

/-- The second derivative is jointly continuous in the variance and the base point. -/
theorem continuousAt_gaussD2 (hF : HasLinearGrowth F) {p : ℝ × ℝ} (hp : 0 < p.1) :
    ContinuousAt (fun q : ℝ × ℝ => gaussD2 q.1.toNNReal F q.2) p := by
  refine continuousAt_congr_pos hp (fun q hq => gaussD2_eq_heatKernel hq F q.2)
    (continuousAt_heatKernel_integral hF hp (m := fun t z => (z ^ 2 / t - 1) / t)
      (fun q hq => ?_)
      fun t z ht => abs_sq_div_sub_one_div_le_quadratic (by positivity) ht z)
  have := hq.ne'
  fun_prop (disch := assumption)

/-- The Gaussian average is strictly differentiable in the variance and the base point. -/
theorem hasStrictFDerivAt_gaussAvg (hF : HasLinearGrowth F) {p : ℝ × ℝ} (hp : 0 < p.1) :
    HasStrictFDerivAt (fun q : ℝ × ℝ => gaussAvg q.1.toNNReal F q.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ (1 / 2 * gaussD2 p.1.toNNReal F p.2)).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ (gaussD1 p.1.toNNReal F p.2))) p := by
  have hpos : ∀ᶠ q : ℝ × ℝ in 𝓝 p, 0 < q.1 := continuousAt_fst.eventually (lt_mem_nhds hp)
  refine hasStrictFDerivAt_uncurry_coprod (f := fun t y => gaussAvg t.toNNReal F y)
    (f₁ := fun t y => ContinuousLinearMap.toSpanSingleton ℝ (1 / 2 * gaussD2 t.toNNReal F y))
    (f₂ := fun t y => ContinuousLinearMap.toSpanSingleton ℝ (gaussD1 t.toNNReal F y)) ?_ ?_ ?_ ?_
  · filter_upwards [hpos] with q hq
    exact (hasDerivAt_gaussAvg_var hq hF q.2).hasFDerivAt
  · filter_upwards [hpos] with q hq
    exact (hasDerivAt_gaussAvg (Real.toNNReal_pos.2 hq).ne' hF q.2).hasFDerivAt
  · exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.continuousAt.comp
      ((continuousAt_gaussD2 hF hp).const_mul _)
  · exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.continuousAt.comp
      (continuousAt_gaussD1 hF hp)

/-- The Gaussian average is jointly continuous in the variance and the base point. -/
theorem continuousAt_gaussAvg (hF : HasLinearGrowth F) {p : ℝ × ℝ} (hp : 0 < p.1) :
    ContinuousAt (fun q : ℝ × ℝ => gaussAvg q.1.toNNReal F q.2) p :=
  (hasStrictFDerivAt_gaussAvg hF hp).hasFDerivAt.continuousAt

/-- **Chain rule** for a Gaussian average whose variance depends on the base point. -/
theorem hasDerivAt_gaussAvg_comp (hF : HasLinearGrowth F) {s : ℝ → ℝ} {s' : ℝ}
    (hs : HasDerivAt s s' y) (hsy : 0 < s y) :
    HasDerivAt (fun y => gaussAvg (s y).toNNReal F y)
      (gaussD1 (s y).toNNReal F y + s' * (1 / 2 * gaussD2 (s y).toNNReal F y)) y := by
  have hc : HasDerivAt (fun y => (s y, y)) (s', 1) y := hs.prodMk (hasDerivAt_id y)
  have h := HasFDerivAt.comp_hasDerivAt (f := fun y => (s y, y)) y
    (hasStrictFDerivAt_gaussAvg hF (p := (s y, y)) hsy).hasFDerivAt hc
  refine h.congr_deriv ?_
  simp [ContinuousLinearMap.coprod_apply]
  ring

end LevyStochCalc.Probability
