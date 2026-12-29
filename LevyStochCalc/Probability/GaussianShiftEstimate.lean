/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The finite shift of a product of centred Gaussian laws

Let `γ` be the product on `ℝ^d` of centred Gaussian laws of variance `v > 0`, and `s = η² / v`.
The law `γ` translated by `η e_j` has density `exp(η x_j / v − s / 2)` with respect to `γ`. For
`s ≤ 1` this density differs from `1 + η x_j / v` by at most `s` in `L²(γ)`, so for a function
`f` at distance at most `h` from a constant,

`|∫ (f(x + η e_j) − f(x)) dγ − (η / v) ∫ f(x) x_j dγ| ≤ s (∫ h² dγ)^{1/2}`.

## Main definitions

* `gaussianShiftDensity` — the density `x ↦ exp(η x / v − η² / (2 v))`.

## Main statements

* `map_add_single_pi_gaussianReal` — the law translated along a coordinate.
* `integral_sq_gaussianShiftDensity_sub_le` — the distance of the density to its linearisation.
* `abs_integral_shift_sub_le` — the finite shift estimate.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace LevyStochCalc.Probability

/-- The density of the centred Gaussian law of variance `v` translated by `η`, with respect to
the centred law. -/
noncomputable def gaussianShiftDensity (v : ℝ≥0) (η x : ℝ) : ℝ :=
  Real.exp (η * x / v - η ^ 2 / (2 * v))

variable {v : ℝ≥0} {η : ℝ}

theorem gaussianShiftDensity_nonneg (v : ℝ≥0) (η x : ℝ) : 0 ≤ gaussianShiftDensity v η x :=
  (Real.exp_pos _).le

@[fun_prop]
theorem measurable_gaussianShiftDensity (v : ℝ≥0) (η : ℝ) :
    Measurable (gaussianShiftDensity v η) := by
  unfold gaussianShiftDensity
  fun_prop

/-- The centred Gaussian law translated by `η` has density `gaussianShiftDensity v η`. -/
theorem gaussianReal_withDensity_shift (hv : v ≠ 0) (η : ℝ) :
    (gaussianReal 0 v).withDensity (fun x => ENNReal.ofReal (gaussianShiftDensity v η x))
      = gaussianReal η v := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul _ (measurable_gaussianPDF _ _)
      (measurable_gaussianShiftDensity v η).ennreal_ofReal]
  congr 1
  funext x
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  rw [gaussianPDFReal, gaussianPDFReal, gaussianShiftDensity, mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- **The product of centred Gaussian laws translated along the coordinate `j`** has density
`gaussianShiftDensity v η (x_j)`. -/
theorem map_add_single_pi_gaussianReal (hv : v ≠ 0) (η : ℝ) {d : ℕ} (j : Fin d) :
    (Measure.pi fun _ : Fin d => gaussianReal 0 v).map (fun x => x + Pi.single j η)
      = (Measure.pi fun _ : Fin d => gaussianReal 0 v).withDensity
          fun x => ENNReal.ofReal (gaussianShiftDensity v η (x j)) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, (Nat.succ_pred_eq_of_pos j.pos).symm⟩
  have hρ : Measurable fun x : Fin (m + 1) → ℝ =>
      ENNReal.ofReal (gaussianShiftDensity v η (x j)) := by fun_prop
  have hshift : Measurable fun x : Fin (m + 1) → ℝ => x + Pi.single j η := by fun_prop
  have hmp := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (m + 1) => gaussianReal 0 v) j).symm
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
  have he : ∀ a (y : Fin m → ℝ), e.symm (a, y) = j.insertNth a y := fun a y => rfl
  have hes : ∀ a (y : Fin m → ℝ), e.symm (a, y) + Pi.single j η = e.symm (a + η, y) := by
    intro a y
    rw [he, he]
    funext i
    refine Fin.succAboveCases j ?_ (fun i => ?_) i
    · simp
    · simp [Fin.succAbove_ne]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf hshift, lintegral_withDensity_eq_lintegral_mul _ hρ hf]
  refine (hmp.lintegral_comp (hf.comp hshift)).symm.trans
    (Eq.trans ?_ (hmp.lintegral_comp (hρ.mul hf)))
  refine (lintegral_prod_symm _ ((hf.comp hshift).comp e.symm.measurable).aemeasurable).trans
    (Eq.trans ?_ (lintegral_prod_symm _
      ((hρ.mul hf).comp e.symm.measurable).aemeasurable).symm)
  refine lintegral_congr fun y => ?_
  have hfy : Measurable fun a => f (e.symm (a, y)) :=
    hf.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
  have h1 : (gaussianReal 0 v).map (· + η)
      = (gaussianReal 0 v).withDensity
          fun x => ENNReal.ofReal (gaussianShiftDensity v η x) := by
    rw [gaussianReal_withDensity_shift hv, gaussianReal_map_add_const, zero_add]
  have h2 := lintegral_map (μ := gaussianReal 0 v) hfy (measurable_id.add_const η)
  simp only [id] at h2
  rw [h1, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hfy] at h2
  refine Eq.trans (lintegral_congr fun a => ?_) (h2.symm.trans (lintegral_congr fun a => ?_))
  · simp only [Function.comp_apply, hes]
  · simp only [Function.comp_apply, Pi.mul_apply, he, Fin.insertNth_apply_same]

/-- Exponentials of linear functions are square integrable for a Gaussian law. -/
theorem memLp_gaussianShiftDensity (v : ℝ≥0) (η : ℝ) :
    MemLp (gaussianShiftDensity v η) 2 (gaussianReal 0 v) := by
  rw [memLp_two_iff_integrable_sq (measurable_gaussianShiftDensity v η).aestronglyMeasurable]
  refine ((integrable_exp_mul_gaussianReal (μ := 0) (v := v) (2 * η / v)).const_mul
    (Real.exp (-(η ^ 2 / v)))).congr (ae_of_all _ fun x => ?_)
  simp only [gaussianShiftDensity]
  rw [← Real.exp_add, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The density of the translated law has integral one. -/
theorem integral_gaussianShiftDensity (hv : v ≠ 0) (η : ℝ) :
    ∫ x, gaussianShiftDensity v η x ∂gaussianReal 0 v = 1 := by
  have h := integral_withDensity_eq_integral_toReal_smul (μ := gaussianReal 0 v)
    (f := fun x => ENNReal.ofReal (gaussianShiftDensity v η x)) (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (fun _ => (1 : ℝ))
  rw [gaussianReal_withDensity_shift hv] at h
  simpa [ENNReal.toReal_ofReal (gaussianShiftDensity_nonneg _ _ _)] using h.symm

/-- The first moment of the density of the translated law is the translation. -/
theorem integral_gaussianShiftDensity_mul (hv : v ≠ 0) (η : ℝ) :
    ∫ x, gaussianShiftDensity v η x * x ∂gaussianReal 0 v = η := by
  have h := integral_withDensity_eq_integral_toReal_smul (μ := gaussianReal 0 v)
    (f := fun x => ENNReal.ofReal (gaussianShiftDensity v η x)) (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (fun x => x)
  rw [gaussianReal_withDensity_shift hv] at h
  simpa [ENNReal.toReal_ofReal (gaussianShiftDensity_nonneg _ _ _)] using h.symm

/-- The second moment of the density of the translated law. -/
theorem integral_sq_gaussianShiftDensity (hv : v ≠ 0) (η : ℝ) :
    ∫ x, gaussianShiftDensity v η x ^ 2 ∂gaussianReal 0 v = Real.exp (η ^ 2 / v) := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) (2 * η / v)
  rw [mgf] at h
  have e : ∀ x, gaussianShiftDensity v η x ^ 2
      = Real.exp (-(η ^ 2 / v)) * Real.exp (2 * η / v * id x) := fun x => by
    rw [gaussianShiftDensity, ← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    push_cast
    simp only [id]
    ring
  simp_rw [e]
  rw [integral_const_mul, h, ← Real.exp_add]
  congr 1
  field_simp
  ring

/-- **The density of the translated law and its linearisation**: for `s = η² / v ≤ 1`,
`∫ (exp(η x / v − s / 2) − 1 − η x / v)² dγ ≤ s²`. -/
theorem integral_sq_gaussianShiftDensity_sub_le (hv : v ≠ 0) (hη : η ^ 2 ≤ v) :
    ∫ x, (gaussianShiftDensity v η x - 1 - η / v * x) ^ 2 ∂gaussianReal 0 v
      ≤ (η ^ 2 / v) ^ 2 := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.mpr hv
  have hρ := memLp_gaussianShiftDensity v η
  have hx : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
  have h2 : ∫ x, x ^ 2 ∂gaussianReal 0 v = v := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
    rwa [variance_of_integral_eq_zero (by fun_prop) (by simp)] at h
  have i1 := hρ.integrable_sq
  have i2 := (hρ.integrable one_le_two).const_mul 2
  have i3 := (hρ.integrable_mul hx).const_mul (2 * (η / v))
  have i4 := hx.integrable_sq.const_mul ((η / v) ^ 2)
  have i5 := (hx.integrable one_le_two).const_mul (2 * (η / v))
  have i6 : Integrable (fun _ : ℝ => (1 : ℝ)) (gaussianReal 0 v) := integrable_const _
  have e : ∫ x, (gaussianShiftDensity v η x - 1 - η / v * x) ^ 2 ∂gaussianReal 0 v
      = Real.exp (η ^ 2 / v) - 1 - η ^ 2 / v := by
    calc _ = ∫ x, ((gaussianShiftDensity v η x ^ 2 - 2 * gaussianShiftDensity v η x
            - 2 * (η / v) * (gaussianShiftDensity v η x * x)) + ((η / v) ^ 2 * x ^ 2
            + 2 * (η / v) * x + 1)) ∂gaussianReal 0 v :=
          integral_congr_ae (ae_of_all _ fun x => by ring)
      _ = _ := by
          have a1 := integral_add ((i1.sub i2).sub i3) ((i4.add i5).add i6)
          have a2 := integral_sub (i1.sub i2) i3
          have a3 := integral_sub i1 i2
          have a4 := integral_add (i4.add i5) i6
          have a5 := integral_add i4 i5
          simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply] at a1 a2 a3 a4 a5
          rw [a1, a2, a3, a4, a5]
          have a6 : ∫ x, 2 * (η / v) * x ∂gaussianReal 0 v = 0 := by
            rw [integral_const_mul (2 * (η / v)) fun x : ℝ => x, integral_id_gaussianReal, mul_zero]
          rw [a6]
          simp only [integral_const_mul]
          rw [integral_sq_gaussianShiftDensity hv, integral_gaussianShiftDensity hv,
            integral_gaussianShiftDensity_mul hv, h2]
          simp only [integral_const, probReal_univ, smul_eq_mul]
          field_simp
          ring
  rw [e]
  refine (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le ?_)
  rw [abs_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ hη hv'.le

private theorem abs_integral_mul_le_sqrt {α : Type*} [MeasurableSpace α] {m : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 m) (hg : MemLp g 2 m) :
    |∫ x, f x * g x ∂m| ≤ √(∫ x, f x ^ 2 ∂m) * √(∫ x, g x ^ 2 ∂m) := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := m) (f := f) (g := g) Real.HolderConjugate.two_two
    (by simpa using hf) (by simpa using hg)
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at h
  refine (abs_integral_le_integral_abs).trans (le_of_eq_of_le ?_ h)
  simp only [abs_mul]

/-- **The finite shift estimate.** For `f` at distance at most `h` from a constant `c`, with `h`
square integrable for the product `γ` of centred Gaussian laws of variance `v`, and `η² ≤ v`,
`|∫ (f(x + η e_j) − f(x)) dγ − (η / v) ∫ f(x) x_j dγ| ≤ (η² / v) (∫ h² dγ)^{1/2}`. -/
theorem abs_integral_shift_sub_le (hv : v ≠ 0) (hη : η ^ 2 ≤ v) {d : ℕ} (j : Fin d)
    {f h : (Fin d → ℝ) → ℝ} (hf : Measurable f) {c : ℝ} (hfh : ∀ x, |f x - c| ≤ h x)
    (hh : MemLp h 2 (Measure.pi fun _ : Fin d => gaussianReal 0 v)) :
    |∫ x, (f (x + Pi.single j η) - f x) ∂(Measure.pi fun _ : Fin d => gaussianReal 0 v)
        - η / v * ∫ x, f x * x j ∂(Measure.pi fun _ : Fin d => gaussianReal 0 v)|
      ≤ η ^ 2 / v * √(∫ x, h x ^ 2 ∂(Measure.pi fun _ : Fin d => gaussianReal 0 v)) := by
  set γ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d => gaussianReal 0 v with hγ
  have hev : MeasurePreserving (fun x : Fin d → ℝ => x j) γ (gaussianReal 0 v) :=
    measurePreserving_eval (fun _ : Fin d => gaussianReal 0 v) j
  have hg : MemLp (fun x => f x - c) 2 γ :=
    hh.mono' (hf.sub_const c).aestronglyMeasurable (ae_of_all _ hfh)
  have hρ : MemLp (fun x : Fin d → ℝ => gaussianShiftDensity v η (x j)) 2 γ :=
    (memLp_gaussianShiftDensity v η).comp_measurePreserving hev
  have hx : MemLp (fun x : Fin d → ℝ => x j) 2 γ :=
    (memLp_id_gaussianReal (μ := 0) (v := v) 2).comp_measurePreserving hev
  have hx0 : ∫ x, x j ∂γ = 0 := by
    have := hev.map_eq ▸ integral_map (μ := γ) hev.measurable.aemeasurable
      (f := fun y : ℝ => y) (by fun_prop)
    rw [← this, integral_id_gaussianReal]
  have hb : MemLp (fun x : Fin d → ℝ => gaussianShiftDensity v η (x j) - 1 - η / v * x j) 2 γ :=
    (hρ.sub (memLp_const 1)).sub (hx.const_mul _)
  have hb2 : ∫ x, (gaussianShiftDensity v η (x j) - 1 - η / v * x j) ^ 2 ∂γ
      ≤ (η ^ 2 / v) ^ 2 := by
    have := hev.map_eq ▸ integral_map (μ := γ) hev.measurable.aemeasurable
      (f := fun y : ℝ => (gaussianShiftDensity v η y - 1 - η / v * y) ^ 2) (by fun_prop)
    rw [← this]
    exact integral_sq_gaussianShiftDensity_sub_le hv hη
  have hsm : Measurable fun x : Fin d → ℝ => x + Pi.single j η := by fun_prop
  -- the shifted integral
  have hs : ∫ x, (f (x + Pi.single j η) - c) ∂γ
      = ∫ x, gaussianShiftDensity v η (x j) * (f x - c) ∂γ := by
    rw [← integral_map (f := fun x => f x - c) hsm.aemeasurable
        (hf.sub_const c).aestronglyMeasurable, hγ,
      map_add_single_pi_gaussianReal hv η j, integral_withDensity_eq_integral_toReal_smul
        (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (gaussianShiftDensity_nonneg _ _ _), smul_eq_mul]
  have hsi : Integrable (fun x => f (x + Pi.single j η) - c) γ := by
    refine (integrable_map_measure (g := fun x => f x - c)
      (hf.sub_const c).aestronglyMeasurable hsm.aemeasurable).mp ?_
    rw [hγ, map_add_single_pi_gaussianReal hv η j, integrable_withDensity_iff_integrable_smul'
      (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (gaussianShiftDensity_nonneg _ _ _), smul_eq_mul]
    exact hρ.integrable_mul hg
  have hgi := hg.integrable one_le_two
  have hρg : Integrable (fun x => gaussianShiftDensity v η (x j) * (f x - c)) γ :=
    hρ.integrable_mul hg
  have hxg : Integrable (fun x => η / v * ((f x - c) * x j)) γ :=
    (hg.integrable_mul hx).const_mul (η / v)
  have e1 : ∫ x, (f (x + Pi.single j η) - f x) ∂γ
      = ∫ x, gaussianShiftDensity v η (x j) * (f x - c) ∂γ - ∫ x, (f x - c) ∂γ := by
    rw [← hs, ← integral_sub hsi hgi]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have e2 : ∫ x, f x * x j ∂γ = ∫ x, (f x - c) * x j ∂γ := by
    have h1 := integral_add (hg.integrable_mul hx) ((hx.integrable one_le_two).const_mul c)
    simp only [Pi.mul_apply] at h1
    rw [integral_const_mul, hx0, mul_zero, add_zero] at h1
    rw [← h1]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have e3 : ∫ x, (f (x + Pi.single j η) - f x) ∂γ - η / v * ∫ x, f x * x j ∂γ
      = ∫ x, (gaussianShiftDensity v η (x j) - 1 - η / v * x j) * (f x - c) ∂γ := by
    rw [e1, e2, ← integral_const_mul, ← integral_sub hρg hgi]
    refine (integral_sub (hρg.sub hgi) hxg).symm.trans
      (integral_congr_ae (ae_of_all _ fun x => ?_))
    simp only [Pi.sub_apply]
    ring
  rw [e3]
  refine (abs_integral_mul_le_sqrt hb hg).trans ?_
  have hle : ∫ x, (f x - c) ^ 2 ∂γ ≤ ∫ x, h x ^ 2 ∂γ :=
    integral_mono hg.integrable_sq hh.integrable_sq fun x => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hfh x) 2
  refine mul_le_mul ((Real.sqrt_le_sqrt hb2).trans (Real.sqrt_sq (by positivity)).le)
    (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg _) (by positivity)

end LevyStochCalc.Probability
