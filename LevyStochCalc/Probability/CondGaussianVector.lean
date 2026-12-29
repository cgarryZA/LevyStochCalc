/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Probability.GaussianShiftEstimate
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Moments.Variance

/-!
# The finite shift of a conditionally Gaussian vector

Let `X = (X_1, …, X_d)` be centred Gaussian with independent coordinates of variance `v`, jointly
independent of a σ-algebra `m`, let `ℓ` be an `m`-measurable random vector of `ℝⁿ`, let
`σ_1, …, σ_d ∈ ℝⁿ` and `L = ℓ + ∑_i X_i σ_i`. For `F : ℝⁿ → ℝ` `K`-Lipschitz, `G` bounded and
`m`-measurable and `η² ≤ v`,

`|𝔼[G (F(L + η σ_j) − F(L))] − (η / v) 𝔼[G F(L) X_j]| ≤ (η² / v) K (v ∑_i ‖σ_i‖²)^{1/2} 𝔼|G|`.

## Main definitions

* `IsCondGaussianVector` — the characters of a Gaussian vector over the sets of `m`.

## Main statements

* `IsCondGaussianVector.map_prod` — the joint law with an `m`-measurable variable.
* `integral_norm_sum_smul_sq` — the second moment of `∑_i x_i σ_i`.
* `IsCondGaussianVector.abs_integral_mul_shift_sub_le` — the estimate above.
-/

open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal

namespace LevyStochCalc.Probability

/-- `X` is a centred Gaussian vector with independent coordinates of variance `v`, independent of
the σ-algebra `m`: its characters over the sets of `m`. -/
def IsCondGaussianVector {Ω : Type*} (m : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) {d : ℕ} (X : Fin d → Ω → ℝ) (v : ℝ≥0) : Prop :=
  ∀ A, MeasurableSet[m] A → ∀ u : Fin d → ℝ,
    ∫ ω in A, cexp (((∑ i, u i * X i ω : ℝ) : ℂ) * I) ∂P
      = P.real A * cexp (((-(v * (∑ i, u i ^ 2) / 2) : ℝ) : ℂ))

private theorem memLp_smul_const {α V : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : α → ℝ} (hf : MemLp f 2 μ) (y : V) :
    MemLp (fun x => f x • y) 2 μ :=
  (ContinuousLinearMap.toSpanSingleton ℝ y).comp_memLp' hf

/-- The second moment of a linear image of a product of centred Gaussian laws. -/
theorem integral_norm_sum_smul_sq (v : ℝ≥0) {d n : ℕ} (σ : Fin d → EuclideanSpace ℝ (Fin n)) :
    ∫ x, ‖∑ i, x i • σ i‖ ^ 2 ∂(Measure.pi fun _ : Fin d => gaussianReal 0 v)
      = v * ∑ i, ‖σ i‖ ^ 2 := by
  set γ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d => gaussianReal 0 v
  have hev : ∀ i, MeasurePreserving (fun x : Fin d → ℝ => x i) γ (gaussianReal 0 v) :=
    measurePreserving_eval (fun _ : Fin d => gaussianReal 0 v)
  have hx : ∀ i, MemLp (fun x : Fin d → ℝ => x i) 2 γ := fun i =>
    (memLp_id_gaussianReal (μ := 0) (v := v) 2).comp_measurePreserving (hev i)
  have hx0 : ∀ i, ∫ x, x i ∂γ = 0 := fun i => by
    have := (hev i).map_eq ▸ integral_map (μ := γ) (hev i).measurable.aemeasurable
      (f := fun y : ℝ => y) (by fun_prop)
    rw [← this, integral_id_gaussianReal]
  have hs : ∀ a : Fin n, MemLp (fun x : Fin d → ℝ => ∑ i, x i * σ i a) 2 γ := fun a =>
    memLp_finsetSum _ fun i _ => (hx i).mul_const _
  have key : ∀ a : Fin n, ∫ x, (∑ i, x i * σ i a) ^ 2 ∂γ = v * ∑ i, σ i a ^ 2 := fun a => by
    have h := variance_sum_pi (μ := fun _ : Fin d => gaussianReal 0 v)
      (X := fun i y => y * σ i a) fun i => (memLp_id_gaussianReal (μ := 0) (v := v) 2).mul_const _
    have h0 : ∫ x, (∑ i, fun x : Fin d → ℝ => x i * σ i a) x ∂γ = 0 := by
      simp only [Finset.sum_apply]
      rw [integral_finsetSum _ fun i _ => ((hx i).mul_const _).integrable one_le_two]
      exact Finset.sum_eq_zero fun i _ => by rw [integral_mul_const, hx0, zero_mul]
    rw [variance_of_integral_eq_zero (by fun_prop) h0] at h
    simp only [Finset.sum_apply] at h
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [variance_mul_const, variance_fun_id_gaussianReal, mul_comm]
  calc _ = ∫ x, ∑ a, (∑ i, x i * σ i a) ^ 2 ∂γ := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [EuclideanSpace.real_norm_sq_eq, WithLp.ofLp_sum, Finset.sum_apply,
          PiLp.smul_apply, smul_eq_mul]
    _ = _ := by
        rw [integral_finsetSum _ fun a _ => (hs a).integrable_sq]
        simp only [key, ← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]
        rw [Finset.sum_comm]

/-- A linear image of a product of centred Gaussian laws is square integrable. -/
theorem memLp_sum_smul_gaussianReal (v : ℝ≥0) {d n : ℕ} (σ : Fin d → EuclideanSpace ℝ (Fin n)) :
    MemLp (fun x : Fin d → ℝ => ∑ i, x i • σ i) 2
      (Measure.pi fun _ : Fin d => gaussianReal 0 v) := by
  refine memLp_finsetSum _ fun i _ => memLp_smul_const ?_ (σ i)
  exact MemLp.comp_measurePreserving (g := fun y : ℝ => y)
    (memLp_id_gaussianReal (μ := 0) (v := v) 2)
    (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 v) i)

/-- The finite shift of a Lipschitz function of a linear image of a product of centred Gaussian
laws, at a base point `y`. -/
theorem abs_integral_lipschitz_shift_sub_le {v : ℝ≥0} (hv : v ≠ 0) {η : ℝ} (hη : η ^ 2 ≤ v)
    {d n : ℕ} (j : Fin d) (σ : Fin d → EuclideanSpace ℝ (Fin n))
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F)
    (y : EuclideanSpace ℝ (Fin n)) :
    |∫ x, (F (y + ∑ i, x i • σ i + η • σ j) - F (y + ∑ i, x i • σ i))
          ∂(Measure.pi fun _ : Fin d => gaussianReal 0 v)
        - η / v * ∫ x, F (y + ∑ i, x i • σ i) * x j
          ∂(Measure.pi fun _ : Fin d => gaussianReal 0 v)|
      ≤ η ^ 2 / v * (K * √(v * ∑ i, ‖σ i‖ ^ 2)) := by
  have hSj : ∀ x : Fin d → ℝ, ∑ i, (x + Pi.single j η : Fin d → ℝ) i • σ i
      = ∑ i, x i • σ i + η • σ j := fun x => by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ hi => by
      rw [Pi.single_eq_of_ne hi, zero_smul], Pi.single_eq_same]
  have hSi : √(∫ x : Fin d → ℝ, ((K : ℝ) * ‖∑ i, x i • σ i‖) ^ 2
      ∂(Measure.pi fun _ : Fin d => gaussianReal 0 v)) = K * √(v * ∑ i, ‖σ i‖ ^ 2) := by
    simp only [mul_pow]
    rw [integral_const_mul, integral_norm_sum_smul_sq, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (NNReal.coe_nonneg K)]
  have hFm : Measurable F := hF.continuous.measurable
  have h1 := abs_integral_shift_sub_le hv hη j (f := fun x => F (y + ∑ i, x i • σ i))
    (h := fun x => (K : ℝ) * ‖∑ i, x i • σ i‖) (c := F y) (by fun_prop) (fun x => by
      have := hF.dist_le_mul (y + ∑ i, x i • σ i) y
      rwa [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at this)
    ((memLp_sum_smul_gaussianReal v σ).norm.const_mul _)
  rw [hSi] at h1
  simpa only [hSj, ← add_assoc] using h1

namespace IsCondGaussianVector

variable {Ω : Type*} {m : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {d n : ℕ} {X : Fin d → Ω → ℝ} {v : ℝ≥0}

/-- The law of the vector on a set `A` of `m` is `P(A)` times the product Gaussian law. -/
theorem map_restrict (h : IsCondGaussianVector m P X v) (hX : ∀ i, AEMeasurable (X i) P)
    {A : Set Ω} (hA : MeasurableSet[m] A) :
    (P.restrict A).map (fun ω i => X i ω)
      = P A • Measure.pi fun _ : Fin d => gaussianReal 0 v := by
  have hT : AEMeasurable (fun ω i => X i ω) (P.restrict A) := (aemeasurable_pi_lambda _ hX).restrict
  haveI : IsFiniteMeasure (P A • Measure.pi fun _ : Fin d => gaussianReal 0 v) :=
    Measure.smul_finite _ (measure_ne_top P A)
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  set u : Fin d → ℝ := fun i => L (Pi.single i 1)
  have hL : ∀ x : Fin d → ℝ, L x = ∑ i, u i * x i := fun x => by
    conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show Pi.single i (x i) = x i • (Pi.single i 1 : Fin d → ℝ) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
  have hg : ∀ t : ℝ, ∫ s, cexp ((t : ℂ) * s * I) ∂gaussianReal 0 v
      = cexp (((-(v * t ^ 2 / 2) : ℝ) : ℂ)) := fun t => by
    rw [← charFun_apply_real, charFun_gaussianReal]
    push_cast
    congr 1
    ring
  rw [charFunDual_apply, charFunDual_apply, integral_map hT (by fun_prop), integral_smul_measure]
  simp_rw [hL]
  rw [h A hA]
  have e : ∀ x : Fin d → ℝ, cexp (((∑ i, u i * x i : ℝ) : ℂ) * I)
      = ∏ i, cexp ((u i : ℂ) * x i * I) := fun x => by
    rw [← Complex.exp_sum, ← Finset.sum_mul]
    push_cast
    rfl
  simp_rw [e]
  rw [integral_fintype_prod_eq_prod (fun i (s : ℝ) => cexp ((u i : ℂ) * s * I))]
  simp_rw [hg]
  rw [← Complex.exp_sum, Complex.real_smul]
  congr 2
  rw [← Complex.ofReal_sum, Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum]

/-- **The joint law of an `m`-measurable variable and of the vector** is the product law. -/
theorem map_prod (hm : m ≤ mΩ) (h : IsCondGaussianVector m P X v)
    (hX : ∀ i, AEMeasurable (X i) P) {β : Type*} [MeasurableSpace β] {V : Ω → β}
    (hV : Measurable[m] V) :
    P.map (fun ω => (V ω, fun i => X i ω))
      = (P.map V).prod (Measure.pi fun _ : Fin d => gaussianReal 0 v) := by
  have hV' : Measurable V := hV.mono hm le_rfl
  have hT : AEMeasurable (fun ω i => X i ω) P := aemeasurable_pi_lambda _ hX
  haveI := Measure.isProbabilityMeasure_map (μ := P) hV'.aemeasurable
  refine (Measure.prod_eq fun A B hA hB => ?_).symm
  have hVA : MeasurableSet[m] (V ⁻¹' A) := hV hA
  have h1 := congrArg (fun μ => μ B) (h.map_restrict hX hVA)
  simp only [Measure.smul_apply, smul_eq_mul] at h1
  rw [Measure.map_apply_of_aemeasurable hT.restrict hB] at h1
  rw [Measure.map_apply_of_aemeasurable (hV'.aemeasurable.prodMk hT) (hA.prod hB),
    Measure.map_apply hV' hA, ← h1, Measure.restrict_apply' (hm _ hVA)]
  congr 1
  ext ω
  simp [and_comm]

/-- **The finite shift of a conditionally Gaussian vector.** For `F` `K`-Lipschitz, `G` bounded
and `m`-measurable, `ℓ` square integrable and `m`-measurable, `L = ℓ + ∑_i X_i σ_i` and
`η² ≤ v`,
`|𝔼[G (F(L + η σ_j) − F(L))] − (η / v) 𝔼[G F(L) X_j]| ≤ (η² / v) K (v ∑_i ‖σ_i‖²)^{1/2} 𝔼|G|`. -/
theorem abs_integral_mul_shift_sub_le (hm : m ≤ mΩ) (h : IsCondGaussianVector m P X v)
    (hX : ∀ i, MemLp (X i) 2 P) (hv : v ≠ 0) {η : ℝ} (hη : η ^ 2 ≤ v)
    {ℓ L : Ω → EuclideanSpace ℝ (Fin n)} (hℓ : AEStronglyMeasurable[m] ℓ P) (hℓ2 : MemLp ℓ 2 P)
    {σ : Fin d → EuclideanSpace ℝ (Fin n)} (hL : L =ᵐ[P] fun ω => ℓ ω + ∑ i, X i ω • σ i)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F) {G : Ω → ℝ}
    (hG : Measurable[m] G) {M : ℝ} (hGb : ∀ ω, |G ω| ≤ M) (j : Fin d) :
    |∫ ω, G ω * (F (L ω + η • σ j) - F (L ω)) ∂P - η / v * ∫ ω, G ω * (F (L ω) * X j ω) ∂P|
      ≤ η ^ 2 / v * (K * √(v * ∑ i, ‖σ i‖ ^ 2)) * ∫ ω, |G ω| ∂P := by
  obtain ⟨ℓ', hℓ'm, hℓℓ⟩ := hℓ
  have hℓ'2 : MemLp ℓ' 2 P := hℓ2.ae_eq hℓℓ
  have hG' : Measurable G := hG.mono hm le_rfl
  have hXm : ∀ i, AEMeasurable (X i) P := fun i => (hX i).1.aemeasurable
  set γ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d => gaussianReal 0 v with hγ
  set V : Ω → ℝ × EuclideanSpace ℝ (Fin n) := fun ω => (G ω, ℓ' ω)
  have hV : Measurable[m] V := hG.prodMk hℓ'm.measurable
  have hV' : Measurable V := hV.mono hm le_rfl
  haveI := Measure.isProbabilityMeasure_map (μ := P) hV'.aemeasurable
  have hT : AEMeasurable (fun ω => (V ω, fun i => X i ω)) P :=
    hV'.aemeasurable.prodMk (aemeasurable_pi_lambda _ hXm)
  have hlaw := h.map_prod hm hXm hV
  set S : (Fin d → ℝ) → EuclideanSpace ℝ (Fin n) := fun x => ∑ i, x i • σ i
  have hSm : Measurable S := by fun_prop
  set L' : Ω → EuclideanSpace ℝ (Fin n) := fun ω => ℓ' ω + S fun i => X i ω
  have hLL : L =ᵐ[P] L' := by
    filter_upwards [hL, hℓℓ] with ω h1 h2
    rw [h1, h2]
  have hL'2 : MemLp L' 2 P := hℓ'2.add (memLp_finsetSum _ fun i _ => memLp_smul_const (hX i) (σ i))
  have hFm : Measurable F := hF.continuous.measurable
  have hF2 : MemLp (fun ω => F (L' ω)) 2 P := by
    refine ((hL'2.norm.const_mul (K : ℝ)).add (memLp_const |F 0|)).mono'
      (hF.continuous.comp_aestronglyMeasurable hL'2.1) (ae_of_all _ fun ω => ?_)
    have h1 := hF.dist_le_mul (L' ω) 0
    rw [Real.dist_eq, dist_zero_right] at h1
    have h2 := abs_sub_abs_le_abs_sub (F (L' ω)) (F 0)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    linarith
  have hd : ∀ x y : EuclideanSpace ℝ (Fin n), |F (x + y) - F x| ≤ K * ‖y‖ := fun x y => by
    have := hF.dist_le_mul (x + y) x
    rwa [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at this
  -- the two integrands on the product space
  set f₁ : (ℝ × EuclideanSpace ℝ (Fin n)) × (Fin d → ℝ) → ℝ := fun z =>
    z.1.1 * (F (z.1.2 + S z.2 + η • σ j) - F (z.1.2 + S z.2))
  set f₂ : (ℝ × EuclideanSpace ℝ (Fin n)) × (Fin d → ℝ) → ℝ := fun z =>
    z.1.1 * (F (z.1.2 + S z.2) * z.2 j)
  have hf₁ : Measurable f₁ := by fun_prop
  have hf₂ : Measurable f₂ := by fun_prop
  have hGm := hG'.aestronglyMeasurable (μ := P)
  have hGn : ∀ᵐ ω ∂P, ‖G ω‖ ≤ M := ae_of_all _ hGb
  have i₁ : Integrable f₁ ((P.map V).prod γ) := by
    rw [← hlaw, integrable_map_measure hf₁.aestronglyMeasurable hT]
    refine Integrable.bdd_mul (c := M) ?_ hGm hGn
    refine (integrable_const (K * ‖η • σ j‖)).mono' ?_ (ae_of_all _ fun ω => hd _ _)
    exact (hF.continuous.comp_aestronglyMeasurable
      (hL'2.1.add aestronglyMeasurable_const)).sub hF2.1
  have i₂ : Integrable f₂ ((P.map V).prod γ) := by
    rw [← hlaw, integrable_map_measure hf₂.aestronglyMeasurable hT]
    exact (hF2.integrable_mul (hX j)).bdd_mul (c := M) hGm hGn
  have t₁ : ∫ ω, G ω * (F (L ω + η • σ j) - F (L ω)) ∂P = ∫ z, f₁ z ∂((P.map V).prod γ) := by
    rw [← hlaw, integral_map hT hf₁.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hLL] with ω hω
    rw [hω]
  have t₂ : ∫ ω, G ω * (F (L ω) * X j ω) ∂P = ∫ z, f₂ z ∂((P.map V).prod γ) := by
    rw [← hlaw, integral_map hT hf₂.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hLL] with ω hω
    rw [hω]
  have hin : ∀ y : ℝ × EuclideanSpace ℝ (Fin n),
      |∫ x, f₁ (y, x) ∂γ - η / v * ∫ x, f₂ (y, x) ∂γ|
        ≤ η ^ 2 / v * (K * √(v * ∑ i, ‖σ i‖ ^ 2)) * |y.1| := fun y => by
    simp only [f₁, f₂, integral_const_mul]
    rw [mul_left_comm, ← mul_sub, abs_mul, mul_comm _ |y.1|]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact abs_integral_lipschitz_shift_sub_le hv hη j σ hF y.2
  rw [t₁, t₂, integral_prod _ i₁, integral_prod _ i₂, ← integral_const_mul,
    ← integral_sub i₁.integral_prod_left (i₂.integral_prod_left.const_mul _)]
  have hGi : Integrable (fun ω => |G ω|) P :=
    (integrable_const M).mono' hG'.abs.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_abs]
      exact hGb ω)
  have t₃ : ∫ y, |y.1| ∂(P.map V) = ∫ ω, |G ω| ∂P :=
    integral_map hV'.aemeasurable (by fun_prop)
  have i₃ : Integrable (fun y : ℝ × EuclideanSpace ℝ (Fin n) => |y.1|) (P.map V) :=
    (integrable_map_measure (by fun_prop) hV'.aemeasurable).mpr hGi
  rw [← t₃, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) (i₃.const_mul _) (ae_of_all _ hin))

end IsCondGaussianVector

end LevyStochCalc.Probability
