/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Probability.GaussianLipschitz
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Pairing with one component of a conditionally Gaussian pair

Let `(X, S)` be a pair of random variables which, given a σ-algebra `m`, is centred Gaussian with
a deterministic covariance matrix `(a, b; b, c)`, in the sense that

`𝔼[1_A e^{i(uX + wS)}] = P(A) e^{-(u² a + 2uw b + w² c)/2}` for `A ∈ m` and `u, w ∈ ℝ`.

The residual `X − (b/c) S` is then independent of `S` and of `m`, and integration by parts in `S`
gives `𝔼[G X F(η + S)] = b 𝔼[G F'(η + S)]` for `F` Lipschitz, `G` bounded and `m`-measurable and
`η` square integrable and `m`-measurable. The variance `c` may vanish.

## Main statements

* `IsCondGaussianPair` — the condition on the pair.
* `IsCondGaussianPair.map_restrict_residual` — the joint law of `S` and the residual on a set
  of `m`.
* `IsCondGaussianPair.integral_mul_lipschitz` — the pairing.
-/

open MeasureTheory ProbabilityTheory Filter Complex
open scoped NNReal ENNReal

namespace LevyStochCalc.Probability

/-- The pair `(X, S)` is centred Gaussian given `m`, with covariance matrix `(a, b; b, c)`. -/
def IsCondGaussianPair {Ω : Type*} (m : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (X S : Ω → ℝ) (a b c : ℝ) : Prop :=
  ∀ A, MeasurableSet[m] A → ∀ u w : ℝ,
    ∫ ω in A, cexp (((u * X ω + w * S ω : ℝ) : ℂ) * I) ∂P
      = P.real A * cexp (((-((u ^ 2 * a + 2 * u * w * b + w ^ 2 * c) / 2) : ℝ) : ℂ))

namespace IsCondGaussianPair

variable {Ω : Type*} {m : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {X S : Ω → ℝ} {a b c : ℝ}

/-- The covariance form is nonnegative. -/
theorem form_nonneg (h : IsCondGaussianPair m P X S a b c) (u w : ℝ) :
    0 ≤ u ^ 2 * a + 2 * u * w * b + w ^ 2 * c := by
  have h1 := h Set.univ MeasurableSet.univ u w
  have h2 : ‖∫ ω in Set.univ, cexp (((u * X ω + w * S ω : ℝ) : ℂ) * I) ∂P‖ ≤ 1 := by
    refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun ω => ?_)).trans (by simp)
    rw [norm_exp_ofReal_mul_I]
  rw [h1, norm_mul, norm_exp_ofReal, probReal_univ, ofReal_one, norm_one, one_mul,
    Real.exp_le_one_iff] at h2
  linarith

/-- The regression coefficient `b / c` satisfies `(b / c) c = b`, also for `c = 0`. -/
theorem div_mul_eq (h : IsCondGaussianPair m P X S a b c) : b / c * c = b := by
  rcases eq_or_ne c 0 with hc | hc
  · have h1 : ∀ w : ℝ, 0 ≤ a + 2 * w * b := fun w => by
      have := h.form_nonneg 1 w
      rw [hc] at this
      linarith
    have hb : b = 0 := by
      by_contra hb
      have := h1 (-(a + 1) / (2 * b))
      field_simp at this
      linarith
    rw [hb, zero_div, zero_mul]
  · exact div_mul_cancel₀ b hc

/-- The variance of `S` is nonnegative. -/
theorem var_nonneg (h : IsCondGaussianPair m P X S a b c) : 0 ≤ c := by
  have := h.form_nonneg 0 1
  linarith

/-- The variance of the residual is nonnegative. -/
theorem residual_nonneg (h : IsCondGaussianPair m P X S a b c) : 0 ≤ a - b / c * b := by
  have h1 := h.form_nonneg 1 (-(b / c))
  have h2 := h.div_mul_eq
  have h3 : (-(b / c)) ^ 2 * c = b / c * b := by
    calc (-(b / c)) ^ 2 * c = b / c * (b / c * c) := by ring
      _ = b / c * b := by rw [h2]
  rw [h3] at h1
  linarith

/-- **The joint law of `S` and of the residual** on a set `A` of `m` is `P(A)` times the product
of the two centred Gaussian laws. -/
theorem map_restrict_residual (h : IsCondGaussianPair m P X S a b c) (hX : AEMeasurable X P)
    (hS : AEMeasurable S P) {A : Set Ω} (hA : MeasurableSet[m] A) :
    (P.restrict A).map (fun ω => (S ω, X ω - b / c * S ω))
      = P A • (gaussianReal 0 c.toNNReal).prod (gaussianReal 0 (a - b / c * b).toNNReal) := by
  have hT : AEMeasurable (fun ω => (S ω, X ω - b / c * S ω)) (P.restrict A) :=
    (hS.prodMk (hX.sub (hS.const_mul _))).restrict
  haveI : IsFiniteMeasure (P A • (gaussianReal 0 c.toNNReal).prod
      (gaussianReal 0 (a - b / c * b).toNNReal)) :=
    Measure.smul_finite _ (measure_ne_top P A)
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  have hL : ∀ s r : ℝ, L (s, r) = L (1, 0) * s + L (0, 1) * r := fun s r => by
    have e : ((s, r) : ℝ × ℝ) = s • ((1, 0) : ℝ × ℝ) + r • ((0, 1) : ℝ × ℝ) := by simp
    rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  set x := L (1, 0)
  set y := L (0, 1)
  rw [charFunDual_apply, charFunDual_apply, integral_map hT (by fun_prop),
    integral_smul_measure]
  have e1 : ∀ ω, cexp ((L (S ω, X ω - b / c * S ω) : ℂ) * I)
      = cexp (((y * X ω + (x - y * (b / c)) * S ω : ℝ) : ℂ) * I) := fun ω => by
    rw [hL]
    congr 3
    ring
  have e2 : ∀ z : ℝ × ℝ, cexp ((L z : ℂ) * I)
      = cexp ((x : ℂ) * z.1 * I) * cexp ((y : ℂ) * z.2 * I) := fun z => by
    rw [← Complex.exp_add, show z = (z.1, z.2) from rfl, hL]
    push_cast
    congr 1
    ring
  have hg : ∀ (v : ℝ≥0) (t : ℝ), ∫ s, cexp ((t : ℂ) * s * I) ∂gaussianReal 0 v
      = cexp (((-(v * t ^ 2 / 2) : ℝ) : ℂ)) := fun v t => by
    rw [← charFun_apply_real, charFun_gaussianReal]
    push_cast
    congr 1
    ring
  simp_rw [e1, e2]
  rw [h A hA, integral_prod_mul (fun s : ℝ => cexp ((x : ℂ) * s * I))
    (fun s : ℝ => cexp ((y : ℂ) * s * I)), hg, hg, ← Complex.exp_add, ← ofReal_add,
    Real.coe_toNNReal _ h.var_nonneg, Real.coe_toNNReal _ h.residual_nonneg,
    Complex.real_smul]
  have h2 := h.div_mul_eq
  congr 4
  linear_combination (y * x - y ^ 2 * (b / c) / 2) * h2

/-- The joint law of an `m`-measurable variable, `S` and the residual. -/
theorem map_prod_residual (hm : m ≤ mΩ) (h : IsCondGaussianPair m P X S a b c)
    (hX : AEMeasurable X P) (hS : AEMeasurable S P) {β : Type*} [MeasurableSpace β] {V : Ω → β}
    (hV : Measurable[m] V) :
    P.map (fun ω => (V ω, (S ω, X ω - b / c * S ω)))
      = (P.map V).prod ((gaussianReal 0 c.toNNReal).prod
          (gaussianReal 0 (a - b / c * b).toNNReal)) := by
  have hV' : Measurable V := hV.mono hm le_rfl
  have hT : AEMeasurable (fun ω => (S ω, X ω - b / c * S ω)) P :=
    hS.prodMk (hX.sub (hS.const_mul _))
  haveI := Measure.isProbabilityMeasure_map (μ := P) hV'.aemeasurable
  refine (Measure.prod_eq fun A B hA hB => ?_).symm
  have hVA : MeasurableSet[m] (V ⁻¹' A) := hV hA
  have h1 := congrArg (fun μ => μ B) (h.map_restrict_residual hX hS hVA)
  simp only [Measure.smul_apply, smul_eq_mul] at h1
  rw [Measure.map_apply_of_aemeasurable hT.restrict hB] at h1
  rw [Measure.map_apply_of_aemeasurable (hV'.aemeasurable.prodMk hT) (hA.prod hB),
    Measure.map_apply hV' hA, ← h1, Measure.restrict_apply' (hm _ hVA)]
  congr 1
  ext ω
  simp [and_comm]

/-- **Integration by parts against one component of a conditionally Gaussian pair**: for `F`
Lipschitz, `G` bounded and `m`-measurable and `η` square integrable and `m`-measurable,
`𝔼[G X F(η + S)] = b 𝔼[G F'(η + S)]`. -/
theorem integral_mul_lipschitz (hm : m ≤ mΩ) (h : IsCondGaussianPair m P X S a b c)
    (hX : MemLp X 2 P) (hS : MemLp S 2 P) {η : Ω → ℝ} (hη : AEStronglyMeasurable[m] η P)
    (hη2 : MemLp η 2 P) {F : ℝ → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F) {G : Ω → ℝ}
    (hG : Measurable[m] G) {M : ℝ} (hGb : ∀ ω, |G ω| ≤ M) :
    ∫ ω, G ω * X ω * F (η ω + S ω) ∂P = b * ∫ ω, G ω * deriv F (η ω + S ω) ∂P := by
  obtain ⟨η', hη'm, hηη⟩ := hη
  have hη'2 : MemLp η' 2 P := hη2.ae_eq hηη
  have hXm := hX.1.aemeasurable
  have hSm := hS.1.aemeasurable
  set β := b / c
  set γ := gaussianReal 0 c.toNNReal
  set γ' := gaussianReal 0 (a - β * b).toNNReal
  have hV : Measurable[m] fun ω => (G ω, η' ω) := hG.prodMk hη'm.measurable
  have hV' : Measurable fun ω => (G ω, η' ω) := hV.mono hm le_rfl
  have hT : AEMeasurable (fun ω => (S ω, X ω - β * S ω)) P := hSm.prodMk (hXm.sub (hSm.const_mul _))
  have hVT := hV'.aemeasurable.prodMk hT
  have hlaw := h.map_prod_residual hm hXm hSm hV
  have hG' : AEStronglyMeasurable G P := (hG.mono hm le_rfl).aestronglyMeasurable
  have hFL : MemLp (fun ω => F (η' ω + S ω)) 2 P := by
    refine ((memLp_const |F 0|).add ((hη'2.add hS).norm.const_mul (K : ℝ))).mono
      (hF.continuous.comp_aestronglyMeasurable (hη'2.add hS).1) (ae_of_all _ fun ω => ?_)
    have := abs_le_add_mul_abs_of_lipschitz hF 0 (η' ω + S ω)
    rw [zero_add] at this
    simp only [Pi.add_apply, Real.norm_eq_abs]
    exact this.trans (le_abs_self _)
  have hFm : Measurable F := hF.continuous.measurable
  have hdFm : Measurable (deriv F) := measurable_deriv F
  -- the two integrands as functions of the four variables
  set Φ : (ℝ × ℝ) × ℝ × ℝ → ℝ := fun q => q.1.1 * (q.2.2 + β * q.2.1) * F (q.1.2 + q.2.1) with hΦ
  set Φ' : (ℝ × ℝ) × ℝ × ℝ → ℝ := fun q => q.1.1 * deriv F (q.1.2 + q.2.1) with hΦ'
  have hΦm : Measurable Φ := by fun_prop
  have hΦ'm : Measurable Φ' := by fun_prop
  have e1 : ∫ ω, G ω * X ω * F (η ω + S ω) ∂P
      = ∫ ω, Φ ((G ω, η' ω), (S ω, X ω - β * S ω)) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hηη] with ω hω
    simp only [hΦ, hω, sub_add_cancel]
  have e2 : ∫ ω, G ω * deriv F (η ω + S ω) ∂P
      = ∫ ω, Φ' ((G ω, η' ω), (S ω, X ω - β * S ω)) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hηη] with ω hω
    simp only [hΦ', hω]
  have i1 : Integrable Φ (P.map fun ω => ((G ω, η' ω), (S ω, X ω - β * S ω))) := by
    refine (integrable_map_measure hΦm.aestronglyMeasurable hVT).mpr ?_
    refine ((hX.integrable_mul hFL).bdd_mul (c := M) hG' (ae_of_all _ hGb)).congr
      (ae_of_all _ fun ω => ?_)
    simp only [hΦ, Function.comp_apply, Pi.mul_apply, sub_add_cancel]
    ring
  have i2 : Integrable Φ' (P.map fun ω => ((G ω, η' ω), (S ω, X ω - β * S ω))) := by
    refine (integrable_map_measure hΦ'm.aestronglyMeasurable hVT).mpr ?_
    refine Integrable.of_bound (hΦ'm.comp_aemeasurable hVT).aestronglyMeasurable (M * K)
      (ae_of_all _ fun ω => ?_)
    simp only [hΦ', Function.comp_apply, norm_mul]
    exact mul_le_mul (hGb ω) (norm_deriv_le_of_lipschitz hF) (norm_nonneg _)
      ((abs_nonneg _).trans (hGb ω))
  rw [e1, e2, ← integral_map hVT hΦm.aestronglyMeasurable,
    ← integral_map hVT hΦ'm.aestronglyMeasurable]
  rw [hlaw] at i1 i2 ⊢
  rw [integral_prod _ i1, integral_prod _ i2, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  -- the inner integral
  have hid : ∀ w : ℝ≥0, MemLp (fun x : ℝ => x) 2 (gaussianReal 0 w) := fun w =>
    memLp_id_gaussianReal' 2 (by simp)
  have hFv : MemLp (fun s => F (v.2 + s)) 2 γ := by
    refine ((memLp_const |F v.2|).add ((hid _).norm.const_mul (K : ℝ))).mono
      (hFm.comp (measurable_const.add measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    exact (abs_le_add_mul_abs_of_lipschitz hF v.2 x).trans (le_abs_self _)
  have j1 : Integrable (fun t : ℝ × ℝ => F (v.2 + t.1) * t.2) (γ.prod γ') :=
    (hFv.integrable one_le_two).mul_prod ((hid _).integrable one_le_two)
  have j2 : Integrable (fun t : ℝ × ℝ => (t.1 * F (v.2 + t.1)) * 1) (γ.prod γ') :=
    ((hid _).integrable_mul hFv).mul_prod (integrable_const 1)
  have k1 : ∫ t : ℝ × ℝ, F (v.2 + t.1) * t.2 ∂(γ.prod γ') = 0 := by
    rw [integral_prod_mul (fun s => F (v.2 + s)) (fun r : ℝ => r), integral_id_gaussianReal,
      mul_zero]
  have k2 : ∫ t : ℝ × ℝ, (t.1 * F (v.2 + t.1)) * 1 ∂(γ.prod γ')
      = c * ∫ s, deriv F (v.2 + s) ∂γ := by
    rw [integral_prod_mul (fun s => s * F (v.2 + s)) (fun _ : ℝ => (1 : ℝ)),
      integral_mul_lipschitz_gaussianReal hF, Real.coe_toNNReal _ h.var_nonneg]
    simp [γ]
  have k3 : ∫ t : ℝ × ℝ, deriv F (v.2 + t.1) * 1 ∂(γ.prod γ') = ∫ s, deriv F (v.2 + s) ∂γ := by
    rw [integral_prod_mul (fun s => deriv F (v.2 + s)) (fun _ : ℝ => (1 : ℝ))]
    simp
  calc ∫ t, Φ (v, t) ∂(γ.prod γ')
      = ∫ t : ℝ × ℝ, v.1 * (F (v.2 + t.1) * t.2 + β * ((t.1 * F (v.2 + t.1)) * 1))
          ∂(γ.prod γ') := integral_congr_ae (ae_of_all _ fun t => by simp only [hΦ]; ring)
    _ = v.1 * (0 + β * (c * ∫ s, deriv F (v.2 + s) ∂γ)) := by
        rw [integral_const_mul, integral_add j1 (j2.const_mul β), integral_const_mul, k1, k2]
    _ = b * (v.1 * ∫ s, deriv F (v.2 + s) ∂γ) := by
        rw [zero_add, ← mul_assoc β, h.div_mul_eq]
        ring
    _ = b * ∫ t, Φ' (v, t) ∂(γ.prod γ') := by
        rw [← k3, ← integral_const_mul]
        congr 1
        exact integral_congr_ae (ae_of_all _ fun t => by simp only [hΦ', mul_one])

end IsCondGaussianPair

end LevyStochCalc.Probability
