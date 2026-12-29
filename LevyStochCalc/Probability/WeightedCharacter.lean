/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Weighted expectations are determined by the characters

Let `X₁`, `X₂` be random vectors on two measure spaces and `w₁`, `w₂` integrable real weights with

`∫ w₁ cos ⟪u, X₁⟫ dμ₁ = ∫ w₂ cos ⟪u, X₂⟫ dμ₂` and `∫ w₁ sin ⟪u, X₁⟫ dμ₁ = ∫ w₂ sin ⟪u, X₂⟫ dμ₂`

for every vector `u`. Then `∫ w₁ F(X₁) dμ₁ = ∫ w₂ F(X₂) dμ₂` for every measurable `F` for which
both sides are integrable: the signed laws of `X₁` under `w₁ μ₁` and of `X₂` under `w₂ μ₂` agree.

## Main statements

* `integral_mul_comp_eq_of_forall_cos_sin` — the statement above.
-/

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace LevyStochCalc.Probability

/-- The law of `X` under the positive part of the weight `w`. -/
private noncomputable def posLaw {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    (μ : Measure Ω) (w : Ω → ℝ) (X : Ω → V) : Measure V :=
  (μ.withDensity fun ω => ENNReal.ofReal (w ω)).map X

section Law

variable {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V] {μ : Measure Ω} {w : Ω → ℝ}
  {X : Ω → V}

private theorem isFiniteMeasure_posLaw (hw : Integrable w μ) :
    IsFiniteMeasure (posLaw μ w X) := by
  haveI := isFiniteMeasure_withDensity_ofReal hw.2
  exact Measure.isFiniteMeasure_map _ _

/-- The positive part of an integrable product is integrable. -/
private theorem integrable_max_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hw : Integrable w μ) (hX : AEMeasurable X μ) {f : V → E} (hf : StronglyMeasurable f)
    (hi : Integrable (fun ω => w ω • f (X ω)) μ) :
    Integrable (fun ω => max (w ω) 0 • f (X ω)) μ := by
  refine hi.mono ((hw.1.aemeasurable.max aemeasurable_const).aestronglyMeasurable.smul
    (hf.aestronglyMeasurable.comp_aemeasurable hX)) (ae_of_all _ fun ω => ?_)
  rw [norm_smul, norm_smul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self _) (abs_nonneg _)

private theorem posLaw_spec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hw : Integrable w μ) (hX : AEMeasurable X μ) {f : V → E} (hf : StronglyMeasurable f)
    (hi : Integrable (fun ω => w ω • f (X ω)) μ) :
    Integrable f (posLaw μ w X)
      ∧ ∫ x, f x ∂(posLaw μ w X) = ∫ ω, max (w ω) 0 • f (X ω) ∂μ := by
  have hm : AEMeasurable (fun ω => ENNReal.ofReal (w ω)) μ := hw.1.aemeasurable.ennreal_ofReal
  have hX' : AEMeasurable X (μ.withDensity fun ω => ENNReal.ofReal (w ω)) :=
    hX.mono_ac (withDensity_absolutelyContinuous _ _)
  have hlt : ∀ᵐ ω ∂μ, ENNReal.ofReal (w ω) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hi' := integrable_max_smul hw hX hf hi
  constructor
  · rw [posLaw, integrable_map_measure hf.aestronglyMeasurable hX',
      integrable_withDensity_iff_integrable_smul₀' hm hlt]
    simpa only [ENNReal.toReal_ofReal', Function.comp_apply] using hi'
  · rw [posLaw, integral_map hX' hf.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀ hm hlt]
    simp only [ENNReal.toReal_ofReal']

/-- The law of `X` under a signed weight, as a difference of two integrals. -/
private theorem integral_posLaw_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hw : Integrable w μ) (hX : AEMeasurable X μ) {f : V → E} (hf : StronglyMeasurable f)
    (hi : Integrable (fun ω => w ω • f (X ω)) μ) :
    Integrable f (posLaw μ w X) ∧ Integrable f (posLaw μ (-w) X)
      ∧ ∫ x, f x ∂(posLaw μ w X) - ∫ x, f x ∂(posLaw μ (-w) X) = ∫ ω, w ω • f (X ω) ∂μ := by
  have hi2 : Integrable (fun ω => (-w) ω • f (X ω)) μ := by
    refine hi.neg.congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.neg_apply, neg_smul]
  obtain ⟨h1, h2⟩ := posLaw_spec hw hX hf hi
  obtain ⟨h3, h4⟩ := posLaw_spec hw.neg hX hf hi2
  refine ⟨h1, h3, ?_⟩
  rw [h2, h4, ← integral_sub (integrable_max_smul hw hX hf hi)
    (integrable_max_smul hw.neg hX hf hi2)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [Pi.neg_apply]
  rw [← sub_smul]
  congr 1
  rcases le_total (w ω) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    ring

/-- A bounded continuous function against an integrable weight. -/
private theorem integrable_smul_bounded [TopologicalSpace V] [BorelSpace V] (hw : Integrable w μ)
    (hX : AEMeasurable X μ) {g : V → ℝ} (hg : Continuous g) (hgb : ∀ x, |g x| ≤ 1) :
    Integrable (fun ω => w ω • g (X ω)) μ :=
  hw.mul_bdd (c := 1) (hg.measurable.comp_aemeasurable hX).aestronglyMeasurable
    (ae_of_all _ fun _ => hgb _)

end Law

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁}
  {μ₂ : Measure Ω₂} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] [CompleteSpace V]

/-- **Weighted expectations are determined by the characters.** If the weighted expectations of
`cos ⟪u, X₁⟫`, `cos ⟪u, X₂⟫` and those of `sin ⟪u, X₁⟫`, `sin ⟪u, X₂⟫` agree for every `u`, then
the weighted expectations of `F(X₁)` and `F(X₂)` agree for every measurable `F` for which both
are integrable. -/
theorem integral_mul_comp_eq_of_forall_cos_sin {w₁ : Ω₁ → ℝ} {w₂ : Ω₂ → ℝ} {X₁ : Ω₁ → V}
    {X₂ : Ω₂ → V} (hw₁ : Integrable w₁ μ₁) (hw₂ : Integrable w₂ μ₂) (hX₁ : AEMeasurable X₁ μ₁)
    (hX₂ : AEMeasurable X₂ μ₂)
    (hcos : ∀ u : V, ∫ ω, w₁ ω * Real.cos ⟪u, X₁ ω⟫ ∂μ₁ = ∫ ω, w₂ ω * Real.cos ⟪u, X₂ ω⟫ ∂μ₂)
    (hsin : ∀ u : V, ∫ ω, w₁ ω * Real.sin ⟪u, X₁ ω⟫ ∂μ₁ = ∫ ω, w₂ ω * Real.sin ⟪u, X₂ ω⟫ ∂μ₂)
    {F : V → ℝ} (hF : Measurable F) (h₁ : Integrable (fun ω => w₁ ω * F (X₁ ω)) μ₁)
    (h₂ : Integrable (fun ω => w₂ ω * F (X₂ ω)) μ₂) :
    ∫ ω, w₁ ω * F (X₁ ω) ∂μ₁ = ∫ ω, w₂ ω * F (X₂ ω) ∂μ₂ := by
  haveI := isFiniteMeasure_posLaw (X := X₁) hw₁
  haveI := isFiniteMeasure_posLaw (X := X₁) hw₁.neg
  haveI := isFiniteMeasure_posLaw (X := X₂) hw₂
  haveI := isFiniteMeasure_posLaw (X := X₂) hw₂.neg
  have hreal : ∀ g : V → ℝ, Continuous g → (∀ x, |g x| ≤ 1) →
      ∫ ω, w₁ ω * g (X₁ ω) ∂μ₁ = ∫ ω, w₂ ω * g (X₂ ω) ∂μ₂ →
      ∫ x, g x ∂(posLaw μ₁ w₁ X₁ + posLaw μ₂ (-w₂) X₂)
        = ∫ x, g x ∂(posLaw μ₂ w₂ X₂ + posLaw μ₁ (-w₁) X₁) := by
    intro g hg hgb h
    obtain ⟨a1, a2, a3⟩ := integral_posLaw_sub hw₁ hX₁ hg.stronglyMeasurable
      (integrable_smul_bounded hw₁ hX₁ hg hgb)
    obtain ⟨b1, b2, b3⟩ := integral_posLaw_sub hw₂ hX₂ hg.stronglyMeasurable
      (integrable_smul_bounded hw₂ hX₂ hg hgb)
    simp only [smul_eq_mul] at a3 b3
    rw [integral_add_measure a1 b2, integral_add_measure b1 a2]
    linarith
  have hlaw : posLaw μ₁ w₁ X₁ + posLaw μ₂ (-w₂) X₂ = posLaw μ₂ w₂ X₂ + posLaw μ₁ (-w₁) X₁ := by
    refine Measure.ext_of_charFun (funext fun u => ?_)
    have hsplit : ∀ (ρ : Measure V) [IsFiniteMeasure ρ], charFun ρ u
        = ((∫ x, Real.cos ⟪u, x⟫ ∂ρ : ℝ) : ℂ) + ((∫ x, Real.sin ⟪u, x⟫ ∂ρ : ℝ) : ℂ)
          * Complex.I := by
      intro ρ _
      have i1 : Integrable (fun x => Real.cos ⟪u, x⟫) ρ :=
        Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => Real.abs_cos_le_one _)
      have i2 : Integrable (fun x => Real.sin ⟪u, x⟫) ρ :=
        Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => Real.abs_sin_le_one _)
      rw [charFun_apply, ← integral_complex_ofReal, ← integral_complex_ofReal,
        ← integral_mul_const, ← integral_add i1.ofReal (i2.ofReal.mul_const _)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only
      rw [Complex.exp_mul_I, real_inner_comm, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hsplit, hsplit, hreal (fun x => Real.cos ⟪u, x⟫) (by fun_prop)
        (fun x => Real.abs_cos_le_one _) (hcos u),
      hreal (fun x => Real.sin ⟪u, x⟫) (by fun_prop) (fun x => Real.abs_sin_le_one _) (hsin u)]
  obtain ⟨a1, a2, a3⟩ := integral_posLaw_sub hw₁ hX₁ hF.stronglyMeasurable h₁
  obtain ⟨b1, b2, b3⟩ := integral_posLaw_sub hw₂ hX₂ hF.stronglyMeasurable h₂
  have h := congrArg (fun ρ => ∫ x, F x ∂ρ) hlaw
  simp only [integral_add_measure a1 b2, integral_add_measure b1 a2] at h
  simp only [smul_eq_mul] at a3 b3
  linarith

end LevyStochCalc.Probability
