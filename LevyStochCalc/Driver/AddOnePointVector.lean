/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Driver.AddOnePointRepresentation
import LevyStochCalc.Poisson.AddOnePointVector

/-!
# The jump integrand of a Lipschitz function of a random vector

Let `L = ℓ + ∫_0^T ∫_E k dÑ` in `ℝⁿ` with a deterministic kernel `k` and `ℓ` measurable at time `p`
of the enlargement carrying the Brownian motion, let `F : ℝⁿ → ℝ` be Lipschitz, and let

`F(L) = Y₀ + ∫_0^T Z dW + ∫_0^T ∫_E U dÑ`

be a representation of `F(L)` over a Lévy driver. The integrand `U` is the projection of
`Ψ(s, e) = F(L + k(s, e)) - F(L)`: for `G` bounded and measurable at time `p`,

`𝔼[G U(s, e)] = 𝔼[G (F(L + k(s, e)) - F(L))]` for almost every time `s > p` and mark `e`.

## Main statements

* `LevyDriver.integral_mul_jumpIntegrand_eq_vector` — the identity over a region of finite
  intensity.
* `LevyDriver.ae_integral_mul_jumpIntegrand_eq_vector` — the identity at almost every time and
  mark.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace LevyStochCalc.Driver.LevyDriver

open Brownian.Ito Brownian.Multidim.MultidimBrownianMotion Poisson Poisson.Compensated

universe u v w

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d n : ℕ}
  {D : LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ mΩ} {T : ℝ}
  (hcoord : ∀ k : Fin d, Brownian.IsBrownianFiltration (D.W.W k) ℱ)
  (hℱN : IsPoissonFiltration D.N ℱ)
  {J : Fin n → MarkedHorizonIntegrand P ν ℱ T} {U : MarkedHorizonIntegrand P ν ℱ T}
  {Z : ∀ _ : Fin d, HorizonIntegrand P ℱ T} {k : ℝ × E → EuclideanSpace ℝ (Fin n)}
  {ℓ L : Ω → EuclideanSpace ℝ (Fin n)} {Y₀ : Ω → ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0}
  {p : ℝ}

/-- **The jump integrand of `F(L)`, over a region of finite intensity**, for a random vector
`L = ℓ + ∫_0^T ∫_E k dÑ`. -/
theorem integral_mul_jumpIntegrand_eq_vector (𝒲 : CrossWitness D ℱ) (hT : 0 < T)
    (hJ : ∀ i ω s e, (J i).toFun ω s e = k (s, e) i) (hp : 0 ≤ p) (hpT : p ≤ T)
    (hℓ : AEStronglyMeasurable[𝒲.poissonLarger p] ℓ P) (hℓ2 : MemLp ℓ 2 P)
    (hL : ∀ i, (fun ω => L ω i) =ᵐ[P] fun ω => ℓ ω i + (J i).integral D.N hℱN ω)
    (hF : LipschitzWith K F) (hY₀ : AEStronglyMeasurable[ℱ p] Y₀ P) (hY₀2 : MemLp Y₀ 2 P)
    (hrep : (fun ω => F (L ω)) =ᵐ[P] fun ω => Y₀ ω + jointIntegral hcoord hℱN Z U ω)
    {C : Set (ℝ × E)} (hC : MeasurableSet C) (hCT : C ⊆ Set.Ioc p T ×ˢ Set.univ)
    (hCfin : referenceIntensity ν C ≠ ⊤) {G : Ω → ℝ} (hG : Measurable[ℱ p] G) {M : ℝ}
    (hGb : ∀ ω, |G ω| ≤ M) :
    ∫ q, G q.1 * U.toFun q.1 q.2.1 q.2.2 ∂(P.prod ((referenceIntensity ν).restrict C))
      = ∫ q, G q.1 * (F (L q.1 + k q.2) - F (L q.1))
          ∂(P.prod ((referenceIntensity ν).restrict C)) := by
  rw [← integral_mul_compensated_mul_jointIntegral hcoord hℱN 𝒲 hT Z U hp hpT hC hCT hCfin hG hGb
      hY₀ hY₀2,
    ← 𝒲.isPoisson.integral_mul_comp_vector_mul_compensated hℱN hT J hJ hp hC
      (hCT.trans (Set.prod_mono (fun _ h => h.1) le_rfl)) hCfin (hG.mono (𝒲.poisson_le p) le_rfl)
      hGb hℓ hℓ2 hL hF]
  refine integral_congr_ae ?_
  filter_upwards [hrep] with ω hω
  rw [← hω]
  ring

/-- **The jump integrand of `F(L)` at almost every time and mark after `p`**, for a random vector
`L = ℓ + ∫_0^T ∫_E k dÑ`. -/
theorem ae_integral_mul_jumpIntegrand_eq_vector (𝒲 : CrossWitness D ℱ) (hT : 0 < T)
    (hJ : ∀ i ω s e, (J i).toFun ω s e = k (s, e) i) (hp : 0 ≤ p) (hpT : p ≤ T)
    (hℓ : AEStronglyMeasurable[𝒲.poissonLarger p] ℓ P) (hℓ2 : MemLp ℓ 2 P)
    (hL : ∀ i, (fun ω => L ω i) =ᵐ[P] fun ω => ℓ ω i + (J i).integral D.N hℱN ω)
    (hF : LipschitzWith K F) (hY₀ : AEStronglyMeasurable[ℱ p] Y₀ P) (hY₀2 : MemLp Y₀ 2 P)
    (hrep : (fun ω => F (L ω)) =ᵐ[P] fun ω => Y₀ ω + jointIntegral hcoord hℱN Z U ω)
    {G : Ω → ℝ} (hG : Measurable[ℱ p] G) {M : ℝ} (hGb : ∀ ω, |G ω| ≤ M) :
    ∀ᵐ z ∂((referenceIntensity ν).restrict (Set.Ioc p T ×ˢ Set.univ)),
      ∫ ω, G ω * U.toFun ω z.1 z.2 ∂P = ∫ ω, G ω * (F (L ω + k z) - F (L ω)) ∂P := by
  have hL2 : MemLp L 2 P := memLp_of_eq_add_compensatedIntegral hℱN hℓ2 hL
  have hG' : Measurable G := hG.mono (ℱ.le p) le_rfl
  set W : Set (ℝ × E) := Set.Ioc p T ×ˢ Set.univ with hW
  have hWm : MeasurableSet W := measurableSet_Ioc.prod MeasurableSet.univ
  have hW0 : W ⊆ Set.Icc (0 : ℝ) T ×ˢ Set.univ :=
    Set.prod_mono ((Set.Ioc_subset_Ioc_left hp).trans Set.Ioc_subset_Icc_self) le_rfl
  have hint : ∀ s, MeasurableSet s → (referenceIntensity ν).restrict W s < ⊤ →
      ((referenceIntensity ν).restrict W).restrict s = (referenceIntensity ν).restrict (s ∩ W)
        ∧ referenceIntensity ν (s ∩ W) ≠ ⊤
        ∧ Integrable (fun q : Ω × ℝ × E => G q.1 * U.toFun q.1 q.2.1 q.2.2)
            (P.prod ((referenceIntensity ν).restrict (s ∩ W)))
        ∧ Integrable (fun q : Ω × ℝ × E => G q.1 * (F (L q.1 + k q.2) - F (L q.1)))
            (P.prod ((referenceIntensity ν).restrict (s ∩ W))) := by
    intro s hs hsfin
    rw [Measure.restrict_apply hs] at hsfin
    haveI : IsFiniteMeasure ((referenceIntensity ν).restrict (s ∩ W)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hsfin⟩
    refine ⟨Measure.restrict_restrict hs, hsfin.ne, ?_, ?_⟩
    · exact ((memLp_integrand_restrict U (Set.inter_subset_right.trans hW0)).integrable
        one_le_two).bdd_mul (hG'.comp measurable_fst).aestronglyMeasurable
        (ae_of_all _ fun q => hGb q.1)
    · exact integrable_mul_addOnePoint_vector hF hL2.1
        (((memLp_vectorKernel hJ).restrict _).integrable one_le_two) hG' hGb
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun s hs hsfin => ?_)
    (fun s hs hsfin => ?_) fun s hs hsfin => ?_
  · obtain ⟨h1, -, h3, -⟩ := hint s hs hsfin
    rw [IntegrableOn, h1]
    exact h3.integral_prod_right
  · obtain ⟨h1, -, -, h4⟩ := hint s hs hsfin
    rw [IntegrableOn, h1]
    exact h4.integral_prod_right
  · obtain ⟨h1, h2, h3, h4⟩ := hint s hs hsfin
    rw [h1, ← integral_prod_symm _ h3, ← integral_prod_symm _ h4]
    exact integral_mul_jumpIntegrand_eq_vector hcoord hℱN 𝒲 hT hJ hp hpT hℓ hℓ2 hL hF hY₀ hY₀2
      hrep (hs.inter hWm) Set.inter_subset_right h2 hG hGb

end LevyStochCalc.Driver.LevyDriver
