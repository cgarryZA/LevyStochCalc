/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Poisson.CompensatedCountPairing
import LevyStochCalc.Driver.JointRange

/-!
# The jump integrand of a Lipschitz function of a compensated integral

Let `L = ℓ + ∫_0^T ∫_E k dÑ` with a deterministic kernel `k`, let `F` be Lipschitz, and let

`F(L) = Y₀ + ∫_0^T Z dW + ∫_0^T ∫_E U dÑ`

be a representation of `F(L)` over a Lévy driver. The integrand `U` is the projection of
`Ψ(s, e) = F(L + k(s, e)) - F(L)`: for `G` bounded and measurable at time `p` and a deterministic
weight `φ ∈ L²(ds ν)` after `p`,

`𝔼[G ∫ φ U d(ds ν)] = 𝔼[G ∫ φ Ψ d(ds ν)]`.

## Main statements

* `LevyDriver.integral_mul_compensated_mul_jointIntegral` — the pairing of a joint integral with a
  weighted compensated count.
* `LevyDriver.integral_mul_jumpIntegrand_eq` — the identity over a region of finite intensity.
* `LevyDriver.ae_integral_mul_jumpIntegrand_eq` — the identity at almost every time and mark.
* `LevyDriver.integral_mul_weight_jumpIntegrand_eq` — the identity with a deterministic weight.
* `LevyDriver.setIntegral_Icc_jumpIntegrand_eq` — the identity on `A × [p, q] × B`, `A ∈ ℱ_p`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace LevyStochCalc.Driver.LevyDriver

open Brownian.Ito Brownian.Multidim.MultidimBrownianMotion Poisson Poisson.Compensated

universe u v w

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}
  {D : LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ mΩ} {T : ℝ}
  (hcoord : ∀ k : Fin d, Brownian.IsBrownianFiltration (D.W.W k) ℱ)
  (hℱN : IsPoissonFiltration D.N ℱ)

/-- **The pairing of a joint integral with a weighted compensated count.** For `Y₀` square
integrable and measurable at time `p`, only the jump integrand contributes:
`𝔼[G Ñ(C) (Y₀ + ∫ Z dW + ∫ U dÑ)] = 𝔼[∫_C G U d(ds ν)]`. -/
theorem integral_mul_compensated_mul_jointIntegral (𝒲 : CrossWitness D ℱ) (hT : 0 < T)
    (Z : ∀ _ : Fin d, HorizonIntegrand P ℱ T) (U : MarkedHorizonIntegrand P ν ℱ T) {p : ℝ}
    (hp : 0 ≤ p) (hpT : p ≤ T) {C : Set (ℝ × E)} (hC : MeasurableSet C)
    (hCT : C ⊆ Set.Ioc p T ×ˢ Set.univ) (hCfin : referenceIntensity ν C ≠ ⊤) {G Y₀ : Ω → ℝ}
    (hG : Measurable[ℱ p] G) {M : ℝ} (hGb : ∀ ω, |G ω| ≤ M)
    (hY₀ : AEStronglyMeasurable[ℱ p] Y₀ P) (hY₀2 : MemLp Y₀ 2 P) :
    ∫ ω, G ω * D.N.compensated C ω * (Y₀ ω + jointIntegral hcoord hℱN Z U ω) ∂P
      = ∫ q, G q.1 * U.toFun q.1 q.2.1 q.2.2 ∂(P.prod ((referenceIntensity ν).restrict C)) := by
  have hGs : StronglyMeasurable[ℱ p] G := hG.stronglyMeasurable
  set H := MarkedHorizonIntegrand.countWeight (P := P) hp hC hCT hCfin hGs hGb
  have hH : H.integral D.N hℱN =ᵐ[P] fun ω => G ω * D.N.compensated C ω :=
    MarkedHorizonIntegrand.integral_countWeight D.N hℱN hT hp hpT hC hCT hCfin hGs hGb
  have hGN : MemLp (fun ω => G ω * D.N.compensated C ω) 2 P :=
    (MarkedHorizonIntegrand.memLp D.N hℱN H).ae_eq hH
  have hZ2 := fun i => HorizonIntegrand.memLp (D.W.W i) (hcoord i) (Z i)
  have hU2 := MarkedHorizonIntegrand.memLp D.N hℱN U
  have hZ : ∀ i, ∫ ω, G ω * D.N.compensated C ω
      * (Z i).integral (D.W.W i) (hcoord i) ω ∂P = 0 := by
    intro i
    have h : ∫ ω, (Z i).integral (D.W.W i) (hcoord i) ω * H.integral D.N hℱN ω ∂P = 0 :=
      integral_stochasticIntegral_mul_compensated_eq_zero 𝒲 hcoord hℱN (Z i).measurable_uncurry
        (Z i).progressive (Z i).sq_int_global H.measurable_uncurry H.progressive H.sq_int_global
        hT.le
    rw [← h]
    exact integral_congr_ae (by filter_upwards [hH] with ω hω; rw [hω, mul_comm])
  have hY : ∫ ω, G ω * D.N.compensated C ω * Y₀ ω ∂P = 0 := by
    rw [← integral_mul_compensated_eq_zero_of_past hℱN hT hp hC hCT hCfin
      (hGs.aestronglyMeasurable.mul hY₀)]
    exact integral_congr_ae (Eventually.of_forall fun ω => by
      simp only [Pi.mul_apply]; ring)
  have hsplit : ∀ ω, G ω * D.N.compensated C ω * (Y₀ ω + jointIntegral hcoord hℱN Z U ω)
      = G ω * D.N.compensated C ω * Y₀ ω
        + (∑ i, G ω * D.N.compensated C ω * (Z i).integral (D.W.W i) (hcoord i) ω
          + G ω * D.N.compensated C ω * U.integral D.N hℱN ω) := fun ω => by
    rw [← Finset.mul_sum, jointIntegral, vectorIntegral]
    ring
  simp_rw [hsplit]
  have hiZ : ∀ i ∈ Finset.univ, Integrable (fun ω => G ω * D.N.compensated C ω
      * (Z i).integral (D.W.W i) (hcoord i) ω) P := fun i _ => hGN.integrable_mul (hZ2 i)
  have hiU : Integrable (fun ω => G ω * D.N.compensated C ω * U.integral D.N hℱN ω) P :=
    hGN.integrable_mul hU2
  have hiY : Integrable (fun ω => G ω * D.N.compensated C ω * Y₀ ω) P := hGN.integrable_mul hY₀2
  have hiZU : Integrable (fun ω => ∑ i, G ω * D.N.compensated C ω
      * (Z i).integral (D.W.W i) (hcoord i) ω
        + G ω * D.N.compensated C ω * U.integral D.N hℱN ω) P :=
    (integrable_finsetSum _ hiZ).add hiU
  rw [integral_add hiY hiZU, hY, zero_add,
    integral_add (integrable_finsetSum _ hiZ) hiU, integral_finsetSum _ hiZ,
    Finset.sum_eq_zero fun i _ => hZ i, zero_add]
  exact MarkedHorizonIntegrand.integral_mul_compensated_mul_integral D.N hℱN hT U hp hpT hC hCT
    hCfin hGs hGb

variable {J U : MarkedHorizonIntegrand P ν ℱ T} {Z : ∀ _ : Fin d, HorizonIntegrand P ℱ T}
  {k : ℝ × E → ℝ} {ℓ L Y₀ : Ω → ℝ} {F : ℝ → ℝ} {K : ℝ≥0} {p : ℝ}

/-- **The jump integrand of `F(L)`, over a region of finite intensity.** -/
theorem integral_mul_jumpIntegrand_eq (𝒲 : CrossWitness D ℱ) (hT : 0 < T)
    (hJ : ∀ ω s e, J.toFun ω s e = k (s, e)) (hp : 0 ≤ p) (hpT : p ≤ T)
    (hℓ : AEStronglyMeasurable[𝒲.poissonLarger p] ℓ P) (hℓ2 : MemLp ℓ 2 P)
    (hL : L =ᵐ[P] fun ω => ℓ ω + J.integral D.N hℱN ω) (hF : LipschitzWith K F)
    (hY₀ : AEStronglyMeasurable[ℱ p] Y₀ P) (hY₀2 : MemLp Y₀ 2 P)
    (hrep : (fun ω => F (L ω)) =ᵐ[P] fun ω => Y₀ ω + jointIntegral hcoord hℱN Z U ω)
    {C : Set (ℝ × E)} (hC : MeasurableSet C) (hCT : C ⊆ Set.Ioc p T ×ˢ Set.univ)
    (hCfin : referenceIntensity ν C ≠ ⊤) {G : Ω → ℝ} (hG : Measurable[ℱ p] G) {M : ℝ}
    (hGb : ∀ ω, |G ω| ≤ M) :
    ∫ q, G q.1 * U.toFun q.1 q.2.1 q.2.2 ∂(P.prod ((referenceIntensity ν).restrict C))
      = ∫ q, G q.1 * (F (L q.1 + k q.2) - F (L q.1))
          ∂(P.prod ((referenceIntensity ν).restrict C)) := by
  have hL2 : MemLp L 2 P := (hℓ2.add (MarkedHorizonIntegrand.memLp D.N hℱN J)).ae_eq hL.symm
  haveI : IsFiniteMeasure ((referenceIntensity ν).restrict C) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hCfin.lt_top⟩
  have hki : Integrable k ((referenceIntensity ν).restrict C) :=
    ((J.memLp_kernel hJ).restrict _).integrable (by norm_num)
  rw [← integral_mul_compensated_mul_jointIntegral hcoord hℱN 𝒲 hT Z U hp hpT hC hCT hCfin hG hGb
      hY₀ hY₀2,
    ← integral_mul_setIntegral_addOnePoint hF (hG.mono (ℱ.le p) le_rfl) hGb hL2.1
      (J.measurable_kernel hJ) hki,
    ← 𝒲.isPoisson.integral_mul_comp_mul_compensated_of_isPoissonFiltration hℱN hT J hJ hp hC
      (hCT.trans (Set.prod_mono (fun _ h => h.1) le_rfl)) hCfin (hG.mono (𝒲.poisson_le p) le_rfl)
      hGb hℓ hℓ2 hL hF]
  refine integral_congr_ae ?_
  filter_upwards [hrep] with ω hω
  rw [← hω]
  ring

omit [IsProbabilityMeasure P] in
/-- An admissible marked integrand is square integrable on a region of the horizon. -/
theorem memLp_integrand_restrict (U : MarkedHorizonIntegrand P ν ℱ T)
    {C : Set (ℝ × E)} (hCT : C ⊆ Set.Icc (0 : ℝ) T ×ˢ Set.univ) :
    MemLp (fun q : Ω × ℝ × E => U.toFun q.1 q.2.1 q.2.2) 2
      (P.prod ((referenceIntensity ν).restrict C)) := by
  have h := U.memLp_uncurry
  rw [markedEnergyMeasure, ← referenceIntensity_restrict_Icc] at h
  exact h.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono hCT le_rfl))

/-- A bounded weight times a deterministic square-integrable weight times a square-integrable
function on the product is integrable. -/
private theorem integrable_mul_mul {μ : Measure (ℝ × E)} [SFinite μ] {G : Ω → ℝ}
    (hG : Measurable G) {M : ℝ} (hGb : ∀ ω, |G ω| ≤ M) {φ : ℝ × E → ℝ} (hφ : MemLp φ 2 μ)
    {V : Ω × ℝ × E → ℝ} (hV : MemLp V 2 (P.prod μ)) :
    Integrable (fun q : Ω × ℝ × E => G q.1 * (φ q.2 * V q)) (P.prod μ) :=
  ((hφ.comp_snd P).integrable_mul hV).bdd_mul (c := M)
    (hG.comp measurable_fst).aestronglyMeasurable
    (Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hGb q.1)

/-- The add-one-point increment is square integrable on the product when the kernel is. -/
theorem memLp_addOnePoint (hF : LipschitzWith K F) (hL : AEStronglyMeasurable L P)
    (hk : Measurable k) {μ : Measure (ℝ × E)} [SFinite μ] (hk2 : MemLp k 2 μ) :
    MemLp (fun q : Ω × ℝ × E => F (L q.1 + k q.2) - F (L q.1)) 2 (P.prod μ) :=
  ((hk2.comp_snd P).const_mul (K : ℝ)).mono
    (aestronglyMeasurable_addOnePoint hF.continuous hL hk μ)
    (Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, NNReal.abs_eq]
      exact abs_comp_add_sub_le hF _ _)

/-- **The jump integrand of `F(L)` at almost every time and mark after `p`.** -/
theorem ae_integral_mul_jumpIntegrand_eq (𝒲 : CrossWitness D ℱ) (hT : 0 < T)
    (hJ : ∀ ω s e, J.toFun ω s e = k (s, e)) (hp : 0 ≤ p) (hpT : p ≤ T)
    (hℓ : AEStronglyMeasurable[𝒲.poissonLarger p] ℓ P) (hℓ2 : MemLp ℓ 2 P)
    (hL : L =ᵐ[P] fun ω => ℓ ω + J.integral D.N hℱN ω) (hF : LipschitzWith K F)
    (hY₀ : AEStronglyMeasurable[ℱ p] Y₀ P) (hY₀2 : MemLp Y₀ 2 P)
    (hrep : (fun ω => F (L ω)) =ᵐ[P] fun ω => Y₀ ω + jointIntegral hcoord hℱN Z U ω)
    {G : Ω → ℝ} (hG : Measurable[ℱ p] G) {M : ℝ} (hGb : ∀ ω, |G ω| ≤ M) :
    ∀ᵐ z ∂((referenceIntensity ν).restrict (Set.Ioc p T ×ˢ Set.univ)),
      ∫ ω, G ω * U.toFun ω z.1 z.2 ∂P = ∫ ω, G ω * (F (L ω + k z) - F (L ω)) ∂P := by
  have hL2 : MemLp L 2 P := (hℓ2.add (MarkedHorizonIntegrand.memLp D.N hℱN J)).ae_eq hL.symm
  have hG' : Measurable G := hG.mono (ℱ.le p) le_rfl
  set W : Set (ℝ × E) := Set.Ioc p T ×ˢ Set.univ with hW
  have hWm : MeasurableSet W := measurableSet_Ioc.prod MeasurableSet.univ
  have hW0 : W ⊆ Set.Icc (0 : ℝ) T ×ˢ Set.univ :=
    Set.prod_mono ((Set.Ioc_subset_Ioc_left hp).trans Set.Ioc_subset_Icc_self) le_rfl
  have hone : ∀ {s : Set (ℝ × E)}, referenceIntensity ν s ≠ ⊤ →
      MemLp (fun _ => (1 : ℝ)) 2 ((referenceIntensity ν).restrict s) := fun {s} hs => by
    haveI : IsFiniteMeasure ((referenceIntensity ν).restrict s) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hs.lt_top⟩
    exact memLp_const 1
  have hint : ∀ s, MeasurableSet s → (referenceIntensity ν).restrict W s < ⊤ →
      ((referenceIntensity ν).restrict W).restrict s = (referenceIntensity ν).restrict (s ∩ W)
        ∧ referenceIntensity ν (s ∩ W) ≠ ⊤
        ∧ Integrable (fun q : Ω × ℝ × E => G q.1 * U.toFun q.1 q.2.1 q.2.2)
            (P.prod ((referenceIntensity ν).restrict (s ∩ W)))
        ∧ Integrable (fun q : Ω × ℝ × E => G q.1 * (F (L q.1 + k q.2) - F (L q.1)))
            (P.prod ((referenceIntensity ν).restrict (s ∩ W))) := by
    intro s hs hsfin
    rw [Measure.restrict_apply hs] at hsfin
    refine ⟨Measure.restrict_restrict hs, hsfin.ne, ?_, ?_⟩
    · simpa only [one_mul] using integrable_mul_mul (P := P) hG' hGb (hone hsfin.ne)
        (memLp_integrand_restrict U (Set.inter_subset_right.trans hW0))
    · simpa only [one_mul] using integrable_mul_mul (P := P) hG' hGb (hone hsfin.ne)
        (memLp_addOnePoint hF hL2.1 (J.measurable_kernel hJ) ((J.memLp_kernel hJ).restrict _))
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
    exact integral_mul_jumpIntegrand_eq hcoord hℱN 𝒲 hT hJ hp hpT hℓ hℓ2 hL hF hY₀ hY₀2 hrep
      (hs.inter hWm) Set.inter_subset_right h2 hG hGb

/-- **The jump integrand of `F(L)` tested against a deterministic weight** `φ`, square integrable
on a region `C` after `p`, of finite intensity or not. -/
theorem integral_mul_weight_jumpIntegrand_eq (𝒲 : CrossWitness D ℱ) (hT : 0 < T)
    (hJ : ∀ ω s e, J.toFun ω s e = k (s, e)) (hp : 0 ≤ p) (hpT : p ≤ T)
    (hℓ : AEStronglyMeasurable[𝒲.poissonLarger p] ℓ P) (hℓ2 : MemLp ℓ 2 P)
    (hL : L =ᵐ[P] fun ω => ℓ ω + J.integral D.N hℱN ω) (hF : LipschitzWith K F)
    (hY₀ : AEStronglyMeasurable[ℱ p] Y₀ P) (hY₀2 : MemLp Y₀ 2 P)
    (hrep : (fun ω => F (L ω)) =ᵐ[P] fun ω => Y₀ ω + jointIntegral hcoord hℱN Z U ω)
    {C : Set (ℝ × E)} (hCT : C ⊆ Set.Ioc p T ×ˢ Set.univ) {φ : ℝ × E → ℝ}
    (hφ : MemLp φ 2 ((referenceIntensity ν).restrict C)) {G : Ω → ℝ} (hG : Measurable[ℱ p] G)
    {M : ℝ} (hGb : ∀ ω, |G ω| ≤ M) :
    ∫ ω, G ω * ∫ z in C, φ z * U.toFun ω z.1 z.2 ∂(referenceIntensity ν) ∂P
      = ∫ ω, G ω * ∫ z in C, φ z * (F (L ω + k z) - F (L ω)) ∂(referenceIntensity ν) ∂P := by
  have hL2 : MemLp L 2 P := (hℓ2.add (MarkedHorizonIntegrand.memLp D.N hℱN J)).ae_eq hL.symm
  have hG' : Measurable G := hG.mono (ℱ.le p) le_rfl
  have hC0 : C ⊆ Set.Icc (0 : ℝ) T ×ˢ Set.univ := hCT.trans
    (Set.prod_mono ((Set.Ioc_subset_Ioc_left hp).trans Set.Ioc_subset_Icc_self) le_rfl)
  have h1 := integrable_mul_mul (P := P) hG' hGb hφ (memLp_integrand_restrict U hC0)
  have h2 := integrable_mul_mul (P := P) hG' hGb hφ
    (memLp_addOnePoint hF hL2.1 (J.measurable_kernel hJ) ((J.memLp_kernel hJ).restrict C))
  simp_rw [← integral_const_mul]
  rw [← integral_prod _ h1, ← integral_prod _ h2, integral_prod_symm _ h1,
    integral_prod_symm _ h2]
  refine integral_congr_ae ?_
  filter_upwards [ae_mono (Measure.restrict_mono hCT le_rfl) (ae_integral_mul_jumpIntegrand_eq
    hcoord hℱN 𝒲 hT hJ hp hpT hℓ hℓ2 hL hF hY₀ hY₀2 hrep hG hGb)] with z hz
  simp only [mul_left_comm (G _) (φ z)]
  rw [integral_const_mul, integral_const_mul, hz]

/-- **The jump integrand of `F(L)` on a cell.** For `A ∈ ℱ_p`, `0 ≤ p ≤ q ≤ T`, `ν B < ∞` and a
deterministic weight `φ`, square integrable on `(p, q] × B`,
`𝔼[1_A ∫_p^q ∫_B φ U dν ds] = 𝔼[1_A ∫_p^q ∫_B φ (F(L + k) - F(L)) dν ds]`. -/
theorem setIntegral_Icc_jumpIntegrand_eq (𝒲 : CrossWitness D ℱ) (hT : 0 < T)
    (hJ : ∀ ω s e, J.toFun ω s e = k (s, e)) (hp : 0 ≤ p) {q : ℝ} (hpq : p ≤ q) (hq : q ≤ T)
    (hℓ : AEStronglyMeasurable[𝒲.poissonLarger p] ℓ P) (hℓ2 : MemLp ℓ 2 P)
    (hL : L =ᵐ[P] fun ω => ℓ ω + J.integral D.N hℱN ω) (hF : LipschitzWith K F)
    (hY₀ : AEStronglyMeasurable[ℱ p] Y₀ P) (hY₀2 : MemLp Y₀ 2 P)
    (hrep : (fun ω => F (L ω)) =ᵐ[P] fun ω => Y₀ ω + jointIntegral hcoord hℱN Z U ω)
    {A : Set Ω} (hA : MeasurableSet[ℱ p] A) {B : Set E} {φ : ℝ × E → ℝ}
    (hφ : MemLp φ 2 ((volume.restrict (Set.Ioc p q)).prod (ν.restrict B))) :
    ∫ ω in A, ∫ s in Set.Icc p q, ∫ e in B, φ (s, e) * U.toFun ω s e ∂ν ∂volume ∂P
      = ∫ ω in A, ∫ s in Set.Icc p q, ∫ e in B,
          φ (s, e) * (F (L ω + k (s, e)) - F (L ω)) ∂ν ∂volume ∂P := by
  have hL2 : MemLp L 2 P := (hℓ2.add (MarkedHorizonIntegrand.memLp D.N hℱN J)).ae_eq hL.symm
  have hCT : Set.Ioc p q ×ˢ B ⊆ Set.Ioc p T ×ˢ Set.univ :=
    Set.prod_mono (Set.Ioc_subset_Ioc_right hq) (Set.subset_univ B)
  have hC0 : Set.Ioc p q ×ˢ B ⊆ Set.Icc (0 : ℝ) T ×ˢ Set.univ := hCT.trans
    (Set.prod_mono ((Set.Ioc_subset_Ioc_left hp).trans Set.Ioc_subset_Icc_self) le_rfl)
  have hμ := referenceIntensity_restrict_Ioc_prod (ν := ν) hp q B
  have hGm : Measurable[ℱ p] (A.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hA
  have hGb : ∀ ω, |A.indicator (fun _ => (1 : ℝ)) ω| ≤ 1 := fun ω => by
    by_cases h : ω ∈ A <;> simp [h]
  have hU2 := memLp_integrand_restrict (P := P) U hC0
  have hΨ2 := memLp_addOnePoint (P := P) hF hL2.1 (J.measurable_kernel hJ)
    ((J.memLp_kernel hJ).restrict (Set.Ioc p q ×ˢ B))
  have key := integral_mul_weight_jumpIntegrand_eq hcoord hℱN 𝒲 hT hJ hp (hpq.trans hq) hℓ hℓ2 hL
    hF hY₀ hY₀2 hrep hCT (hμ ▸ hφ) hGm hGb
  rw [hμ] at key hU2 hΨ2
  have hconv : ∀ {V : Ω × ℝ × E → ℝ},
      MemLp V 2 (P.prod ((volume.restrict (Set.Ioc p q)).prod (ν.restrict B))) →
      ∫ ω in A, ∫ s in Set.Icc p q, ∫ e in B, φ (s, e) * V (ω, s, e) ∂ν ∂volume ∂P
        = ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω
            * ∫ z, φ z * V (ω, z) ∂((volume.restrict (Set.Ioc p q)).prod (ν.restrict B)) ∂P := by
    intro V hV
    rw [← integral_indicator (ℱ.le p A hA)]
    refine integral_congr_ae ?_
    filter_upwards [((hφ.comp_snd P).integrable_mul hV).prod_right_ae] with ω hω
    replace hω : Integrable (fun z => φ z * V (ω, z))
        ((volume.restrict (Set.Ioc p q)).prod (ν.restrict B)) := hω
    by_cases h : ω ∈ A
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, one_mul, integral_prod _ hω,
        integral_Icc_eq_integral_Ioc]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
  rw [hconv hU2, hconv hΨ2]
  exact key

end LevyStochCalc.Driver.LevyDriver
