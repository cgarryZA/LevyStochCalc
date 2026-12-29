/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Brownian.EuclideanFibre
import LevyStochCalc.BSDEJ.HilbertCellProjection
import LevyStochCalc.BSDEJ.HilbertCellRate
import LevyStochCalc.Driver.GaussianShiftRepresentation

/-!
# Conditional cell integrals of the Brownian integrand of a Lipschitz function

Let `L = ℓ + ∑_j ∫_0^T γ(s) σ_j dW^j` with `σ ∈ ℝ^d` and `ℓ` measurable at time `0` of the
enlargement carrying the Poisson random measure, let `F` be `K`-Lipschitz, and let
`F(L) = Y₀ + ∫_0^T Z dW + ∫_0^T ∫_E U dÑ`. For weights `c, γ` nonnegative and nondecreasing on
`[0, T]`, the conditional cell integrals of the `ℝ^d`-valued process `c(s) Z_s` are those of

`Ψ_s = c(s) γ(s) F'(L) σ`,

a family of mean-square norm at most `K c(s) γ(s) ‖σ‖` and of increments at most
`K ‖σ‖ (c(t) γ(t) − c(s) γ(s))`.

## Main statements

* `condExp_cell_ae_eq_gaussianShift` — the equality of the conditional cell integrals.
* `exists_gaussianShift_family` — the family `Ψ` with its bounds.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace LevyStochCalc.BSDEJ.HilbertCell

open Brownian.Ito Brownian.Multidim.MultidimBrownianMotion Poisson Poisson.Compensated Driver
  Driver.LevyDriver

universe u v w

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}
  {D : LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ mΩ} {T : ℝ}

/-- The derivative of a `K`-Lipschitz real function is bounded by `K`. -/
theorem abs_deriv_le_of_lipschitz {F : ℝ → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F) (x : ℝ) :
    |deriv F x| ≤ K := by
  rw [← Real.norm_eq_abs]
  exact norm_deriv_le_of_lipschitz hF

/-- **Conditional cell integrals of the Brownian integrand of `F(L)`**, as an identity between
`ℝ^d`-valued processes, with a bounded deterministic weight `c`. -/
theorem condExp_cell_ae_eq_gaussianShift
    (hcoord : ∀ k : Fin d, Brownian.IsBrownianFiltration (D.W.W k) ℱ)
    (hℱN : IsPoissonFiltration D.N ℱ) (𝒲 : CrossWitness D ℱ)
    {I Z : ∀ _ : Fin d, HorizonIntegrand P ℱ T} {U : MarkedHorizonIntegrand P ν ℱ T}
    {k : Fin d → ℝ → ℝ} (hI : ∀ j ω s, (I j).toFun ω s = k j s) {ℓ L Y₀ : Ω → ℝ}
    (hℓ : AEStronglyMeasurable[𝒲.brownianLarger 0] ℓ P) (hℓ2 : MemLp ℓ 2 P)
    (hL : L =ᵐ[P] fun ω => ℓ ω + vectorIntegral D.W hcoord I ω) {F : ℝ → ℝ} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hY₀ : AEStronglyMeasurable[ℱ 0] Y₀ P) (hY₀2 : MemLp Y₀ 2 P)
    (hrep : (fun ω => F (L ω)) =ᵐ[P] fun ω => Y₀ ω + jointIntegral hcoord hℱN Z U ω)
    {c : ℝ → ℝ} {V Ψ : Ω → ℝ → EuclideanSpace ℝ (Fin d)}
    (hV : StronglyMeasurable (Function.uncurry V)) (hΨ : StronglyMeasurable (Function.uncurry Ψ))
    (hVq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤)
    (hΨq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖Ψ ω s‖ₑ ^ 2 ∂volume ∂P < ⊤)
    (hVZ : ∀ ω, ∀ s ∈ Set.Icc 0 T, ∀ j, V ω s j = c s * (Z j).toFun ω s)
    (hΨF : ∀ᵐ ω ∂P, ∀ s ∈ Set.Icc 0 T, ∀ j, Ψ ω s j = c s * (k j s * deriv F (L ω)))
    {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ T) :
    P[fun ω => ∫ s in Set.Icc p q, V ω s | ℱ p]
      =ᵐ[P] P[fun ω => ∫ s in Set.Icc p q, Ψ ω s | ℱ p] := by
  classical
  have hsub : Set.Icc p q ⊆ Set.Icc 0 T := Set.Icc_subset_Icc hp hq
  have hVc := (lintegral_mono fun _ => lintegral_mono_set hsub).trans_lt hVq
  have hΨc := (lintegral_mono fun _ => lintegral_mono_set hsub).trans_lt hΨq
  refine condExp_ae_eq_of_setIntegral_inner_eq (ℱ.le p)
    ((memLp_setIntegral_Icc hV hVc).integrable one_le_two)
    ((memLp_setIntegral_Icc hΨ hΨc).integrable one_le_two)
    (S := Set.range fun j : Fin d => EuclideanSpace.single j (1 : ℝ)) (fun x hx => ?_) ?_
  · ext j
    have := hx _ ⟨j, rfl⟩
    simpa [EuclideanSpace.inner_single_left] using this
  rintro _ ⟨j, rfl⟩ A hA
  have hAm := ℱ.le p A hA
  -- pairing a process with a basis vector and integrating the sample point first
  have hin : ∀ {X : Ω → ℝ → EuclideanSpace ℝ (Fin d)}, StronglyMeasurable (Function.uncurry X) →
      ∫⁻ ω, ∫⁻ s in Set.Icc p q, ‖X ω s‖ₑ ^ 2 ∂volume ∂P < ⊤ →
      ∫ ω in A, inner ℝ (EuclideanSpace.single j (1 : ℝ)) (∫ s in Set.Icc p q, X ω s) ∂P
        = ∫ s in Set.Ioc p q, ∫ ω in A, X ω s j ∂P := by
    intro X hX hXq
    have hXL := memLp_prod_restrict hX hXq
    have hXj : Integrable (fun z : Ω × ℝ => X z.1 z.2 j)
        ((P.restrict A).prod (volume.restrict (Set.Icc p q))) := by
      have h1 : Integrable (fun z : Ω × ℝ => X z.1 z.2 j)
          (P.prod (volume.restrict (Set.Icc p q))) := by
        refine ((hXL.integrable one_le_two).norm).mono
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable hXL.1)
          (ae_of_all _ fun z => ?_)
        rw [norm_norm]
        exact PiLp.norm_apply_le _ j
      exact h1.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
    rw [← integral_Icc_eq_integral_Ioc, ← integral_integral_swap hXj]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_memLp_section hX hXq] with ω hω
    rw [← integral_inner (hω.integrable one_le_two)]
    exact integral_congr_ae (ae_of_all _ fun s => by simp [EuclideanSpace.inner_single_left])
  rw [hin hV hVc, hin hΨ hΨc]
  have hGm : Measurable[ℱ p] (A.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hA
  have hGb : ∀ ω, |A.indicator (fun _ => (1 : ℝ)) ω| ≤ 1 := fun ω => by
    by_cases h : ω ∈ A <;> simp [h]
  have hind : ∀ f : Ω → ℝ, ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω * f ω ∂P = ∫ ω in A, f ω ∂P :=
    fun f => by
      rw [← integral_indicator hAm]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      by_cases h : ω ∈ A <;> simp [h]
  have key := ae_integral_mul_brownianIntegrand_eq hcoord hℱN 𝒲 hI hp
    (hℓ.mono (𝒲.brownianLarger.mono hp)) hℓ2 hL hF (hY₀.mono (ℱ.mono hp)) hY₀2 hrep hGm hGb j
  refine integral_congr_ae ?_
  filter_upwards [ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hq) le_rfl) key,
    ae_restrict_mem measurableSet_Ioc] with s hs hsm
  have hs0 : s ∈ Set.Icc 0 T := hsub (Set.Ioc_subset_Icc_self hsm)
  rw [hind, hind] at hs
  rw [setIntegral_congr_ae (g := fun ω => c s * (k j s * deriv F (L ω))) hAm
    (hΨF.mono fun ω hω _ => hω s hs0 j)]
  simp only [hVZ _ s hs0 j, integral_const_mul, hs]

/-- **The family projected onto the Brownian integrand.** For `F` `K`-Lipschitz,
`L = ℓ + ∑_j ∫_0^T γ(s) σ_j dW^j` and `c, γ` nonnegative and nondecreasing on `[0, T]`, there is a
jointly measurable `ℝ^d`-valued family with the conditional cell integrals of `c(s) Z_s`, of
mean-square norm at most `K c(t) γ(t) ‖σ‖` and of increments at most the increments of this
bound. -/
theorem exists_gaussianShift_family
    (hcoord : ∀ k : Fin d, Brownian.IsBrownianFiltration (D.W.W k) ℱ)
    (hℱN : IsPoissonFiltration D.N ℱ) (𝒲 : CrossWitness D ℱ) (hT : 0 < T)
    {I Z : ∀ _ : Fin d, HorizonIntegrand P ℱ T} {U : MarkedHorizonIntegrand P ν ℱ T}
    {γ c : ℝ → ℝ} {σ : EuclideanSpace ℝ (Fin d)}
    (hI : ∀ j ω, ∀ s ∈ Set.Icc 0 T, (I j).toFun ω s = γ s * σ j) {ℓ L Y₀ : Ω → ℝ}
    (hℓ : AEStronglyMeasurable[𝒲.brownianLarger 0] ℓ P) (hℓ2 : MemLp ℓ 2 P)
    (hL : L =ᵐ[P] fun ω => ℓ ω + vectorIntegral D.W hcoord I ω) {F : ℝ → ℝ} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hY₀ : AEStronglyMeasurable[ℱ 0] Y₀ P) (hY₀2 : MemLp Y₀ 2 P)
    (hrep : (fun ω => F (L ω)) =ᵐ[P] fun ω => Y₀ ω + jointIntegral hcoord hℱN Z U ω)
    (hγ0 : 0 ≤ γ 0) (hγ : MonotoneOn γ (Set.Icc 0 T)) (hc0 : 0 ≤ c 0)
    (hc : MonotoneOn c (Set.Icc 0 T)) :
    ∃ Ψ : Ω → ℝ → EuclideanSpace ℝ (Fin d), StronglyMeasurable (Function.uncurry Ψ) ∧
      (∀ t ∈ Set.Icc 0 T,
        ∫⁻ ω, ‖Ψ ω t‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal ((K * (c t * γ t) * ‖σ‖) ^ 2)) ∧
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∫⁻ ω, ‖Ψ ω t - Ψ ω s‖ₑ ^ 2 ∂P
        ≤ ENNReal.ofReal ((K * (c t * γ t) * ‖σ‖ - K * (c s * γ s) * ‖σ‖) ^ 2)) ∧
      ∀ p q, 0 ≤ p → p < q → q ≤ T →
        P[fun ω => ∫ s in Set.Icc p q, c s • HorizonIntegrand.euclidean Z ω s | ℱ p]
          =ᵐ[P] P[fun ω => ∫ s in Set.Icc p q, Ψ ω s | ℱ p] := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hTT : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  have hcs : ∀ s ∈ Set.Icc 0 T, 0 ≤ c s := fun s hs => hc0.trans (hc h0 hs hs.1)
  have hγs : ∀ s ∈ Set.Icc 0 T, 0 ≤ γ s := fun s hs => hγ0.trans (hγ h0 hs hs.1)
  have hcγ : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, s ≤ t → c s * γ s ≤ c t * γ t :=
    fun s hs t ht hst => mul_le_mul (hc hs ht hst) (hγ hs ht hst) (hγs s hs) (hcs t ht)
  set c' : ℝ → ℝ := (Set.Icc 0 T).indicator c
  set γ' : ℝ → ℝ := (Set.Icc 0 T).indicator γ
  have hc'm : Measurable c' := measurable_indicator_Icc_of_monotoneOn hT.le hc
  have hγ'm : Measurable γ' := measurable_indicator_Icc_of_monotoneOn hT.le hγ
  have hc'e : ∀ s ∈ Set.Icc 0 T, c' s = c s := fun s hs => Set.indicator_of_mem hs c
  have hγ'e : ∀ s ∈ Set.Icc 0 T, γ' s = γ s := fun s hs => Set.indicator_of_mem hs γ
  have hIk : ∀ j ω s, (I j).toFun ω s = γ' s * σ j := fun j ω s => by
    by_cases hs : s ∈ Set.Icc 0 T
    · rw [hγ'e s hs, hI j ω s hs]
    · rw [show γ' s = 0 from Set.indicator_of_notMem hs γ, zero_mul, (I j).vanishing ω s hs]
  have hL2 : MemLp L 2 P := (hℓ2.add (memLp_vectorIntegral D.W hcoord I)).ae_eq hL.symm
  set L' : Ω → ℝ := hL2.1.mk L
  have hL'm : Measurable L' := hL2.1.stronglyMeasurable_mk.measurable
  set Ψ : Ω → ℝ → EuclideanSpace ℝ (Fin d) := fun ω s =>
    (c' s * γ' s * deriv F (L' ω)) • σ with hΨdef
  have hΨe : ∀ ω, ∀ s ∈ Set.Icc 0 T, Ψ ω s = (c s * γ s * deriv F (L' ω)) • σ := fun ω s hs => by
    simp only [Ψ, hc'e s hs, hγ'e s hs]
  have hΨm : StronglyMeasurable (Function.uncurry Ψ) :=
    (((hc'm.mul hγ'm).comp measurable_snd).mul
      (((measurable_deriv F).comp hL'm).comp measurable_fst)).stronglyMeasurable.smul_const σ
  have hbd : ∀ (r : ℝ), 0 ≤ r → ∀ ω,
      ‖(r * deriv F (L' ω)) • σ‖ₑ ^ 2 ≤ ENNReal.ofReal ((K * r * ‖σ‖) ^ 2) := fun r hr ω => by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_smul, norm_mul,
      Real.norm_of_nonneg hr, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ 2)
    rw [mul_comm (K : ℝ) r]
    gcongr
    exact abs_deriv_le_of_lipschitz hF _
  have hint : ∀ {f : Ω → ℝ≥0∞} {C : ℝ≥0∞}, (∀ ω, f ω ≤ C) → ∫⁻ ω, f ω ∂P ≤ C := fun hf =>
    (lintegral_mono hf).trans (by simp)
  have hΨb : ∀ t ∈ Set.Icc 0 T,
      ∫⁻ ω, ‖Ψ ω t‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal ((K * (c t * γ t) * ‖σ‖) ^ 2) := fun t ht =>
    hint fun ω => by
      rw [hΨe ω t ht]
      exact hbd _ (mul_nonneg (hcs t ht) (hγs t ht)) ω
  refine ⟨Ψ, hΨm, hΨb, fun s t hs hst ht => ?_, fun p q hp _ hq => ?_⟩
  · have hs' : s ∈ Set.Icc 0 T := ⟨hs, hst.trans ht⟩
    have ht' : t ∈ Set.Icc 0 T := ⟨hs.trans hst, ht⟩
    refine hint fun ω => ?_
    rw [hΨe ω t ht', hΨe ω s hs', ← sub_smul, ← sub_mul, ← sub_mul, ← mul_sub]
    exact hbd _ (sub_nonneg.mpr (hcγ s hs' t ht' hst)) ω
  · have hg0 : ∀ t ∈ Set.Icc 0 T, 0 ≤ K * (c t * γ t) * ‖σ‖ := fun t ht =>
      mul_nonneg (mul_nonneg K.2 (mul_nonneg (hcs t ht) (hγs t ht))) (norm_nonneg _)
    have hΨq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖Ψ ω s‖ₑ ^ 2 ∂volume ∂P < ⊤ :=
      (lintegral_cell_le_of_forall_le hΨm hT.le fun t ht => (hΨb t ht).trans
        (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hg0 t ht)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcγ t ht T hTT ht.2) K.2)
            (norm_nonneg _)) 2))).trans_lt ENNReal.ofReal_lt_top
    refine condExp_cell_ae_eq_gaussianShift hcoord hℱN 𝒲 hIk hℓ hℓ2 hL hF hY₀ hY₀2 hrep (c := c)
      (HorizonIntegrand.stronglyMeasurable_smul_euclidean Z hT.le hc) hΨm
      (HorizonIntegrand.lintegral_smul_euclidean_sq_lt_top Z hc) hΨq
      (fun ω s _ j => by simp) ?_ hp hq
    filter_upwards [hL2.1.ae_eq_mk] with ω hω s hs j
    rw [hΨe ω s hs, hω, hγ'e s hs, PiLp.smul_apply, smul_eq_mul]
    ring

end LevyStochCalc.BSDEJ.HilbertCell
