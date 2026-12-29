/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.BSDEJ.HilbertCellProjection
import LevyStochCalc.Driver.AddOnePointRepresentation

/-!
# Conditional cell integrals of the jump integrand of a Lipschitz function

Let `L = ℓ + ∫_0^T ∫_E k dÑ` with a deterministic kernel `k`, let `F` be Lipschitz, and let
`F(L) = Y₀ + ∫_0^T Z dW + ∫_0^T ∫_E U dÑ`. For a deterministic `w ∈ L²(0, T)` consider the
`L²(ν)`-valued processes

`V_s = w(s) U_s` and `Ψ_s(e) = w(s) (F(L + k(s, e)) - F(L))`.

Their conditional cell integrals agree:
`𝔼[∫_p^q V_s ds | ℱ_p] = 𝔼[∫_p^q Ψ_s ds | ℱ_p]` for `0 ≤ p < q ≤ T`.

## Main statements

* `condExp_cell_ae_eq_addOnePoint` — the equality of the conditional cell integrals.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace LevyStochCalc.BSDEJ.HilbertCell

open Brownian.Ito Poisson Poisson.Compensated Driver Driver.LevyDriver

universe u v w

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}
  {D : LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ mΩ} {T : ℝ}

/-- **Conditional cell integrals of the jump integrand of `F(L)`**, as an identity between
`L²(ν)`-valued processes, with a deterministic weight `c`. -/
theorem condExp_cell_ae_eq_addOnePoint
    (hcoord : ∀ k : Fin d, Brownian.IsBrownianFiltration (D.W.W k) ℱ)
    (hℱN : IsPoissonFiltration D.N ℱ) (𝒲 : CrossWitness D ℱ) (hT : 0 < T)
    {J U : MarkedHorizonIntegrand P ν ℱ T} {Z : ∀ _ : Fin d, HorizonIntegrand P ℱ T}
    {k : ℝ × E → ℝ} (hJ : ∀ ω s e, J.toFun ω s e = k (s, e)) {ℓ L Y₀ : Ω → ℝ}
    (hℓ : AEStronglyMeasurable[𝒲.poissonLarger 0] ℓ P) (hℓ2 : MemLp ℓ 2 P)
    (hL : L =ᵐ[P] fun ω => ℓ ω + J.integral D.N hℱN ω) {F : ℝ → ℝ} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hY₀ : AEStronglyMeasurable[ℱ 0] Y₀ P) (hY₀2 : MemLp Y₀ 2 P)
    (hrep : (fun ω => F (L ω)) =ᵐ[P] fun ω => Y₀ ω + jointIntegral hcoord hℱN Z U ω)
    {c : ℝ → ℝ} (hc : MemLp c 2 (volume.restrict (Set.Icc (0 : ℝ) T)))
    {V Ψ : Ω → ℝ → Lp ℝ 2 ν} (hV : StronglyMeasurable (Function.uncurry V))
    (hΨ : StronglyMeasurable (Function.uncurry Ψ))
    (hVq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤)
    (hΨq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖Ψ ω s‖ₑ ^ 2 ∂volume ∂P < ⊤)
    (hVU : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
      V ω s =ᵐ[ν] fun e => c s * U.toFun ω s e)
    (hΨF : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
      Ψ ω s =ᵐ[ν] fun e => c s * (F (L ω + k (s, e)) - F (L ω)))
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ T) :
    P[fun ω => ∫ s in Set.Icc p q, V ω s | ℱ p]
      =ᵐ[P] P[fun ω => ∫ s in Set.Icc p q, Ψ ω s | ℱ p] := by
  have hsub : Set.Icc p q ⊆ Set.Icc 0 T := Set.Icc_subset_Icc hp hq
  refine condExp_cell_ae_eq_of_setIntegral_indicator_eq hV hΨ
    ((lintegral_mono fun _ => lintegral_mono_set hsub).trans_lt hVq)
    ((lintegral_mono fun _ => lintegral_mono_set hsub).trans_lt hΨq) fun A hA B hB hνB => ?_
  haveI : IsFiniteMeasure (ν.restrict B) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hφ : MemLp (fun z : ℝ × E => c z.1) 2
      ((volume.restrict (Set.Ioc p q)).prod (ν.restrict B)) :=
    (hc.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Icc_self.trans hsub) le_rfl)).comp_fst
      (ν.restrict B)
  have hcongr : ∀ {X : Ω → ℝ → Lp ℝ 2 ν} {R : Ω → ℝ → E → ℝ},
      (∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), X ω s =ᵐ[ν] R ω s) →
      ∫ ω in A, ∫ s in Set.Icc p q, ∫ e in B, X ω s e ∂ν ∂volume ∂P
        = ∫ ω in A, ∫ s in Set.Icc p q, ∫ e in B, R ω s e ∂ν ∂volume ∂P := by
    intro X R h
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [h] with ω hω
    refine integral_congr_ae ?_
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hω] with s hs
    exact integral_congr_ae (ae_restrict_of_ae hs)
  rw [hcongr hVU, hcongr hΨF]
  exact setIntegral_Icc_jumpIntegrand_eq hcoord hℱN 𝒲 hT hJ hp hpq.le hq
    (hℓ.mono (𝒲.poissonLarger.mono hp)) hℓ2 hL hF (hY₀.mono (ℱ.mono hp)) hY₀2 hrep hA hφ

end LevyStochCalc.BSDEJ.HilbertCell
