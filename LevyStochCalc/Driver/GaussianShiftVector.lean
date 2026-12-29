/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Brownian.IncrementVector
import LevyStochCalc.Driver.GaussianShiftRepresentation

/-!
# The Brownian integrand of a Lipschitz function of a random vector on one cell

Let `L = ℓ + ∑_i (W^i_q − W^i_p) σ_i` in `ℝⁿ` with `σ_1, …, σ_d ∈ ℝⁿ` and `ℓ` measurable at time
`p` of the enlargement carrying the Poisson random measure, let `F : ℝⁿ → ℝ` be `K`-Lipschitz, and
let `F(L) = Y₀ + ∫_0^T Z dW + ∫_0^T ∫_E U dÑ` be a representation of `F(L)` over a Lévy driver.
For `G` bounded and measurable at time `p` and `η² ≤ q − p`, the pairing of `G` with
`∫_p^q Z^j ds` is that of `G` with the finite shift `(q − p) η⁻¹ (F(L + η σ_j) − F(L))`, up to

`η K ((q − p) ∑_i ‖σ_i‖²)^{1/2} 𝔼|G|`.

No derivative of `F` enters.

## Main statements

* `LevyDriver.abs_integral_mul_shift_sub_increment_le` — the finite shift against the increment.
* `LevyDriver.integral_mul_increment_mul_jointIntegral` — the pairing of a joint integral with an
  increment.
* `LevyDriver.abs_integral_mul_shift_sub_brownianIntegrand_le` — the finite shift against the
  integrand.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace LevyStochCalc.Driver.LevyDriver

open Brownian.Ito Brownian.Multidim.MultidimBrownianMotion Poisson Poisson.Compensated

universe u v w

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d n : ℕ}
  {D : LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ mΩ} {T p q : ℝ}
  (hcoord : ∀ k : Fin d, Brownian.IsBrownianFiltration (D.W.W k) ℱ)
  (hℱN : IsPoissonFiltration D.N ℱ)
  {Z : ∀ _ : Fin d, HorizonIntegrand P ℱ T} {U : MarkedHorizonIntegrand P ν ℱ T}
  {σ : Fin d → EuclideanSpace ℝ (Fin n)} {ℓ L : Ω → EuclideanSpace ℝ (Fin n)} {Y₀ G : Ω → ℝ}
  {F : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0} {η M : ℝ}

/-- **The finite shift of `F(L)` against a Brownian increment**: for
`L = ℓ + ∑_i (W^i_q − W^i_p) σ_i`, `δ = q − p` and `η² ≤ δ`,
`|𝔼[G (F(L + η σ_j) − F(L))] − (η / δ) 𝔼[G F(L) (W^j_q − W^j_p)]|
  ≤ (η² / δ) K (δ ∑_i ‖σ_i‖²)^{1/2} 𝔼|G|`. -/
theorem abs_integral_mul_shift_sub_increment_le (𝒲 : CrossWitness D ℱ) (hp : 0 ≤ p)
    (hpq : p < q) (hη : η ^ 2 ≤ q - p) (hℓ : AEStronglyMeasurable[𝒲.brownianLarger p] ℓ P)
    (hℓ2 : MemLp ℓ 2 P)
    (hL : L =ᵐ[P] fun ω => ℓ ω + ∑ i, ((D.W.W i).W q ω - (D.W.W i).W p ω) • σ i)
    (hF : LipschitzWith K F) (hG : Measurable[ℱ p] G) (hGb : ∀ ω, |G ω| ≤ M) (j : Fin d) :
    |∫ ω, G ω * (F (L ω + η • σ j) - F (L ω)) ∂P
        - η / (q - p) * ∫ ω, G ω * (F (L ω) * ((D.W.W j).W q ω - (D.W.W j).W p ω)) ∂P|
      ≤ η ^ 2 / (q - p) * (K * √((q - p) * ∑ i, ‖σ i‖ ^ 2)) * ∫ ω, |G ω| ∂P := by
  have hδ : 0 < q - p := sub_pos.mpr hpq
  have hc : ((q - p).toNNReal : ℝ) = q - p := Real.coe_toNNReal _ hδ.le
  have h := (isCondGaussianVector_increment D.W 𝒲.isBrownian hp hpq).abs_integral_mul_shift_sub_le
    (𝒲.brownianLarger.le p) (fun i => memLp_two_increment (D.W.W i) hp hpq)
    (Real.toNNReal_pos.mpr hδ).ne' (η := η) (by rwa [hc]) hℓ hℓ2 hL hF
    (hG.mono (𝒲.brownian_le p) le_rfl) hGb j
  rwa [hc] at h

/-- **The pairing of a joint integral with a Brownian increment** over `(p, q]` is the integral
over the cell of the integrand of the same coordinate. -/
theorem integral_mul_increment_mul_jointIntegral (𝒲 : CrossWitness D ℱ) (hp : 0 ≤ p)
    (hpq : p < q) (hq : q ≤ T) (hG : Measurable[ℱ p] G) (hGb : ∀ ω, |G ω| ≤ M)
    (hY₀ : AEStronglyMeasurable[ℱ p] Y₀ P) (hY₀2 : MemLp Y₀ 2 P) (j : Fin d) :
    ∫ ω, G ω * ((Y₀ ω + jointIntegral hcoord hℱN Z U ω)
        * ((D.W.W j).W q ω - (D.W.W j).W p ω)) ∂P
      = ∫ ω, G ω * (∫ s in Set.Icc p q, (Z j).toFun ω s) ∂P := by
  set H : HorizonIntegrand P ℱ T := HorizonIntegrand.window P ℱ hp hq with hH
  have hHi := HorizonIntegrand.integral_window (T := T) (D.W.W j) (hcoord j) hp hpq hq
  have hz : ∀ ω, ∀ s ≤ p, H.toFun ω s = 0 := fun ω s hs => by
    rw [hH, HorizonIntegrand.window_toFun]
    exact Set.indicator_of_notMem (fun h => absurd h.1 (not_lt.mpr hs)) _
  have key := integral_mul_integral_mul_jointIntegral hcoord hℱN 𝒲 Z U hp (hpq.trans_le hq) j H hz
    hG hGb hY₀ hY₀2
  have hsub : Set.Ioc p q ⊆ Set.Icc 0 T :=
    Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc hp hq)
  calc _ = ∫ ω, G ω * H.integral (D.W.W j) (hcoord j) ω
          * (Y₀ ω + jointIntegral hcoord hℱN Z U ω) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hHi] with ω hω
        rw [hω]
        ring
    _ = _ := by
        rw [key]
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        have e : ∀ s, G ω * (H.toFun ω s * (Z j).toFun ω s)
            = (Set.Ioc p q).indicator (fun s => G ω * (Z j).toFun ω s) s := fun s => by
          rw [hH, HorizonIntegrand.window_toFun]
          by_cases hs : s ∈ Set.Ioc p q <;> simp [hs]
        simp only [e]
        rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub,
          integral_const_mul, integral_Icc_eq_integral_Ioc]

/-- **The finite shift of `F(L)` against the Brownian integrand**: for
`F(L) = Y₀ + ∫_0^T Z dW + ∫_0^T ∫_E U dÑ`, `L = ℓ + ∑_i (W^i_q − W^i_p) σ_i`, `δ = q − p` and
`η² ≤ δ`, the pairings of `G` with `F(L + η σ_j) − F(L)` and with `(η / δ) ∫_p^q Z^j ds` differ by
at most `(η² / δ) K (δ ∑_i ‖σ_i‖²)^{1/2} 𝔼|G|`. -/
theorem abs_integral_mul_shift_sub_brownianIntegrand_le (𝒲 : CrossWitness D ℱ) (hp : 0 ≤ p)
    (hpq : p < q) (hq : q ≤ T) (hη : η ^ 2 ≤ q - p)
    (hℓ : AEStronglyMeasurable[𝒲.brownianLarger p] ℓ P) (hℓ2 : MemLp ℓ 2 P)
    (hL : L =ᵐ[P] fun ω => ℓ ω + ∑ i, ((D.W.W i).W q ω - (D.W.W i).W p ω) • σ i)
    (hF : LipschitzWith K F) (hY₀ : AEStronglyMeasurable[ℱ p] Y₀ P) (hY₀2 : MemLp Y₀ 2 P)
    (hrep : (fun ω => F (L ω)) =ᵐ[P] fun ω => Y₀ ω + jointIntegral hcoord hℱN Z U ω)
    (hG : Measurable[ℱ p] G) (hGb : ∀ ω, |G ω| ≤ M) (j : Fin d) :
    |∫ ω, G ω * (F (L ω + η • σ j) - F (L ω)) ∂P
        - η / (q - p) * ∫ ω, G ω * (∫ s in Set.Icc p q, (Z j).toFun ω s) ∂P|
      ≤ η ^ 2 / (q - p) * (K * √((q - p) * ∑ i, ‖σ i‖ ^ 2)) * ∫ ω, |G ω| ∂P := by
  rw [← integral_mul_increment_mul_jointIntegral hcoord hℱN (Z := Z) (U := U) 𝒲 hp hpq hq hG hGb
    hY₀ hY₀2 j]
  refine le_of_eq_of_le ?_ (abs_integral_mul_shift_sub_increment_le 𝒲 hp hpq hη hℓ hℓ2 hL hF hG
    hGb j)
  congr 3
  refine integral_congr_ae ?_
  filter_upwards [hrep] with ω hω
  rw [hω]

/-- The displacement of a cell by its Brownian increment is measurable at time `p` of the
enlargement carrying the Brownian motion. -/
theorem stronglyMeasurable_sum_increment_smul (𝒲 : CrossWitness D ℱ)
    (σ : Fin d → EuclideanSpace ℝ (Fin n)) (r p q : ℝ) :
    StronglyMeasurable[𝒲.poissonLarger r]
      fun ω => ∑ i, ((D.W.W i).W q ω - (D.W.W i).W p ω) • σ i :=
  Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    (𝒲.measurable_increment i r p q).stronglyMeasurable.smul_const (σ i)

end LevyStochCalc.Driver.LevyDriver
