/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.BSDEJ.GaussianShiftCell
import LevyStochCalc.BSDEJ.HilbertCellAffine
import LevyStochCalc.BSDEJ.HilbertCellProjectionBound
import LevyStochCalc.BSDEJ.HilbertCellRateVariation
import LevyStochCalc.Driver.BrownianIntegrandZero

/-!
# The cell-projection rate of the Brownian integrand of a Lipschitz function

Let `L = ℓ + ∑_j ∫_0^T γ(s) σ_j dW^j` with `σ ∈ ℝ^d` and `ℓ` measurable at time `0` of the
enlargement carrying the Poisson random measure, let `F` be `K`-Lipschitz, and let
`F(L) = Y₀ + ∫_0^T Z dW + ∫_0^T ∫_E U dÑ`. For weights `c, γ` nonnegative and nondecreasing on
`[0, T]`, the `ℝ^d`-valued process `V_s = c(s) Z_s` satisfies on the uniform grid with `N` steps

`∑_{i < N} 𝔼 ∫_{t_i}^{t_{i+1}} ‖V_s − V̌_i‖² ds ≤ (K c(T) γ(T) ‖σ‖)² T / N`,

and `𝔼 ∫_a^b ‖V_s‖² ds ≤ (K c(T) γ(T) ‖σ‖)² (b − a)` for `0 ≤ a ≤ b ≤ T`. The variable `ℓ` may
contain the compensated integral of any deterministic kernel. No differentiability of `F` is
assumed.

## Main statements

* `cellDefect_smul_euclidean_le` — the rate for `c(s) Z_s`.
* `lintegral_smul_euclidean_sq_le` — the energy of `c(s) Z_s` on an interval.
* `cellDefect_le_of_ae_eq_affine_euclidean` — the rate for `r S(c(s) Z_s) + w`, with `S` a linear
  isometry.
* `aestronglyMeasurable_add_integral_deterministic` — absorbing a compensated integral in `ℓ`.
* `cellDefect_smul_euclidean_le_of_jointIntegral` — the rate for
  `L = ℓ + ∫ γ σ dW + ∫ ∫ k dÑ`.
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

/-- **The cell-projection rate of the weighted Brownian integrand `c(s) Z_s`** of `F(L)`, for
`L = ℓ + ∑_j ∫_0^T γ(s) σ_j dW^j`, with `F` `K`-Lipschitz and `c, γ` nonnegative and nondecreasing
on `[0, T]`: on the uniform grid with `N` steps the defect is at most
`(K c(T) γ(T) ‖σ‖)² T / N`. -/
theorem cellDefect_smul_euclidean_le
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
    (hc : MonotoneOn c (Set.Icc 0 T)) (N : ℕ) :
    cellDefect ℱ P T N (fun ω s => c s • HorizonIntegrand.euclidean Z ω s)
      ≤ ENNReal.ofReal ((K * (c T * γ T) * ‖σ‖) ^ 2 * (T / N)) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  obtain ⟨Ψ, hΨm, hΨb, hΨv, hproj⟩ := exists_gaussianShift_family hcoord hℱN 𝒲 hT hI hℓ hℓ2 hL hF
    hY₀ hY₀2 hrep hγ0 hγ hc0 hc
  have hmono : MonotoneOn (fun t => K * (c t * γ t) * ‖σ‖) (Set.Icc 0 T) := fun s hs t ht hst =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul (hc hs ht hst)
      (hγ hs ht hst) (hγ0.trans (hγ h0 hs hs.1)) (hc0.trans (hc h0 ht ht.1))) K.coe_nonneg)
      (norm_nonneg _)
  refine (cellDefect_le_of_projection_variation hT
    (mul_nonneg (mul_nonneg K.coe_nonneg (mul_nonneg hc0 hγ0)) (norm_nonneg σ))
    (HorizonIntegrand.stronglyMeasurable_smul_euclidean Z hT.le hc)
    (HorizonIntegrand.progressivelyMeasurable_smul_euclidean Z hT.le hc)
    (HorizonIntegrand.lintegral_smul_euclidean_sq_lt_top Z hc) hΨm (hΨb 0 h0) hmono hΨv hproj
    N).trans (le_of_eq ?_)
  rw [add_sub_cancel]

/-- **The energy of the weighted Brownian integrand `c(s) Z_s`** of `F(L)` on `[a, b] ⊆ [0, T]` is
at most `(K c(T) γ(T) ‖σ‖)² (b − a)`. -/
theorem lintegral_smul_euclidean_sq_le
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
    (hc : MonotoneOn c (Set.Icc 0 T)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖c s • HorizonIntegrand.euclidean Z ω s‖ₑ ^ 2 ∂volume ∂P
      ≤ ENNReal.ofReal ((K * (c T * γ T) * ‖σ‖) ^ 2 * (b - a)) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hTT : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  obtain ⟨Ψ, hΨm, hΨb, -, hproj⟩ := exists_gaussianShift_family hcoord hℱN 𝒲 hT hI hℓ hℓ2 hL hF
    hY₀ hY₀2 hrep hγ0 hγ hc0 hc
  refine lintegral_sq_le_of_projection hT
    (HorizonIntegrand.stronglyMeasurable_smul_euclidean Z hT.le hc)
    (HorizonIntegrand.progressivelyMeasurable_smul_euclidean Z hT.le hc)
    (HorizonIntegrand.lintegral_smul_euclidean_sq_lt_top Z hc) hΨm (fun t ht =>
      (hΨb t ht).trans (ENNReal.ofReal_le_ofReal ?_)) hproj ha hab hb
  have hct : 0 ≤ c t := hc0.trans (hc h0 ht ht.1)
  have hγt : 0 ≤ γ t := hγ0.trans (hγ h0 ht ht.1)
  have h1 : c t ≤ c T := hc ht hTT ht.2
  have h2 : γ t ≤ γ T := hγ ht hTT ht.2
  gcongr
  exact hct.trans h1

/-- **The cell-projection rate of an affine function of the Brownian integrand of `F(L)`**: any
process `V` equal to `r S(c(s) Z_s) + w`, for a scalar `r`, a linear isometry `S` and a vector `w`,
has a cell-projection defect of at most `r² (K c(T) γ(T) ‖σ‖)² T / N`. -/
theorem cellDefect_le_of_ae_eq_affine_euclidean {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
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
    (hc : MonotoneOn c (Set.Icc 0 T)) {V : Ω → ℝ → H} (S : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] H)
    {r : ℝ} {w : H}
    (hV : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
      V ω s = r • S (c s • HorizonIntegrand.euclidean Z ω s) + w) (N : ℕ) :
    cellDefect ℱ P T N V
      ≤ ENNReal.ofReal (r ^ 2 * ((K * (c T * γ T) * ‖σ‖) ^ 2 * (T / N))) := by
  have hm := HorizonIntegrand.stronglyMeasurable_smul_euclidean Z hT.le hc
  have hq := HorizonIntegrand.lintegral_smul_euclidean_sq_lt_top Z hc
  have hSq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖S (c s • HorizonIntegrand.euclidean Z ω s)‖ₑ ^ 2
      ∂volume ∂P < ⊤ := by
    simpa only [S.enorm_map] using hq
  rw [cellDefect_congr_ae hT.le hV, cellDefect_smul_add_const hT
    (S.continuous.comp_stronglyMeasurable hm) hSq, ENNReal.ofReal_mul (sq_nonneg r),
    cellDefect_linearIsometry_comp hT.le hm hq S N]
  gcongr
  exact cellDefect_smul_euclidean_le hcoord hℱN 𝒲 hT hI hℓ hℓ2 hL hF hY₀ hY₀2 hrep hγ0 hγ hc0 hc N

/-- The sum of a variable known at time `0` and of the compensated integral of a deterministic
kernel is measurable at time `0` of the enlargement carrying the Poisson random measure. -/
theorem aestronglyMeasurable_add_integral_deterministic (hℱN : IsPoissonFiltration D.N ℱ)
    (𝒲 : CrossWitness D ℱ) (hT : 0 < T) (J : MarkedHorizonIntegrand P ν ℱ T) {k : ℝ × E → ℝ}
    (hJ : ∀ ω s e, J.toFun ω s e = k (s, e)) {ℓ : Ω → ℝ}
    (hℓ : AEStronglyMeasurable[ℱ 0] ℓ P) :
    AEStronglyMeasurable[𝒲.brownianLarger 0] (fun ω => ℓ ω + J.integral D.N hℱN ω) P :=
  (hℓ.mono (𝒲.brownian_le 0)).add (aestronglyMeasurable_integral_deterministic hℱN 𝒲 hT J hJ)

/-- **The cell-projection rate of the weighted Brownian integrand** of `F(L)`, for
`L = ℓ + ∑_j ∫_0^T γ(s) σ_j dW^j + ∫_0^T ∫_E k dÑ` with a deterministic kernel `k` and `ℓ` known
at time `0`. -/
theorem cellDefect_smul_euclidean_le_of_jointIntegral
    (hcoord : ∀ k : Fin d, Brownian.IsBrownianFiltration (D.W.W k) ℱ)
    (hℱN : IsPoissonFiltration D.N ℱ) (𝒲 : CrossWitness D ℱ) (hT : 0 < T)
    {I Z : ∀ _ : Fin d, HorizonIntegrand P ℱ T} {J U : MarkedHorizonIntegrand P ν ℱ T}
    {γ c : ℝ → ℝ} {σ : EuclideanSpace ℝ (Fin d)}
    (hI : ∀ j ω, ∀ s ∈ Set.Icc 0 T, (I j).toFun ω s = γ s * σ j) {k : ℝ × E → ℝ}
    (hJ : ∀ ω, ∀ s ∈ Set.Icc 0 T, ∀ e, J.toFun ω s e = k (s, e)) {ℓ L Y₀ : Ω → ℝ}
    (hℓ : AEStronglyMeasurable[ℱ 0] ℓ P) (hℓ2 : MemLp ℓ 2 P)
    (hL : L =ᵐ[P] fun ω => ℓ ω + jointIntegral hcoord hℱN I J ω) {F : ℝ → ℝ} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hY₀ : AEStronglyMeasurable[ℱ 0] Y₀ P) (hY₀2 : MemLp Y₀ 2 P)
    (hrep : (fun ω => F (L ω)) =ᵐ[P] fun ω => Y₀ ω + jointIntegral hcoord hℱN Z U ω)
    (hγ0 : 0 ≤ γ 0) (hγ : MonotoneOn γ (Set.Icc 0 T)) (hc0 : 0 ≤ c 0)
    (hc : MonotoneOn c (Set.Icc 0 T)) (N : ℕ) :
    cellDefect ℱ P T N (fun ω s => c s • HorizonIntegrand.euclidean Z ω s)
      ≤ ENNReal.ofReal ((K * (c T * γ T) * ‖σ‖) ^ 2 * (T / N)) := by
  set k' : ℝ × E → ℝ := fun z => (Set.Icc 0 T).indicator (fun s => k (s, z.2)) z.1
  have hJk : ∀ ω s e, J.toFun ω s e = k' (s, e) := fun ω s e => by
    by_cases hs : s ∈ Set.Icc 0 T
    · simp only [k', Set.indicator_of_mem hs, hJ ω s hs e]
    · simp only [k', Set.indicator_of_notMem hs, J.vanishing ω s e hs]
  refine cellDefect_smul_euclidean_le hcoord hℱN 𝒲 hT hI
    (aestronglyMeasurable_add_integral_deterministic hℱN 𝒲 hT J hJk hℓ)
    (hℓ2.add (MarkedHorizonIntegrand.memLp D.N hℱN J)) (hL.trans (ae_of_all _ fun ω => ?_)) hF hY₀
    hY₀2 hrep hγ0 hγ hc0 hc N
  simp only [jointIntegral]
  ring

end LevyStochCalc.BSDEJ.HilbertCell
