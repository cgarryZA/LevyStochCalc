/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.BSDEJ.AddOnePointVectorCell
import LevyStochCalc.BSDEJ.GaussianShiftVectorCell
import LevyStochCalc.Driver.BrownianIntegrandZero

/-!
# The two integrands on a cell with frozen coefficients

On a cell `(p, q]` of length `δ = q − p` let

`L = ℓ + ∑_i (W^i_q − W^i_p) σ_i + ∫_p^q ∫_E a(e) Ñ(ds, de)`

in `ℝⁿ`, with `ℓ` measurable at time `p`, `σ_1, …, σ_d ∈ ℝⁿ` and `a ∈ L²(ν; ℝⁿ)` deterministic. Let
`F : ℝⁿ → ℝ` be `K`-Lipschitz and let `X = Y₀ + ∫_0^T Z dW + ∫_0^T ∫_E U dÑ` be close to `F(L)`.
In mean square, and up to `𝔼|X − F(L)|²`,

* `𝔼[∫_p^q U_s ds | ℱ_p]` is `δ 𝔼[F(L + a) − F(L) | ℱ_p]` in `L²(ν)`;
* `𝔼[∫_p^q Z^j_s ds | ℱ_p]` is `(δ / η) 𝔼[F(L + η σ_j) − F(L) | ℱ_p]` up to
  `η K (δ ∑_i ‖σ_i‖²)^{1/2}`, for `0 < η` and `η² ≤ δ`.

## Main statements

* `exists_windowKernel` — the kernel `1_{(p, q]}(s) a(e)` as a family of marked integrands.
* `lintegral_condExp_cell_sub_addOnePoint_frozen_sq_le` — the jump integrand.
* `lintegral_condExp_cell_sub_shift_frozen_sq_le` — the Brownian integrand.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace LevyStochCalc.BSDEJ.HilbertCell

open Brownian.Ito Poisson Poisson.Compensated Driver Driver.LevyDriver

universe u v w

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d n : ℕ}
  {T p q : ℝ} {a : E → EuclideanSpace ℝ (Fin n)}

/-- The kernel `1_{(p, q]}(s) a(e)`, for `a ∈ L²(ν; ℝⁿ)`, as a family of marked integrands. -/
theorem exists_windowKernel (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ mΩ)
    (hp : 0 ≤ p) (hq : q ≤ T) (ham : Measurable a) (ha : MemLp a 2 ν) :
    ∃ J : Fin n → MarkedHorizonIntegrand P ν ℱ T,
      ∀ i ω s e, (J i).toFun ω s e = (Set.Ioc p q).indicator (fun _ => a e i) s := by
  have hai : ∀ i, Measurable fun e => a e i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp ham
  have hC : MeasurableSet (Set.Ioc p q ×ˢ (Set.univ : Set E)) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  set k : Fin n → ℝ × E → ℝ := fun i =>
    (Set.Ioc p q ×ˢ (Set.univ : Set E)).indicator fun z => a z.2 i with hk
  have hke : ∀ i s e, k i (s, e) = (Set.Ioc p q).indicator (fun _ => a e i) s := fun i s e => by
    by_cases hs : s ∈ Set.Ioc p q <;> simp [hk, hs]
  have hkm : ∀ i, Measurable (k i) := fun i => ((hai i).comp measurable_snd).indicator hC
  have hvan : ∀ i, ∀ z : ℝ × E, z.1 ∉ Set.Icc (0 : ℝ) T → k i z = 0 := fun i z hz =>
    Set.indicator_of_notMem (fun h => hz ⟨hp.trans h.1.1.le, h.1.2.trans hq⟩) _
  have hk2 : ∀ i, MemLp (k i) 2 (referenceIntensity ν) := fun i => by
    have hμ := referenceIntensity_restrict_Ioc_prod (ν := ν) hp q Set.univ
    rw [Measure.restrict_univ] at hμ
    rw [memLp_indicator_iff_restrict hC, hμ]
    exact (ha.eval_piLp i).comp_snd (volume.restrict (Set.Ioc p q))
  exact ⟨fun i => MarkedHorizonIntegrand.ofKernel P ℱ (hkm i) (hvan i) (hk2 i),
    fun i _ s e => hke i s e⟩

variable {D : LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ mΩ}
  (hcoord : ∀ k : Fin d, Brownian.IsBrownianFiltration (D.W.W k) ℱ)
  (hℱN : IsPoissonFiltration D.N ℱ)
  {Z Z' : ∀ _ : Fin d, HorizonIntegrand P ℱ T} {U U' : MarkedHorizonIntegrand P ν ℱ T}
  {J : Fin n → MarkedHorizonIntegrand P ν ℱ T} {σ : Fin d → EuclideanSpace ℝ (Fin n)}
  {ℓ L : Ω → EuclideanSpace ℝ (Fin n)} {X Y₀ Y₀' : Ω → ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
  {K : ℝ≥0} {η : ℝ}

/-- The Brownian displacement of a cell is square integrable. -/
theorem memLp_sum_increment_smul (D : LevyDriver.{u, v, w} P d ν) (hp : 0 ≤ p) (hpq : p < q)
    (σ : Fin d → EuclideanSpace ℝ (Fin n)) :
    MemLp (fun ω => ∑ i, ((D.W.W i).W q ω - (D.W.W i).W p ω) • σ i) 2 P :=
  memLp_finsetSum _ fun i _ => (ContinuousLinearMap.toSpanSingleton ℝ (σ i)).comp_memLp'
    (memLp_two_increment (D.W.W i) hp hpq)

/-- **The jump integrand on a cell with frozen coefficients**: for
`L = ℓ + ∑_i (W^i_q − W^i_p) σ_i + ∫_p^q ∫_E a dÑ`, the second moment in `L²(ν)` of
`𝔼[∫_p^q U_s ds | ℱ_p] − 𝔼[(q − p) (F(L + a) − F(L)) | ℱ_p]` is at most `(q − p) 𝔼|X − F(L)|²`. -/
theorem lintegral_condExp_cell_sub_addOnePoint_frozen_sq_le
    [MeasurableSpace.CountablyGenerated E] (𝒲 : CrossWitness D ℱ) (hp : 0 ≤ p) (hpq : p < q)
    (hq : q ≤ T)
    (hJ : ∀ i ω s e, (J i).toFun ω s e = (Set.Ioc p q).indicator (fun _ => a e i) s)
    (hℓ : AEStronglyMeasurable[ℱ p] ℓ P) (hℓ2 : MemLp ℓ 2 P)
    (hL : ∀ i, (fun ω => L ω i) =ᵐ[P] fun ω =>
      (ℓ ω + ∑ i, ((D.W.W i).W q ω - (D.W.W i).W p ω) • σ i) i + (J i).integral D.N hℱN ω)
    (hF : LipschitzWith K F) (hY₀ : AEStronglyMeasurable[ℱ p] Y₀ P) (hY₀2 : MemLp Y₀ 2 P)
    (hrep : X =ᵐ[P] fun ω => Y₀ ω + jointIntegral hcoord hℱN Z U ω)
    (hY₀' : AEStronglyMeasurable[ℱ p] Y₀' P) (hY₀2' : MemLp Y₀' 2 P)
    (hrep' : (fun ω => F (L ω)) =ᵐ[P] fun ω => Y₀' ω + jointIntegral hcoord hℱN Z' U' ω) :
    ∫⁻ ω, ‖(P[fun ω => ∫ s in Set.Icc p q, U.fibre ω s | ℱ p]) ω
        - (P[fun ω => (q - p) • addOnePointClass ν F a (L ω) | ℱ p]) ω‖ₑ ^ 2 ∂P
      ≤ ENNReal.ofReal (q - p) * ∫⁻ ω, ‖X ω - F (L ω)‖ₑ ^ 2 ∂P := by
  set k : ℝ × E → EuclideanSpace ℝ (Fin n) := fun z =>
    (Set.Ioc p q).indicator (fun _ => a z.2) z.1
  have hJk : ∀ i ω s e, (J i).toFun ω s e = k (s, e) i := fun i ω s e => by
    rw [hJ i ω s e]
    by_cases hs : s ∈ Set.Ioc p q <;> simp [k, hs]
  exact lintegral_condExp_cell_sub_addOnePointClass_sq_le hcoord hℱN 𝒲 hJk hp hpq hq
    (fun s hs e => Set.indicator_of_mem hs _)
    ((hℓ.mono (𝒲.poisson_le p)).add
      (stronglyMeasurable_sum_increment_smul 𝒲 σ p p q).aestronglyMeasurable)
    (hℓ2.add (memLp_sum_increment_smul D hp hpq σ)) hL hF hY₀ hY₀2 hrep hY₀' hY₀2' hrep'

/-- **The Brownian integrand on a cell with frozen coefficients**: for
`L = ℓ + ∑_i (W^i_q − W^i_p) σ_i + ∫_p^q ∫_E a dÑ`, `δ = q − p`, `0 < η` and `η² ≤ δ`, the second
moment of `𝔼[∫_p^q Z^j ds | ℱ_p] − (δ / η) 𝔼[F(L + η σ_j) − F(L) | ℱ_p]` is at most
`2 δ 𝔼|X − F(L)|² + 2 (η K (δ ∑_i ‖σ_i‖²)^{1/2})²`. -/
theorem lintegral_condExp_cell_sub_shift_frozen_sq_le (𝒲 : CrossWitness D ℱ) (hp : 0 ≤ p)
    (hpq : p < q) (hq : q ≤ T) (hη0 : 0 < η) (hη : η ^ 2 ≤ q - p)
    (hJ : ∀ i ω s e, (J i).toFun ω s e = (Set.Ioc p q).indicator (fun _ => a e i) s)
    (hℓ : AEStronglyMeasurable[ℱ p] ℓ P) (hℓ2 : MemLp ℓ 2 P)
    (hL : ∀ i, (fun ω => L ω i) =ᵐ[P] fun ω =>
      (ℓ ω + ∑ i, ((D.W.W i).W q ω - (D.W.W i).W p ω) • σ i) i + (J i).integral D.N hℱN ω)
    (hF : LipschitzWith K F) (hY₀ : AEStronglyMeasurable[ℱ p] Y₀ P) (hY₀2 : MemLp Y₀ 2 P)
    (hrep : X =ᵐ[P] fun ω => Y₀ ω + jointIntegral hcoord hℱN Z U ω)
    (hY₀' : AEStronglyMeasurable[ℱ p] Y₀' P) (hY₀2' : MemLp Y₀' 2 P)
    (hrep' : (fun ω => F (L ω)) =ᵐ[P] fun ω => Y₀' ω + jointIntegral hcoord hℱN Z' U' ω)
    (j : Fin d) :
    ∫⁻ ω, ‖(P[fun ω => ∫ s in Set.Icc p q, (Z j).toFun ω s | ℱ p]) ω
        - (q - p) / η * (P[fun ω => F (L ω + η • σ j) - F (L ω) | ℱ p]) ω‖ₑ ^ 2 ∂P
      ≤ 2 * (ENNReal.ofReal (q - p) * ∫⁻ ω, ‖X ω - F (L ω)‖ₑ ^ 2 ∂P)
        + 2 * ENNReal.ofReal ((η * (K * √((q - p) * ∑ i, ‖σ i‖ ^ 2))) ^ 2) := by
  have hT : 0 < T := hp.trans_lt (hpq.trans_le hq)
  set R : Ω → EuclideanSpace ℝ (Fin n) := fun ω =>
    WithLp.toLp 2 fun i => (J i).integral D.N hℱN ω
  have hR2 : MemLp R 2 P := MemLp.of_eval_piLp fun i => MarkedHorizonIntegrand.memLp D.N hℱN (J i)
  have hRm : AEStronglyMeasurable[𝒲.brownianLarger p] R P := by
    have h : ∀ i, AEStronglyMeasurable[𝒲.brownianLarger p] ((J i).integral D.N hℱN) P := fun i =>
      (aestronglyMeasurable_integral_deterministic hℱN 𝒲 hT (J i)
        (k := fun z => (Set.Ioc p q).indicator (fun _ => a z.2 i) z.1) (hJ i)).mono
        (𝒲.brownianLarger.mono hp)
    choose g hg hge using h
    refine ⟨fun ω => ∑ i, g i ω • EuclideanSpace.single i (1 : ℝ),
      Finset.stronglyMeasurable_fun_sum _ fun i _ => (hg i).smul_const _, ?_⟩
    filter_upwards [ae_all_iff.mpr hge] with ω hω
    ext i
    simp [R, hω, WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
  refine lintegral_condExp_cell_sub_shift_sq_le hcoord hℱN 𝒲 hp hpq hq hη0 hη
    (ℓ := fun ω => ℓ ω + R ω) ((hℓ.mono (𝒲.brownian_le p)).add hRm) (hℓ2.add hR2) ?_ hF hY₀ hY₀2
    hrep hY₀' hY₀2' hrep' j
  filter_upwards [ae_all_iff.mpr hL] with ω hω
  ext i
  rw [hω i]
  simp only [R, PiLp.add_apply]
  ring

end LevyStochCalc.BSDEJ.HilbertCell
