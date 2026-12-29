/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.BSDEJ.HilbertCellDifference
import LevyStochCalc.Driver.GaussianShiftVector
import LevyStochCalc.Driver.RepresentationStability

/-!
# One-cell estimate for the Brownian integrand of a Lipschitz function of a random vector

Let `L = ℓ + ∑_i (W^i_q − W^i_p) σ_i` in `ℝⁿ` with `ℓ` measurable at time `p` of the enlargement
carrying the Poisson random measure, let `F : ℝⁿ → ℝ` be `K`-Lipschitz, and let
`F(L) = Y₀ + ∫_0^T Z dW + ∫_0^T ∫_E U dÑ`. For `δ = q − p`, `0 < η` and `η² ≤ δ`, almost surely

`|𝔼[∫_p^q Z^j ds | ℱ_p] − (δ / η) 𝔼[F(L + η σ_j) − F(L) | ℱ_p]| ≤ η K (δ ∑_i ‖σ_i‖²)^{1/2}`.

If `Z` is instead the Brownian integrand of a variable `X`, the two sides differ in mean square by
at most `2 δ 𝔼|X − F(L)|²` plus twice the square of the right side.

## Main statements

* `ae_abs_le_of_forall_abs_setIntegral_le` — a bound for a variable from its integrals.
* `ae_abs_condExp_cell_sub_shift_le` — the almost sure bound.
* `lintegral_condExp_cell_sub_shift_sq_le` — the bound up to an error.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace LevyStochCalc.BSDEJ.HilbertCell

open Brownian.Ito Poisson Poisson.Compensated Driver Driver.LevyDriver

universe u v w

/-- An `m`-measurable variable whose integral over every set `A` of `m` is at most `C P(A)` in
absolute value is almost surely at most `C` in absolute value. -/
theorem ae_abs_le_of_forall_abs_setIntegral_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ) {g : Ω → ℝ} (hg : StronglyMeasurable[m] g)
    (hgi : Integrable g P) {C : ℝ}
    (h : ∀ A, MeasurableSet[m] A → |∫ ω in A, g ω ∂P| ≤ C * P.real A) :
    ∀ᵐ ω ∂P, |g ω| ≤ C := by
  have key : ∀ {f : Ω → ℝ}, StronglyMeasurable[m] f → Integrable f P →
      (∀ A, MeasurableSet[m] A → ∫ ω in A, f ω ∂P ≤ C * P.real A) → ∀ᵐ ω ∂P, f ω ≤ C := by
    intro f hf hfi hfA
    refine ae_le_of_ae_le_trim (hm := hm) (f₂ := fun _ => C)
      (ae_le_of_forall_setIntegral_le (hfi.trim hm hf) (integrable_const C) fun A hA _ => ?_)
    rw [← setIntegral_trim hm hf hA, ← setIntegral_trim hm stronglyMeasurable_const hA,
      setIntegral_const, smul_eq_mul, mul_comm]
    exact hfA A hA
  filter_upwards [key hg hgi fun A hA => (le_abs_self _).trans (h A hA),
    key hg.neg hgi.neg fun A hA => by
      simp only [Pi.neg_apply, integral_neg]
      exact (neg_le_abs _).trans (h A hA)] with ω h1 h2
  exact abs_le.mpr ⟨neg_le.mp h2, h1⟩

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d n : ℕ}
  {D : LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ mΩ} {T p q : ℝ}
  (hcoord : ∀ k : Fin d, Brownian.IsBrownianFiltration (D.W.W k) ℱ)
  (hℱN : IsPoissonFiltration D.N ℱ)
  {Z Z' : ∀ _ : Fin d, HorizonIntegrand P ℱ T} {U U' : MarkedHorizonIntegrand P ν ℱ T}
  {σ : Fin d → EuclideanSpace ℝ (Fin n)} {ℓ L : Ω → EuclideanSpace ℝ (Fin n)}
  {X Y₀ Y₀' : Ω → ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0} {η : ℝ}

omit [IsProbabilityMeasure P] in
/-- An admissible integrand has finite energy on a cell of the horizon. -/
theorem lintegral_cell_enorm_sq_lt_top (Z : HorizonIntegrand P ℱ T) (hp : 0 ≤ p) (hq : q ≤ T) :
    ∫⁻ ω, ∫⁻ s in Set.Icc p q, ‖Z.toFun ω s‖ₑ ^ 2 ∂volume ∂P < ⊤ :=
  (lintegral_mono fun _ => lintegral_mono_set (Set.Icc_subset_Icc hp hq)).trans_lt
    (lt_top_iff_ne_top.mpr Z.energy_ne_top)

/-- **The one-cell estimate for the Brownian integrand of `F(L)`**: for
`L = ℓ + ∑_i (W^i_q − W^i_p) σ_i`, `δ = q − p`, `0 < η` and `η² ≤ δ`, almost surely
`|𝔼[∫_p^q Z^j ds | ℱ_p] − (δ / η) 𝔼[F(L + η σ_j) − F(L) | ℱ_p]| ≤ η K (δ ∑_i ‖σ_i‖²)^{1/2}`. -/
theorem ae_abs_condExp_cell_sub_shift_le (𝒲 : CrossWitness D ℱ) (hp : 0 ≤ p) (hpq : p < q)
    (hq : q ≤ T) (hη0 : 0 < η) (hη : η ^ 2 ≤ q - p)
    (hℓ : AEStronglyMeasurable[𝒲.brownianLarger p] ℓ P) (hℓ2 : MemLp ℓ 2 P)
    (hL : L =ᵐ[P] fun ω => ℓ ω + ∑ i, ((D.W.W i).W q ω - (D.W.W i).W p ω) • σ i)
    (hF : LipschitzWith K F) (hY₀ : AEStronglyMeasurable[ℱ p] Y₀ P) (hY₀2 : MemLp Y₀ 2 P)
    (hrep : (fun ω => F (L ω)) =ᵐ[P] fun ω => Y₀ ω + jointIntegral hcoord hℱN Z U ω)
    (j : Fin d) :
    ∀ᵐ ω ∂P, |(P[fun ω => ∫ s in Set.Icc p q, (Z j).toFun ω s | ℱ p]) ω
        - (q - p) / η * (P[fun ω => F (L ω + η • σ j) - F (L ω) | ℱ p]) ω|
      ≤ η * (K * √((q - p) * ∑ i, ‖σ i‖ ^ 2)) := by
  have hδ : 0 < q - p := sub_pos.mpr hpq
  set B : ℝ := K * √((q - p) * ∑ i, ‖σ i‖ ^ 2) with hB
  have hV : Integrable (fun ω => ∫ s in Set.Icc p q, (Z j).toFun ω s) P :=
    (memLp_setIntegral_Icc (Z j).measurable_uncurry.stronglyMeasurable
      (lintegral_cell_enorm_sq_lt_top (Z j) hp hq)).integrable one_le_two
  have hLm : AEStronglyMeasurable L P := by
    refine AEStronglyMeasurable.congr (hℓ2.1.add ?_) hL.symm
    exact (Finset.stronglyMeasurable_fun_sum _ fun i _ =>
      (((D.W.W i).measurable_eval q).sub
        ((D.W.W i).measurable_eval p)).stronglyMeasurable.smul_const (σ i)).aestronglyMeasurable
  have hD : Integrable (fun ω => F (L ω + η • σ j) - F (L ω)) P := by
    refine (integrable_const (K * ‖η • σ j‖)).mono'
      ((hF.continuous.comp_aestronglyMeasurable (hLm.add aestronglyMeasurable_const)).sub
        (hF.continuous.comp_aestronglyMeasurable hLm)) (ae_of_all _ fun ω => ?_)
    have := hF.dist_le_mul (L ω + η • σ j) (L ω)
    rwa [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at this
  refine ae_abs_le_of_forall_abs_setIntegral_le (ℱ.le p)
    (g := fun ω => (P[fun ω => ∫ s in Set.Icc p q, (Z j).toFun ω s | ℱ p]) ω
      - (q - p) / η * (P[fun ω => F (L ω + η • σ j) - F (L ω) | ℱ p]) ω)
    (stronglyMeasurable_condExp.sub (stronglyMeasurable_condExp.const_mul _))
    (integrable_condExp.sub (integrable_condExp.const_mul _)) fun A hA => ?_
  have hAm := ℱ.le p A hA
  have hGm : Measurable[ℱ p] (A.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hA
  have hGb : ∀ ω, |A.indicator (fun _ => (1 : ℝ)) ω| ≤ 1 := fun ω => by
    by_cases h : ω ∈ A <;> simp [h]
  have hind : ∀ f : Ω → ℝ, ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω * f ω ∂P = ∫ ω in A, f ω ∂P :=
    fun f => by
      rw [← integral_indicator hAm]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      by_cases h : ω ∈ A <;> simp [h]
  have hone : ∫ ω, |A.indicator (fun _ => (1 : ℝ)) ω| ∂P = P.real A := by
    have e : ∀ ω, |A.indicator (fun _ => (1 : ℝ)) ω| = A.indicator (fun _ => (1 : ℝ)) ω :=
      fun ω => by by_cases h : ω ∈ A <;> simp [h]
    simp_rw [e]
    rw [integral_indicator hAm, setIntegral_const, smul_eq_mul, mul_one]
  have key := abs_integral_mul_shift_sub_brownianIntegrand_le hcoord hℱN 𝒲 hp hpq hq hη hℓ hℓ2 hL
    hF hY₀ hY₀2 hrep hGm hGb j
  rw [hind, hind, hone, ← hB] at key
  have hs := integral_sub (μ := P.restrict A)
    (f := P[fun ω => ∫ s in Set.Icc p q, (Z j).toFun ω s | ℱ p])
    (g := fun ω => (q - p) / η * (P[fun ω => F (L ω + η • σ j) - F (L ω) | ℱ p]) ω)
    integrable_condExp.integrableOn (integrable_condExp.const_mul _).integrableOn
  rw [hs, integral_const_mul, setIntegral_condExp (ℱ.le p) hV hA,
    setIntegral_condExp (ℱ.le p) hD hA]
  set a := ∫ ω in A, ∫ s in Set.Icc p q, (Z j).toFun ω s ∂volume ∂P
  set b := ∫ ω in A, (F (L ω + η • σ j) - F (L ω)) ∂P
  have e : a - (q - p) / η * b = -((q - p) / η) * (b - η / (q - p) * a) := by
    field_simp
    ring
  rw [e, abs_mul, abs_neg, abs_of_pos (div_pos hδ hη0)]
  refine (mul_le_mul_of_nonneg_left key (div_pos hδ hη0).le).trans (le_of_eq ?_)
  field_simp

/-- **The one-cell estimate up to an error.** Let `Z` be the Brownian integrand of a variable `X`,
and let `F(L)`, for `L = ℓ + ∑_i (W^i_q − W^i_p) σ_i`, have a representation. Then, for
`δ = q − p`, `0 < η` and `η² ≤ δ`, the second moment of
`𝔼[∫_p^q Z^j ds | ℱ_p] − (δ / η) 𝔼[F(L + η σ_j) − F(L) | ℱ_p]` is at most
`2 δ 𝔼|X − F(L)|² + 2 (η K (δ ∑_i ‖σ_i‖²)^{1/2})²`. -/
theorem lintegral_condExp_cell_sub_shift_sq_le (𝒲 : CrossWitness D ℱ) (hp : 0 ≤ p) (hpq : p < q)
    (hq : q ≤ T) (hη0 : 0 < η) (hη : η ^ 2 ≤ q - p)
    (hℓ : AEStronglyMeasurable[𝒲.brownianLarger p] ℓ P) (hℓ2 : MemLp ℓ 2 P)
    (hL : L =ᵐ[P] fun ω => ℓ ω + ∑ i, ((D.W.W i).W q ω - (D.W.W i).W p ω) • σ i)
    (hF : LipschitzWith K F) (hY₀ : AEStronglyMeasurable[ℱ p] Y₀ P) (hY₀2 : MemLp Y₀ 2 P)
    (hrep : X =ᵐ[P] fun ω => Y₀ ω + jointIntegral hcoord hℱN Z U ω)
    (hY₀' : AEStronglyMeasurable[ℱ p] Y₀' P) (hY₀2' : MemLp Y₀' 2 P)
    (hrep' : (fun ω => F (L ω)) =ᵐ[P] fun ω => Y₀' ω + jointIntegral hcoord hℱN Z' U' ω)
    (j : Fin d) :
    ∫⁻ ω, ‖(P[fun ω => ∫ s in Set.Icc p q, (Z j).toFun ω s | ℱ p]) ω
        - (q - p) / η * (P[fun ω => F (L ω + η • σ j) - F (L ω) | ℱ p]) ω‖ₑ ^ 2 ∂P
      ≤ 2 * (ENNReal.ofReal (q - p) * ∫⁻ ω, ‖X ω - F (L ω)‖ₑ ^ 2 ∂P)
        + 2 * ENNReal.ofReal ((η * (K * √((q - p) * ∑ i, ‖σ i‖ ^ 2))) ^ 2) := by
  have hpT : p < T := hpq.trans_le hq
  set f : Ω → ℝ := P[fun ω => ∫ s in Set.Icc p q, (Z j).toFun ω s | ℱ p]
  set f' : Ω → ℝ := P[fun ω => ∫ s in Set.Icc p q, (Z' j).toFun ω s | ℱ p]
  set g : Ω → ℝ := P[fun ω => F (L ω + η • σ j) - F (L ω) | ℱ p]
  have h1 : ∫⁻ ω, ‖f ω - f' ω‖ₑ ^ 2 ∂P
      ≤ ENNReal.ofReal (q - p) * ∫⁻ ω, ‖X ω - F (L ω)‖ₑ ^ 2 ∂P := by
    refine (lintegral_condExp_cell_sub_sq_le (ℱ := ℱ) (Z j).measurable_uncurry.stronglyMeasurable
      (Z' j).measurable_uncurry.stronglyMeasurable (lintegral_cell_enorm_sq_lt_top (Z j) hp hq)
      (lintegral_cell_enorm_sq_lt_top (Z' j) hp hq)).trans (mul_le_mul_right (le_trans ?_
        (lintegral_brownianIntegrand_sub_sq_le hcoord hℱN 𝒲 hp hpT hY₀ hY₀2 hrep hY₀' hY₀2'
          hrep' j)) _)
    refine lintegral_mono fun ω => ?_
    rw [setLIntegral_congr Ioc_ae_eq_Icc.symm]
    exact lintegral_mono_set (Set.Ioc_subset_Ioc_right hq)
  have h2 : ∫⁻ ω, ‖f' ω - (q - p) / η * g ω‖ₑ ^ 2 ∂P
      ≤ ENNReal.ofReal ((η * (K * √((q - p) * ∑ i, ‖σ i‖ ^ 2))) ^ 2) := by
    refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal
      ((η * (K * √((q - p) * ∑ i, ‖σ i‖ ^ 2))) ^ 2)) ?_).trans (by simp)
    filter_upwards [ae_abs_condExp_cell_sub_shift_le hcoord hℱN 𝒲 hp hpq hq hη0 hη hℓ hℓ2 hL hF
      hY₀' hY₀2' hrep' j] with ω hω
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) hω 2)
  have hm : Measurable fun ω => 2 * ‖f ω - f' ω‖ₑ ^ 2 := by
    have hf : Measurable f := (stronglyMeasurable_condExp.mono (ℱ.le p)).measurable
    have hf' : Measurable f' := (stronglyMeasurable_condExp.mono (ℱ.le p)).measurable
    fun_prop
  calc _ ≤ ∫⁻ ω, (2 * ‖f ω - f' ω‖ₑ ^ 2 + 2 * ‖f' ω - (q - p) / η * g ω‖ₑ ^ 2) ∂P := by
        refine lintegral_mono fun ω => ?_
        have := enorm_add_sq_le (f ω - f' ω) (f' ω - (q - p) / η * g ω)
        rwa [sub_add_sub_cancel] at this
    _ ≤ _ := by
        rw [lintegral_add_left hm, lintegral_const_mul' _ _ (by simp),
          lintegral_const_mul' _ _ (by simp)]
        gcongr

end LevyStochCalc.BSDEJ.HilbertCell
