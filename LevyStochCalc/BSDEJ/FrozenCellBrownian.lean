/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.BSDEJ.FrozenCell
import LevyStochCalc.BSDEJ.HilbertCellConstant

/-!
# The Brownian integrand on a cell with frozen coefficients, by the derivative

On a cell `(p, q]` let

`L = ℓ + ∑_i (W^i_q − W^i_p) σ_i + ∫_p^q ∫_E a(e) Ñ(ds, de)`

in `ℝⁿ`, with `ℓ` measurable at time `p` and `σ_1, …, σ_d`, `a` deterministic. Let `F : ℝⁿ → ℝ` be
Lipschitz and differentiable at `L` almost surely, and let
`F(L) = Y₀ + ∫_0^T Z dW + ∫_0^T ∫_E U dÑ`.
Then `𝔼[∫_r^q Z^j_s ds | ℱ_r] = (q − r) 𝔼[DF(L) σ_j | ℱ_r]` for `p ≤ r < q`, and for every
square-integrable `z` measurable at time `p`,

`𝔼 ∫_p^q |Z^j_s − z|² ds ≤ (q − p) 𝔼|DF(L) σ_j − z|²`.

## Main statements

* `condExp_cell_ae_eq_fderiv` — the conditional cell integral.
* `lintegral_cell_brownianIntegrand_sub_sq_le` — the energy bound.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace LevyStochCalc.BSDEJ.HilbertCell

open Brownian.Ito Poisson Poisson.Compensated Driver Driver.LevyDriver

universe u v w

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d n : ℕ}
  {T p q : ℝ} {a : E → EuclideanSpace ℝ (Fin n)}
  {D : LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ mΩ}
  (hcoord : ∀ k : Fin d, Brownian.IsBrownianFiltration (D.W.W k) ℱ)
  (hℱN : IsPoissonFiltration D.N ℱ)
  {Z : ∀ _ : Fin d, HorizonIntegrand P ℱ T} {U : MarkedHorizonIntegrand P ν ℱ T}
  {J : Fin n → MarkedHorizonIntegrand P ν ℱ T} {σ : Fin d → EuclideanSpace ℝ (Fin n)}
  {ℓ L : Ω → EuclideanSpace ℝ (Fin n)} {Y₀ : Ω → ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
  {K : ℝ≥0}

omit [IsProbabilityMeasure P] in
/-- The directional derivative of a Lipschitz function at a random point is square integrable. -/
theorem memLp_fderiv_apply [IsFiniteMeasure P] (hF : LipschitzWith K F)
    (hLm : AEStronglyMeasurable L P) (x : EuclideanSpace ℝ (Fin n)) :
    MemLp (fun ω => fderiv ℝ F (L ω) x) 2 P :=
  (memLp_const (K * ‖x‖)).mono'
    ((measurable_fderiv_apply_const ℝ F x).comp_aemeasurable
      hLm.aemeasurable).aestronglyMeasurable
    (ae_of_all _ fun _ => (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hF) (norm_nonneg _)))

/-- **The conditional cell integral of the Brownian integrand of `F(L)`**, for
`L = ℓ + ∑_i (W^i_q − W^i_p) σ_i` and `F` Lipschitz and differentiable at `L` almost surely:
`𝔼[∫_p^q Z^j_s ds | ℱ_p] = 𝔼[(q − p) DF(L) σ_j | ℱ_p]`. -/
theorem condExp_cell_ae_eq_fderiv (𝒲 : CrossWitness D ℱ) (hp : 0 ≤ p) (hpq : p < q)
    (hq : q ≤ T) (hℓ : AEStronglyMeasurable[𝒲.brownianLarger p] ℓ P) (hℓ2 : MemLp ℓ 2 P)
    (hL : L =ᵐ[P] fun ω => ℓ ω + ∑ i, ((D.W.W i).W q ω - (D.W.W i).W p ω) • σ i)
    (hF : LipschitzWith K F) (hFd : ∀ᵐ ω ∂P, DifferentiableAt ℝ F (L ω))
    (hY₀ : AEStronglyMeasurable[ℱ p] Y₀ P) (hY₀2 : MemLp Y₀ 2 P)
    (hrep : (fun ω => F (L ω)) =ᵐ[P] fun ω => Y₀ ω + jointIntegral hcoord hℱN Z U ω)
    (j : Fin d) :
    P[fun ω => ∫ s in Set.Icc p q, (Z j).toFun ω s | ℱ p]
      =ᵐ[P] P[fun ω => (q - p) • fderiv ℝ F (L ω) (σ j) | ℱ p] := by
  have hδ : 0 < q - p := sub_pos.mpr hpq
  have hV : Integrable (fun ω => ∫ s in Set.Icc p q, (Z j).toFun ω s) P :=
    (memLp_setIntegral_Icc (Z j).measurable_uncurry.stronglyMeasurable
      (lintegral_cell_enorm_sq_lt_top (Z j) hp hq)).integrable one_le_two
  have hLm : AEStronglyMeasurable L P :=
    (hℓ2.add (memLp_sum_increment_smul D hp hpq σ)).1.congr hL.symm
  have hDi : Integrable (fun ω => fderiv ℝ F (L ω) (σ j)) P :=
    (memLp_fderiv_apply hF hLm (σ j)).integrable one_le_two
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le p) (hDi.smul (q - p))
    (fun _ _ _ => integrable_condExp.integrableOn) (fun A hA _ => ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable
  rw [setIntegral_condExp (ℱ.le p) hV hA, integral_smul, smul_eq_mul]
  have hAm := ℱ.le p A hA
  have hGm : Measurable[ℱ p] (A.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hA
  have hGb : ∀ ω, |A.indicator (fun _ => (1 : ℝ)) ω| ≤ 1 := fun ω => by
    by_cases h : ω ∈ A <;> simp [h]
  have hind : ∀ f : Ω → ℝ, ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω * f ω ∂P = ∫ ω in A, f ω ∂P :=
    fun f => by
      rw [← integral_indicator hAm]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      by_cases h : ω ∈ A <;> simp [h]
  set I := ∫ ω in A, ∫ s in Set.Icc p q, (Z j).toFun ω s ∂volume ∂P with hI
  set C := K * √((q - p) * ∑ i, ‖σ i‖ ^ 2) * ∫ ω, |A.indicator (fun _ => (1 : ℝ)) ω| ∂P with hC
  -- the difference quotients converge
  have hlim : Tendsto (fun η : ℝ => ∫ ω in A, η⁻¹ • (F (L ω + η • σ j) - F (L ω)) ∂P) (𝓝[>] 0)
      (𝓝 (∫ ω in A, fderiv ℝ F (L ω) (σ j) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => K * ‖σ j‖) ?_ ?_
      (integrable_const _) ?_
    · refine Eventually.of_forall fun η => ?_
      exact (((hF.continuous.comp_aestronglyMeasurable
        (hLm.add aestronglyMeasurable_const)).sub
        (hF.continuous.comp_aestronglyMeasurable hLm)).const_smul η⁻¹).restrict
    · filter_upwards [self_mem_nhdsWithin] with η hη
      have hη' : (0 : ℝ) < η := hη
      refine ae_of_all _ fun ω => ?_
      have h := hF.dist_le_mul (L ω + η • σ j) (L ω)
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hη'.le]
        at h
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hη'.le, inv_mul_le_iff₀ hη']
      linarith
    · filter_upwards [ae_restrict_of_ae hFd] with ω hω
      exact (hω.hasFDerivAt.hasLineDerivAt (σ j)).tendsto_slope_zero_right
  have hbd : ∀ᶠ η : ℝ in 𝓝[>] 0,
      |∫ ω in A, η⁻¹ • (F (L ω + η • σ j) - F (L ω)) ∂P - (q - p)⁻¹ * I| ≤ η * ((q - p)⁻¹ * C) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iic_mem_nhds (Real.sqrt_pos.mpr hδ))] with η hη hη2
    have hη' : (0 : ℝ) < η := hη
    have hsq : η ^ 2 ≤ q - p := by
      rw [← Real.sq_sqrt hδ.le]
      exact pow_le_pow_left₀ hη'.le hη2 2
    have key := abs_integral_mul_shift_sub_brownianIntegrand_le hcoord hℱN 𝒲 hp hpq hq hsq hℓ hℓ2
      hL hF hY₀ hY₀2 hrep hGm hGb j
    rw [hind, hind, ← hI] at key
    rw [integral_smul, smul_eq_mul, ← sub_nonneg]
    set B := ∫ ω in A, (F (L ω + η • σ j) - F (L ω)) ∂P
    have e : η⁻¹ * B - (q - p)⁻¹ * I = η⁻¹ * (B - η / (q - p) * I) := by
      field_simp
    rw [e, abs_mul, abs_of_pos (inv_pos.mpr hη'), sub_nonneg, inv_mul_le_iff₀ hη']
    refine key.trans (le_of_eq ?_)
    rw [hC]
    ring
  have h0 : Tendsto (fun η : ℝ => η * ((q - p)⁻¹ * C)) (𝓝[>] 0) (𝓝 0) := by
    have h := ((continuous_id (X := ℝ)).mul_const ((q - p)⁻¹ * C)).tendsto 0
    simp only [id, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hle := le_of_tendsto_of_tendsto ((hlim.sub_const _).abs) h0 hbd
  have h3 := sub_eq_zero.mp (abs_nonpos_iff.mp hle)
  rw [h3, mul_inv_cancel_left₀ hδ.ne']

/-- **The Brownian integrand on a cell with frozen coefficients**: for
`L = ℓ + ∑_i (W^i_q − W^i_p) σ_i + ∫_p^q ∫_E a dÑ`, `F` Lipschitz and differentiable at `L` almost
surely, and `z` square integrable and measurable at time `p`,
`𝔼 ∫_p^q |Z^j_s − z|² ds ≤ (q − p) 𝔼|DF(L) σ_j − z|²`. -/
theorem lintegral_cell_brownianIntegrand_sub_sq_le (𝒲 : CrossWitness D ℱ) (hp : 0 ≤ p)
    (hpq : p < q) (hq : q ≤ T)
    (hJ : ∀ i ω s e, (J i).toFun ω s e = (Set.Ioc p q).indicator (fun _ => a e i) s)
    (hℓ : AEStronglyMeasurable[ℱ p] ℓ P) (hℓ2 : MemLp ℓ 2 P)
    (hL : ∀ i, (fun ω => L ω i) =ᵐ[P] fun ω =>
      (ℓ ω + ∑ i, ((D.W.W i).W q ω - (D.W.W i).W p ω) • σ i) i + (J i).integral D.N hℱN ω)
    (hF : LipschitzWith K F) (hFd : ∀ᵐ ω ∂P, DifferentiableAt ℝ F (L ω))
    (hY₀ : AEStronglyMeasurable[ℱ p] Y₀ P) (hY₀2 : MemLp Y₀ 2 P)
    (hrep : (fun ω => F (L ω)) =ᵐ[P] fun ω => Y₀ ω + jointIntegral hcoord hℱN Z U ω)
    (j : Fin d) {z : Ω → ℝ} (hz : AEStronglyMeasurable[ℱ p] z P) (hz2 : MemLp z 2 P) :
    ∫⁻ ω, ∫⁻ s in Set.Icc p q, ‖(Z j).toFun ω s - z ω‖ₑ ^ 2 ∂volume ∂P
      ≤ ENNReal.ofReal (q - p) * ∫⁻ ω, ‖fderiv ℝ F (L ω) (σ j) - z ω‖ₑ ^ 2 ∂P := by
  have hT : 0 < T := hp.trans_lt (hpq.trans_le hq)
  set R : Ω → EuclideanSpace ℝ (Fin n) := fun ω =>
    WithLp.toLp 2 fun i => (J i).integral D.N hℱN ω
  have hR2 : MemLp R 2 P := MemLp.of_eval_piLp fun i => MarkedHorizonIntegrand.memLp D.N hℱN (J i)
  have hRm : AEStronglyMeasurable[𝒲.brownianLarger 0] R P := by
    have h : ∀ i, AEStronglyMeasurable[𝒲.brownianLarger 0] ((J i).integral D.N hℱN) P := fun i =>
      aestronglyMeasurable_integral_deterministic hℱN 𝒲 hT (J i)
        (k := fun z => (Set.Ioc p q).indicator (fun _ => a z.2 i) z.1) (hJ i)
    choose g hg hge using h
    refine ⟨fun ω => ∑ i, g i ω • EuclideanSpace.single i (1 : ℝ),
      Finset.stronglyMeasurable_fun_sum _ fun i _ => (hg i).smul_const _, ?_⟩
    filter_upwards [ae_all_iff.mpr hge] with ω hω
    ext i
    simp [R, hω, WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
  have hLeq : L =ᵐ[P] fun ω =>
      ℓ ω + ∑ i, ((D.W.W i).W q ω - (D.W.W i).W p ω) • σ i + R ω := by
    filter_upwards [ae_all_iff.mpr hL] with ω hω
    ext i
    rw [hω i]
    simp only [R, PiLp.add_apply]
  have hLm : AEStronglyMeasurable L P :=
    ((hℓ2.add (memLp_sum_increment_smul D hp hpq σ)).add hR2).1.congr hLeq.symm
  refine lintegral_cell_sub_sq_le_of_condExp_tail (T := T) (Φ := fun ω => fderiv ℝ F (L ω) (σ j))
    (Z j).measurable_uncurry.stronglyMeasurable (Z j).progressive
    (lt_top_iff_ne_top.mpr (Z j).energy_ne_top) hp hpq hq (memLp_fderiv_apply hF hLm (σ j)) hz hz2
    fun r hr hrq => ?_
  -- on `(r, q]` the vector is again of the frozen form
  have hSm : StronglyMeasurable[𝒲.brownianLarger r]
      fun ω => ∑ i, ((D.W.W i).W r ω - (D.W.W i).W p ω) • σ i :=
    Finset.stronglyMeasurable_fun_sum _ fun i _ =>
      ((((𝒲.isBrownian i).measurable r).sub (((𝒲.isBrownian i).measurable p).mono
        (𝒲.brownianLarger.mono hr) le_rfl)).stronglyMeasurable).smul_const (σ i)
  have hS2 : MemLp (fun ω => ∑ i, ((D.W.W i).W r ω - (D.W.W i).W p ω) • σ i) 2 P := by
    rcases hr.eq_or_lt with rfl | h
    · simp
    · exact memLp_sum_increment_smul D hp h σ
  refine condExp_cell_ae_eq_fderiv hcoord hℱN 𝒲 (hp.trans hr) hrq hq
    (ℓ := fun ω => ℓ ω + ∑ i, ((D.W.W i).W r ω - (D.W.W i).W p ω) • σ i + R ω)
    (((hℓ.mono ((ℱ.mono hr).trans (𝒲.brownian_le r))).add hSm.aestronglyMeasurable).add
      (hRm.mono (𝒲.brownianLarger.mono (hp.trans hr)))) ((hℓ2.add hS2).add hR2) ?_ hF hFd
    (hY₀.mono (ℱ.mono hr)) hY₀2 hrep j
  filter_upwards [hLeq] with ω hω
  rw [hω]
  have e : ∑ i, ((D.W.W i).W q ω - (D.W.W i).W p ω) • σ i
      = ∑ i, ((D.W.W i).W r ω - (D.W.W i).W p ω) • σ i
        + ∑ i, ((D.W.W i).W q ω - (D.W.W i).W r ω) • σ i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← add_smul]; congr 1; ring
  rw [e]
  abel

end LevyStochCalc.BSDEJ.HilbertCell
