/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.BSDEJ.CellResidual
import LevyStochCalc.BSDEJ.FrozenCellBrownian
import LevyStochCalc.BSDEJ.FrozenCellJump

/-!
# The part of a Lipschitz function on a cell orthogonal to the increments

On a cell `(p, q]` of length `δ = q − p` let

`L = ℓ + ∑_i (W^i_q − W^i_p) σ_i + ∫_p^q ∫_E a(e) Ñ(ds, de)`

in `ℝⁿ`, with `ℓ` measurable at time `p` and `σ_1, …, σ_d`, `a` deterministic. Let `F : ℝⁿ → ℝ` be
`K`-Lipschitz and differentiable at `L` almost surely. For square-integrable `z_1, …, z_d`
and `ξ` measurable at time `p`, the residual

`R = F(L) − 𝔼[F(L) | ℱ_p] − ∑_j z_j (W^j_q − W^j_p) − ∫_p^q ∫_E (F(ξ + a(e)) − F(ξ)) Ñ(ds, de)`

satisfies

`𝔼 R² ≤ δ ∑_j 𝔼|DF(L) σ_j − z_j|² + δ (2K)² ν(E) 𝔼‖L − ξ‖²`,

which is informative for a finite mark intensity `ν`.

The left side bounds the squared distance of `F(L)` from the span of the constants, the Brownian
increments and the compensated integrals of marks over the cell, with coefficients measurable at
time `p`.

## Main statements

* `lintegral_cell_orthogonal_sq_le` — the bound for random `z` and `ξ`.
* `integral_cell_orthogonal_sq_le` — the bound for deterministic `z` and `ξ`, with real integrals.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace LevyStochCalc.BSDEJ.HilbertCell

open Brownian.Ito Brownian.Multidim.MultidimBrownianMotion
open Poisson Poisson.Compensated Driver Driver.LevyDriver

universe u v w

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} {d n : ℕ}
  {T p q : ℝ} {ℱ : Filtration ℝ mΩ}

/-- The kernel `1_{(p, q]}(s) u(e)`, for `u ∈ L²(ν)`, as a marked integrand. -/
theorem exists_windowKernel_real [SigmaFinite ν] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ mΩ) (hp : 0 ≤ p) (hq : q ≤ T) {u : E → ℝ} (hum : Measurable u)
    (hu : MemLp u 2 ν) :
    ∃ H : MarkedHorizonIntegrand P ν ℱ T,
      ∀ ω s e, H.toFun ω s e = (Set.Ioc p q).indicator (fun _ => u e) s := by
  obtain ⟨J, hJ⟩ := exists_windowKernel (T := T) (n := 1) P ℱ hp hq
    (a := fun e => u e • EuclideanSpace.single 0 (1 : ℝ)) (hum.smul_const _)
    ((ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).comp_memLp' hu)
  exact ⟨J 0, fun ω s e => by simp [hJ]⟩

variable [SigmaFinite ν] {a : E → EuclideanSpace ℝ (Fin n)} {D : LevyDriver.{u, v, w} P d ν}
  (hcoord : ∀ k : Fin d, Brownian.IsBrownianFiltration (D.W.W k) ℱ)
  (hℱN : IsPoissonFiltration D.N ℱ)
  {Z G : ∀ _ : Fin d, HorizonIntegrand P ℱ T} {U H : MarkedHorizonIntegrand P ν ℱ T}
  {J : Fin n → MarkedHorizonIntegrand P ν ℱ T} {σ : Fin d → EuclideanSpace ℝ (Fin n)}
  {ℓ L ξ : Ω → EuclideanSpace ℝ (Fin n)} {Y₀ : Ω → ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
  {K : ℝ≥0}

include hcoord in
/-- The random vector of a cell with frozen coefficients is measurable at the end of the cell. -/
theorem aestronglyMeasurable_frozen (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ T)
    (hJ : ∀ i ω s e, (J i).toFun ω s e = (Set.Ioc p q).indicator (fun _ => a e i) s)
    (hℓ : AEStronglyMeasurable[ℱ p] ℓ P)
    (hL : ∀ i, (fun ω => L ω i) =ᵐ[P] fun ω =>
      (ℓ ω + ∑ i, ((D.W.W i).W q ω - (D.W.W i).W p ω) • σ i) i + (J i).integral D.N hℱN ω) :
    AEStronglyMeasurable[ℱ q] L P := by
  have hT : 0 < T := hp.trans_lt (hpq.trans_le hq)
  have h1 : ∀ i, AEStronglyMeasurable[ℱ q] ((J i).integral D.N hℱN) P := fun i =>
    MarkedHorizonIntegrand.aestronglyMeasurable_integral_of_vanishing D.N hℱN (hp.trans hpq.le)
      hq hT (J i) fun ω s e hs => by
        rw [hJ i ω s e]
        exact Set.indicator_of_notMem (fun h => absurd h.2 (not_le.mpr hs)) _
  choose g hg hge using h1
  have hS : StronglyMeasurable[ℱ q]
      fun ω => ∑ i, ((D.W.W i).W q ω - (D.W.W i).W p ω) • σ i :=
    Finset.stronglyMeasurable_fun_sum _ fun i _ =>
      (((hcoord i).measurable q).sub (((hcoord i).measurable p).mono
        (ℱ.mono hpq.le) le_rfl)).stronglyMeasurable.smul_const (σ i)
  refine ((hℓ.mono (ℱ.mono hpq.le)).add hS.aestronglyMeasurable).add
    (g := fun ω => ∑ i, g i ω • EuclideanSpace.single i (1 : ℝ))
    (Finset.stronglyMeasurable_fun_sum _ fun i _ =>
      (hg i).smul_const _).aestronglyMeasurable |>.congr ?_
  filter_upwards [ae_all_iff.mpr hL, ae_all_iff.mpr hge] with ω e1 e2
  ext i
  rw [e1 i, e2 i]
  simp [WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]

/-- **The part of `F(L)` orthogonal to the increments of a cell**: for `G^j = 1_{(p, q]} z_j` and
`H = 1_{(p, q]} (F(ξ + a) − F(ξ))` with `z` and `ξ` measurable at time `p`, the second
moment of `F(L) − 𝔼[F(L) | ℱ_p] − ∫ G dW − ∫∫ H dÑ` is at most
`(q − p) ∑_j 𝔼|DF(L) σ_j − z_j|² + (q − p) (2K)² ν(E) 𝔼‖L − ξ‖²`. -/
theorem lintegral_cell_orthogonal_sq_le [MeasurableSpace.CountablyGenerated E]
    (𝒲 : CrossWitness D ℱ) (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ T) (ham : Measurable a)
    (ha : MemLp a 2 ν)
    (hJ : ∀ i ω s e, (J i).toFun ω s e = (Set.Ioc p q).indicator (fun _ => a e i) s)
    (hℓ : AEStronglyMeasurable[ℱ p] ℓ P) (hℓ2 : MemLp ℓ 2 P)
    (hL : ∀ i, (fun ω => L ω i) =ᵐ[P] fun ω =>
      (ℓ ω + ∑ i, ((D.W.W i).W q ω - (D.W.W i).W p ω) • σ i) i + (J i).integral D.N hℱN ω)
    (hF : LipschitzWith K F) (hFd : ∀ᵐ ω ∂P, DifferentiableAt ℝ F (L ω))
    (hY₀ : AEStronglyMeasurable[ℱ p] Y₀ P) (hY₀2 : MemLp Y₀ 2 P)
    (hrep : (fun ω => F (L ω)) =ᵐ[P] fun ω => Y₀ ω + jointIntegral hcoord hℱN Z U ω)
    {z : Fin d → Ω → ℝ} (hz : ∀ j, AEStronglyMeasurable[ℱ p] (z j) P)
    (hz2 : ∀ j, MemLp (z j) 2 P) (hξ : AEStronglyMeasurable[ℱ p] ξ P)
    (hG : ∀ j ω s, (G j).toFun ω s = (Set.Ioc p q).indicator (fun _ => z j ω) s)
    (hH : ∀ ω s e, H.toFun ω s e
      = (Set.Ioc p q).indicator (fun _ => F (ξ ω + a e) - F (ξ ω)) s) :
    ∫⁻ ω, ‖F (L ω) - (P[fun ω => F (L ω) | ℱ p]) ω - jointIntegral hcoord hℱN G H ω‖ₑ ^ 2 ∂P
      ≤ ENNReal.ofReal (q - p) * ∑ j, ∫⁻ ω, ‖fderiv ℝ F (L ω) (σ j) - z j ω‖ₑ ^ 2 ∂P
        + ENNReal.ofReal (q - p)
          * ((2 * K) ^ 2 * ν Set.univ * ∫⁻ ω, ‖L ω - ξ ω‖ₑ ^ 2 ∂P) := by
  have hT : 0 < T := hp.trans_lt (hpq.trans_le hq)
  have hsub : Set.Ioc p q ⊆ Set.Icc 0 T :=
    Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc hp hq)
  have hFL : AEStronglyMeasurable[ℱ q] (fun ω => F (L ω)) P :=
    hF.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_frozen hcoord hℱN hp hpq hq hJ hℓ hL)
  rw [lintegral_cell_residual_sq_eq hcoord hℱN 𝒲 hT hp hpq.le hq hFL hY₀ hY₀2 hrep
    (fun j ω s hs => (hG j ω s).trans (Set.indicator_of_notMem hs _))
    (fun ω s hs e => (hH ω s e).trans (Set.indicator_of_notMem hs _)), Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun j _ => ?_) ?_
  · refine le_of_eq_of_le (lintegral_congr fun ω => ?_)
      (lintegral_cell_brownianIntegrand_sub_sq_le hcoord hℱN 𝒲 hp hpq hq hJ hℓ hℓ2 hL hF hFd hY₀
        hY₀2 hrep j (hz j) (hz2 j))
    rw [setLIntegral_congr Ioc_ae_eq_Icc.symm, setLIntegral_congr Ioc_ae_eq_Icc.symm]
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    simp only [hG j ω s, Set.indicator_of_mem hs]
  · refine le_of_eq_of_le (lintegral_congr_ae ?_)
      (lintegral_cell_jumpIntegrand_sub_addOnePointClass_sq_le hcoord hℱN 𝒲 hp hpq hq ham ha hJ
        hℓ hℓ2 hL hF hY₀ hY₀2 hrep hξ)
    filter_upwards [U.ae_fibre_eq] with ω hω
    rw [setLIntegral_congr Ioc_ae_eq_Icc.symm, setLIntegral_congr Ioc_ae_eq_Icc.symm]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hω,
      ae_restrict_mem measurableSet_Ioc] with s hs hs'
    rw [Lp.enorm_def, LevyStochCalc.Probability.eLpNorm_two_sq]
    refine lintegral_congr_ae ?_
    filter_upwards [hs, coeFn_addOnePointClass hF ha (ξ ω),
      Lp.coeFn_sub (U.fibre ω s) (addOnePointClass ν F a (ξ ω))] with e e1 e2 e3
    rw [e3, Pi.sub_apply, e1, e2, hH ω s e, Set.indicator_of_mem hs']

/-- **The part of `F(L)` orthogonal to the increments of a cell, for deterministic coefficients**:
for reals `z_j`, a point `x` and a finite mark intensity `ν`,
`𝔼(F(L) − 𝔼[F(L) | ℱ_p] − ∑_j z_j (W^j_q − W^j_p) − ∫_p^q ∫_E (F(x + a) − F(x)) dÑ)²
  ≤ (q − p) ∑_j 𝔼(DF(L) σ_j − z_j)² + (q − p) (2K)² ν(E) 𝔼‖L − x‖²`. -/
theorem integral_cell_orthogonal_sq_le [IsFiniteMeasure ν]
    [MeasurableSpace.CountablyGenerated E]
    (𝒲 : CrossWitness D ℱ) (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ T) (ham : Measurable a)
    (ha : MemLp a 2 ν)
    (hJ : ∀ i ω s e, (J i).toFun ω s e = (Set.Ioc p q).indicator (fun _ => a e i) s)
    (hℓ : AEStronglyMeasurable[ℱ p] ℓ P) (hℓ2 : MemLp ℓ 2 P)
    (hL : ∀ i, (fun ω => L ω i) =ᵐ[P] fun ω =>
      (ℓ ω + ∑ i, ((D.W.W i).W q ω - (D.W.W i).W p ω) • σ i) i + (J i).integral D.N hℱN ω)
    (hF : LipschitzWith K F) (hFd : ∀ᵐ ω ∂P, DifferentiableAt ℝ F (L ω))
    (hY₀ : AEStronglyMeasurable[ℱ p] Y₀ P) (hY₀2 : MemLp Y₀ 2 P)
    (hrep : (fun ω => F (L ω)) =ᵐ[P] fun ω => Y₀ ω + jointIntegral hcoord hℱN Z U ω)
    (z : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hH : ∀ ω s e, H.toFun ω s e = (Set.Ioc p q).indicator (fun _ => F (x + a e) - F x) s) :
    ∫ ω, (F (L ω) - (P[fun ω => F (L ω) | ℱ p]) ω
        - ∑ j, z j * ((D.W.W j).W q ω - (D.W.W j).W p ω) - H.integral D.N hℱN ω) ^ 2 ∂P
      ≤ (q - p) * ∑ j, ∫ ω, (fderiv ℝ F (L ω) (σ j) - z j) ^ 2 ∂P
        + (q - p) * ((2 * K) ^ 2 * ν.real Set.univ * ∫ ω, ‖L ω - x‖ ^ 2 ∂P) := by
  have hT : 0 < T := hp.trans_lt (hpq.trans_le hq)
  have hδ : 0 ≤ q - p := sub_nonneg.mpr hpq.le
  set G : ∀ _ : Fin d, HorizonIntegrand P ℱ T := fun j =>
    (HorizonIntegrand.window P ℱ hp hq).smul (z j) with hG'
  have hG : ∀ j ω s, (G j).toFun ω s = (Set.Ioc p q).indicator (fun _ => z j) s := fun j ω s => by
    change z j * (HorizonIntegrand.window P ℱ hp hq).toFun ω s = _
    rw [HorizonIntegrand.window_toFun]
    by_cases hs : s ∈ Set.Ioc p q <;> simp [hs]
  have hGi : ∀ᵐ ω ∂P, jointIntegral hcoord hℱN G H ω
      = ∑ j, z j * ((D.W.W j).W q ω - (D.W.W j).W p ω) + H.integral D.N hℱN ω := by
    have h1 : ∀ᵐ ω ∂P, ∀ j, (G j).integral (D.W.W j) (hcoord j) ω
        = z j * ((D.W.W j).W q ω - (D.W.W j).W p ω) := ae_all_iff.mpr fun j => by
      filter_upwards [HorizonIntegrand.integral_smul (D.W.W j) (hcoord j) hT (z j)
        (HorizonIntegrand.window P ℱ hp hq),
        HorizonIntegrand.integral_window (D.W.W j) (hcoord j) hp hpq hq] with ω e1 e2
      rw [e1, e2]
    filter_upwards [h1] with ω hω
    simp only [jointIntegral, vectorIntegral, hω]
  have hL2 : MemLp L 2 P := memLp_of_eq_add_compensatedIntegral hℱN
    (hℓ2.add (memLp_sum_increment_smul D hp hpq σ)) hL
  have hX2 : MemLp (fun ω => F (L ω)) 2 P :=
    (hY₀2.add (memLp_jointIntegral hcoord hℱN Z U)).ae_eq hrep.symm
  have hR2 : MemLp (fun ω => F (L ω) - (P[fun ω => F (L ω) | ℱ p]) ω
      - jointIntegral hcoord hℱN G H ω) 2 P :=
    (hX2.sub (hX2.condExp one_le_two)).sub (memLp_jointIntegral hcoord hℱN G H)
  have hD2 : ∀ j, MemLp (fun ω => fderiv ℝ F (L ω) (σ j) - z j) 2 P := fun j =>
    (memLp_fderiv_apply hF hL2.1 (σ j)).sub (memLp_const _)
  have key := lintegral_cell_orthogonal_sq_le hcoord hℱN 𝒲 hp hpq hq ham ha hJ hℓ hℓ2 hL hF hFd
    hY₀ hY₀2 hrep (z := fun j _ => z j) (ξ := fun _ => x) (fun _ => aestronglyMeasurable_const)
    (fun _ => memLp_const _) aestronglyMeasurable_const hG hH
  have hK : ((2 * K : ℝ≥0∞)) ^ 2 * ν Set.univ
      = ENNReal.ofReal ((2 * K) ^ 2 * ν.real Set.univ) := by
    rw [ENNReal.ofReal_mul (by positivity), ofReal_measureReal, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
  have hs0 : ∀ j ∈ Finset.univ, 0 ≤ ∫ ω, ‖fderiv ℝ F (L ω) (σ j) - z j‖ ^ 2 ∂P := fun j _ =>
    integral_nonneg fun _ => sq_nonneg _
  have hL0 : 0 ≤ ∫ ω, ‖L ω - x‖ ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hLx : ∫⁻ ω, ‖L ω - x‖ₑ ^ 2 ∂P = ENNReal.ofReal (∫ ω, ‖L ω - x‖ ^ 2 ∂P) :=
    lintegral_enorm_sq_eq_ofReal (hL2.sub (memLp_const x))
  rw [lintegral_enorm_sq_eq_ofReal hR2,
    Finset.sum_congr rfl fun j _ => lintegral_enorm_sq_eq_ofReal (hD2 j),
    hLx, hK,
    ← ENNReal.ofReal_sum_of_nonneg hs0, ← ENNReal.ofReal_mul hδ,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hδ,
    ← ENNReal.ofReal_add (mul_nonneg hδ (Finset.sum_nonneg hs0)) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hδ (Finset.sum_nonneg hs0))
      (by positivity))] at key
  simp only [Real.norm_eq_abs, sq_abs] at key
  refine le_of_eq_of_le (integral_congr_ae ?_) key
  filter_upwards [hGi] with ω hω
  rw [hω, ← sub_sub]

end LevyStochCalc.BSDEJ.HilbertCell
