/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Driver.JointRange
import LevyStochCalc.Poisson.DeterministicKernel
import LevyStochCalc.Brownian.HorizonPullOut
import LevyStochCalc.Brownian.HorizonFiltrationChange

/-!
# Variables without a Brownian part

An Itô integral is orthogonal to every square-integrable variable measurable at time `0`. Applied
to an enlargement of the filtration that carries the Poisson random measure and for which `W` is
still a Brownian motion, this shows that the Brownian integrands vanish in every representation

`X = Y₀ + ∫_0^T Z dW + ∫_0^T ∫_E U dÑ`

of a square-integrable functional `X` of the initial information and of the jumps, in particular of
a function of `ℓ + ∫_0^T ∫_E k dÑ` with a deterministic kernel `k`.

## Main statements

* `HorizonIntegrand.integral_mul_integral_eq_zero_of_initial` — the orthogonality.
* `LevyDriver.aestronglyMeasurable_integral_deterministic` — the compensated integral of a
  deterministic kernel is measurable at time `0` of the enlargement.
* `LevyDriver.energy_brownianIntegrand_eq_zero` — the vanishing of the Brownian integrands.
* `LevyDriver.brownianIntegrand_ae_eq_zero_of_comp` — the case of `F(ℓ + ∫ k dÑ)`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

universe u v w

namespace LevyStochCalc.Brownian.Ito.HorizonIntegrand

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ mΩ} {T : ℝ}

/-- An Itô integral is orthogonal to every square-integrable variable measurable at time `0`. -/
theorem integral_mul_integral_eq_zero_of_initial (W : BrownianMotion P)
    (hℱ : IsBrownianFiltration W ℱ) (hT : 0 < T) (G : HorizonIntegrand P ℱ T) {X : Ω → ℝ}
    (hX : AEStronglyMeasurable[ℱ 0] X P) (hX2 : MemLp X 2 P) :
    ∫ ω, X ω * G.integral W hℱ ω ∂P = 0 := by
  have hG2 := HorizonIntegrand.memLp W hℱ G
  have hc : P[G.integral W hℱ | ℱ 0] =ᵐ[P] 0 := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le 0) (hG2.integrable one_le_two)
      (fun _ _ _ => integrableOn_zero) (fun A hA _ => ?_)
      aestronglyMeasurable_zero).symm
    rw [setIntegral_integral_eq_zero W hℱ hT G hA]
    simp
  have hpull := condExp_mul_of_aestronglyMeasurable_left hX (hX2.integrable_mul hG2)
    (hG2.integrable one_le_two)
  calc ∫ ω, X ω * G.integral W hℱ ω ∂P
      = ∫ ω, (P[X * G.integral W hℱ | ℱ 0]) ω ∂P := (integral_condExp (ℱ.le 0)).symm
    _ = ∫ _, (0 : ℝ) ∂P := integral_congr_ae (by
        filter_upwards [hpull, hc] with ω h1 h2
        rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero])
    _ = 0 := MeasureTheory.integral_zero _ _

end LevyStochCalc.Brownian.Ito.HorizonIntegrand

namespace LevyStochCalc.Driver.LevyDriver

open Brownian.Ito Brownian.Multidim.MultidimBrownianMotion Poisson Poisson.Compensated

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}
  {D : LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ mΩ} {T : ℝ}
  (hcoord : ∀ k : Fin d, Brownian.IsBrownianFiltration (D.W.W k) ℱ)
  (hℱN : IsPoissonFiltration D.N ℱ)

/-- The compensated integral of a deterministic kernel is measurable at time `0` of the
enlargement carrying the Poisson random measure. -/
theorem aestronglyMeasurable_integral_deterministic (𝒲 : CrossWitness D ℱ) (hT : 0 < T)
    (J : MarkedHorizonIntegrand P ν ℱ T) {k : ℝ × E → ℝ}
    (hJ : ∀ ω s e, J.toFun ω s e = k (s, e)) :
    AEStronglyMeasurable[𝒲.brownianLarger 0] (J.integral D.N hℱN) P := by
  obtain ⟨f, -, -, hf⟩ := J.exists_simple_approx D.N hℱN hT hJ
  have hsm : ∀ n, StronglyMeasurable[𝒲.brownianLarger 0] (simpleKernelIntegral D.N (f n)) :=
    fun n => Finset.stronglyMeasurable_fun_sum _ fun x _ =>
      (𝒲.stronglyMeasurable_compensated 0 ((f n).measurableSet_fiber x)).const_mul x
  have hme : TendstoInMeasure P (fun n => simpleKernelIntegral D.N (f n)) atTop
      (J.integral D.N hℱN) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
      (fun n => ((hsm n).mono (𝒲.brownianLarger.le 0)).aestronglyMeasurable)
      (MarkedHorizonIntegrand.memLp D.N hℱN J).1 hf
  obtain ⟨ns, -, hns⟩ := hme.exists_seq_tendsto_ae
  refine ⟨fun ω => limsup (fun n => simpleKernelIntegral D.N (f (ns n)) ω) atTop,
    (Measurable.limsup fun n => (hsm (ns n)).measurable).stronglyMeasurable, ?_⟩
  filter_upwards [hns] with ω hω
  exact hω.limsup_eq.symm

variable {Z : ∀ _ : Fin d, HorizonIntegrand P ℱ T} {U : MarkedHorizonIntegrand P ν ℱ T}
  {X Y₀ : Ω → ℝ}

/-- **The Brownian integrands of a functional of the jumps vanish.** If `X` is square integrable
and measurable at time `0` of the enlargement carrying the Poisson random measure, every
representation `X = Y₀ + ∫ Z dW + ∫ U dÑ` with `Y₀` measurable at time `0` has `Z = 0`. -/
theorem energy_brownianIntegrand_eq_zero (𝒲 : CrossWitness D ℱ) (hT : 0 < T)
    (hX : AEStronglyMeasurable[𝒲.brownianLarger 0] X P) (hX2 : MemLp X 2 P)
    (hY₀ : AEStronglyMeasurable[ℱ 0] Y₀ P) (hY₀2 : MemLp Y₀ 2 P)
    (hrep : X =ᵐ[P] fun ω => Y₀ ω + jointIntegral hcoord hℱN Z U ω) (i : Fin d) :
    energy P T (Z i).toFun = 0 := by
  classical
  set I : Fin d → Ω → ℝ := fun j => (Z j).integral (D.W.W j) (hcoord j) with hI
  have hI2 : ∀ j, MemLp (I j) 2 P := fun j =>
    HorizonIntegrand.memLp (D.W.W j) (hcoord j) (Z j)
  have hU2 := MarkedHorizonIntegrand.memLp D.N hℱN U
  have hXI : ∫ ω, X ω * I i ω ∂P = 0 := by
    rw [← HorizonIntegrand.integral_mul_integral_eq_zero_of_initial (D.W.W i) (𝒲.isBrownian i) hT
      ((Z i).ofLE 𝒲.brownian_le) hX hX2]
    refine integral_congr_ae ?_
    filter_upwards [HorizonIntegrand.integral_ofLE (D.W.W i) (hcoord i) (𝒲.isBrownian i)
      𝒲.brownian_le (Z i)] with ω hω
    rw [hω]
  have hYI : ∫ ω, Y₀ ω * I i ω ∂P = 0 :=
    HorizonIntegrand.integral_mul_integral_eq_zero_of_initial (D.W.W i) (hcoord i) hT (Z i) hY₀
      hY₀2
  have hZI : ∀ j, j ≠ i → ∫ ω, I j ω * I i ω ∂P = 0 := fun j hj =>
    Brownian.Multidim.MultidimBrownianMotion.integral_stochasticIntegral_mul_eq_zero D.W hj hcoord
      (Z j).measurable_uncurry (Z j).progressive (Z j).sq_int_global (Z i).measurable_uncurry
      (Z i).progressive (Z i).sq_int_global hT.le
  have hUI : ∫ ω, U.integral D.N hℱN ω * I i ω ∂P = 0 := by
    have h : ∫ ω, I i ω * U.integral D.N hℱN ω ∂P = 0 :=
      integral_stochasticIntegral_mul_compensated_eq_zero 𝒲 hcoord hℱN (Z i).measurable_uncurry
        (Z i).progressive (Z i).sq_int_global U.measurable_uncurry U.progressive U.sq_int_global
        hT.le
    rw [← h]
    exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
  have hiZ : ∀ j ∈ Finset.univ, Integrable (fun ω => I j ω * I i ω) P := fun j _ =>
    (hI2 j).integrable_mul (hI2 i)
  have hiU : Integrable (fun ω => U.integral D.N hℱN ω * I i ω) P := hU2.integrable_mul (hI2 i)
  have hiY : Integrable (fun ω => Y₀ ω * I i ω) P := hY₀2.integrable_mul (hI2 i)
  have hiZU : Integrable (fun ω => ∑ j, I j ω * I i ω + U.integral D.N hℱN ω * I i ω) P :=
    (integrable_finsetSum _ hiZ).add hiU
  have hsq : ∫ ω, I i ω * I i ω ∂P = 0 := by
    have hsplit : ∫ ω, X ω * I i ω ∂P = ∫ ω, (Y₀ ω * I i ω
        + (∑ j, I j ω * I i ω + U.integral D.N hℱN ω * I i ω)) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hrep] with ω hω
      rw [hω, jointIntegral, vectorIntegral, ← Finset.sum_mul]
      ring
    rw [hXI, integral_add hiY hiZU, hYI, integral_add (integrable_finsetSum _ hiZ) hiU, hUI,
      integral_finsetSum _ hiZ,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => hZI j hj] at hsplit
    linarith
  have hI0 : I i =ᵐ[P] 0 := by
    have h := (integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg (I i ω))
      ((hI2 i).integrable_mul (hI2 i))).mp hsq
    filter_upwards [h] with ω hω
    exact mul_self_eq_zero.mp hω
  have hiso := isometry_stochasticIntegralBrownian (D.W.W i) ℱ (hcoord i) (Z i).toFun
    (Z i).measurable_uncurry (Z i).progressive (Z i).sq_int_global hT
  rw [energy, ← hiso]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [hI0] with ω hω
  change (‖I i ω‖₊ : ℝ≥0∞) ^ 2 = 0
  rw [hω]
  simp

omit [IsProbabilityMeasure P] in
/-- An integrand of zero energy vanishes at almost every sample point and time. -/
theorem ae_eq_zero_of_energy_eq_zero {G : HorizonIntegrand P ℱ T} (h : energy P T G.toFun = 0) :
    ∀ᵐ q ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))), G.toFun q.1 q.2 = 0 := by
  have hm : Measurable fun q : Ω × ℝ => (‖G.toFun q.1 q.2‖₊ : ℝ≥0∞) ^ 2 :=
    G.measurable_uncurry.nnnorm.coe_nnreal_ennreal.pow_const 2
  have h' : ∫⁻ q, (‖G.toFun q.1 q.2‖₊ : ℝ≥0∞) ^ 2
      ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) = 0 := by
    rw [lintegral_prod _ hm.aemeasurable]
    exact h
  filter_upwards [(lintegral_eq_zero_iff hm).mp h'] with q hq
  simpa using hq

/-- **The Brownian integrands of `F(ℓ + ∫ k dÑ)` vanish**, for a deterministic kernel `k`, a
square-integrable `ℓ` measurable at time `0` and a Lipschitz `F`. -/
theorem brownianIntegrand_ae_eq_zero_of_comp (𝒲 : CrossWitness D ℱ) (hT : 0 < T)
    {J : MarkedHorizonIntegrand P ν ℱ T} {k : ℝ × E → ℝ}
    (hJ : ∀ ω s e, J.toFun ω s e = k (s, e)) {ℓ L : Ω → ℝ}
    (hℓ : AEStronglyMeasurable[ℱ 0] ℓ P) (hℓ2 : MemLp ℓ 2 P)
    (hL : L =ᵐ[P] fun ω => ℓ ω + J.integral D.N hℱN ω) {F : ℝ → ℝ} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hY₀ : AEStronglyMeasurable[ℱ 0] Y₀ P) (hY₀2 : MemLp Y₀ 2 P)
    (hrep : (fun ω => F (L ω)) =ᵐ[P] fun ω => Y₀ ω + jointIntegral hcoord hℱN Z U ω)
    (i : Fin d) :
    ∀ᵐ q ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))), (Z i).toFun q.1 q.2 = 0 := by
  have hL2 : MemLp L 2 P := (hℓ2.add (MarkedHorizonIntegrand.memLp D.N hℱN J)).ae_eq hL.symm
  have hLm : AEStronglyMeasurable[𝒲.brownianLarger 0] L P :=
    ((hℓ.mono (𝒲.brownian_le 0)).add
      (aestronglyMeasurable_integral_deterministic hℱN 𝒲 hT J hJ)).congr hL.symm
  exact ae_eq_zero_of_energy_eq_zero (energy_brownianIntegrand_eq_zero hcoord hℱN 𝒲 hT
    (hF.continuous.comp_aestronglyMeasurable hLm) (memLp_two_comp_lipschitz hF hL2) hY₀ hY₀2
    hrep i)

end LevyStochCalc.Driver.LevyDriver
