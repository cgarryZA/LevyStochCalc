/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Brownian.DeterministicPair
import LevyStochCalc.Brownian.HorizonPast
import LevyStochCalc.Driver.JointRange
import LevyStochCalc.Ito.SecondMomentToolkit

/-!
# The Brownian integrand of a Lipschitz function of a Gaussian shift

Let `L = ℓ + ∑_j ∫_0^T k_j dW^j` with deterministic kernels `k_j` and `ℓ` measurable at time `p`
of the enlargement carrying the Poisson random measure, let `F` be Lipschitz, and let

`F(L) = Y₀ + ∫_0^T Z dW + ∫_0^T ∫_E U dÑ`

be a representation of `F(L)` over a Lévy driver. The integrand `Z^j_t` is the projection of
`k_j(t) F'(L)`: for `G` bounded and measurable at time `p`,

`𝔼[G Z^j_t] = k_j(t) 𝔼[G F'(L)]` for almost every `t ∈ (p, T]`,

where `F'` is the derivative of `F` where it exists and `0` elsewhere.

## Main statements

* `LevyDriver.integral_mul_integral_mul_jointIntegral` — the pairing of a joint integral with a
  weighted Itô integral over the future of `p`.
* `LevyDriver.integral_mul_brownianIntegrand_eq` — the identity integrated over a set of times.
* `LevyDriver.ae_integral_mul_brownianIntegrand_eq` — the identity at almost every time.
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

/-- **The pairing of a joint integral with a weighted Itô integral over the future of `p`.** For
`Y₀` square integrable and measurable at time `p`, only the integrand of the same Brownian
coordinate contributes. -/
theorem integral_mul_integral_mul_jointIntegral (𝒲 : CrossWitness D ℱ)
    (Z : ∀ _ : Fin d, HorizonIntegrand P ℱ T) (U : MarkedHorizonIntegrand P ν ℱ T) {p : ℝ}
    (hp : 0 ≤ p) (hpT : p < T) (j : Fin d) (H : HorizonIntegrand P ℱ T)
    (hz : ∀ ω, ∀ s ≤ p, H.toFun ω s = 0) {G Y₀ : Ω → ℝ} (hG : Measurable[ℱ p] G) {M : ℝ}
    (hGb : ∀ ω, |G ω| ≤ M) (hY₀ : AEStronglyMeasurable[ℱ p] Y₀ P) (hY₀2 : MemLp Y₀ 2 P) :
    ∫ ω, G ω * H.integral (D.W.W j) (hcoord j) ω * (Y₀ ω + jointIntegral hcoord hℱN Z U ω) ∂P
      = ∫ ω, ∫ s in Set.Icc 0 T, G ω * (H.toFun ω s * (Z j).toFun ω s) ∂volume ∂P := by
  have hT : 0 < T := hp.trans_lt hpT
  have hGs : StronglyMeasurable[ℱ p] G := hG.stronglyMeasurable
  set R := H.mulPast hp hpT ⟨M, hGb⟩ hGs with hRdef
  have hRi := H.integral_mulPast (D.W.W j) (hcoord j) hp hpT ⟨M, hGb⟩ hGs hz
  have hRz : ∀ ω, ∀ s ≤ p, R.toFun ω s = 0 := fun ω s hs => by
    change G ω * indIoc Ω p T ω s * H.toFun ω s = 0
    rw [hz ω s hs, mul_zero]
  have hRe : ∀ ω s, R.toFun ω s = G ω * H.toFun ω s := fun ω s => by
    change G ω * indIoc Ω p T ω s * H.toFun ω s = _
    rw [mul_assoc, H.indIoc_mul_toFun hz]
  set ρ : Ω → ℝ := R.integral (D.W.W j) (hcoord j) with hρ
  set I : Fin d → Ω → ℝ := fun i => (Z i).integral (D.W.W i) (hcoord i) with hI
  have hρ2 : MemLp ρ 2 P := HorizonIntegrand.memLp (D.W.W j) (hcoord j) R
  have hI2 : ∀ i, MemLp (I i) 2 P := fun i =>
    HorizonIntegrand.memLp (D.W.W i) (hcoord i) (Z i)
  have hU2 := MarkedHorizonIntegrand.memLp D.N hℱN U
  have hYI : ∫ ω, Y₀ ω * ρ ω ∂P = 0 :=
    R.integral_mul_integral_eq_zero_of_past (D.W.W j) (hcoord j) hp hpT.le hRz hY₀ hY₀2
  have hZI : ∀ i, i ≠ j → ∫ ω, I i ω * ρ ω ∂P = 0 := fun i hi =>
    Brownian.Multidim.MultidimBrownianMotion.integral_stochasticIntegral_mul_eq_zero D.W hi hcoord
      (Z i).measurable_uncurry (Z i).progressive (Z i).sq_int_global R.measurable_uncurry
      R.progressive R.sq_int_global hT.le
  have hUI : ∫ ω, U.integral D.N hℱN ω * ρ ω ∂P = 0 := by
    have h : ∫ ω, ρ ω * U.integral D.N hℱN ω ∂P = 0 :=
      integral_stochasticIntegral_mul_compensated_eq_zero 𝒲 hcoord hℱN R.measurable_uncurry
        R.progressive R.sq_int_global U.measurable_uncurry U.progressive U.sq_int_global
        hT.le
    rw [← h]
    exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
  have hiZ : ∀ i ∈ Finset.univ, Integrable (fun ω => I i ω * ρ ω) P := fun i _ =>
    (hI2 i).integrable_mul hρ2
  have hiU : Integrable (fun ω => U.integral D.N hℱN ω * ρ ω) P := hU2.integrable_mul hρ2
  have hiY : Integrable (fun ω => Y₀ ω * ρ ω) P := hY₀2.integrable_mul hρ2
  have hiZU : Integrable (fun ω => ∑ i, I i ω * ρ ω + U.integral D.N hℱN ω * ρ ω) P :=
    (integrable_finsetSum _ hiZ).add hiU
  have hiso : ∫ ω, I j ω * ρ ω ∂P
      = ∫ ω, ∫ s in Set.Icc 0 T, (Z j).toFun ω s * R.toFun ω s ∂volume ∂P :=
    LevyStochCalc.Ito.SecondMoment.integral_mul_stochasticIntegralBrownian (D.W.W j) ℱ (hcoord j)
      (Z j).measurable_uncurry (Z j).progressive (Z j).sq_int_global R.measurable_uncurry
      R.progressive R.sq_int_global hT
  calc ∫ ω, G ω * H.integral (D.W.W j) (hcoord j) ω
        * (Y₀ ω + jointIntegral hcoord hℱN Z U ω) ∂P
      = ∫ ω, (Y₀ ω * ρ ω + (∑ i, I i ω * ρ ω + U.integral D.N hℱN ω * ρ ω)) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hRi] with ω hω
        rw [← hω, jointIntegral, vectorIntegral, ← Finset.sum_mul]
        ring
    _ = ∫ ω, I j ω * ρ ω ∂P := by
        rw [integral_add hiY hiZU, hYI, integral_add (integrable_finsetSum _ hiZ) hiU, hUI,
          integral_finsetSum _ hiZ,
          Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ hi => hZI i hi]
        ring
    _ = _ := by
        rw [hiso]
        refine integral_congr_ae (ae_of_all _ fun ω => integral_congr_ae (ae_of_all _ fun s => ?_))
        simp only [hRe]
        ring

variable {I Z : ∀ _ : Fin d, HorizonIntegrand P ℱ T} {U : MarkedHorizonIntegrand P ν ℱ T}
  {k : Fin d → ℝ → ℝ} {ℓ L Y₀ : Ω → ℝ} {F : ℝ → ℝ} {K : ℝ≥0} {p : ℝ}

/-- **The Gaussian integration by parts for `F(L)`.** For a deterministic kernel `h` vanishing up
to time `p` and `G` bounded and measurable at time `p`,
`𝔼[G (∫_0^T h dW^j) F(L)] = (∫_0^T h k_j ds) 𝔼[G F'(L)]`. -/
theorem integral_mul_integral_mul_comp (𝒲 : CrossWitness D ℱ)
    (hI : ∀ j ω s, (I j).toFun ω s = k j s) (hp : 0 ≤ p) (hpT : p < T)
    (hℓ : AEStronglyMeasurable[𝒲.brownianLarger p] ℓ P) (hℓ2 : MemLp ℓ 2 P)
    (hL : L =ᵐ[P] fun ω => ℓ ω + vectorIntegral D.W hcoord I ω) (hF : LipschitzWith K F)
    (j : Fin d) (H : HorizonIntegrand P ℱ T) {h : ℝ → ℝ} (hH : ∀ ω s, H.toFun ω s = h s)
    (hz : ∀ s ≤ p, h s = 0) {G : Ω → ℝ} (hG : Measurable[ℱ p] G) {M : ℝ}
    (hGb : ∀ ω, |G ω| ≤ M) :
    ∫ ω, G ω * H.integral (D.W.W j) (hcoord j) ω * F (L ω) ∂P
      = (∫ s in Set.Icc 0 T, h s * k j s) * ∫ ω, G ω * deriv F (L ω) ∂P := by
  classical
  have hT : 0 < T := hp.trans_lt hpT
  have hle := 𝒲.brownian_le
  have hc' := 𝒲.isBrownian
  -- the kernels after time `p`
  set g : Fin d → ℝ → ℝ := fun i => (Set.Ioc p T).indicator (k i) with hg
  have hgT : ∀ i, ∀ s ∉ Set.Icc 0 T, g i s = 0 := fun i s hs =>
    Set.indicator_of_notMem (fun h' => hs ⟨hp.trans h'.1.le, h'.2⟩) _
  have hgz : ∀ i, ∀ s ≤ p, g i s = 0 := fun i s hs =>
    Set.indicator_of_notMem (fun h' => absurd h'.1 (not_lt.mpr hs)) _
  set S : ∀ _ : Fin d, HorizonIntegrand P 𝒲.brownianLarger T := fun i =>
    HorizonIntegrand.ofKernel P 𝒲.brownianLarger
      (((I i).measurable_kernel (hI i)).indicator measurableSet_Ioc) (hgT i)
      (((I i).memLp_kernel (hI i)).indicator measurableSet_Ioc) with hS
  set hj : Fin d → ℝ → ℝ := fun i => if i = j then h else 0 with hhj
  have hhm := H.measurable_kernel hH
  have hh2 := H.memLp_kernel hH
  have hhv := H.kernel_vanishing hH
  set X : ∀ _ : Fin d, HorizonIntegrand P 𝒲.brownianLarger T := fun i =>
    HorizonIntegrand.ofKernel (h := hj i) P 𝒲.brownianLarger
      (by simp only [hhj]; split_ifs; exacts [hhm, measurable_const])
      (fun s hs => by simp only [hhj]; split_ifs; exacts [hhv s hs, rfl])
      (by simp only [hhj]; split_ifs; exacts [hh2, MemLp.zero]) with hX
  have hpair := isCondGaussianPair_vectorIntegral D.W hc' hp hpT X S (h := hj) (g := g)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun i s hs => by simp only [hhj]; split_ifs; exacts [hz s hs, rfl]) hgz
  have hb : ∑ i, ∫ s in Set.Icc 0 T, hj i s * g i s = ∫ s in Set.Icc 0 T, h s * k j s := by
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ hi => by simp [hhj, hi]]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    simp only [hhj, if_true]
    by_cases hs' : s ≤ p
    · rw [hz s hs', zero_mul, zero_mul]
    · rw [hg]
      simp only [Set.indicator_of_mem (show s ∈ Set.Ioc p T from ⟨not_le.mp hs', hs.2⟩)]
  -- the tested integral
  have hXe : ∀ᵐ ω ∂P, vectorIntegral D.W hc' X ω = H.integral (D.W.W j) (hcoord j) ω := by
    have h1 : ∀ᵐ ω ∂P, ∀ i, i ≠ j → (X i).integral (D.W.W i) (hc' i) ω = 0 := by
      refine ae_all_iff.mpr fun i => ?_
      by_cases hi : i = j
      · exact Eventually.of_forall fun ω h' => absurd hi h'
      · have hzero := stochasticIntegralBrownian_congr_ae (D.W.W i) 𝒲.brownianLarger (hc' i)
          (X i).measurable_uncurry (X i).progressive (X i).sq_int_global
          (HorizonIntegrand.zero P 𝒲.brownianLarger T).measurable_uncurry
          (HorizonIntegrand.zero P 𝒲.brownianLarger T).progressive
          (HorizonIntegrand.zero P 𝒲.brownianLarger T).sq_int_global hT
          (Eventually.of_forall fun ω => Eventually.of_forall fun s => by
            change hj i s = 0
            simp [hhj, hi])
        filter_upwards [hzero, HorizonIntegrand.integral_zero (D.W.W i) (hc' i) hT] with ω e1 e2 _
        exact e1.trans e2
    have h2 := stochasticIntegralBrownian_congr_ae (D.W.W j) 𝒲.brownianLarger (hc' j)
      (X j).measurable_uncurry (X j).progressive (X j).sq_int_global
      (H.ofLE hle).measurable_uncurry (H.ofLE hle).progressive (H.ofLE hle).sq_int_global hT
      (Eventually.of_forall fun ω => Eventually.of_forall fun s => by
        change hj j s = H.toFun ω s
        simp [hhj, hH])
    filter_upwards [h1, h2, H.integral_ofLE (D.W.W j) (hcoord j) (hc' j) hle] with ω e1 e2 e3
    rw [vectorIntegral, Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ hi => e1 i hi]
    exact e2.trans e3
  -- the splitting of `L`
  set A : Fin d → Ω → ℝ := fun i => stochasticIntegralBrownian (D.W.W i) 𝒲.brownianLarger (hc' i)
    ((I i).ofLE hle).toFun ((I i).ofLE hle).measurable_uncurry ((I i).ofLE hle).progressive
    ((I i).ofLE hle).sq_int_global p with hA
  set η : Ω → ℝ := fun ω => ℓ ω + ∑ i, A i ω with hη
  have hLe : ∀ᵐ ω ∂P, L ω = η ω + vectorIntegral D.W hc' S ω := by
    have h1 : ∀ᵐ ω ∂P, ∀ i, (I i).integral (D.W.W i) (hcoord i) ω
        = A i ω + (S i).integral (D.W.W i) (hc' i) ω := by
      refine ae_all_iff.mpr fun i => ?_
      have h2 := HorizonIntegrand.integral_eq_add_of_future (D.W.W i) (hc' i) hp hpT
        ((I i).ofLE hle) (S i) fun ω s => by
          change g i s = indIoc Ω p T ω s * (I i).toFun ω s
          rw [hI i ω s]
          change _ = (Set.Ioc p T).indicator (fun _ => (1 : ℝ)) s * k i s
          by_cases hs : s ∈ Set.Ioc p T <;> simp [hg, hs]
      filter_upwards [h2, (I i).integral_ofLE (D.W.W i) (hcoord i) (hc' i) hle] with ω e1 e2
      rw [← e2, e1]
    filter_upwards [hL, h1] with ω e1 e2
    rw [e1, hη, vectorIntegral, vectorIntegral]
    simp only [e2, Finset.sum_add_distrib]
    ring
  have hA2 : ∀ i, MemLp (A i) 2 P := fun i => stochasticIntegralBrownian_memLp (D.W.W i) _
    (hc' i) _ _ _ _ p
  have hηm : AEStronglyMeasurable[𝒲.brownianLarger p] η P := by
    refine hℓ.add ?_
    exact (Finset.stronglyMeasurable_fun_sum _ fun i _ =>
      (martingale_stochasticIntegralBrownian (D.W.W i) 𝒲.brownianLarger (hc' i) _ _ _
        ((I i).ofLE hle).sq_int_global).1 p).aestronglyMeasurable
  have hη2 : MemLp η 2 P := hℓ2.add (memLp_finsetSum _ fun i _ => hA2 i)
  have key := hpair.integral_mul_lipschitz (𝒲.brownianLarger.le p)
    (memLp_vectorIntegral D.W hc' X) (memLp_vectorIntegral D.W hc' S) hηm hη2 hF
    (hG.mono (hle p) le_rfl) hGb
  rw [hb] at key
  calc ∫ ω, G ω * H.integral (D.W.W j) (hcoord j) ω * F (L ω) ∂P
      = ∫ ω, G ω * vectorIntegral D.W hc' X ω * F (η ω + vectorIntegral D.W hc' S ω) ∂P :=
        integral_congr_ae (by filter_upwards [hXe, hLe] with ω e1 e2; rw [e1, e2])
    _ = _ := key
    _ = _ := by
        congr 1
        exact integral_congr_ae (by filter_upwards [hLe] with ω e2; rw [e2])

/-- **The Brownian integrand of `F(L)`, over a set of times after `p`.** -/
theorem integral_mul_brownianIntegrand_eq (𝒲 : CrossWitness D ℱ)
    (hI : ∀ j ω s, (I j).toFun ω s = k j s) (hp : 0 ≤ p) (hpT : p < T)
    (hℓ : AEStronglyMeasurable[𝒲.brownianLarger p] ℓ P) (hℓ2 : MemLp ℓ 2 P)
    (hL : L =ᵐ[P] fun ω => ℓ ω + vectorIntegral D.W hcoord I ω) (hF : LipschitzWith K F)
    (hY₀ : AEStronglyMeasurable[ℱ p] Y₀ P) (hY₀2 : MemLp Y₀ 2 P)
    (hrep : (fun ω => F (L ω)) =ᵐ[P] fun ω => Y₀ ω + jointIntegral hcoord hℱN Z U ω)
    {B : Set ℝ} (hB : MeasurableSet B) (hBT : B ⊆ Set.Ioc p T) {G : Ω → ℝ}
    (hG : Measurable[ℱ p] G) {M : ℝ} (hGb : ∀ ω, |G ω| ≤ M) (j : Fin d) :
    ∫ ω, ∫ s in B, G ω * (Z j).toFun ω s ∂volume ∂P
      = ∫ s in B, k j s * ∫ ω, G ω * deriv F (L ω) ∂P := by
  have hB0 : B ⊆ Set.Icc 0 T := hBT.trans fun s hs => ⟨hp.trans hs.1.le, hs.2⟩
  set h : ℝ → ℝ := B.indicator fun _ => 1 with hh
  have hhv : ∀ s ∉ Set.Icc 0 T, h s = 0 := fun s hs =>
    Set.indicator_of_notMem (fun h' => hs (hB0 h')) _
  have hhz : ∀ s ≤ p, h s = 0 := fun s hs =>
    Set.indicator_of_notMem (fun h' => absurd (hBT h').1 (not_lt.mpr hs)) _
  set H : HorizonIntegrand P ℱ T := HorizonIntegrand.ofKernel P ℱ
    (measurable_const.indicator hB) hhv ((memLp_const (1 : ℝ)).indicator hB) with hHdef
  have h1 := integral_mul_integral_mul_jointIntegral hcoord hℱN 𝒲 Z U hp hpT j H
    (fun ω s hs => hhz s hs) hG hGb hY₀ hY₀2
  have h2 := integral_mul_integral_mul_comp hcoord 𝒲 hI hp hpT hℓ hℓ2 hL hF j H
    (fun _ _ => rfl) hhz hG hGb
  have h3 : ∀ f : ℝ → ℝ, ∫ s in Set.Icc 0 T, h s * f s = ∫ s in B, f s := fun f => by
    have e : (fun s => h s * f s) = B.indicator f := by
      funext s
      by_cases hs : s ∈ B <;> simp [hh, hs]
    rw [e, integral_indicator hB, Measure.restrict_restrict hB, Set.inter_eq_left.mpr hB0]
  rw [h3] at h2
  rw [integral_mul_const, ← h2]
  refine Eq.trans ?_ (h1.symm.trans (integral_congr_ae ?_))
  · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only
    rw [integral_const_mul, integral_const_mul]
    congr 1
    exact (h3 fun s => (Z j).toFun ω s).symm
  · filter_upwards [hrep] with ω hω
    rw [← hω]

/-- **The Brownian integrand of `F(L)` at almost every time after `p`**:
`𝔼[G Z^j_t] = k_j(t) 𝔼[G F'(L)]`. -/
theorem ae_integral_mul_brownianIntegrand_eq (𝒲 : CrossWitness D ℱ)
    (hI : ∀ j ω s, (I j).toFun ω s = k j s) (hp : 0 ≤ p)
    (hℓ : AEStronglyMeasurable[𝒲.brownianLarger p] ℓ P) (hℓ2 : MemLp ℓ 2 P)
    (hL : L =ᵐ[P] fun ω => ℓ ω + vectorIntegral D.W hcoord I ω) (hF : LipschitzWith K F)
    (hY₀ : AEStronglyMeasurable[ℱ p] Y₀ P) (hY₀2 : MemLp Y₀ 2 P)
    (hrep : (fun ω => F (L ω)) =ᵐ[P] fun ω => Y₀ ω + jointIntegral hcoord hℱN Z U ω)
    {G : Ω → ℝ} (hG : Measurable[ℱ p] G) {M : ℝ} (hGb : ∀ ω, |G ω| ≤ M) (j : Fin d) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioc p T)),
      ∫ ω, G ω * (Z j).toFun ω t ∂P = k j t * ∫ ω, G ω * deriv F (L ω) ∂P := by
  rcases lt_or_ge p T with hpT | hpT
  swap
  · rw [Set.Ioc_eq_empty (not_lt.mpr hpT), Measure.restrict_empty]
    simp
  have hsub : Set.Ioc p T ⊆ Set.Icc 0 T := fun s hs => ⟨hp.trans hs.1.le, hs.2⟩
  have hG' : Measurable G := hG.mono (ℱ.le p) le_rfl
  have hZ2 : MemLp (fun q : Ω × ℝ => (Z j).toFun q.1 q.2) 2
      (P.prod (volume.restrict (Set.Icc 0 T))) :=
    LevyStochCalc.Ito.SecondMoment.memLp_two_prod (Z j).measurable_uncurry ((Z j).sq_int_global T
      (hp.trans_lt hpT))
  have hi : Integrable (fun q : Ω × ℝ => G q.1 * (Z j).toFun q.1 q.2)
      (P.prod (volume.restrict (Set.Ioc p T))) :=
    ((hZ2.integrable one_le_two).mono_measure
      (Measure.prod_mono le_rfl (Measure.restrict_mono hsub le_rfl))).bdd_mul (c := M)
      (hG'.comp measurable_fst).aestronglyMeasurable (ae_of_all _ fun q => hGb q.1)
  have hk : Integrable (fun t => k j t * ∫ ω, G ω * deriv F (L ω) ∂P)
      (volume.restrict (Set.Ioc p T)) :=
    ((((I j).memLp_kernel (hI j)).integrable one_le_two).mono_measure
      (Measure.restrict_mono hsub le_rfl)).mul_const _
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hi.integral_prod_right hk
    fun s hs _ => ?_
  have hsi : Integrable (fun q : Ω × ℝ => G q.1 * (Z j).toFun q.1 q.2)
      (P.prod (volume.restrict (s ∩ Set.Ioc p T))) :=
    hi.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono Set.inter_subset_right le_rfl))
  rw [Measure.restrict_restrict hs, ← integral_integral_swap hsi]
  exact integral_mul_brownianIntegrand_eq hcoord hℱN 𝒲 hI hp hpT hℓ hℓ2 hL hF hY₀ hY₀2 hrep
    (hs.inter measurableSet_Ioc) Set.inter_subset_right hG hGb j

end LevyStochCalc.Driver.LevyDriver
