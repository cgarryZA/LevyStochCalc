/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Brownian.DeterministicTrig
import LevyStochCalc.Brownian.HorizonFiltrationChange
import LevyStochCalc.Brownian.PRPMultidimRange
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# The Itô integral of a deterministic kernel is conditionally Gaussian

Let `W` be a `d`-dimensional Brownian motion, each coordinate of which is a Brownian motion for a
filtration `ℱ`, and let `S = ∑_k ∫_0^T h_k dW^k` for deterministic square-integrable kernels
`h_k` vanishing up to time `p`. For every `A ∈ ℱ_p`,

`𝔼[1_A e^{iS}] = P(A) exp(−½ ∑_k ∫_0^T h_k(s)² ds)`,

so that `S` is centred Gaussian and independent of `ℱ_p`.

## Main statements

* `setIntegral_character_of_continuous` — kernels continuous and bounded after time `p`.
* `setIntegral_character_vectorIntegral` — square-integrable kernels.
-/

open MeasureTheory ProbabilityTheory Filter Complex
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace LevyStochCalc.Brownian.Ito

open Multidim.MultidimBrownianMotion

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  (W : Multidim.MultidimBrownianMotion P d) {ℱ : Filtration ℝ mΩ}
  (hcoord : ∀ k : Fin d, IsBrownianFiltration (W.W k) ℱ) {T p : ℝ}

/-- The character of the Itô integral of kernels continuous and bounded after time `p`. -/
theorem setIntegral_character_of_continuous (hp : 0 ≤ p) (hpT : p < T)
    (G : ∀ _ : Fin d, HorizonIntegrand P ℱ T) (g : Fin d → ℝ →ᵇ ℝ)
    (hG : ∀ k ω s, (G k).toFun ω s = (Set.Ioc p T).indicator (g k) s) {A : Set Ω}
    (hA : MeasurableSet[ℱ p] A) :
    ∫ ω in A, cexp ((vectorIntegral W hcoord G ω : ℂ) * I) ∂P
      = P.real A * cexp (((-(1 / 2 * ∑ k, ∫ s in Set.Ioc p T, g k s ^ 2) : ℝ) : ℂ)) := by
  have hT : 0 < T := hp.trans_lt hpT
  have hle : ∀ t, ℱ t ≤ augFiltration ℱ P t := le_augFiltration ℱ P
  set h : Fin d → ℝ → ℝ := fun k => (Set.Ioc p T).indicator (g k) with hh
  set C : ℝ := ∑ k, ‖g k‖ with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun k _ => norm_nonneg _
  have hhb : ∀ k s, |h k s| ≤ C := fun k s => by
    refine (norm_indicator_le_norm_self (g k) s).trans (((g k).norm_coe_le_norm s).trans ?_)
    exact Finset.single_le_sum (f := fun k => ‖g k‖) (fun k _ => norm_nonneg _) (Finset.mem_univ k)
  have hhz : ∀ k, ∀ s ≤ p, h k s = 0 := fun k s hs =>
    Set.indicator_of_notMem (fun h => absurd h.1 (not_lt.mpr hs)) _
  have hGh : ∀ k, (G k).toFun = fun _ s => h k s := fun k =>
    funext fun ω => funext fun s => hG k ω s
  have hHm : ∀ (_ : Fin 1) k, Measurable (Function.uncurry fun (_ : Ω) s => h k s) :=
    fun _ k => by rw [← hGh k]; exact (G k).measurable_uncurry
  have hHp : ∀ (_ : Fin 1) k, Probability.ProgressivelyMeasurable (augFiltration ℱ P)
      fun (_ : Ω) s => h k s := fun _ k => by
    rw [← hGh k]; exact ((G k).ofLE hle).progressive
  obtain ⟨X, hX⟩ := exists_isVectorItoVersion_aug W ℱ hcoord
    (fun (_ : Fin 1) k _ s => h k s) hHm hC0 (fun _ k _ s => hhb k s) hHp
    (fun _ k => lintegral_sq_lt_top_of_bounded (P := P) fun _ s => hhb k s)
    (X₀ := fun _ _ => 0) (fun _ => measurable_const) (fun _ _ _ => 0)
    (fun _ => measurable_const) (fun _ => progressivelyMeasurable_const _ 0) le_rfl
    (fun _ _ _ => by simp)
  -- the version at time `T` is the integral
  have hXT : ∀ᵐ ω ∂P, X T ω 0 = vectorIntegral W hcoord G ω := by
    have h1 : ∀ᵐ ω ∂P, ∀ k, ((G k).ofLE hle).integral (W.W k)
        (isBrownianFiltration_augFiltration (hcoord k)) ω
          = (G k).integral (W.W k) (hcoord k) ω := ae_all_iff.mpr fun k =>
      HorizonIntegrand.integral_ofLE (W.W k) (hcoord k) _ hle (G k)
    filter_upwards [hX.ae_eq T hT.le, h1] with ω e1 e2
    rw [e1, vectorItoProcess, vectorItoMartingale, vectorIntegral]
    simp only [integral_zero, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← e2 k, coordItoIntegral, HorizonIntegrand.integral]
    congr 1
    simp only [HorizonIntegrand.ofLE_toFun, hGh k]
  -- the trigonometric means
  set q : ℝ → ℝ := fun s => ∑ k, g k s ^ 2 with hq
  have hqc : Continuous q := continuous_finsetSum _ fun k _ => (g k).continuous.pow 2
  have hev : Continuous fun z : Fin 1 → ℝ => z 0 := continuous_apply 0
  have hA' := hle p A hA
  have key : ∀ f f' : ℝ → ℝ, (∀ x, HasDerivAt f (f' x) x) → (∀ x, HasDerivAt f' (-f x) x) →
      (∀ x, |f x| ≤ 1) → (∀ x, |f' x| ≤ 1) →
      ∫ ω in A, f (X T ω 0) ∂P
        = P.real A * f 0 * Real.exp (-(1 / 2 * ∫ s in Set.Ioc p T, q s)) := by
    intro f f' hf hf' hfb hfb'
    have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
    have hφm : Measurable fun t => ∫ ω in A, f (X t ω 0) ∂P := by
      have h1 : StronglyMeasurable (Function.uncurry fun (t : ℝ) (ω : Ω) => f (X t ω 0)) :=
        ((hX.measurable_uncurry_comp (hfc.comp hev).measurable).comp
          measurable_swap).stronglyMeasurable
      exact h1.integral_prod_right.measurable
    have hφb : ∀ t, |∫ ω in A, f (X t ω 0) ∂P| ≤ 1 := fun t => by
      refine (norm_setIntegral_le_of_norm_le_const (f := fun ω => f (X t ω 0)) (C := 1)
        (measure_lt_top P A) fun ω _ => hfb (X t ω 0)).trans ?_
      rw [one_mul]
      exact measureReal_le_one
    refine eq_mul_exp_of_integral_equation (p := p) (T := T) (M := 1) hqc hφm hφb
      (fun t ht => ?_) T ⟨hpT.le, le_rfl⟩
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · -- at time `p` the integral vanishes
      have h0 : ∀ᵐ ω ∂P, X p ω 0 = 0 := by
        have hz : ∀ᵐ ω ∂P, ∀ k, coordItoIntegral W (augFiltration ℱ P)
            (fun k => isBrownianFiltration_augFiltration (hcoord k))
            (fun (_ : Fin 1) k _ s => h k s) hHm hHp
            (fun _ k => lintegral_sq_lt_top_of_bounded (P := P) fun _ s => hhb k s)
            0 k p ω = 0 := ae_all_iff.mpr fun k => by
          have h2 := stochasticIntegralBrownian_lintegral_sq (W.W k) (augFiltration ℱ P)
            (isBrownianFiltration_augFiltration (hcoord k)) (fun _ s => h k s) (hHm 0 k) (hHp 0 k)
            (lintegral_sq_lt_top_of_bounded (P := P) fun _ s => hhb k s) hp
          have hzero : ∫⁻ _ : Ω, ∫⁻ s in Set.Icc (0 : ℝ) p, (‖h k s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P
              = 0 := by
            refine (lintegral_congr fun ω => ?_).trans lintegral_zero
            refine (setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_).trans lintegral_zero
            simp [hhz k s hs.2]
          rw [hzero] at h2
          have hae := (stochasticIntegralBrownian_memLp (W.W k) (augFiltration ℱ P)
            (isBrownianFiltration_augFiltration (hcoord k)) (fun _ s => h k s) (hHm 0 k) (hHp 0 k)
            (lintegral_sq_lt_top_of_bounded (P := P) fun _ s => hhb k s) p).1.aemeasurable
          filter_upwards [(lintegral_eq_zero_iff'
            (hae.nnnorm.coe_nnreal_ennreal.pow_const 2)).mp h2] with ω hω
          have h3 : stochasticIntegralBrownian (W.W k) (augFiltration ℱ P)
              (isBrownianFiltration_augFiltration (hcoord k)) (fun _ s => h k s) (hHm 0 k)
              (hHp 0 k) (lintegral_sq_lt_top_of_bounded (P := P) fun _ s => hhb k s) p ω = 0 := by
            simpa using hω
          exact h3
        filter_upwards [hX.ae_eq p hp, hz] with ω h1 h2
        rw [h1, vectorItoProcess, vectorItoMartingale, Finset.sum_eq_zero fun k _ => h2 k]
        simp
      rw [setIntegral_congr_ae (g := fun _ => f 0) (ℱ.le _ A hA) (h0.mono fun ω hω _ => by rw [hω]),
        setIntegral_const, smul_eq_mul]
      simp
    · rw [hX.setIntegral_trig_eq hf hf' hfb hfb' hhb hp hhz hA' hlt]
      congr 2
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      have : ∀ k, h k s = g k s := fun k =>
        Set.indicator_of_mem (s := Set.Ioc p T) ⟨hs.1, hs.2.trans ht.2⟩ _
      simp only [this, hq]
  have hcos := key Real.cos (fun x => -Real.sin x) Real.hasDerivAt_cos
    (fun x => (Real.hasDerivAt_sin x).neg) Real.abs_cos_le_one
    fun x => by rw [abs_neg]; exact Real.abs_sin_le_one x
  have hsin := key Real.sin Real.cos Real.hasDerivAt_sin Real.hasDerivAt_cos Real.abs_sin_le_one
    Real.abs_cos_le_one
  rw [Real.cos_zero, mul_one] at hcos
  rw [Real.sin_zero, mul_zero, zero_mul] at hsin
  have hqs : ∫ s in Set.Ioc p T, q s = ∑ k, ∫ s in Set.Ioc p T, g k s ^ 2 :=
    integral_finsetSum _ fun k _ => ((g k).continuous.pow 2).integrableOn_Ioc
  have hXm : Measurable fun ω => X T ω 0 := hX.measurable_coord T 0
  have hi : ∀ {f : ℝ → ℝ}, Continuous f → (∀ x, |f x| ≤ 1) →
      Integrable (fun ω => ((f (X T ω 0) : ℝ) : ℂ)) (P.restrict A) := fun hf hb =>
    (Integrable.of_bound (hf.measurable.comp hXm).aestronglyMeasurable 1
      (ae_of_all _ fun ω => hb _)).ofReal
  calc ∫ ω in A, cexp ((vectorIntegral W hcoord G ω : ℂ) * I) ∂P
      = ∫ ω in A, (((Real.cos (X T ω 0) : ℝ) : ℂ) + ((Real.sin (X T ω 0) : ℝ) : ℂ) * I) ∂P := by
        refine integral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [hXT] with ω hω
        rw [← hω, Complex.exp_mul_I, ofReal_cos, ofReal_sin]
    _ = P.real A * cexp (((-(1 / 2 * ∑ k, ∫ s in Set.Ioc p T, g k s ^ 2) : ℝ) : ℂ)) := by
        rw [integral_add (hi Real.continuous_cos Real.abs_cos_le_one)
          ((hi Real.continuous_sin Real.abs_sin_le_one).mul_const I), integral_mul_const,
          integral_complex_ofReal, integral_complex_ofReal, hcos, hsin, hqs, ofReal_zero, zero_mul,
          add_zero, ofReal_mul, ofReal_exp]

/-- Convergence in `L²` implies convergence of the characters over a set. -/
theorem tendsto_setIntegral_character {S : Ω → ℝ} {Sn : ℕ → Ω → ℝ} (hS : MemLp S 2 P)
    (hSn : ∀ n, MemLp (Sn n) 2 P)
    (hlim : Tendsto (fun n => eLpNorm (fun ω => Sn n ω - S ω) 2 P) atTop (𝓝 0)) (A : Set Ω) :
    Tendsto (fun n => ∫ ω in A, cexp ((Sn n ω : ℂ) * I) ∂P) atTop
      (𝓝 (∫ ω in A, cexp ((S ω : ℂ) * I) ∂P)) := by
  have hm : ∀ {f : Ω → ℝ}, AEStronglyMeasurable f P →
      AEStronglyMeasurable (fun ω => cexp ((f ω : ℂ) * I)) P := fun hf =>
    (by fun_prop : Continuous fun x : ℝ => cexp ((x : ℂ) * I)).comp_aestronglyMeasurable hf
  have hi : ∀ {f : Ω → ℝ}, AEStronglyMeasurable f P →
      Integrable (fun ω => cexp ((f ω : ℂ) * I)) P := fun hf =>
    Integrable.of_bound (hm hf) 1 (ae_of_all _ fun ω => (norm_exp_ofReal_mul_I _).le)
  refine tendsto_setIntegral_of_L1' _ (hi hS.1).1 (Eventually.of_forall fun n => hi (hSn n).1)
    ?_ A
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => zero_le)
    fun n => ?_
  refine le_trans ?_ (eLpNorm_le_eLpNorm_of_exponent_le (p := 1) one_le_two
    ((hSn n).1.sub hS.1))
  refine eLpNorm_mono fun ω => ?_
  have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := Sn n ω - S ω)
  have h2 : cexp ((Sn n ω : ℂ) * I) - cexp ((S ω : ℂ) * I)
      = cexp ((S ω : ℂ) * I) * (cexp (I * ((Sn n ω - S ω : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [Pi.sub_apply, h2, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  exact h1

/-- **The Itô integral of deterministic square-integrable kernels vanishing up to time `p`** is
centred Gaussian and independent of `ℱ_p`: its characters over the sets of `ℱ_p`. -/
theorem setIntegral_character_vectorIntegral (hp : 0 ≤ p) (hpT : p < T)
    (G : ∀ _ : Fin d, HorizonIntegrand P ℱ T) {h : Fin d → ℝ → ℝ}
    (hG : ∀ k ω s, (G k).toFun ω s = h k s) (hz : ∀ k, ∀ s ≤ p, h k s = 0) {A : Set Ω}
    (hA : MeasurableSet[ℱ p] A) :
    ∫ ω in A, cexp ((vectorIntegral W hcoord G ω : ℂ) * I) ∂P
      = P.real A * cexp (((-(1 / 2 * ∑ k, ∫ s in Set.Icc 0 T, h k s ^ 2) : ℝ) : ℂ)) := by
  have hT : 0 < T := hp.trans_lt hpT
  set μ : Measure ℝ := volume.restrict (Set.Icc 0 T) with hμ
  have hsub : Set.Ioc p T ⊆ Set.Icc 0 T := fun s hs => ⟨hp.trans hs.1.le, hs.2⟩
  have hh2 : ∀ k, MemLp (h k) 2 μ := fun k => (G k).memLp_kernel (hG k)
  have happ : ∀ (n : ℕ) (k : Fin d), ∃ g : ℝ →ᵇ ℝ,
      eLpNorm (h k - (g : ℝ → ℝ)) 2 μ ≤ ((n : ℝ≥0∞) + 1)⁻¹ ∧ MemLp g 2 μ := fun n k =>
    (hh2 k).exists_boundedContinuous_eLpNorm_sub_le (by norm_num)
      (ENNReal.inv_ne_zero.mpr (by finiteness))
  choose g hg hg2 using happ
  set gi : ℕ → Fin d → ℝ → ℝ := fun n k => (Set.Ioc p T).indicator (g n k) with hgi
  have hgi2 : ∀ n k, MemLp (gi n k) 2 μ := fun n k => (hg2 n k).indicator measurableSet_Ioc
  set Gn : ℕ → ∀ _ : Fin d, HorizonIntegrand P ℱ T := fun n k =>
    HorizonIntegrand.ofKernel P ℱ ((g n k).continuous.measurable.indicator measurableSet_Ioc)
      (fun s hs => Set.indicator_of_notMem (fun h => hs (hsub h)) _) (hgi2 n k) with hGn
  have hle : ∀ n k, eLpNorm (gi n k - h k) 2 μ ≤ ((n : ℝ≥0∞) + 1)⁻¹ := fun n k => by
    refine (eLpNorm_mono fun s => ?_).trans (hg n k)
    rw [Pi.sub_apply, Pi.sub_apply, norm_sub_rev]
    by_cases hs : s ∈ Set.Ioc p T
    · simp only [hgi, Set.indicator_of_mem hs, le_refl]
    · have h0 : h k s = 0 := by
        by_cases hsp : s ≤ p
        · exact hz k s hsp
        · exact (G k).kernel_vanishing (hG k) s fun h' => hs ⟨not_le.mp hsp, h'.2⟩
      simp only [hgi, Set.indicator_of_notMem hs, h0, sub_zero, norm_zero, norm_nonneg]
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_add_atTop_iff_nat 1).mpr ENNReal.tendsto_inv_nat_nhds_zero
    simpa using this
  have hk : ∀ k, Tendsto (fun n => eLpNorm (gi n k - h k) 2 μ) atTop (𝓝 0) := fun k =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv (fun _ => zero_le)
      fun n => hle n k
  -- convergence of the integrals
  have hIk : ∀ k, Tendsto (fun n => eLpNorm (fun ω => (Gn n k).integral (W.W k) (hcoord k) ω
      - (G k).integral (W.W k) (hcoord k) ω) 2 P) atTop (𝓝 0) := fun k => by
    refine (hk k).congr fun n => ?_
    have h1 := HorizonIntegrand.lintegral_sq_integral_sub (W.W k) (hcoord k) hT (Gn n k) (G k)
    have h2 : energy P T (fun ω s => (Gn n k).toFun ω s - (G k).toFun ω s)
        = eLpNorm (gi n k - h k) 2 μ ^ 2 := by
      rw [← energy_deterministic (P := P)]
      congr 1
      funext ω s
      rw [hG k ω s]
      rfl
    rw [h2, ← eLpNorm_sq_eq_lintegral P (fun ω => (Gn n k).integral (W.W k) (hcoord k) ω
      - (G k).integral (W.W k) (hcoord k) ω)] at h1
    exact ((ENNReal.pow_right_strictMono two_ne_zero).injective h1).symm
  have hIlim : Tendsto (fun n => eLpNorm (fun ω => vectorIntegral W hcoord (Gn n) ω
      - vectorIntegral W hcoord G ω) 2 P) atTop (𝓝 0) := by
    have hs : Tendsto (fun n => ∑ k, eLpNorm (fun ω => (Gn n k).integral (W.W k) (hcoord k) ω
        - (G k).integral (W.W k) (hcoord k) ω) 2 P) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun k _ => hIk k
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => zero_le)
      fun n => ?_
    have e : (fun ω => vectorIntegral W hcoord (Gn n) ω - vectorIntegral W hcoord G ω)
        = ∑ k, fun ω => (Gn n k).integral (W.W k) (hcoord k) ω
            - (G k).integral (W.W k) (hcoord k) ω := by
      funext ω
      simp only [vectorIntegral, Finset.sum_apply, Finset.sum_sub_distrib]
    simp only [e]
    exact eLpNorm_sum_le (fun k _ => ((HorizonIntegrand.memLp (W.W k) (hcoord k) (Gn n k)).sub
      (HorizonIntegrand.memLp (W.W k) (hcoord k) (G k))).1) one_le_two
  have hL := tendsto_setIntegral_character (memLp_vectorIntegral W hcoord G)
    (fun n => memLp_vectorIntegral W hcoord (Gn n)) hIlim A
  -- convergence of the variances
  have hsq : ∀ {f : ℝ → ℝ}, MemLp f 2 μ → ∫ s, f s ^ 2 ∂μ = (∫⁻ s, (‖f s‖₊ : ℝ≥0∞) ^ 2 ∂μ).toReal :=
    fun {f} hf => by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
        (hf.1.pow 2)]
      congr 1
      refine lintegral_congr fun s => ?_
      rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm]
      rfl
  have hV : Tendsto (fun n => ∑ k, ∫ s in Set.Ioc p T, g n k s ^ 2) atTop
      (𝓝 (∑ k, ∫ s in Set.Icc 0 T, h k s ^ 2)) := by
    refine tendsto_finsetSum _ fun k _ => ?_
    have h1 := tendsto_lintegral_nnnorm_sq_of_eLpNorm (fun n => (hgi2 n k).1) (hh2 k).1
      (hh2 k).2.ne (hk k)
    have hfin : ∫⁻ s, (‖h k s‖₊ : ℝ≥0∞) ^ 2 ∂μ ≠ ⊤ := by
      rw [← eLpNorm_sq_eq_lintegral]; exact ENNReal.pow_ne_top (hh2 k).2.ne
    have h2 := (ENNReal.tendsto_toReal hfin).comp h1
    rw [← hsq (hh2 k)] at h2
    refine h2.congr fun n => ?_
    rw [Function.comp_apply, ← hsq (hgi2 n k)]
    have e : (fun s => gi n k s ^ 2) = (Set.Ioc p T).indicator fun s => g n k s ^ 2 := by
      funext s
      by_cases hs : s ∈ Set.Ioc p T
      · simp only [hgi, Set.indicator_of_mem hs]
      · simp only [hgi, Set.indicator_of_notMem hs]; norm_num
    rw [e, integral_indicator measurableSet_Ioc, hμ, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr hsub]
  have hR := ((Complex.continuous_exp.comp Complex.continuous_ofReal).tendsto _).comp
    ((hV.const_mul (1 / 2)).neg)
  refine tendsto_nhds_unique hL ((hR.const_mul (P.real A : ℂ)).congr fun n => ?_)
  exact (setIntegral_character_of_continuous W hcoord hp hpT (Gn n) (g n) (fun k ω s => rfl)
    hA).symm

end LevyStochCalc.Brownian.Ito
