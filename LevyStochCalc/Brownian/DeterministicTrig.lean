/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Analysis.GronwallIntegral
import LevyStochCalc.Brownian.DeterministicIntegrand
import LevyStochCalc.Brownian.ItoTrigIncrement
import LevyStochCalc.Brownian.VectorItoFormula
import LevyStochCalc.Brownian.VectorItoVersionExists

/-!
# Trigonometric means of the Itô integral of a deterministic kernel

Let `X_t = ∑_k ∫_0^t h_k dW^k` for bounded deterministic kernels `h_k` vanishing up to time `p`,
and let `g` be a function with `g'' = -g`, for instance the cosine or the sine. By Itô's formula
the mean of `g(X_t)` over a set `A` known at time `p` solves the linear integral equation

`φ(t) = P(A) g(0) − ½ ∫_p^t |h(s)|² φ(s) ds`,

whose solution, when `|h|²` is continuous after `p`, is
`P(A) g(0) exp(−½ ∫_p^t |h(s)|² ds)`.

## Main statements

* `IsVectorItoVersion.setIntegral_trig_eq` — the integral equation.
* `eq_mul_exp_of_integral_equation` — its solution.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace LevyStochCalc.Brownian.Ito

universe u

/-- A bounded solution of `φ(t) = c − ½ ∫_p^t q φ` with `q` continuous and bounded is
`c exp(−½ ∫_p^t q)`. -/
theorem eq_mul_exp_of_integral_equation {p T c M : ℝ} {q φ : ℝ → ℝ} (hq : Continuous q)
    (hφm : Measurable φ) (hφb : ∀ t, |φ t| ≤ M)
    (h : ∀ t ∈ Set.Icc p T, φ t = c - 1 / 2 * ∫ s in Set.Ioc p t, q s * φ s) :
    ∀ t ∈ Set.Icc p T, φ t = c * Real.exp (-(1 / 2 * ∫ s in Set.Ioc p t, q s)) := by
  set ψ : ℝ → ℝ := fun t => c * Real.exp (-(1 / 2 * ∫ s in p..t, q s)) with hψ
  have hψd : ∀ t, HasDerivAt ψ (-(1 / 2 * (q t * ψ t))) t := fun t => by
    have h1 : HasDerivAt (fun t => ∫ s in p..t, q s) (q t) t :=
      intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable _ _)
        (hq.stronglyMeasurableAtFilter _ _) hq.continuousAt
    have h2 : HasDerivAt (fun t => -(1 / 2 * ∫ s in p..t, q s)) (-(1 / 2 * q t)) t :=
      (h1.const_mul (1 / 2)).neg
    refine (h2.exp.const_mul c).congr_deriv ?_
    simp only [hψ]
    ring
  have hψc : Continuous ψ := continuous_iff_continuousAt.mpr fun t => (hψd t).continuousAt
  have hψe : ∀ t ∈ Set.Icc p T, ψ t = c - 1 / 2 * ∫ s in Set.Ioc p t, q s * ψ s := by
    intro t ht
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hψd s)
      ((((hq.mul hψc).const_mul (1 / 2)).neg).intervalIntegrable p t)
    have h2 : ψ p = c := by simp [hψ]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le ht.1, h2] at h1
    linarith
  obtain ⟨Q, hQ⟩ := isCompact_Icc.exists_bound_of_continuousOn (hq.continuousOn (s := Set.Icc p T))
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (hψc.continuousOn (s := Set.Icc p T))
  have hφi : ∀ t, IntegrableOn φ (Set.Ioc p t) := fun t =>
    Measure.integrableOn_of_bounded (M := M) (measure_Ioc_lt_top.ne) hφm.aestronglyMeasurable
      (ae_of_all _ hφb)
  have hDi : ∀ t, IntegrableOn (fun s => |φ s - ψ s|) (Set.Ioc p t) := fun t =>
    ((hφi t).sub (hψc.integrableOn_Ioc)).abs
  have hzero := Analysis.eq_zero_of_le_mul_setIntegral (a := p) (b := T) (c := 1 / 2 * |Q|)
    (B := M + R) (f := fun t => |φ t - ψ t|) (by positivity)
    ((hφm.sub hψc.measurable).abs.aestronglyMeasurable) (fun t => abs_nonneg _)
    (fun t ht => (abs_sub _ _).trans (add_le_add (hφb t) (hR t ht))) fun t ht => by
      have hqi : ∀ {f : ℝ → ℝ}, IntegrableOn f (Set.Ioc p t) →
          IntegrableOn (fun s => q s * f s) (Set.Ioc p t) := fun hf => by
        refine hf.bdd_mul (c := Q) hq.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact hQ s ⟨hs.1.le, hs.2.trans ht.2⟩
      rw [h t ht, hψe t ht, show c - 1 / 2 * (∫ s in Set.Ioc p t, q s * φ s)
          - (c - 1 / 2 * ∫ s in Set.Ioc p t, q s * ψ s)
        = -(1 / 2 * ((∫ s in Set.Ioc p t, q s * φ s) - ∫ s in Set.Ioc p t, q s * ψ s)) by ring,
        ← integral_sub (hqi (hφi t)) (hqi hψc.integrableOn_Ioc), abs_neg, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [← integral_const_mul]
      refine abs_integral_le_integral_abs.trans (setIntegral_mono_on ?_ ?_ measurableSet_Ioc ?_)
      · exact ((hqi (hφi t)).sub (hqi hψc.integrableOn_Ioc)).abs
      · exact (hDi t).const_mul _
      · intro s hs
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_right ((hQ s ⟨hs.1.le, hs.2.trans ht.2⟩).trans (le_abs_self Q))
          (abs_nonneg _)
  intro t ht
  have := hzero t ht
  rw [abs_eq_zero, sub_eq_zero] at this
  rw [this, ← intervalIntegral.integral_of_le ht.1]

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {W : Multidim.MultidimBrownianMotion P d} {ℱ : Filtration ℝ mΩ}
  {hcoord : ∀ k : Fin d, IsBrownianFiltration (W.W k) ℱ} {h : Fin d → ℝ → ℝ}
  {hHm : ∀ (_ : Fin 1) k, Measurable (Function.uncurry fun (_ : Ω) s => h k s)}
  {hHp : ∀ (_ : Fin 1) k, Probability.ProgressivelyMeasurable ℱ fun (_ : Ω) s => h k s}
  {hHs : ∀ (_ : Fin 1) (k : Fin d) (T : ℝ), 0 < T → ∫⁻ _ : Ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
    (‖h k s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤}
  {X : ℝ → Ω → Fin 1 → ℝ} {g g' : ℝ → ℝ}

/-- **The mean of `g(X_t)` over a set known at time `p`**, for `g'' = −g` and bounded kernels
vanishing up to time `p`. -/
theorem IsVectorItoVersion.setIntegral_trig_eq
    (hX : IsVectorItoVersion W ℱ hcoord (fun (_ : Fin 1) k _ s => h k s) hHm hHp hHs
      (fun _ _ => 0) (fun _ _ _ => 0) X)
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : ∀ x, HasDerivAt g' (-g x) x) (hgb : ∀ x, |g x| ≤ 1)
    (hgb' : ∀ x, |g' x| ≤ 1) {C : ℝ} (hC : ∀ k s, |h k s| ≤ C) {p : ℝ} (hp0 : 0 ≤ p)
    (hpz : ∀ k, ∀ s ≤ p, h k s = 0) {A : Set Ω} (hA : MeasurableSet[ℱ p] A) {t : ℝ} (hpt : p < t) :
    ∫ ω in A, g (X t ω 0) ∂P
      = P.real A * g 0
        - 1 / 2 * ∫ s in Set.Ioc p t, (∑ k, h k s ^ 2) * ∫ ω in A, g (X s ω 0) ∂P := by
  have ht : 0 < t := hp0.trans_lt hpt
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have hgc' : Continuous g' := continuous_iff_continuousAt.mpr fun x => (hg' x).continuousAt
  have hhm : ∀ k, Measurable (h k) := fun k => by
    obtain ⟨ω⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
    exact (hHm 0 k).comp (measurable_prodMk_left (x := ω))
  set π : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0 with hπ
  have hπn : ‖π‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact norm_le_pi_norm x 0
  set f' : (Fin 1 → ℝ) → (Fin 1 → ℝ) →L[ℝ] ℝ := fun z => g' (z 0) • π with hf'
  set f'' : (Fin 1 → ℝ) → (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) →L[ℝ] ℝ := fun z =>
    ((-g (z 0)) • π).smulRight π with hf''
  have hd1 : ∀ z : Fin 1 → ℝ, HasFDerivAt (fun z : Fin 1 → ℝ => g (z 0)) (f' z) z := fun z =>
    (hg (z 0)).comp_hasFDerivAt z π.hasFDerivAt
  have hd2 : ∀ z, HasFDerivAt f' (f'' z) z := fun z =>
    ((hg' (z 0)).comp_hasFDerivAt z π.hasFDerivAt).smul_const π
  have hc1 : ∀ z m, coordDeriv f' m z = g' (z 0) := fun z m => by
    have : m = 0 := Subsingleton.elim _ _
    subst this
    simp [coordDeriv, hf', hπ]
  have hc2 : ∀ z m n, coordDeriv₂ f'' m n z = -g (z 0) := fun z m n => by
    have h1 : m = 0 := Subsingleton.elim _ _
    have h2 : n = 0 := Subsingleton.elim _ _
    subst h1 h2
    simp [coordDeriv₂, hf'', hπ]
  have hn2 : ∀ r : ℝ, ‖(r • π).smulRight π‖ ≤ |r| := fun r => by
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (mul_le_one₀ hπn (norm_nonneg _) hπn)
  have hL2 : ∀ z w : Fin 1 → ℝ, ‖f'' z - f'' w‖ ≤ ‖z - w‖ := fun z w => by
    have e : f'' z - f'' w = ((-g (z 0) - -g (w 0)) • π).smulRight π := by
      ext x y
      simp [hf'']
      ring
    rw [e]
    refine (hn2 _).trans ?_
    have hlip : LipschitzWith 1 g := lipschitzWith_of_nnnorm_deriv_le
      (fun x => (hg x).differentiableAt) fun x => by
        rw [(hg x).deriv, ← NNReal.coe_le_coe]
        exact hgb' x
    have h1 := hlip.dist_le_mul (z 0) (w 0)
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h1
    rw [neg_sub_neg, abs_sub_comm]
    exact h1.trans (norm_le_pi_norm (z - w) 0)
  have hf''c : Continuous f'' :=
    (lipschitzWith_iff_norm_sub_le (C := 1).mpr fun z w => by
      rw [NNReal.coe_one, one_mul]; exact hL2 z w).continuous
  have hC' : ∀ k s, |h k s| ≤ max C 0 := fun k s => (hC k s).trans (le_max_left _ _)
  have hKb : ∀ k ω s, |g' (X s ω 0) * h k s| ≤ max C 0 := fun k ω s => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hgb' _)).trans (hC' k s)
  have hev : Continuous fun z : Fin 1 → ℝ => z 0 := continuous_apply 0
  have hKm : ∀ k, Measurable (Function.uncurry fun ω s => g' (X s ω 0) * h k s) := fun k =>
    (hX.measurable_uncurry_comp (hgc'.comp hev).measurable).mul (hHm 0 k)
  have hKp : ∀ k, Probability.ProgressivelyMeasurable ℱ fun ω s => g' (X s ω 0) * h k s :=
    fun k => (hX.progressivelyMeasurable_comp (hgc'.comp hev)).mul (hHp 0 k)
  have hKq := fun k => lintegral_sq_lt_top_of_bounded (P := P) (hKb k)
  have hb2 : ∀ (k : Fin d) (s : ℝ), |h k s + h k s| ≤ max C 0 + max C 0 := fun k s =>
    (abs_add_le _ _).trans (add_le_add (hC' k s) (hC' k s))
  have hito := hX.itoFormula (le_max_right C 0) (fun _ k _ s => hC' k s)
    (fun _ => measurable_const) (fun _ => measurable_const) (B := 0) le_rfl
    (fun _ _ _ => by simp) (fun _ _ k => (hHm 0 k).add (hHm 0 k))
    (fun _ _ k => (hHp 0 k).add (hHp 0 k))
    (fun _ _ k => lintegral_sq_lt_top_of_bounded (P := P) fun _ s => hb2 k s) hd1 hd2 (K₁ := 1)
    (fun z => by
      rw [hf', norm_smul]
      exact mul_le_one₀ (hgb' _) (norm_nonneg _) hπn)
    (K₂ := 1) zero_le_one (fun z => (hn2 _).trans (by rw [abs_neg]; exact hgb _)) hf''c
    (fun ε hε => ⟨ε, hε, fun z w hzw => (hL2 z w).trans hzw.le⟩)
    (fun m k => by simp only [hc1]; exact hKm k) (fun m k => by simp only [hc1]; exact hKp k)
    (fun m k => by simp only [hc1]; exact hKq k) ht
  simp only [hc1, hc2, mul_zero, integral_zero, Finset.sum_const_zero, zero_add,
    Fin.sum_univ_one] at hito
  have hX0 : X 0 =ᵐ[P] fun _ _ => 0 := by
    have hz : ∀ᵐ ω ∂P, ∀ k, coordItoIntegral W ℱ hcoord (fun (_ : Fin 1) k _ s => h k s) hHm hHp
        hHs 0 k 0 ω = 0 := ae_all_iff.mpr fun k =>
      stochasticIntegralBrownian_ae_zero_of_nonpos (W.W k) ℱ (hcoord k) _ _ _ _ le_rfl
    filter_upwards [hX.ae_eq 0 le_rfl, hz] with ω h1 h2
    funext m
    have : m = 0 := Subsingleton.elim _ _
    subst this
    rw [h1, vectorItoProcess, vectorItoMartingale, Finset.sum_eq_zero fun k _ => h2 k]
    simp
  have hAm := ℱ.le p A hA
  -- integrability of the terms
  have hgi : ∀ s, IntegrableOn (fun ω => g (X s ω 0)) A P := fun s =>
    (Integrable.of_bound ((hgc.comp hev).measurable.comp (hX.measurable s)).aestronglyMeasurable
      1 (ae_of_all _ fun ω => hgb _)).integrableOn
  have hSi : ∀ k ∈ Finset.univ, IntegrableOn (stochasticIntegralBrownian (W.W k) ℱ (hcoord k)
      (fun ω s => g' (X s ω 0) * h k s) (hKm k) (hKp k) (hKq k) t) A P := fun k _ =>
    ((stochasticIntegralBrownian_memLp (W.W k) ℱ (hcoord k) _ (hKm k) (hKp k) (hKq k)
      t).integrable one_le_two).integrableOn
  set q : ℝ → ℝ := fun s => ∑ k, h k s ^ 2 with hq
  have hqm : Measurable q := Finset.measurable_sum _ fun k _ => (hhm k).pow_const 2
  have hqb : ∀ s, |q s| ≤ d * (max C 0) ^ 2 := fun s => by
    rw [abs_of_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _)]
    refine (Finset.sum_le_sum fun k _ => ?_).trans (by simp : ∑ _ : Fin d, (max C 0) ^ 2 ≤ _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC' k s) 2
  have hqp : ∀ s ≤ p, q s = 0 := fun s hs => Finset.sum_eq_zero fun k _ => by
    rw [hpz k s hs]; norm_num
  have hjm : Measurable fun z : Ω × ℝ => -g (X z.2 z.1 0) * q z.2 :=
    (hX.measurable_uncurry_comp (hgc.comp hev).measurable).neg.mul (hqm.comp measurable_snd)
  have hji : Integrable (fun z : Ω × ℝ => -g (X z.2 z.1 0) * q z.2)
      ((P.restrict A).prod (volume.restrict (Set.Ioc 0 t))) := by
    refine Integrable.of_bound hjm.aestronglyMeasurable (1 * (d * (max C 0) ^ 2))
      (ae_of_all _ fun z => ?_)
    rw [norm_mul, norm_neg]
    exact mul_le_mul (hgb _) (hqb _) (norm_nonneg _) zero_le_one
  have hq' : ∀ ω, ∑ k, h k ω * h k ω = q ω := fun ω =>
    Finset.sum_congr rfl fun k _ => (sq _).symm
  simp only [hq'] at hito
  have hint := setIntegral_congr_ae (μ := P) hAm (hito.mono fun ω hω _ => hω)
  rw [integral_add (integrable_finsetSum _ hSi) (hji.integral_prod_left.const_mul _),
    integral_finsetSum _ hSi, Finset.sum_eq_zero fun k _ =>
      setIntegral_stochasticIntegralBrownian_eq_zero (W.W k) (hcoord k) (hKm k) (hKp k) (hKq k)
        hp0 hpt.le (fun ω s hs => by rw [hpz k s hs, mul_zero]) hA,
    zero_add, integral_const_mul, integral_integral_swap hji, integral_sub (hgi t) (hgi 0)] at hint
  have h0 : ∫ ω in A, g (X 0 ω 0) ∂P = P.real A * g 0 := by
    rw [setIntegral_congr_ae (g := fun _ => g 0) hAm (hX0.mono fun ω hω _ => by rw [hω]),
      setIntegral_const, smul_eq_mul]
  have h1 : ∫ s in Set.Ioc 0 t, ∫ ω in A, -g (X s ω 0) * q s ∂P
      = -∫ s in Set.Ioc p t, q s * ∫ ω in A, g (X s ω 0) ∂P := by
    rw [← integral_neg]
    have e : ∀ s, ∫ ω in A, -g (X s ω 0) * q s ∂P = -(q s * ∫ ω in A, g (X s ω 0) ∂P) := fun s => by
      rw [integral_mul_const, integral_neg]; ring
    simp only [e]
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Set.Ioc_subset_Ioc_left hp0) fun s hs => ?_)
    rw [hqp s (not_lt.mp fun hlt => hs.2 ⟨hlt, hs.1.2⟩), zero_mul, neg_zero]
  rw [h0, h1] at hint
  linarith

end LevyStochCalc.Brownian.Ito
