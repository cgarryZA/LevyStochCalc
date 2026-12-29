/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Poisson.DeterministicKernel
import LevyStochCalc.Poisson.FiniteActivity

/-!
# The add-one-point pairing

Let `N` be a Poisson random measure for the filtration `ℱ`, with intensity `ds ν` and `ν`
σ-finite, and let `L = ℓ + ∫_0^T ∫_E k dÑ` with `k` deterministic in `L²(ds ν)` and `ℓ` square
integrable and measurable at time `p`. For `F` Lipschitz, `G` bounded and measurable at time `p`,
and `C` a region after `p` of finite intensity,

`𝔼[G F(L) Ñ(C)] = 𝔼[G ∫_C (F(L + k) - F(L)) d(ds ν)]`.

For a simple kernel this is `IsPoissonFiltration.integral_mul_comp_simple_mul_compensated`; both
sides are continuous in the kernel for the `L²(ds ν)` distance.

## Main statements

* `IsPoissonFiltration.integral_mul_comp_mul_compensated` — the pairing over a region.
* `IsPoissonFiltration.integral_mul_comp_mul_compensated_of_isPoissonFiltration` — the same with
  the integral and the past variables taken over two filtrations.
* `IsPoissonFiltration.integral_mul_comp_mul_compensated_Ioc` — the pairing over `(p, q] × B`,
  with iterated integrals over the time and the marks.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace LevyStochCalc.Poisson

universe u v w

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {ℱ : Filtration ℝ mΩ} {T : ℝ}

/-- The increment of a Lipschitz function under a shift is bounded by the shift. -/
theorem abs_comp_add_sub_le {F : ℝ → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F) (x y : ℝ) :
    |F (x + y) - F x| ≤ K * |y| := by
  have h := hF.dist_le_mul (x + y) x
  rwa [Real.dist_eq, Real.dist_eq, add_sub_cancel_left] at h

omit [IsProbabilityMeasure P] in
/-- The add-one-point increment of a Lipschitz function is jointly almost everywhere strongly
measurable. -/
theorem aestronglyMeasurable_addOnePoint {F : ℝ → ℝ} (hF : Continuous F) {L : Ω → ℝ}
    (hL : AEStronglyMeasurable L P) {k : ℝ × E → ℝ} (hk : Measurable k) (μ : Measure (ℝ × E))
    [SFinite μ] :
    AEStronglyMeasurable (fun q : Ω × ℝ × E => F (L q.1 + k q.2) - F (L q.1)) (P.prod μ) := by
  have h1 : AEStronglyMeasurable (fun q : Ω × ℝ × E => L q.1) (P.prod μ) := hL.comp_fst
  have h2 : AEStronglyMeasurable (fun q : Ω × ℝ × E => k q.2) (P.prod μ) :=
    (hk.comp measurable_snd).aestronglyMeasurable
  exact (hF.comp_aestronglyMeasurable (h1.add h2)).sub (hF.comp_aestronglyMeasurable h1)

/-- A bounded weight times the add-one-point increment is integrable on the product when the
kernel is integrable. -/
theorem integrable_mul_addOnePoint {F : ℝ → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F) {L : Ω → ℝ}
    (hL : AEStronglyMeasurable L P) {k : ℝ × E → ℝ} (hk : Measurable k) {μ : Measure (ℝ × E)}
    [SFinite μ] (hkμ : Integrable k μ) {G : Ω → ℝ} (hG : Measurable G) {M : ℝ}
    (hGb : ∀ ω, |G ω| ≤ M) :
    Integrable (fun q : Ω × ℝ × E => G q.1 * (F (L q.1 + k q.2) - F (L q.1))) (P.prod μ) := by
  have hdom : Integrable (fun q : Ω × ℝ × E => M * (K * |k q.2|)) (P.prod μ) :=
    ((hkμ.abs.comp_snd P).const_mul (K : ℝ)).const_mul M
  refine hdom.mono' ((hG.comp measurable_fst).aestronglyMeasurable.mul
    (aestronglyMeasurable_addOnePoint hF.continuous hL hk μ)) (Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hGb _) (abs_comp_add_sub_le hF _ _) (abs_nonneg _)
    ((abs_nonneg _).trans (hGb q.1))

/-- The pairing with a compensated count is continuous for `L²` convergence. -/
theorem tendsto_integral_mul_comp_mul {F : ℝ → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F)
    {G Q L : Ω → ℝ} {Ln : ℕ → Ω → ℝ} (hG : Measurable G) {M : ℝ} (hGb : ∀ ω, |G ω| ≤ M)
    (hQ : MemLp Q 2 P) (hL : MemLp L 2 P) (hLn : ∀ n, MemLp (Ln n) 2 P)
    (h : Tendsto (fun n => eLpNorm (fun ω => Ln n ω - L ω) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, G ω * F (Ln n ω) * Q ω ∂P) atTop
      (𝓝 (∫ ω, G ω * F (L ω) * Q ω ∂P)) := by
  have hint : ∀ {X : Ω → ℝ}, MemLp X 2 P → Integrable (fun ω => G ω * F (X ω) * Q ω) P := by
    intro X hX
    have h1 := ((memLp_two_comp_lipschitz hF hX).integrable_mul hQ).bdd_mul
      hG.aestronglyMeasurable (Eventually.of_forall hGb)
    refine h1.congr (Eventually.of_forall fun ω => ?_)
    simp only [Pi.mul_apply]
    ring
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hM : 0 ≤ M := (abs_nonneg _).trans (hGb ω₀)
  set c : ℝ≥0 := ⟨M * K, mul_nonneg hM K.2⟩ with hc
  have hcn : ‖(c : ℝ)‖ = c := Real.norm_of_nonneg c.2
  refine tendsto_integral_of_L1' _ (hint hL).aestronglyMeasurable
    (Eventually.of_forall fun n => hint (hLn n)) ?_
  have hle : ∀ n, eLpNorm ((fun ω => G ω * F (Ln n ω) * Q ω) - fun ω => G ω * F (L ω) * Q ω) 1 P
      ≤ c * eLpNorm (fun ω => Ln n ω - L ω) 2 P * eLpNorm Q 2 P := by
    intro n
    have h1 := eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (p := 2) (q := 2) (r := 1) (μ := P)
      ((hLn n).sub hL).1 hQ.1 (fun a b : ℝ => (c : ℝ) * a * b) c
      (Eventually.of_forall fun ω => by
        rw [norm_mul, norm_mul, hcn])
    refine le_trans (eLpNorm_mono fun ω => ?_) h1
    simp only [Pi.sub_apply]
    rw [show G ω * F (Ln n ω) * Q ω - G ω * F (L ω) * Q ω
      = G ω * (F (Ln n ω) - F (L ω)) * Q ω by ring, norm_mul, norm_mul, norm_mul, norm_mul, hcn]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h2 := hF.dist_le_mul (Ln n ω) (L ω)
    rw [dist_eq_norm, dist_eq_norm] at h2
    calc ‖G ω‖ * ‖F (Ln n ω) - F (L ω)‖ ≤ M * (K * ‖Ln n ω - L ω‖) :=
          mul_le_mul (hGb ω) h2 (norm_nonneg _) hM
      _ = c * ‖Ln n ω - L ω‖ := (mul_assoc M (K : ℝ) _).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) hle
  have h3 := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul h
    (Or.inr (ENNReal.coe_ne_top (r := c)))) (Or.inr hQ.2.ne)
  simpa using h3

/-- The product integral of the add-one-point increment is continuous for the joint convergence
of the variable in `L¹(P)` and of the kernel in `L¹(μ)`. -/
private theorem tendsto_integral_mul_addOnePoint {F : ℝ → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F)
    {G L : Ω → ℝ} {Ln : ℕ → Ω → ℝ} (hG : Measurable G) {M : ℝ} (hGb : ∀ ω, |G ω| ≤ M)
    (hL : AEStronglyMeasurable L P) (hLn : ∀ n, AEStronglyMeasurable (Ln n) P)
    (h : Tendsto (fun n => ∫⁻ ω, ‖Ln n ω - L ω‖ₑ ∂P) atTop (𝓝 0))
    {μ : Measure (ℝ × E)} [IsFiniteMeasure μ] {k : ℝ × E → ℝ} {kn : ℕ → ℝ × E → ℝ}
    (hk : Measurable k) (hkn : ∀ n, Measurable (kn n)) (hkμ : Integrable k μ)
    (hknμ : ∀ n, Integrable (kn n) μ)
    (h' : Tendsto (fun n => ∫⁻ z, ‖kn n z - k z‖ₑ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ q, G q.1 * (F (Ln n q.1 + kn n q.2) - F (Ln n q.1)) ∂(P.prod μ)) atTop
      (𝓝 (∫ q, G q.1 * (F (L q.1 + k q.2) - F (L q.1)) ∂(P.prod μ))) := by
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hM : 0 ≤ M := (abs_nonneg _).trans (hGb ω₀)
  set c : ℝ≥0∞ := ENNReal.ofReal (M * K) with hc
  refine tendsto_integral_of_L1 _
    (integrable_mul_addOnePoint hF hL hk hkμ hG hGb).aestronglyMeasurable
    (Eventually.of_forall fun n => integrable_mul_addOnePoint hF (hLn n) (hkn n) (hknμ n) hG hGb) ?_
  have hle : ∀ n, ∫⁻ q, ‖G q.1 * (F (Ln n q.1 + kn n q.2) - F (Ln n q.1))
        - G q.1 * (F (L q.1 + k q.2) - F (L q.1))‖ₑ ∂(P.prod μ)
      ≤ c * (2 * (μ Set.univ * ∫⁻ ω, ‖Ln n ω - L ω‖ₑ ∂P) + ∫⁻ z, ‖kn n z - k z‖ₑ ∂μ) := by
    intro n
    have ha : AEMeasurable (fun ω => ‖Ln n ω - L ω‖ₑ) P := ((hLn n).sub hL).enorm
    have hb : AEMeasurable (fun z => ‖kn n z - k z‖ₑ) μ :=
      ((hkn n).sub hk).enorm.aemeasurable
    calc _ ≤ ∫⁻ q : Ω × ℝ × E, c * (2 * ‖Ln n q.1 - L q.1‖ₑ + ‖kn n q.2 - k q.2‖ₑ) ∂(P.prod μ) := by
          refine lintegral_mono fun q => ?_
          simp only [← ofReal_norm, hc]
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (norm_nonneg _),
            ← ENNReal.ofReal_mul (mul_nonneg hM K.coe_nonneg)]
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [Real.norm_eq_abs]
          rw [← mul_sub, abs_mul, mul_assoc]
          refine mul_le_mul (hGb _) ?_ (abs_nonneg _) hM
          have h1 := hF.dist_le_mul (Ln n q.1 + kn n q.2) (L q.1 + k q.2)
          have h2 := hF.dist_le_mul (Ln n q.1) (L q.1)
          rw [Real.dist_eq, Real.dist_eq] at h1 h2
          have h3 : |Ln n q.1 + kn n q.2 - (L q.1 + k q.2)|
              ≤ |Ln n q.1 - L q.1| + |kn n q.2 - k q.2| := by
            rw [show Ln n q.1 + kn n q.2 - (L q.1 + k q.2)
              = (Ln n q.1 - L q.1) + (kn n q.2 - k q.2) by ring]
            exact abs_add_le _ _
          have h4 := mul_le_mul_of_nonneg_left h3 K.2
          rw [show F (Ln n q.1 + kn n q.2) - F (Ln n q.1) - (F (L q.1 + k q.2) - F (L q.1))
            = (F (Ln n q.1 + kn n q.2) - F (L q.1 + k q.2)) - (F (Ln n q.1) - F (L q.1)) by ring]
          refine (abs_sub _ _).trans ?_
          have h5 : ((K : ℝ≥0) : ℝ) = K.1 := rfl
          rw [h5] at h1 h2 ⊢
          linarith
      _ = _ := by
          have ha' : AEMeasurable (fun q : Ω × ℝ × E => ‖Ln n q.1 - L q.1‖ₑ) (P.prod μ) :=
            ((hLn n).sub hL).comp_fst.enorm
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left' (ha'.const_mul 2),
            lintegral_const_mul' _ _ (by norm_num)]
          congr 3
          · have := lintegral_prod_mul (μ := P) (ν := μ) ha (aemeasurable_const (b := (1 : ℝ≥0∞)))
            simp only [mul_one, lintegral_const, one_mul] at this
            rw [this, mul_comm]
          · have := lintegral_prod_mul (μ := P) (ν := μ) (aemeasurable_const (b := (1 : ℝ≥0∞))) hb
            simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) hle
  have h1 := ENNReal.Tendsto.const_mul (a := μ Set.univ) h (Or.inr (measure_ne_top μ _))
  have h2 := ENNReal.Tendsto.const_mul (a := 2) h1 (Or.inr (by norm_num))
  have h3 := ENNReal.Tendsto.const_mul (a := c) (h2.add h') (Or.inr ENNReal.ofReal_ne_top)
  simpa using h3

/-- A pairing with an integral over a region is an integral over the product. -/
theorem integral_mul_setIntegral_addOnePoint {F : ℝ → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F)
    {G L : Ω → ℝ} (hG : Measurable G) {M : ℝ} (hGb : ∀ ω, |G ω| ≤ M)
    (hL : AEStronglyMeasurable L P) {k : ℝ × E → ℝ} (hk : Measurable k) {μ : Measure (ℝ × E)}
    [SFinite μ] (hkμ : Integrable k μ) :
    ∫ ω, G ω * ∫ z, (F (L ω + k z) - F (L ω)) ∂μ ∂P
      = ∫ q, G q.1 * (F (L q.1 + k q.2) - F (L q.1)) ∂(P.prod μ) := by
  rw [integral_prod _ (integrable_mul_addOnePoint hF hL hk hkμ hG hGb)]
  simp_rw [integral_const_mul]

/-- **The add-one-point pairing, over two filtrations.** For `L = ℓ + ∫_0^T ∫_E k dÑ` with a
deterministic kernel `k` integrated over a filtration `ℱ`, `F` Lipschitz, a region `C` after `p` of
finite intensity, and `ℓ` square integrable and `G` bounded, both measurable at time `p` of a
filtration `𝒢` for which `N` is a Poisson random measure,
`𝔼[G F(L) Ñ(C)] = 𝔼[G ∫_C (F(L + k) - F(L)) d(ds ν)]`. -/
theorem IsPoissonFiltration.integral_mul_comp_mul_compensated_of_isPoissonFiltration
    {𝒢 : Filtration ℝ mΩ} {N : PoissonRandomMeasure.{u, v, w} P ν} (h𝒢 : IsPoissonFiltration N 𝒢)
    (hℱ : IsPoissonFiltration N ℱ) (hT : 0 < T)
    (J : Compensated.MarkedHorizonIntegrand P ν ℱ T) {k : ℝ × E → ℝ}
    (hJ : ∀ ω s e, J.toFun ω s e = k (s, e)) {p : ℝ} (hp : 0 ≤ p) {C : Set (ℝ × E)}
    (hC : MeasurableSet C) (hCp : C ⊆ Set.Ioi p ×ˢ Set.univ) (hCfin : referenceIntensity ν C ≠ ⊤)
    {G ℓ L : Ω → ℝ} (hG : Measurable[𝒢 p] G) {M : ℝ} (hGb : ∀ ω, |G ω| ≤ M)
    (hℓ : AEStronglyMeasurable[𝒢 p] ℓ P) (hℓ2 : MemLp ℓ 2 P)
    (hL : L =ᵐ[P] fun ω => ℓ ω + J.integral N hℱ ω) {F : ℝ → ℝ} {K : ℝ≥0}
    (hF : LipschitzWith K F) :
    ∫ ω, G ω * F (L ω) * N.compensated C ω ∂P
      = ∫ ω, G ω * ∫ z in C, (F (L ω + k z) - F (L ω)) ∂(referenceIntensity ν) ∂P := by
  have hkm := J.measurable_kernel hJ
  have hk2 := J.memLp_kernel hJ
  have hGm : Measurable G := hG.mono (𝒢.le p) le_rfl
  obtain ⟨ℓ', hℓ'm, hℓ'⟩ := hℓ
  have hℓ'2 : MemLp ℓ' 2 P := hℓ2.ae_eq hℓ'
  set L' : Ω → ℝ := fun ω => ℓ' ω + J.integral N hℱ ω with hL'
  have hLL' : L =ᵐ[P] L' := by
    filter_upwards [hL, hℓ'] with ω h1 h2
    rw [h1, h2]
  have hJ2 : MemLp (J.integral N hℱ) 2 P := Compensated.MarkedHorizonIntegrand.memLp N hℱ J
  have hL'2 : MemLp L' 2 P := hℓ'2.add hJ2
  obtain ⟨f, hfin, hfk, hfJ⟩ := J.exists_simple_approx N hℱ hT hJ
  set Ln : ℕ → Ω → ℝ := fun n ω => ℓ' ω + simpleKernelIntegral N (f n) ω with hLn
  have hLn2 : ∀ n, MemLp (Ln n) 2 P := fun n =>
    hℓ'2.add (memLp_simpleKernelIntegral N (f n) (hfin n))
  have hdiff : ∀ n, (fun ω => Ln n ω - L' ω)
      = fun ω => simpleKernelIntegral N (f n) ω - J.integral N hℱ ω := fun n => by
    funext ω
    simp only [hLn, hL']
    ring
  have hconv : Tendsto (fun n => eLpNorm (fun ω => Ln n ω - L' ω) 2 P) atTop (𝓝 0) := by
    simp only [hdiff]
    exact hfJ
  have hconv1 : Tendsto (fun n => ∫⁻ ω, ‖Ln n ω - L' ω‖ₑ ∂P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv (fun _ => bot_le)
      fun n => lintegral_enorm_le_eLpNorm_two ((hLn2 n).sub hL'2).1
  haveI : IsFiniteMeasure ((referenceIntensity ν).restrict C) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hCfin.lt_top⟩
  have hkC : MemLp k 2 ((referenceIntensity ν).restrict C) := hk2.restrict C
  have hfC : ∀ n, Integrable (f n) ((referenceIntensity ν).restrict C) := fun n =>
    SimpleFunc.integrable_iff.mpr fun x hx =>
      lt_of_le_of_lt (Measure.restrict_apply_le _ _) (hfin n x hx).lt_top
  have hfk1 : Tendsto (fun n => ∫⁻ z, ‖f n z - k z‖ₑ ∂((referenceIntensity ν).restrict C)) atTop
      (𝓝 0) := by
    have hbd : ∀ n, ∫⁻ z, ‖f n z - k z‖ₑ ∂((referenceIntensity ν).restrict C)
        ≤ eLpNorm (fun z => f n z - k z) 2 (referenceIntensity ν)
          * (referenceIntensity ν).restrict C Set.univ
            ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) := by
      intro n
      have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (μ := (referenceIntensity ν).restrict C) (f := fun z => f n z - k z) (p := 1) (q := 2)
        (by norm_num) ((f n).measurable.sub hkm).aestronglyMeasurable
      rw [eLpNorm_one_eq_lintegral_enorm] at h1
      exact h1.trans (mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) _)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) hbd
    have h2 := ENNReal.Tendsto.mul_const (b := (referenceIntensity ν).restrict C Set.univ
      ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)) hfk
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)))
    simpa using h2
  have hstep : ∀ n, ∫ ω, G ω * F (Ln n ω) * N.compensated C ω ∂P
      = ∫ q, G q.1 * (F (Ln n q.1 + f n q.2) - F (Ln n q.1))
          ∂(P.prod ((referenceIntensity ν).restrict C)) := fun n =>
    (h𝒢.integral_mul_comp_simple_mul_compensated hp hC hCp hCfin (f n) (hfin n) hG hGb
      hℓ'm.measurable hℓ'2 hF).trans
      (integral_mul_setIntegral_addOnePoint hF hGm hGb (hLn2 n).1 (f n).measurable (hfC n))
  have hlimL := tendsto_integral_mul_comp_mul hF hGm hGb
    (Compensated.compensated_memLp N hC hCfin) hL'2 hLn2 hconv
  have hlimR := tendsto_integral_mul_addOnePoint hF hGm hGb hL'2.1 (fun n => (hLn2 n).1) hconv1
    hkm (fun n => (f n).measurable) (hkC.integrable (by norm_num)) hfC hfk1
  simp only [hstep] at hlimL
  have hmain := tendsto_nhds_unique hlimL hlimR
  rw [← integral_mul_setIntegral_addOnePoint hF hGm hGb hL'2.1 hkm
    (hkC.integrable (by norm_num))] at hmain
  refine (integral_congr_ae ?_).trans (hmain.trans (integral_congr_ae ?_))
  · filter_upwards [hLL'] with ω hω
    rw [hω]
  · filter_upwards [hLL'] with ω hω
    rw [hω]

/-- **The add-one-point pairing.** For `L = ℓ + ∫_0^T ∫_E k dÑ` with a deterministic kernel `k`,
`ℓ` square integrable and measurable at time `p`, `F` Lipschitz, `G` bounded and measurable at
time `p`, and a region `C` after `p` of finite intensity,
`𝔼[G F(L) Ñ(C)] = 𝔼[G ∫_C (F(L + k) - F(L)) d(ds ν)]`. -/
theorem IsPoissonFiltration.integral_mul_comp_mul_compensated
    {N : PoissonRandomMeasure.{u, v, w} P ν} (hℱ : IsPoissonFiltration N ℱ) (hT : 0 < T)
    (J : Compensated.MarkedHorizonIntegrand P ν ℱ T) {k : ℝ × E → ℝ}
    (hJ : ∀ ω s e, J.toFun ω s e = k (s, e)) {p : ℝ} (hp : 0 ≤ p) {C : Set (ℝ × E)}
    (hC : MeasurableSet C) (hCp : C ⊆ Set.Ioi p ×ˢ Set.univ) (hCfin : referenceIntensity ν C ≠ ⊤)
    {G ℓ L : Ω → ℝ} (hG : Measurable[ℱ p] G) {M : ℝ} (hGb : ∀ ω, |G ω| ≤ M)
    (hℓ : AEStronglyMeasurable[ℱ p] ℓ P) (hℓ2 : MemLp ℓ 2 P)
    (hL : L =ᵐ[P] fun ω => ℓ ω + J.integral N hℱ ω) {F : ℝ → ℝ} {K : ℝ≥0}
    (hF : LipschitzWith K F) :
    ∫ ω, G ω * F (L ω) * N.compensated C ω ∂P
      = ∫ ω, G ω * ∫ z in C, (F (L ω + k z) - F (L ω)) ∂(referenceIntensity ν) ∂P :=
  hℱ.integral_mul_comp_mul_compensated_of_isPoissonFiltration hℱ hT J hJ hp hC hCp hCfin hG hGb hℓ
    hℓ2 hL hF

/-- The reference intensity on a region `(p, q] × B` with `0 ≤ p` is a product measure. -/
theorem referenceIntensity_restrict_Ioc_prod {p : ℝ} (hp : 0 ≤ p) (q : ℝ) (B : Set E) :
    (referenceIntensity ν).restrict (Set.Ioc p q ×ˢ B)
      = (volume.restrict (Set.Ioc p q)).prod (ν.restrict B) := by
  have hsub : Set.Ioc p q ∩ Set.Ici (0 : ℝ) = Set.Ioc p q :=
    Set.inter_eq_left.mpr fun _ h => hp.trans h.1.le
  rw [referenceIntensity, ← Measure.prod_restrict, Measure.restrict_restrict measurableSet_Ioc,
    hsub]

/-- **The add-one-point pairing over `(p, q] × B`.** With `ν B < ∞`,
`𝔼[G F(L) Ñ((p, q] × B)] = 𝔼[G ∫_p^q ∫_B (F(L + k(r, e)) - F(L)) ν(de) dr]`. -/
theorem IsPoissonFiltration.integral_mul_comp_mul_compensated_Ioc
    {N : PoissonRandomMeasure.{u, v, w} P ν} (hℱ : IsPoissonFiltration N ℱ) (hT : 0 < T)
    (J : Compensated.MarkedHorizonIntegrand P ν ℱ T) {k : ℝ × E → ℝ}
    (hJ : ∀ ω s e, J.toFun ω s e = k (s, e)) {p : ℝ} (hp : 0 ≤ p) (q : ℝ) {B : Set E}
    (hB : MeasurableSet B) (hBν : ν B ≠ ⊤)
    {G ℓ L : Ω → ℝ} (hG : Measurable[ℱ p] G) {M : ℝ} (hGb : ∀ ω, |G ω| ≤ M)
    (hℓ : AEStronglyMeasurable[ℱ p] ℓ P) (hℓ2 : MemLp ℓ 2 P)
    (hL : L =ᵐ[P] fun ω => ℓ ω + J.integral N hℱ ω) {F : ℝ → ℝ} {K : ℝ≥0}
    (hF : LipschitzWith K F) :
    ∫ ω, G ω * F (L ω) * N.compensated (Set.Ioc p q ×ˢ B) ω ∂P
      = ∫ ω, G ω * ∫ r in Set.Ioc p q, ∫ e in B, (F (L ω + k (r, e)) - F (L ω)) ∂ν ∂volume ∂P := by
  have hfin : referenceIntensity ν (Set.Ioc p q ×ˢ B) ≠ ⊤ :=
    ne_top_of_le_ne_top (referenceIntensity_Ioc_prod_ne_top hBν q)
      (measure_mono (Set.prod_mono (Set.Ioc_subset_Ioc_left hp) le_rfl))
  rw [hℱ.integral_mul_comp_mul_compensated hT J hJ hp (measurableSet_Ioc.prod hB)
    (Set.prod_mono (fun _ h => h.1) (Set.subset_univ B)) hfin hG hGb hℓ hℓ2 hL hF]
  haveI : IsFiniteMeasure ((referenceIntensity ν).restrict (Set.Ioc p q ×ˢ B)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  have hkm := J.measurable_kernel hJ
  have hki : Integrable k ((referenceIntensity ν).restrict (Set.Ioc p q ×ˢ B)) :=
    ((J.memLp_kernel hJ).restrict _).integrable (by norm_num)
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only
  congr 1
  rw [referenceIntensity_restrict_Ioc_prod hp] at hki ⊢
  refine integral_prod _ ((hki.abs.const_mul (K : ℝ)).mono' ?_ (Eventually.of_forall fun z =>
    abs_comp_add_sub_le hF (L ω) (k z)))
  exact ((hF.continuous.measurable.comp (hkm.const_add (L ω))).sub_const _).aestronglyMeasurable

end LevyStochCalc.Poisson
