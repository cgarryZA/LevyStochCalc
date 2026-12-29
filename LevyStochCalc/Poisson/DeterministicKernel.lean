/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Poisson.AddOnePointSimple
import LevyStochCalc.Poisson.CompensatedPathwise

/-!
# Compensated integrals of deterministic kernels

A measurable function `k` on `ℝ × E`, vanishing off `(0, T] × E` and square integrable for the
reference intensity `ds ν`, is an admissible marked integrand for every filtration
(`MarkedHorizonIntegrand.ofKernel`). When `k` is a simple function its compensated integral is
almost surely `∑ x · Ñ(k = x)`, and the compensated integral of a general deterministic integrand
is an `L²` limit of those of simple functions converging to it in `L²(ds ν)`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace LevyStochCalc.Poisson

universe u v w

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {ℱ : Filtration ℝ mΩ} {T : ℝ}

instance instSigmaFiniteReferenceIntensity : SigmaFinite (referenceIntensity ν) := by
  rw [referenceIntensity]
  infer_instance

/-- The reference intensity does not charge the nonpositive times. -/
theorem referenceIntensity_nonpos : referenceIntensity ν (Set.Iic (0 : ℝ) ×ˢ Set.univ) = 0 := by
  rw [referenceIntensity, Measure.prod_prod, Measure.restrict_apply measurableSet_Iic]
  have h : Set.Iic (0 : ℝ) ∩ Set.Ici 0 = {0} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ici, Set.mem_singleton_iff]
    exact ⟨fun h => le_antisymm h.1 h.2, fun h => by simp [h]⟩
  simp [h]

/-- The reference intensity on the window `[0, T] × E` is the product measure. -/
theorem referenceIntensity_restrict_Icc (T : ℝ) :
    (referenceIntensity ν).restrict (Set.Icc (0 : ℝ) T ×ˢ Set.univ)
      = (volume.restrict (Set.Icc (0 : ℝ) T)).prod ν := by
  have hsub : Set.Icc (0 : ℝ) T ∩ Set.Ici (0 : ℝ) = Set.Icc (0 : ℝ) T :=
    Set.inter_eq_left.mpr fun _ h => h.1
  conv_rhs => rw [← Measure.restrict_univ (μ := ν)]
  rw [referenceIntensity, ← Measure.prod_restrict, Measure.restrict_restrict measurableSet_Icc,
    hsub]

namespace Compensated

/-- The marked energy of a deterministic integrand vanishing off the horizon is its squared
`L²(ds ν)` seminorm. -/
theorem markedEnergy_deterministic {k : ℝ × E → ℝ} (hk : Measurable k)
    (hvan : ∀ z : ℝ × E, z.1 ∉ Set.Icc (0 : ℝ) T → k z = 0) :
    markedEnergy P ν T (fun _ s e => k (s, e)) = eLpNorm k 2 (referenceIntensity ν) ^ 2 := by
  have hme : Measurable fun z : ℝ × E => (‖k z‖₊ : ℝ≥0∞) ^ 2 :=
    ((measurable_nnnorm.comp hk).coe_nnreal_ennreal).pow_const 2
  have hW : MeasurableSet (Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set E)) :=
    measurableSet_Icc.prod MeasurableSet.univ
  rw [Brownian.Ito.eLpNorm_sq_eq_lintegral, markedEnergy, lintegral_const, measure_univ, mul_one,
    ← lintegral_prod (μ := volume.restrict (Set.Icc (0 : ℝ) T)) (ν := ν)
      (fun z : ℝ × E => (‖k z‖₊ : ℝ≥0∞) ^ 2) hme.aemeasurable,
    ← referenceIntensity_restrict_Icc]
  refine setLIntegral_eq_of_support_subset ?_
  intro z hz
  by_contra h
  refine hz ?_
  have hz0 : k z = 0 := hvan z fun h' => h ⟨h', Set.mem_univ _⟩
  simp [hz0]

omit [IsProbabilityMeasure P] in
/-- A deterministic measurable kernel is marked progressive for every filtration. -/
theorem markedProgressivelyMeasurable_deterministic (ℱ : Filtration ℝ mΩ) {k : ℝ × E → ℝ}
    (hk : Measurable k) :
    Probability.MarkedProgressivelyMeasurable ℱ fun (_ : Ω) s e => k (s, e) := by
  intro t
  have h : Measurable fun z : ℝ × E => (Set.Iic t).indicator (fun s => k (s, z.2)) z.1 := by
    have hrw : (fun z : ℝ × E => (Set.Iic t).indicator (fun s => k (s, z.2)) z.1)
        = (Set.Iic t ×ˢ (Set.univ : Set E)).indicator k := by
      funext z
      by_cases hz : z.1 ∈ Set.Iic t
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (Set.mk_mem_prod hz (Set.mem_univ _))]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem fun h' => hz h'.1]
    rw [hrw]
    exact hk.indicator (measurableSet_Iic.prod MeasurableSet.univ)
  exact (h.comp (@measurable_snd Ω (ℝ × E) (ℱ t) _)).stronglyMeasurable

/-- A deterministic kernel vanishing off the horizon and square integrable for the reference
intensity, as an admissible marked integrand. -/
def MarkedHorizonIntegrand.ofKernel (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ mΩ) {k : ℝ × E → ℝ} (hk : Measurable k)
    (hvan : ∀ z : ℝ × E, z.1 ∉ Set.Icc (0 : ℝ) T → k z = 0)
    (hk2 : MemLp k 2 (referenceIntensity ν)) : MarkedHorizonIntegrand P ν ℱ T where
  toFun := fun _ s e => k (s, e)
  measurable_uncurry := hk.comp measurable_snd
  progressive := markedProgressivelyMeasurable_deterministic ℱ hk
  vanishing := fun _ s e hs => hvan (s, e) hs
  energy_ne_top := by
    rw [markedEnergy_deterministic hk hvan]
    exact ENNReal.pow_ne_top hk2.2.ne

omit [SigmaFinite ν] in
/-- The kernel of a deterministic admissible integrand is measurable. -/
theorem MarkedHorizonIntegrand.measurable_kernel (J : MarkedHorizonIntegrand P ν ℱ T)
    {k : ℝ × E → ℝ} (hJ : ∀ ω s e, J.toFun ω s e = k (s, e)) : Measurable k := by
  obtain ⟨ω⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have h : k = fun z : ℝ × E => J.toFun ω z.1 z.2 := funext fun z => (hJ ω z.1 z.2).symm
  rw [h]
  exact J.measurable_uncurry.comp measurable_prodMk_left

omit [SigmaFinite ν] in
/-- The kernel of a deterministic admissible integrand vanishes off the horizon. -/
theorem MarkedHorizonIntegrand.kernel_vanishing (J : MarkedHorizonIntegrand P ν ℱ T)
    {k : ℝ × E → ℝ} (hJ : ∀ ω s e, J.toFun ω s e = k (s, e)) (z : ℝ × E)
    (hz : z.1 ∉ Set.Icc (0 : ℝ) T) : k z = 0 := by
  obtain ⟨ω⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  rw [← hJ ω z.1 z.2]
  exact J.vanishing ω z.1 z.2 hz

/-- The kernel of a deterministic admissible integrand is square integrable for the reference
intensity. -/
theorem MarkedHorizonIntegrand.memLp_kernel (J : MarkedHorizonIntegrand P ν ℱ T)
    {k : ℝ × E → ℝ} (hJ : ∀ ω s e, J.toFun ω s e = k (s, e)) :
    MemLp k 2 (referenceIntensity ν) := by
  have hkm := J.measurable_kernel hJ
  refine ⟨hkm.aestronglyMeasurable, lt_top_iff_ne_top.mpr fun h => J.energy_ne_top ?_⟩
  have hfun : J.toFun = fun _ s e => k (s, e) := by
    funext ω s e
    exact hJ ω s e
  rw [hfun, markedEnergy_deterministic hkm (J.kernel_vanishing hJ), h]
  simp

/-- **The compensated integral of a simple deterministic kernel** is `∑ x · Ñ(f = x)`. -/
theorem integral_ofKernel_simple (N : PoissonRandomMeasure.{u, v, w} P ν)
    (hℱ : IsPoissonFiltration N ℱ) (hT : 0 < T) (f : SimpleFunc (ℝ × E) ℝ)
    (hvan : ∀ z : ℝ × E, z.1 ∉ Set.Ioc (0 : ℝ) T → f z = 0)
    (hf2 : MemLp f 2 (referenceIntensity ν)) :
    (MarkedHorizonIntegrand.ofKernel P ℱ f.measurable
        (fun z hz => hvan z fun h => hz (Set.Ioc_subset_Icc_self h)) hf2).integral N hℱ
      =ᵐ[P] simpleKernelIntegral N f := by
  have hfin : ∀ x : ℝ, x ≠ 0 → referenceIntensity ν (f ⁻¹' {x}) < ⊤ := fun x hx =>
    SimpleFunc.measure_preimage_lt_top_of_memLp (by norm_num) (by norm_num) f hf2 x hx
  have hint : Integrable f (referenceIntensity ν) :=
    SimpleFunc.integrable_iff.mpr hfin
  set J := MarkedHorizonIntegrand.ofKernel P ℱ f.measurable
    (fun z hz => hvan z fun h => hz (Set.Ioc_subset_Icc_self h)) hf2 with hJ
  have hpred : Probability.MarkedPredictable ℱ ν J.toFun := by
    intro S hS
    have hpre := Probability.measurableSet_markedPredictableSigma_pos (Ω := Ω) (E := E) ℱ ν
    have hcut := Probability.measurableSet_markedPredictableSigma_univ_prod_pos (ℱ := ℱ) (ν := ν)
      (f.measurable hS)
    by_cases h0 : (0 : ℝ) ∈ S
    · have hrw : (fun p : Ω × ℝ × E => J.toFun p.1 p.2.1 p.2.2) ⁻¹' S
          = (Set.univ : Set Ω) ×ˢ (f ⁻¹' S ∩ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E))
            ∪ {p : Ω × ℝ × E | 0 < p.2.1}ᶜ := by
        ext p
        have hv := hvan p.2
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_univ, true_and,
          and_true, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_compl_iff, Set.mem_setOf_eq]
        change f p.2 ∈ S ↔ _
        by_cases hp : 0 < p.2.1
        · simp [hp]
        · have h1 : f p.2 = 0 := hv fun h => hp h.1
          simp [hp, h1, h0]
      rw [hrw]
      exact hcut.union hpre.compl
    · have hrw : (fun p : Ω × ℝ × E => J.toFun p.1 p.2.1 p.2.2) ⁻¹' S
          = (Set.univ : Set Ω) ×ˢ (f ⁻¹' S ∩ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E)) := by
        ext p
        have hv := hvan p.2
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and,
          and_true, Set.mem_inter_iff, Set.mem_Ioi]
        change f p.2 ∈ S ↔ _
        by_cases hp : 0 < p.2.1
        · simp [hp]
        · have h1 : f p.2 = 0 := hv fun h => hp h.1
          simp [hp, h1, h0]
      rw [hrw]
      exact hcut
  have hsupp : ∀ z : ℝ × E, z ∉ Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set E) → f z = 0 :=
    fun z hz => hvan z fun h => hz ⟨h, Set.mem_univ _⟩
  have hL1 : ∫⁻ ω, ∫⁻ q in Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set E), ‖J.toFun ω q.1 q.2‖ₑ
      ∂(referenceIntensity ν) ∂P ≠ ⊤ := by
    change ∫⁻ _, ∫⁻ q in Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set E), ‖f q‖ₑ
      ∂(referenceIntensity ν) ∂P ≠ ⊤
    rw [lintegral_const, measure_univ, mul_one]
    exact (lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hint.2).ne
  have hpath := stochasticIntegral_ae_eq_pathwise_of_integrable N hℱ J.measurable_uncurry
    J.progressive J.sq_int_global hpred
    (fun ω s e hs => hvan (s, e) fun h => absurd h.1 (not_lt.mpr hs)) hT hL1
  have hcount : ∀ᵐ ω ∂P, ∀ x ∈ f.range, x ≠ 0 → N.N ω (f ⁻¹' {x}) < ⊤ := by
    refine (ae_ball_iff f.range.countable_toSet).mpr ?_
    intro x _
    by_cases hx : x = 0
    · simp [hx]
    filter_upwards [N.integer_valued (f.measurableSet_fiber x) (hfin x hx).ne] with ω hω _
    obtain ⟨n, hn⟩ := hω
    rw [hn]
    exact ENNReal.natCast_lt_top n
  filter_upwards [hpath, hcount] with ω hω hc
  have hNint : Integrable f (N.N ω) := by
    refine SimpleFunc.integrable_iff.mpr fun x hx => ?_
    by_cases hxr : x ∈ f.range
    · exact hc x hxr hx
    · rw [(SimpleFunc.preimage_eq_empty_iff f x).mpr (by simpa using hxr)]
      simp
  have hval : ∀ μ : Measure (ℝ × E), Integrable f μ →
      ∫ q in Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set E), J.toFun ω q.1 q.2 ∂μ
        = ∑ x ∈ f.range, (μ (f ⁻¹' {x})).toReal * x := by
    intro μ hμ
    change ∫ q in Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set E), f q ∂μ = _
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, SimpleFunc.integral_eq_sum f hμ]
    rfl
  refine hω.trans ?_
  rw [hval _ hNint, hval _ hint, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [PoissonRandomMeasure.compensated]
  ring

/-- **Approximation of a deterministic kernel.** For a deterministic admissible integrand there
are simple functions, with levels of finite intensity, converging to the kernel in `L²(ds ν)`,
whose compensated integrals converge in `L²` to that of the integrand. -/
theorem MarkedHorizonIntegrand.exists_simple_approx (N : PoissonRandomMeasure.{u, v, w} P ν)
    (hℱ : IsPoissonFiltration N ℱ) (hT : 0 < T) (J : MarkedHorizonIntegrand P ν ℱ T)
    {k : ℝ × E → ℝ} (hJ : ∀ ω s e, J.toFun ω s e = k (s, e)) :
    ∃ f : ℕ → SimpleFunc (ℝ × E) ℝ,
      (∀ n x, x ≠ 0 → referenceIntensity ν (f n ⁻¹' {x}) ≠ ⊤) ∧
      Tendsto (fun n => eLpNorm (fun z => f n z - k z) 2 (referenceIntensity ν)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun ω => simpleKernelIntegral N (f n) ω - J.integral N hℱ ω) 2 P)
        atTop (𝓝 0) := by
  have hkm := J.measurable_kernel hJ
  have hk2 := J.memLp_kernel hJ
  have hkvan := J.kernel_vanishing hJ
  set W : Set (ℝ × E) := Set.Ioc (0 : ℝ) T ×ˢ Set.univ with hW
  have hWm : MeasurableSet W := measurableSet_Ioc.prod MeasurableSet.univ
  have hkW : k =ᵐ[referenceIntensity ν] W.indicator k := by
    have h0 : ∀ᵐ z ∂(referenceIntensity ν), z ∉ Set.Iic (0 : ℝ) ×ˢ (Set.univ : Set E) :=
      measure_eq_zero_iff_ae_notMem.mp referenceIntensity_nonpos
    filter_upwards [h0] with z hz
    by_cases hzW : z ∈ W
    · rw [Set.indicator_of_mem hzW]
    · rw [Set.indicator_of_notMem hzW]
      refine hkvan z fun h => hzW ⟨⟨lt_of_not_ge fun h' => hz ⟨h', Set.mem_univ _⟩, h.2⟩,
        Set.mem_univ _⟩
  have hex : ∀ n : ℕ, ∃ g : SimpleFunc (ℝ × E) ℝ,
      eLpNorm (k - ⇑g) 2 (referenceIntensity ν) < ((n : ℝ≥0∞) + 1)⁻¹
        ∧ MemLp g 2 (referenceIntensity ν) := fun n =>
    hk2.exists_simpleFunc_eLpNorm_sub_lt (by norm_num) (by simp)
  choose g hg hg2 using hex
  set f : ℕ → SimpleFunc (ℝ × E) ℝ := fun n => (g n).restrict W with hf
  have hfg : ∀ n, ⇑(f n) = W.indicator (g n) := fun n => SimpleFunc.coe_restrict (g n) hWm
  have hf2 : ∀ n, MemLp (f n) 2 (referenceIntensity ν) := fun n => by
    rw [hfg n]
    exact (hg2 n).indicator hWm
  have hfvan : ∀ n (z : ℝ × E), z.1 ∉ Set.Ioc (0 : ℝ) T → f n z = 0 := fun n z hz => by
    rw [hfg n, Set.indicator_of_notMem fun h => hz h.1]
  have hle : ∀ n, eLpNorm (fun z => f n z - k z) 2 (referenceIntensity ν)
      ≤ ((n : ℝ≥0∞) + 1)⁻¹ := by
    intro n
    refine le_trans ?_ (hg n).le
    refine eLpNorm_mono_ae ?_
    filter_upwards [hkW] with z hz
    rw [hz, hfg n]
    by_cases hzW : z ∈ W
    · rw [Set.indicator_of_mem hzW, Set.indicator_of_mem hzW, Pi.sub_apply, norm_sub_rev]
    · rw [Set.indicator_of_notMem hzW, Set.indicator_of_notMem hzW]
      simp
  have hzero : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have h := (tendsto_add_atTop_iff_nat 1).mpr ENNReal.tendsto_inv_nat_nhds_zero
    simpa using h
  have hlim : Tendsto (fun n => eLpNorm (fun z => f n z - k z) 2 (referenceIntensity ν)) atTop
      (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero (fun _ => bot_le) hle
  refine ⟨f, fun n x hx => (SimpleFunc.measure_preimage_lt_top_of_memLp (by norm_num)
    (by norm_num) (f n) (hf2 n) x hx).ne, hlim, ?_⟩
  refine hlim.congr fun n => ?_
  set Jn := MarkedHorizonIntegrand.ofKernel P ℱ (f n).measurable
    (fun z hz => hfvan n z fun h => hz (Set.Ioc_subset_Icc_self h)) (hf2 n) with hJn
  have hiso := MarkedHorizonIntegrand.lintegral_sq_integral_sub N hℱ hT Jn J
  have hen : markedEnergy P ν T (fun ω s e => Jn.toFun ω s e - J.toFun ω s e)
      = eLpNorm (fun z => f n z - k z) 2 (referenceIntensity ν) ^ 2 := by
    have hfun : (fun ω s e => Jn.toFun ω s e - J.toFun ω s e)
        = fun (_ : Ω) s e => (fun z => f n z - k z) (s, e) := by
      funext ω s e
      rw [hJ]
      rfl
    rw [hfun]
    refine markedEnergy_deterministic ((f n).measurable.sub hkm) fun z hz => ?_
    rw [Pi.sub_apply, hfvan n z fun h => hz (Set.Ioc_subset_Icc_self h), hkvan z hz, sub_zero]
  have hsq : eLpNorm (fun ω => Jn.integral N hℱ ω - J.integral N hℱ ω) 2 P ^ 2
      = eLpNorm (fun z => f n z - k z) 2 (referenceIntensity ν) ^ 2 := by
    rw [Brownian.Ito.eLpNorm_sq_eq_lintegral, hiso, hen]
  have heq : eLpNorm (fun ω => Jn.integral N hℱ ω - J.integral N hℱ ω) 2 P
      = eLpNorm (fun z => f n z - k z) 2 (referenceIntensity ν) :=
    (ENNReal.pow_right_strictMono (n := 2) (by norm_num)).injective hsq
  rw [← heq]
  refine eLpNorm_congr_ae ?_
  filter_upwards [integral_ofKernel_simple N hℱ hT (f n) (hfvan n) (hf2 n)] with ω hω
  rw [← hω]

end Compensated

end LevyStochCalc.Poisson
