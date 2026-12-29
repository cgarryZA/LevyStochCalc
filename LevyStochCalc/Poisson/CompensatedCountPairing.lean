/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Poisson.AddOnePoint
import LevyStochCalc.Poisson.CompensatedPullOut

/-!
# Pairing a compensated integral with a weighted compensated count

For a region `C ⊆ (p, T] × E` of finite intensity and `G` bounded and measurable at time `p`, the
weighted count `G Ñ(C)` is the compensated integral of `G 1_C`. The polarised isometry then gives,
for every admissible marked integrand `U`,

`𝔼[G Ñ(C) ∫_0^T ∫_E U dÑ] = 𝔼[G ∫_C U d(ds ν)]`.

## Main statements

* `Compensated.MarkedHorizonIntegrand.integral_mul_integral` — the polarised isometry.
* `Compensated.MarkedHorizonIntegrand.integral_countWeight` — `G Ñ(C)` as a compensated integral.
* `Compensated.MarkedHorizonIntegrand.integral_mul_compensated_mul_integral` — the pairing.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace LevyStochCalc.Poisson.Compensated

universe u v w

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {ℱ : Filtration ℝ mΩ} {T : ℝ}

/-- The integral of the square of a real function is its squared `L²` seminorm. -/
private theorem integral_sq_eq_toReal {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    ∫ x, f x ^ 2 ∂μ = (eLpNorm f 2 μ ^ 2).toReal := by
  rw [Brownian.Ito.eLpNorm_sq_eq_lintegral,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _) (hf.pow 2)]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [← enorm_eq_nnnorm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs,
    sq_abs]

/-- The expansion of the integral of the square of a sum. -/
private theorem integral_add_sq {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, (f x + g x) ^ 2 ∂μ = ∫ x, f x ^ 2 ∂μ + 2 * ∫ x, f x * g x ∂μ + ∫ x, g x ^ 2 ∂μ := by
  have hfg : Integrable (fun x => 2 * (f x * g x)) μ := (hf.integrable_mul hg).const_mul 2
  rw [← integral_const_mul, ← integral_add hf.integrable_sq hfg,
    ← integral_add (f := fun x => f x ^ 2 + 2 * (f x * g x)) (hf.integrable_sq.add hfg)
      hg.integrable_sq]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)

namespace MarkedHorizonIntegrand

omit [IsProbabilityMeasure P] in
/-- An admissible marked integrand is square integrable on the product space. -/
theorem memLp_uncurry (U : MarkedHorizonIntegrand P ν ℱ T) :
    MemLp (fun q : Ω × ℝ × E => U.toFun q.1 q.2.1 q.2.2) 2 (markedEnergyMeasure P ν T) := by
  refine ⟨U.measurable_uncurry.aestronglyMeasurable, lt_top_iff_ne_top.mpr fun h => ?_⟩
  refine U.energy_ne_top ?_
  rw [markedEnergy_eq_eLpNorm_sq U.measurable_uncurry, h]
  simp

/-- The second moment of a compensated integral is the integral of the squared integrand. -/
theorem integral_sq_integral (N : PoissonRandomMeasure.{u, v, w} P ν)
    (hℱ : IsPoissonFiltration N ℱ) (hT : 0 < T) (U : MarkedHorizonIntegrand P ν ℱ T) :
    ∫ ω, U.integral N hℱ ω ^ 2 ∂P
      = ∫ q, U.toFun q.1 q.2.1 q.2.2 ^ 2 ∂(markedEnergyMeasure P ν T) := by
  rw [integral_sq_eq_toReal (memLp N hℱ U).1,
    integral_sq_eq_toReal U.measurable_uncurry.aestronglyMeasurable,
    ← markedEnergy_eq_eLpNorm_sq U.measurable_uncurry, Brownian.Ito.eLpNorm_sq_eq_lintegral]
  congr 1
  exact isometry_stochasticIntegral N ℱ hℱ U.toFun U.measurable_uncurry U.progressive
    U.sq_int_global T hT

/-- **The polarised isometry** of the compensated integral over the horizon. -/
theorem integral_mul_integral (N : PoissonRandomMeasure.{u, v, w} P ν)
    (hℱ : IsPoissonFiltration N ℱ) (hT : 0 < T) (U V : MarkedHorizonIntegrand P ν ℱ T) :
    ∫ ω, U.integral N hℱ ω * V.integral N hℱ ω ∂P
      = ∫ q, U.toFun q.1 q.2.1 q.2.2 * V.toFun q.1 q.2.1 q.2.2 ∂(markedEnergyMeasure P ν T) := by
  have h1 := integral_add_sq (memLp N hℱ U) (memLp N hℱ V)
  have h2 := integral_add_sq U.memLp_uncurry V.memLp_uncurry
  have h3 : ∫ ω, (U.integral N hℱ ω + V.integral N hℱ ω) ^ 2 ∂P
      = ∫ ω, (U.add V).integral N hℱ ω ^ 2 ∂P :=
    integral_congr_ae (by filter_upwards [integral_add N hℱ hT U V] with ω hω; rw [hω])
  rw [h3, integral_sq_integral N hℱ hT, integral_sq_integral N hℱ hT,
    integral_sq_integral N hℱ hT] at h1
  have h4 : ∫ q, (U.add V).toFun q.1 q.2.1 q.2.2 ^ 2 ∂(markedEnergyMeasure P ν T)
      = ∫ q, (U.toFun q.1 q.2.1 q.2.2 + V.toFun q.1 q.2.1 q.2.2) ^ 2
          ∂(markedEnergyMeasure P ν T) := rfl
  rw [h4, h2] at h1
  linarith

variable {p : ℝ} {C : Set (ℝ × E)}

/-- The indicator of a region of finite intensity in the horizon, as an admissible integrand. -/
noncomputable def indicatorKernel (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ mΩ)
    (hC : MeasurableSet C) (hCT : C ⊆ Set.Ioc (0 : ℝ) T ×ˢ Set.univ)
    (hCfin : referenceIntensity ν C ≠ ⊤) : MarkedHorizonIntegrand P ν ℱ T :=
  ofKernel P ℱ (k := C.indicator fun _ => (1 : ℝ)) (measurable_const.indicator hC)
    (fun _ hz => Set.indicator_of_notMem (fun h => hz (Set.Ioc_subset_Icc_self (hCT h).1)) _)
    (memLp_indicator_const 2 hC 1 (Or.inr hCfin))

/-- The compensated integral of the indicator of a region is its compensated count. -/
theorem integral_indicatorKernel (N : PoissonRandomMeasure.{u, v, w} P ν)
    (hℱ : IsPoissonFiltration N ℱ) (hT : 0 < T) (hC : MeasurableSet C)
    (hCT : C ⊆ Set.Ioc (0 : ℝ) T ×ˢ Set.univ) (hCfin : referenceIntensity ν C ≠ ⊤) :
    (indicatorKernel P ℱ hC hCT hCfin).integral N hℱ =ᵐ[P] N.compensated C := by
  classical
  set f : SimpleFunc (ℝ × E) ℝ :=
    SimpleFunc.piecewise C hC (SimpleFunc.const _ 1) (SimpleFunc.const _ 0) with hf
  have hfC : ⇑f = C.indicator fun _ => (1 : ℝ) := by
    funext z
    by_cases hz : z ∈ C <;> simp [hf, hz]
  have hf2 : MemLp f 2 (referenceIntensity ν) := by
    rw [hfC]
    exact memLp_indicator_const 2 hC 1 (Or.inr hCfin)
  have hvan : ∀ z : ℝ × E, z.1 ∉ Set.Ioc (0 : ℝ) T → f z = 0 := fun z hz => by
    rw [hfC, Set.indicator_of_notMem fun h => hz (hCT h).1]
  have h := integral_ofKernel_simple N hℱ hT f hvan hf2
  have hcongr : (indicatorKernel P ℱ hC hCT hCfin).integral N hℱ
      = (ofKernel P ℱ f.measurable
        (fun z hz => hvan z fun h => hz (Set.Ioc_subset_Icc_self h)) hf2).integral N hℱ :=
    integral_congr_toFun N hℱ (by
      funext ω s e
      exact (congrFun hfC (s, e)).symm)
  rw [hcongr]
  refine h.trans (Eventually.of_forall fun ω => ?_)
  have hpre : f ⁻¹' {1} = C := by
    ext z
    rw [Set.mem_preimage, hfC]
    by_cases hz : z ∈ C <;> simp [hz]
  have hval : ∀ x ∈ f.range, x ≠ 1 → x * N.compensated (f ⁻¹' {x}) ω = 0 := by
    intro x hx hx1
    obtain ⟨z, rfl⟩ := SimpleFunc.mem_range.mp hx
    rw [hfC] at hx1 ⊢
    by_cases hz : z ∈ C
    · exact absurd (Set.indicator_of_mem hz _) hx1
    · rw [Set.indicator_of_notMem hz, zero_mul]
  change ∑ x ∈ f.range, x * N.compensated (f ⁻¹' {x}) ω = N.compensated C ω
  by_cases h1 : (1 : ℝ) ∈ f.range
  · rw [Finset.sum_eq_single_of_mem 1 h1 hval, one_mul, hpre]
  · have hemp : C = ∅ := by
      rw [← hpre]
      exact (SimpleFunc.preimage_eq_empty_iff f 1).mpr (by simpa using h1)
    rw [Finset.sum_eq_zero fun x hx => hval x hx fun h => h1 (h ▸ hx), hemp]
    simp [PoissonRandomMeasure.compensated]

omit [MeasurableSpace E] in
/-- The indicator of a region after `p` vanishes up to `p`. -/
private theorem indicator_eq_zero_of_le (hCT : C ⊆ Set.Ioc p T ×ˢ Set.univ) {s : ℝ} (e : E)
    (hs : s ≤ p) : C.indicator (fun _ => (1 : ℝ)) (s, e) = 0 :=
  Set.indicator_of_notMem (fun h => absurd (hCT h).1.1 (not_lt.mpr hs)) _

/-- The indicator of a region after `p`, multiplied by a bounded weight measurable at `p`. -/
noncomputable def countWeight (hp : 0 ≤ p) (hC : MeasurableSet C)
    (hCT : C ⊆ Set.Ioc p T ×ˢ Set.univ) (hCfin : referenceIntensity ν C ≠ ⊤) {G : Ω → ℝ}
    (hG : StronglyMeasurable[ℱ p] G) {M : ℝ} (hGb : ∀ ω, |G ω| ≤ M) :
    MarkedHorizonIntegrand P ν ℱ T :=
  (indicatorKernel P ℱ hC (hCT.trans (Set.prod_mono (Set.Ioc_subset_Ioc_left hp) le_rfl))
    hCfin).mulLeft (a := p)
    (fun _ _ e hs => indicator_eq_zero_of_le hCT e hs) hG hGb

/-- **A weighted compensated count is a compensated integral**: `∫ G 1_C dÑ = G Ñ(C)`. -/
theorem integral_countWeight (N : PoissonRandomMeasure.{u, v, w} P ν)
    (hℱ : IsPoissonFiltration N ℱ) (hT : 0 < T) (hp : 0 ≤ p) (hpT : p ≤ T)
    (hC : MeasurableSet C) (hCT : C ⊆ Set.Ioc p T ×ˢ Set.univ)
    (hCfin : referenceIntensity ν C ≠ ⊤) {G : Ω → ℝ} (hG : StronglyMeasurable[ℱ p] G) {M : ℝ}
    (hGb : ∀ ω, |G ω| ≤ M) :
    (countWeight (P := P) hp hC hCT hCfin hG hGb).integral N hℱ
      =ᵐ[P] fun ω => G ω * N.compensated C ω := by
  have hCT' : C ⊆ Set.Ioc (0 : ℝ) T ×ˢ Set.univ :=
    hCT.trans (Set.prod_mono (Set.Ioc_subset_Ioc_left hp) le_rfl)
  filter_upwards [integral_mulLeft N hℱ hT (indicatorKernel P ℱ hC hCT' hCfin) hp hpT
    (fun _ _ e hs => indicator_eq_zero_of_le hCT e hs) hG hGb,
    integral_indicatorKernel N hℱ hT hC hCT' hCfin] with ω h1 h2
  rw [← h2]
  exact h1

/-- **The pairing of a compensated integral with a weighted compensated count**, as an integral
over the product: `𝔼[G Ñ(C) ∫ U dÑ] = 𝔼[∫_C G U d(ds ν)]`. -/
theorem integral_mul_compensated_mul_integral (N : PoissonRandomMeasure.{u, v, w} P ν)
    (hℱ : IsPoissonFiltration N ℱ) (hT : 0 < T) (U : MarkedHorizonIntegrand P ν ℱ T)
    (hp : 0 ≤ p) (hpT : p ≤ T) (hC : MeasurableSet C) (hCT : C ⊆ Set.Ioc p T ×ˢ Set.univ)
    (hCfin : referenceIntensity ν C ≠ ⊤) {G : Ω → ℝ} (hG : StronglyMeasurable[ℱ p] G) {M : ℝ}
    (hGb : ∀ ω, |G ω| ≤ M) :
    ∫ ω, G ω * N.compensated C ω * U.integral N hℱ ω ∂P
      = ∫ q, G q.1 * U.toFun q.1 q.2.1 q.2.2
          ∂(P.prod ((referenceIntensity ν).restrict C)) := by
  set H := countWeight (P := P) hp hC hCT hCfin hG hGb with hH
  have h1 : ∫ ω, G ω * N.compensated C ω * U.integral N hℱ ω ∂P
      = ∫ ω, H.integral N hℱ ω * U.integral N hℱ ω ∂P :=
    integral_congr_ae (by
      filter_upwards [integral_countWeight N hℱ hT hp hpT hC hCT hCfin hG hGb] with ω hω
      rw [← hω])
  rw [h1, integral_mul_integral N hℱ hT H U, markedEnergyMeasure,
    ← referenceIntensity_restrict_Icc]
  set W : Set (ℝ × E) := Set.Icc (0 : ℝ) T ×ˢ Set.univ with hW
  have hCW : C ⊆ W := hCT.trans (Set.prod_mono
    ((Set.Ioc_subset_Ioc_left hp).trans Set.Ioc_subset_Icc_self) le_rfl)
  have hres : P.prod ((referenceIntensity ν).restrict C)
      = (P.prod ((referenceIntensity ν).restrict W)).restrict (Set.univ ×ˢ C) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_restrict hC,
      Set.inter_eq_left.mpr hCW]
  rw [hres, ← integral_indicator (MeasurableSet.univ.prod hC)]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  change G q.1 * C.indicator (fun _ => (1 : ℝ)) (q.2.1, q.2.2) * U.toFun q.1 q.2.1 q.2.2 = _
  by_cases hq : q.2 ∈ C
  · rw [Set.indicator_of_mem (show (q.2.1, q.2.2) ∈ C from hq),
      Set.indicator_of_mem (show q ∈ Set.univ ×ˢ C from ⟨Set.mem_univ _, hq⟩), mul_one]
  · rw [Set.indicator_of_notMem (show (q.2.1, q.2.2) ∉ C from hq),
      Set.indicator_of_notMem (fun h : q ∈ Set.univ ×ˢ C => hq h.2), mul_zero, zero_mul]

end MarkedHorizonIntegrand

/-- A square-integrable variable measurable at time `p` is orthogonal to the compensated count of
a region after `p`. -/
theorem integral_mul_compensated_eq_zero_of_past {N : PoissonRandomMeasure.{u, v, w} P ν}
    (hℱ : IsPoissonFiltration N ℱ) (hT : 0 < T) {p : ℝ} (hp : 0 ≤ p) {C : Set (ℝ × E)}
    (hC : MeasurableSet C) (hCT : C ⊆ Set.Ioc p T ×ˢ Set.univ)
    (hCfin : referenceIntensity ν C ≠ ⊤) {Y : Ω → ℝ} (hY : AEStronglyMeasurable[ℱ p] Y P) :
    ∫ ω, Y ω * N.compensated C ω ∂P = 0 := by
  obtain ⟨Y', hY'm, hY'⟩ := hY
  have hcm : Measurable fun ω => N.compensated C ω :=
    measurable_compensated_of (N.measurable_eval hC)
  have hind : IndepFun Y' (fun ω => N.compensated C ω) P := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right (hℱ.indep_future hp) ?_)
      hY'm.measurable.comap_le
    refine le_trans ?_ (le_iSup₂_of_le C ⟨fun z hz => ⟨(hCT hz).1.1, Set.mem_univ _⟩, hC⟩ le_rfl)
    exact (measurable_compensated_of (comap_measurable _)).comap_le
  have h0 : ∫ ω, N.compensated C ω ∂P = 0 := by
    have hCT' : C ⊆ Set.Ioc (0 : ℝ) T ×ˢ Set.univ :=
      hCT.trans (Set.prod_mono (Set.Ioc_subset_Ioc_left hp) le_rfl)
    rw [← integral_congr_ae (MarkedHorizonIntegrand.integral_indicatorKernel N hℱ hT hC hCT'
      hCfin)]
    exact MarkedHorizonIntegrand.integral_mean_zero N hℱ hT.le _
  rw [integral_congr_ae (g := fun ω => Y' ω * N.compensated C ω)
    (by filter_upwards [hY'] with ω hω; rw [hω]),
    hind.integral_fun_mul_eq_mul_integral (hY'm.mono (ℱ.le p)).aestronglyMeasurable
      hcm.aestronglyMeasurable, h0, mul_zero]

end LevyStochCalc.Poisson.Compensated
