/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Poisson.CountIntegrationByParts
import LevyStochCalc.Poisson.CompensatedMartingaleAdapted

/-!
# The add-one-point pairing for a simple deterministic kernel

For a simple function `f` on `ℝ × E` whose nonzero levels have finite intensity, the compensated
integral of `f` is `∑ x · Ñ(f = x)`. With `L = ℓ + ∑ x · Ñ(f = x)`, `ℓ` measurable at time `p`,
`F` Lipschitz, `G` bounded and measurable at time `p`, and `C` a region after `p` of finite
intensity,

`𝔼[G F(L) Ñ(C)] = 𝔼[G ∫_C (F(L + f) - F(L)) d(ds ν)]`.

On each level set of `f` in `C` the kernel is constant, and the rest of `L` is measurable for the
past joined with the outside of that level set, so the identity is integration by parts for one
count, summed over the levels.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace LevyStochCalc.Poisson

universe u v w

variable {Ω : Type u} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {E : Type v}
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {ℱ : Filtration ℝ mΩ}

/-- The compensated integral `∑ x · Ñ(f = x)` of a simple function on `ℝ × E`. -/
noncomputable def simpleKernelIntegral (N : PoissonRandomMeasure P ν)
    (f : SimpleFunc (ℝ × E) ℝ) (ω : Ω) : ℝ :=
  ∑ x ∈ f.range, x * N.compensated (f ⁻¹' {x}) ω

/-- The compensated integral of a simple function whose nonzero levels have finite intensity is
square integrable. -/
theorem memLp_simpleKernelIntegral (N : PoissonRandomMeasure P ν) (f : SimpleFunc (ℝ × E) ℝ)
    (hf : ∀ x : ℝ, x ≠ 0 → referenceIntensity ν (f ⁻¹' {x}) ≠ ⊤) :
    MemLp (simpleKernelIntegral N f) 2 P := by
  refine memLp_finsetSum _ fun x _ => ?_
  by_cases hx : x = 0
  · simp [hx]
  · exact (Compensated.compensated_memLp N (f.measurableSet_fiber x) (hf x hx)).const_mul x

/-- The compensated count is measurable for a σ-algebra for which the count is. -/
theorem measurable_compensated_of {N : PoissonRandomMeasure P ν}
    {B : Set (ℝ × E)} (h : Measurable[m] fun ω => N.N ω B) :
    Measurable[m] fun ω => N.compensated B ω :=
  h.ennreal_toReal.sub_const _

/-- A region is the disjoint union of its intersections with the level sets of a simple
function. -/
private theorem biUnion_level (f : SimpleFunc (ℝ × E) ℝ) (C : Set (ℝ × E)) :
    (⋃ x ∈ f.range, C ∩ f ⁻¹' {x}) = C := by
  ext z
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
    exists_prop]
  exact ⟨fun ⟨_, _, h, _⟩ => h, fun h => ⟨f z, f.mem_range_self z, h, rfl⟩⟩

private theorem disjoint_level (f : SimpleFunc (ℝ × E) ℝ) (C : Set (ℝ × E)) {x y : ℝ}
    (hxy : x ≠ y) : Disjoint (C ∩ f ⁻¹' {x}) (C ∩ f ⁻¹' {y}) :=
  Set.disjoint_left.mpr fun _ h h' => hxy (h.2.symm.trans h'.2)

/-- The compensated count of a region is the sum over the level sets of a simple function. -/
private theorem compensated_eq_sum_level (N : PoissonRandomMeasure P ν)
    (f : SimpleFunc (ℝ × E) ℝ) {C : Set (ℝ × E)} (hC : MeasurableSet C)
    (hCfin : referenceIntensity ν C ≠ ⊤) :
    ∀ᵐ ω ∂P, N.compensated C ω = ∑ x ∈ f.range, N.compensated (C ∩ f ⁻¹' {x}) ω := by
  have hsum : ∀ μ : Measure (ℝ × E), μ C ≠ ⊤ →
      (μ C).toReal = ∑ x ∈ f.range, (μ (C ∩ f ⁻¹' {x})).toReal := by
    intro μ hμ
    conv_lhs => rw [← biUnion_level f C]
    rw [measure_biUnion_finset (fun x _ y _ hxy => disjoint_level f C hxy)
      (fun x _ => hC.inter (f.measurableSet_fiber x)), ENNReal.toReal_sum]
    exact fun x _ => ne_top_of_le_ne_top hμ (measure_mono Set.inter_subset_left)
  filter_upwards [N.integer_valued hC hCfin] with ω hω
  obtain ⟨n, hn⟩ := hω
  simp only [PoissonRandomMeasure.compensated, Finset.sum_sub_distrib]
  rw [hsum (N.N ω) (by rw [hn]; exact ENNReal.natCast_ne_top n), hsum _ hCfin]

/-- An integral over a region of a function of a simple function is a sum over its levels. -/
private theorem setIntegral_comp_eq_sum_level (f : SimpleFunc (ℝ × E) ℝ) {C : Set (ℝ × E)}
    (hC : MeasurableSet C) {μ : Measure (ℝ × E)} (hμ : μ C ≠ ⊤) (φ : ℝ → ℝ) :
    ∫ z in C, φ (f z) ∂μ = ∑ x ∈ f.range, (μ (C ∩ f ⁻¹' {x})).toReal * φ x := by
  have hm : ∀ x, MeasurableSet (C ∩ f ⁻¹' {x}) := fun x => hC.inter (f.measurableSet_fiber x)
  have hfin : ∀ x, μ (C ∩ f ⁻¹' {x}) ≠ ⊤ := fun x =>
    ne_top_of_le_ne_top hμ (measure_mono Set.inter_subset_left)
  have hEq : ∀ x, Set.EqOn (fun z => φ (f z)) (fun _ => φ x) (C ∩ f ⁻¹' {x}) :=
    fun x z hz => congrArg φ hz.2
  conv_lhs => rw [← biUnion_level f C]
  rw [integral_biUnion_finset f.range (fun x _ => hm x)
    (fun x _ y _ hxy => disjoint_level f C hxy)
    (fun x _ => (integrableOn_const (hfin x)).congr_fun (hEq x).symm (hm x))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [setIntegral_congr_fun (hm x) (hEq x), setIntegral_const, smul_eq_mul, Measure.real]

/-- **The add-one-point pairing for a simple kernel.** -/
theorem IsPoissonFiltration.integral_mul_comp_simple_mul_compensated
    {N : PoissonRandomMeasure.{u, v, w} P ν} (hℱ : IsPoissonFiltration N ℱ) {p : ℝ} (hp : 0 ≤ p)
    {C : Set (ℝ × E)} (hC : MeasurableSet C) (hCp : C ⊆ Set.Ioi p ×ˢ Set.univ)
    (hCfin : referenceIntensity ν C ≠ ⊤) (f : SimpleFunc (ℝ × E) ℝ)
    (hf : ∀ x : ℝ, x ≠ 0 → referenceIntensity ν (f ⁻¹' {x}) ≠ ⊤)
    {G ℓ : Ω → ℝ} (hG : Measurable[ℱ p] G) {M : ℝ} (hGb : ∀ ω, |G ω| ≤ M)
    (hℓ : Measurable[ℱ p] ℓ) (hℓ2 : MemLp ℓ 2 P) {F : ℝ → ℝ} {K : ℝ≥0}
    (hF : LipschitzWith K F) :
    ∫ ω, G ω * F (ℓ ω + simpleKernelIntegral N f ω) * N.compensated C ω ∂P
      = ∫ ω, G ω * ∫ z in C, (F (ℓ ω + simpleKernelIntegral N f ω + f z)
          - F (ℓ ω + simpleKernelIntegral N f ω)) ∂(referenceIntensity ν) ∂P := by
  classical
  set L : Ω → ℝ := fun ω => ℓ ω + simpleKernelIntegral N f ω with hL
  have hL2 : MemLp L 2 P := hℓ2.add (memLp_simpleKernelIntegral N f hf)
  have hGm : Measurable G := hG.mono (ℱ.le p) le_rfl
  have hGnorm : ∀ᵐ ω ∂P, ‖G ω‖ ≤ M := Eventually.of_forall hGb
  set A : ℝ → Set (ℝ × E) := fun x => C ∩ f ⁻¹' {x} with hA
  have hAm : ∀ x, MeasurableSet (A x) := fun x => hC.inter (f.measurableSet_fiber x)
  have hAfin : ∀ x, referenceIntensity ν (A x) ≠ ⊤ := fun x =>
    ne_top_of_le_ne_top hCfin (measure_mono Set.inter_subset_left)
  -- one level set
  have hone : ∀ x ∈ f.range, ∫ ω, G ω * F (L ω) * N.compensated (A x) ω ∂P
      = (referenceIntensity ν (A x)).toReal * ∫ ω, G ω * (F (L ω + x) - F (L ω)) ∂P := by
    intro x hx
    set X : Ω → ℝ := fun ω => ℓ ω + ∑ y ∈ f.range, y * N.compensated (f ⁻¹' {y} \ A x) ω with hX
    have hXm : Measurable[futureOutside N p (A x) ⊔ ℱ p] X := by
      refine (hℓ.mono le_sup_right le_rfl).add ?_
      refine Finset.measurable_sum _ fun y _ => Measurable.const_mul ?_ y
      exact measurable_compensated_of (hℱ.measurable_pastOutside p
        ((f.measurableSet_fiber y).diff (hAm x)) disjoint_sdiff_self_left)
    have hX2 : MemLp X 2 P := by
      refine hℓ2.add (memLp_finsetSum _ fun y _ => ?_)
      by_cases hy : y = 0
      · simp [hy]
      · exact (Compensated.compensated_memLp N ((f.measurableSet_fiber y).diff (hAm x))
          (ne_top_of_le_ne_top (hf y hy) (measure_mono Set.sdiff_subset))).const_mul y
    have hsplit : ∀ᵐ ω ∂P, L ω = X ω + x * N.compensated (A x) ω := by
      have hxlev : ∀ᵐ ω ∂P, x * N.compensated (f ⁻¹' {x}) ω
          = x * N.compensated (f ⁻¹' {x} \ A x) ω + x * N.compensated (A x) ω := by
        by_cases hx0 : x = 0
        · simp [hx0]
        have hU : f ⁻¹' {x} \ A x ∪ A x = f ⁻¹' {x} :=
          Set.sdiff_union_of_subset Set.inter_subset_right
        filter_upwards [Compensated.compensated_union_ae N ((f.measurableSet_fiber x).diff (hAm x))
          (hAm x) disjoint_sdiff_self_left
          (ne_top_of_le_ne_top (hf x hx0) (measure_mono Set.sdiff_subset)) (hAfin x)] with ω hω
        rw [hU] at hω
        rw [hω]
        ring
      filter_upwards [hxlev] with ω hω
      have hrest : ∀ y ∈ f.range.erase x, y * N.compensated (f ⁻¹' {y} \ A x) ω
          = y * N.compensated (f ⁻¹' {y}) ω := by
        intro y hy
        have hd : f ⁻¹' {y} \ A x = f ⁻¹' {y} :=
          sdiff_eq_left.mpr (Set.disjoint_left.mpr fun z hz hz' =>
            (Finset.ne_of_mem_erase hy) (hz.symm.trans hz'.2))
        rw [hd]
      simp only [hL, hX, simpleKernelIntegral]
      rw [← Finset.add_sum_erase _ _ hx, ← Finset.add_sum_erase _ _ hx,
        Finset.sum_congr rfl hrest, hω]
      ring
    have hmain := N.integral_mul_comp_mul_compensated (hAm x) (hAfin x)
      (sup_le (futureOutside_le N p (A x)) (ℱ.le p))
      (hℱ.indep_pastOutside hp (hAm x) (Set.inter_subset_left.trans hCp))
      (hG.mono le_sup_right le_rfl) hGb hXm hX2 hF x
    have e1 : ∫ ω, G ω * F (L ω) * N.compensated (A x) ω ∂P
        = ∫ ω, G ω * F (X ω + x * N.compensated (A x) ω) * N.compensated (A x) ω ∂P :=
      integral_congr_ae (by filter_upwards [hsplit] with ω hω; rw [hω])
    have e2 : ∫ ω, G ω * (F (L ω + x) - F (L ω)) ∂P
        = ∫ ω, G ω * (F (X ω + x * N.compensated (A x) ω + x)
            - F (X ω + x * N.compensated (A x) ω)) ∂P :=
      integral_congr_ae (by filter_upwards [hsplit] with ω hω; rw [hω])
    rw [e1, e2, hmain]
  -- the sum over the levels
  have hi1 : ∀ x ∈ f.range,
      Integrable (fun ω => G ω * F (L ω) * N.compensated (A x) ω) P := by
    intro x _
    have h := ((memLp_two_comp_lipschitz hF hL2).integrable_mul
      (Compensated.compensated_memLp N (hAm x) (hAfin x))).bdd_mul hGm.aestronglyMeasurable hGnorm
    refine h.congr (Eventually.of_forall fun ω => ?_)
    simp only [Pi.mul_apply]
    ring
  have hi2 : ∀ x, Integrable (fun ω => G ω * (F (L ω + x) - F (L ω))) P := fun x =>
    (((memLp_two_comp_lipschitz hF (hL2.add (memLp_const x))).sub
      (memLp_two_comp_lipschitz hF hL2)).integrable (by norm_num)).bdd_mul
      hGm.aestronglyMeasurable hGnorm
  have hleft : ∫ ω, G ω * F (L ω) * N.compensated C ω ∂P
      = ∑ x ∈ f.range, ∫ ω, G ω * F (L ω) * N.compensated (A x) ω ∂P := by
    rw [← integral_finsetSum _ hi1]
    refine integral_congr_ae ?_
    filter_upwards [compensated_eq_sum_level N f hC hCfin] with ω hω
    rw [hω, Finset.mul_sum]
  have hright : ∫ ω, G ω * ∫ z in C, (F (L ω + f z) - F (L ω)) ∂(referenceIntensity ν) ∂P
      = ∑ x ∈ f.range, (referenceIntensity ν (A x)).toReal
          * ∫ ω, G ω * (F (L ω + x) - F (L ω)) ∂P := by
    rw [Finset.sum_congr rfl fun x _ => (integral_const_mul (referenceIntensity ν (A x)).toReal
        fun ω => G ω * (F (L ω + x) - F (L ω))).symm,
      ← integral_finsetSum _ fun x _ => (hi2 x).const_mul _]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [setIntegral_comp_eq_sum_level f hC hCfin (fun x => F (L ω + x) - F (L ω)),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  exact hleft.trans ((Finset.sum_congr rfl hone).trans hright.symm)

end LevyStochCalc.Poisson
