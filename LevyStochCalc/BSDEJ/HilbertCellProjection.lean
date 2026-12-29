/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.BSDEJ.HilbertCellConvergence

/-!
# Weak projections onto the progressively measurable processes

Let `V` and `Ψ` be square-integrable processes on `[0, T]` with values in a real Hilbert space,
whose conditional cell integrals agree:

`𝔼[∫_p^q V_s ds | ℱ_p] = 𝔼[∫_p^q Ψ_s ds | ℱ_p]` for `0 ≤ p < q ≤ T`.

Then `𝔼 ∫_a^b ⟪V_s, W_s⟫ ds = 𝔼 ∫_a^b ⟪Ψ_s, W_s⟫ ds` for every progressively measurable `W` of
finite energy and every `[a, b] ⊆ [0, T]`. In particular a progressively measurable `V` is the
orthogonal projection of `Ψ` in `L²(P ⊗ ds)` onto the progressively measurable processes. The
hypothesis gives the identity when `W` is replaced by its conditional cell averages on a uniform
grid, and these converge to `W` in `L²(P ⊗ ds)`.

The equality of conditional cell integrals can be tested against a separating set of vectors; for
`L²(ν)` the indicators of the sets of finite measure suffice.

## Main statements

* `integral_inner_eq_of_condExp_cell_eq` — the orthogonality relation.
* `condExp_ae_eq_of_setIntegral_inner_eq` — testing against a separating set of vectors.
* `condExp_cell_ae_eq_of_setIntegral_indicator_eq` — testing in `L²(ν)` against sets of finite
  measure.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LevyStochCalc.BSDEJ.HilbertCell

open LevyStochCalc.Probability (ProgressivelyMeasurable)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {ℱ : Filtration ℝ mΩ} {P : Measure Ω} {T : ℝ}
  {N : ℕ} {V Ψ D W : Ω → ℝ → H} {a b : ℝ}

/-! ### The product measure on a cell -/

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- The energy on a set of times is the squared norm on the product space. -/
theorem lintegral_prod_restrict_enorm_sq [SFinite P]
    (hV : StronglyMeasurable (Function.uncurry V)) (S : Set ℝ) :
    ∫⁻ p, ‖V p.1 p.2‖ₑ ^ 2 ∂(P.prod (volume.restrict S))
      = ∫⁻ ω, ∫⁻ s in S, ‖V ω s‖ₑ ^ 2 ∂volume ∂P :=
  lintegral_prod _ (measurable_enorm_sq hV).aemeasurable

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- A process of finite energy on a set of times lies in `L²` of the product space. -/
theorem memLp_prod_restrict [SFinite P] (hV : StronglyMeasurable (Function.uncurry V)) {S : Set ℝ}
    (hq : ∫⁻ ω, ∫⁻ s in S, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤) :
    MemLp (fun p : Ω × ℝ => V p.1 p.2) 2 (P.prod (volume.restrict S)) :=
  memLp_two_of_lintegral_enorm_sq_lt_top hV.aestronglyMeasurable
    ((lintegral_prod_restrict_enorm_sq hV S).trans_lt hq)

/-- The product measure over a Borel set of times is a restriction of the one over a larger set. -/
theorem prod_restrict_eq_restrict [SFinite P] {S S' : Set ℝ} (hS : MeasurableSet S)
    (h : S ⊆ S') : P.prod (volume.restrict S)
      = (P.prod (volume.restrict S')).restrict (Prod.snd ⁻¹' S) := by
  rw [← Set.univ_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.restrict_restrict hS, Set.inter_eq_left.mpr h]

/-- The product measure over a Borel set of times is monotone in the set. -/
theorem prod_restrict_mono [SFinite P] {S S' : Set ℝ} (hS : MeasurableSet S) (h : S ⊆ S') :
    P.prod (volume.restrict S) ≤ P.prod (volume.restrict S') := by
  rw [prod_restrict_eq_restrict hS h]
  exact Measure.restrict_le_self

/-- The product measure on the horizon is the sum of the product measures on the grid cells. -/
theorem prod_restrict_eq_sum [SFinite P] (hT : 0 ≤ T) (hN : N ≠ 0) :
    P.prod (volume.restrict (Set.Icc 0 T))
      = ∑ i ∈ Finset.range N,
          P.prod (volume.restrict (Set.Icc (gridPt T N i) (gridPt T N (i + 1)))) := by
  ext A hA
  have hm : Measurable (A.indicator (1 : Ω × ℝ → ℝ≥0∞)) := measurable_one.indicator hA
  have h : ∀ S : Set ℝ, (P.prod (volume.restrict S)) A
      = ∫⁻ ω, ∫⁻ s in S, A.indicator (1 : Ω × ℝ → ℝ≥0∞) (ω, s) ∂volume ∂P := fun S => by
    rw [← lintegral_indicator_one hA, lintegral_prod _ hm.aemeasurable]
  rw [Measure.finsetSum_apply, h]
  simp_rw [h]
  exact (sum_lintegral_cells (G := fun ω s => A.indicator 1 (ω, s)) hm hT hN).symm

/-! ### Orthogonality -/

/-- The pairing of a process on a cell with a random variable is the pairing of its cell
integral. -/
theorem integral_inner_cell_fst [IsFiniteMeasure P]
    (hD : StronglyMeasurable (Function.uncurry D))
    (hDq : ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖D ω s‖ₑ ^ 2 ∂volume ∂P < ⊤) {A : Ω → H}
    (hA2 : MemLp A 2 P) :
    ∫ p, inner ℝ (D p.1 p.2) (A p.1) ∂(P.prod (volume.restrict (Set.Icc a b)))
      = ∫ ω, inner ℝ (A ω) (∫ s in Set.Icc a b, D ω s) ∂P := by
  have hA2' : MemLp (fun p : Ω × ℝ => A p.1) 2 (P.prod (volume.restrict (Set.Icc a b))) :=
    hA2.comp_fst _
  rw [integral_prod _ (integrable_inner_of_memLp (memLp_prod_restrict hD hDq) hA2')]
  refine integral_congr_ae ?_
  filter_upwards [ae_memLp_section hD hDq] with ω hω
  simp_rw [real_inner_comm (A ω)]
  exact integral_inner (hω.integrable one_le_two) _

/-- If the conditional cell integral of `D` vanishes then `D` is orthogonal on the cell to every
square-integrable random variable measurable at the left end. -/
theorem integral_inner_cell_eq_zero [IsFiniteMeasure P]
    (hD : StronglyMeasurable (Function.uncurry D))
    (hDq : ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖D ω s‖ₑ ^ 2 ∂volume ∂P < ⊤)
    (h0 : P[fun ω => ∫ s in Set.Icc a b, D ω s | ℱ a] =ᵐ[P] 0) {A : Ω → H}
    (hA : AEStronglyMeasurable[ℱ a] A P) (hA2 : MemLp A 2 P) :
    ∫ p, inner ℝ (D p.1 p.2) (A p.1) ∂(P.prod (volume.restrict (Set.Icc a b))) = 0 := by
  rw [integral_inner_cell_fst hD hDq hA2,
    integral_inner_condExp (ℱ.le a) hA hA2 (memLp_setIntegral_Icc hD hDq)]
  refine integral_eq_zero_of_ae (h0.mono fun ω hω => ?_)
  simp [hω]

omit [CompleteSpace H] in
/-- Young's inequality for the pairing of two `L²` functions. -/
theorem abs_integral_inner_le_young {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {f g : α → H} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {ε : ℝ} (hε : 0 < ε) :
    |∫ x, inner ℝ (f x) (g x) ∂μ| ≤ ε * ∫ x, ‖f x‖ ^ 2 ∂μ + ε⁻¹ * ∫ x, ‖g x‖ ^ 2 ∂μ := by
  have hf2 := (hf.integrable_norm_pow two_ne_zero).const_mul ε
  have hg2 := (hg.integrable_norm_pow two_ne_zero).const_mul ε⁻¹
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hf2 hg2]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (integrable_inner_of_memLp hf hg).abs (hf2.add hg2) fun x => ?_)
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h1 : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
  have h2 : 0 < ε⁻¹ := inv_pos.mpr hε
  have h3 : 0 ≤ ε * (‖f x‖ - ε⁻¹ * ‖g x‖) ^ 2 := by positivity
  have h4 : ε * (‖f x‖ - ε⁻¹ * ‖g x‖) ^ 2
      = ε * ‖f x‖ ^ 2 - 2 * (ε * ε⁻¹) * (‖f x‖ * ‖g x‖) + (ε * ε⁻¹) * (ε⁻¹ * ‖g x‖ ^ 2) := by
    ring
  rw [h4, h1] at h3
  have h5 : 0 ≤ ‖f x‖ * ‖g x‖ := by positivity
  change ‖f x‖ * ‖g x‖ ≤ ε * ‖f x‖ ^ 2 + ε⁻¹ * ‖g x‖ ^ 2
  linarith

/-- **A process with vanishing conditional cell integrals is orthogonal to the progressively
measurable processes** in `L²(P ⊗ ds)` on the horizon. -/
theorem integral_inner_eq_zero_of_condExp_cell [IsFiniteMeasure P] (hT : 0 < T)
    (hD : StronglyMeasurable (Function.uncurry D))
    (hDq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖D ω s‖ₑ ^ 2 ∂volume ∂P < ⊤)
    (h0 : ∀ p q, 0 ≤ p → p < q → q ≤ T → P[fun ω => ∫ s in Set.Icc p q, D ω s | ℱ p] =ᵐ[P] 0)
    (hW : StronglyMeasurable (Function.uncurry W)) (hWp : ProgressivelyMeasurable ℱ W)
    (hWq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖W ω s‖ₑ ^ 2 ∂volume ∂P < ⊤) :
    ∫ p, inner ℝ (D p.1 p.2) (W p.1 p.2) ∂(P.prod (volume.restrict (Set.Icc 0 T))) = 0 := by
  set π := P.prod (volume.restrict (Set.Icc 0 T)) with hπ
  set I := ∫ p, inner ℝ (D p.1 p.2) (W p.1 p.2) ∂π with hI
  set E := ∫ p, ‖D p.1 p.2‖ ^ 2 ∂π with hE
  have hDL := memLp_prod_restrict hD hDq
  have hWL := memLp_prod_restrict hW hWq
  -- the bound on a grid of `N` steps
  have key : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, N ≠ 0 →
      |I| ≤ ε * E + ε⁻¹ * (cellDefect ℱ P T N W).toReal := by
    intro ε hε N hN
    set μ : ℕ → Measure (Ω × ℝ) := fun i =>
      P.prod (volume.restrict (Set.Icc (gridPt T N i) (gridPt T N (i + 1)))) with hμ
    set A : ℕ → Ω → H := fun i => cellAvg ℱ P W (gridPt T N i) (gridPt T N (i + 1)) with hA
    have hsum : π = ∑ i ∈ Finset.range N, μ i := prod_restrict_eq_sum hT.le hN
    have hle : ∀ i ∈ Finset.range N, μ i ≤ π := fun i hi =>
      prod_restrict_mono measurableSet_Icc (Icc_gridPt_subset hT.le (Finset.mem_range.mp hi))
    have hAL : ∀ i ∈ Finset.range N, MemLp (fun p : Ω × ℝ => A i p.1) 2 (μ i) := fun i hi =>
      (memLp_cellAvg hW ((lintegral_cell_le_horizon hT.le (Finset.mem_range.mp hi) W).trans_lt
        hWq)).comp_fst _
    have hcell : ∀ i ∈ Finset.range N, |∫ p, inner ℝ (D p.1 p.2) (W p.1 p.2) ∂(μ i)|
        ≤ ε * ∫ p, ‖D p.1 p.2‖ ^ 2 ∂(μ i)
          + ε⁻¹ * ∫ p, ‖W p.1 p.2 - A i p.1‖ ^ 2 ∂(μ i) := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hDi : MemLp (fun p : Ω × ℝ => D p.1 p.2) 2 (μ i) := hDL.mono_measure (hle i hi)
      have hWi : MemLp (fun p : Ω × ℝ => W p.1 p.2) 2 (μ i) := hWL.mono_measure (hle i hi)
      have hlt : gridPt T N i < gridPt T N (i + 1) := by
        rw [gridPt_succ]
        have : 0 < T / N := div_pos hT (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))
        linarith
      have hz := integral_inner_cell_eq_zero (ℱ := ℱ) (A := A i) hD
        ((lintegral_cell_le_horizon hT.le hi' D).trans_lt hDq)
        (h0 _ _ (gridPt_nonneg hT.le N i) hlt (gridPt_le hT.le hi'))
        stronglyMeasurable_cellAvg.aestronglyMeasurable
        (memLp_cellAvg hW ((lintegral_cell_le_horizon hT.le hi' W).trans_lt hWq))
      have hsub : ∫ p, inner ℝ (D p.1 p.2) (W p.1 p.2) ∂(μ i)
          = ∫ p, inner ℝ (D p.1 p.2) (W p.1 p.2 - A i p.1) ∂(μ i) := by
        simp_rw [inner_sub_right]
        rw [integral_sub (integrable_inner_of_memLp hDi hWi)
          (integrable_inner_of_memLp hDi (hAL i hi)), hz, sub_zero]
      rw [hsub]
      exact abs_integral_inner_le_young hDi (hWi.sub (hAL i hi)) hε
    have hItot : I = ∑ i ∈ Finset.range N, ∫ p, inner ℝ (D p.1 p.2) (W p.1 p.2) ∂(μ i) := by
      rw [hI, hsum, integral_finsetSum_measure fun i hi =>
        (integrable_inner_of_memLp hDL hWL).mono_measure (hle i hi)]
    have hEtot : E = ∑ i ∈ Finset.range N, ∫ p, ‖D p.1 p.2‖ ^ 2 ∂(μ i) := by
      rw [hE, hsum, integral_finsetSum_measure fun i hi =>
        (hDL.integrable_norm_pow two_ne_zero).mono_measure (hle i hi)]
    have hdef : ∀ i ∈ Finset.range N, ENNReal.ofReal (∫ p, ‖W p.1 p.2 - A i p.1‖ ^ 2 ∂(μ i))
        = ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
            ‖W ω s - A i ω‖ₑ ^ 2 ∂volume ∂P := by
      intro i hi
      have h := lintegral_enorm_sq_eq_ofReal ((hWL.mono_measure (hle i hi)).sub (hAL i hi))
      simp only [Pi.sub_apply] at h
      rw [← h]
      exact lintegral_prod _ (measurable_cellDefect_integrand hW _ _).aemeasurable
    have hDtot : (cellDefect ℱ P T N W).toReal
        = ∑ i ∈ Finset.range N, ∫ p, ‖W p.1 p.2 - A i p.1‖ ^ 2 ∂(μ i) := by
      rw [cellDefect, ← Finset.sum_congr rfl hdef, ← ENNReal.ofReal_sum_of_nonneg fun i _ =>
        integral_nonneg fun p => by positivity]
      exact ENNReal.toReal_ofReal
        (Finset.sum_nonneg fun i _ => integral_nonneg fun p => by positivity)
    rw [hItot, hEtot, hDtot, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hcell)
  -- pass to the limit in the grid, then in `ε`
  have hlim : ∀ ε : ℝ, 0 < ε → |I| ≤ ε * E := by
    intro ε hε
    have ht : Tendsto (fun N => ε * E + ε⁻¹ * (cellDefect ℱ P T N W).toReal) atTop
        (𝓝 (ε * E + ε⁻¹ * 0)) :=
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (tendsto_cellDefect hT hW hWp hWq)).const_mul _ |>.const_add _
    rw [mul_zero, add_zero] at ht
    exact ge_of_tendsto ht ((eventually_ne_atTop 0).mono fun N hN => key ε hε N hN)
  have hz : Tendsto (fun ε : ℝ => ε * E) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => ε * E) (𝓝 0) (𝓝 (0 * E)) := tendsto_id.mul_const E
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact abs_nonpos_iff.mp (ge_of_tendsto hz (eventually_mem_nhdsWithin.mono fun ε hε => hlim ε hε))

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- The restriction of a progressively measurable process to a Borel set of times is
progressively measurable. -/
theorem progressivelyMeasurable_indicator_time (hW : ProgressivelyMeasurable ℱ W) {S : Set ℝ}
    (hS : MeasurableSet S) : ProgressivelyMeasurable ℱ fun ω => S.indicator (W ω) := by
  intro t
  letI : MeasurableSpace Ω := ℱ t
  have heq : (fun p : Ω × ℝ => (Set.Iic t).indicator (S.indicator (W p.1)) p.2)
      = (Prod.snd ⁻¹' S).indicator fun p : Ω × ℝ => (Set.Iic t).indicator (W p.1) p.2 := by
    funext p
    by_cases hp : p.2 ∈ S
    · rw [Set.indicator_of_mem (show p ∈ Prod.snd ⁻¹' S from hp)]
      simp [Set.indicator_apply, hp]
    · rw [Set.indicator_of_notMem (show p ∉ Prod.snd ⁻¹' S from hp)]
      simp [Set.indicator_apply, hp]
  rw [heq]
  exact (hW t).indicator (measurable_snd hS)

/-- **The orthogonality relation of a weak projection.** If the conditional cell integrals of
`V` and `Ψ` agree on every cell of `[0, T]`, then `V` and `Ψ` have the same pairing on
`Ω × [a, b]`, `[a, b] ⊆ [0, T]`, with every progressively measurable `W` of finite energy. -/
theorem integral_inner_eq_of_condExp_cell_eq [IsFiniteMeasure P] (hT : 0 < T)
    (hV : StronglyMeasurable (Function.uncurry V)) (hΨ : StronglyMeasurable (Function.uncurry Ψ))
    (hVq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤)
    (hΨq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖Ψ ω s‖ₑ ^ 2 ∂volume ∂P < ⊤)
    (hproj : ∀ p q, 0 ≤ p → p < q → q ≤ T →
      P[fun ω => ∫ s in Set.Icc p q, V ω s | ℱ p]
        =ᵐ[P] P[fun ω => ∫ s in Set.Icc p q, Ψ ω s | ℱ p])
    (hW : StronglyMeasurable (Function.uncurry W)) (hWp : ProgressivelyMeasurable ℱ W)
    (hWq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖W ω s‖ₑ ^ 2 ∂volume ∂P < ⊤)
    (ha : 0 ≤ a) (hb : b ≤ T) :
    ∫ p, inner ℝ (V p.1 p.2) (W p.1 p.2) ∂(P.prod (volume.restrict (Set.Icc a b)))
      = ∫ p, inner ℝ (Ψ p.1 p.2) (W p.1 p.2) ∂(P.prod (volume.restrict (Set.Icc a b))) := by
  have hsubset : Set.Icc a b ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ha hb
  have hVL := memLp_prod_restrict hV hVq
  have hΨL := memLp_prod_restrict hΨ hΨq
  have hWL := memLp_prod_restrict hW hWq
  have hmono : P.prod (volume.restrict (Set.Icc a b)) ≤ P.prod (volume.restrict (Set.Icc 0 T)) :=
    prod_restrict_mono measurableSet_Icc hsubset
  have hDm : StronglyMeasurable (Function.uncurry fun ω s => V ω s - Ψ ω s) := hV.sub hΨ
  have hDq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V ω s - Ψ ω s‖ₑ ^ 2 ∂volume ∂P < ⊤ := by
    have h := lintegral_enorm_sq_eq_ofReal (hVL.sub hΨL)
    simp only [Pi.sub_apply] at h
    rw [← lintegral_prod_restrict_enorm_sq hDm, h]
    exact ENNReal.ofReal_lt_top
  have h0 : ∀ p q, 0 ≤ p → p < q → q ≤ T →
      P[fun ω => ∫ s in Set.Icc p q, (V ω s - Ψ ω s) | ℱ p] =ᵐ[P] 0 := by
    intro p q hp hpq hq
    have hs : Set.Icc p q ⊆ Set.Icc 0 T := Set.Icc_subset_Icc hp hq
    have hVc : ∫⁻ ω, ∫⁻ s in Set.Icc p q, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤ :=
      (lintegral_mono fun _ => lintegral_mono_set hs).trans_lt hVq
    have hΨc : ∫⁻ ω, ∫⁻ s in Set.Icc p q, ‖Ψ ω s‖ₑ ^ 2 ∂volume ∂P < ⊤ :=
      (lintegral_mono fun _ => lintegral_mono_set hs).trans_lt hΨq
    have he : (fun ω => ∫ s in Set.Icc p q, (V ω s - Ψ ω s))
        =ᵐ[P] (fun ω => ∫ s in Set.Icc p q, V ω s) - fun ω => ∫ s in Set.Icc p q, Ψ ω s := by
      filter_upwards [ae_memLp_section hV hVc, ae_memLp_section hΨ hΨc] with ω h1 h2
      exact integral_sub (h1.integrable one_le_two) (h2.integrable one_le_two)
    filter_upwards [condExp_congr_ae (m := ℱ p) he,
      condExp_sub ((memLp_setIntegral_Icc hV hVc).integrable one_le_two)
        ((memLp_setIntegral_Icc hΨ hΨc).integrable one_le_two) (ℱ p),
      hproj p q hp hpq hq] with ω h1 h2 h3
    rw [h1, h2, Pi.sub_apply, h3, sub_self, Pi.zero_apply]
  have hW'eq : (Function.uncurry fun ω => (Set.Icc a b).indicator (W ω))
      = (Prod.snd ⁻¹' Set.Icc a b).indicator (Function.uncurry W) := by
    funext p
    exact Set.indicator_comp_right (g := Function.uncurry W) (s := Prod.snd ⁻¹' Set.Icc a b)
      (fun s => (p.1, s)) (x := p.2)
  have hW'q : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖(Set.Icc a b).indicator (W ω) s‖ₑ ^ 2 ∂volume ∂P
      < ⊤ := by
    refine (lintegral_mono fun ω => lintegral_mono fun s => ?_).trans_lt hWq
    exact pow_le_pow_left' (enorm_indicator_le_enorm_self _ _) 2
  have h := integral_inner_eq_zero_of_condExp_cell hT hDm hDq h0
    (hW'eq ▸ hW.indicator (measurable_snd measurableSet_Icc))
    (progressivelyMeasurable_indicator_time hWp measurableSet_Icc) hW'q
  have hrestr := prod_restrict_eq_restrict (P := P) measurableSet_Icc hsubset
  have hind : ∀ p : Ω × ℝ,
      inner ℝ (V p.1 p.2 - Ψ p.1 p.2) ((Set.Icc a b).indicator (W p.1) p.2)
        = (Prod.snd ⁻¹' Set.Icc a b).indicator
            (fun p : Ω × ℝ => inner ℝ (V p.1 p.2 - Ψ p.1 p.2) (W p.1 p.2)) p := by
    intro p
    by_cases hp : p.2 ∈ Set.Icc a b
    · rw [Set.indicator_of_mem (show p ∈ Prod.snd ⁻¹' Set.Icc a b from hp),
        Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem (show p ∉ Prod.snd ⁻¹' Set.Icc a b from hp),
        Set.indicator_of_notMem hp, inner_zero_right]
  simp_rw [hind] at h
  rw [integral_indicator (measurable_snd measurableSet_Icc), ← hrestr] at h
  simp_rw [inner_sub_left] at h
  rw [integral_sub (integrable_inner_of_memLp (hVL.mono_measure hmono) (hWL.mono_measure hmono))
    (integrable_inner_of_memLp (hΨL.mono_measure hmono) (hWL.mono_measure hmono))] at h
  exact sub_eq_zero.mp h

/-! ### Testing the conditional cell integrals -/

/-- **Conditional expectations tested against a separating set of vectors.** Two integrable
random variables with values in a Hilbert space whose pairings with every vector of a separating
set have the same integral over every event of `m` have the same conditional expectation. -/
theorem condExp_ae_eq_of_setIntegral_inner_eq [IsFiniteMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {X Y : Ω → H} (hX : Integrable X P) (hY : Integrable Y P) {S : Set H}
    (hS : ∀ x : H, (∀ h ∈ S, inner ℝ h x = 0) → x = 0)
    (heq : ∀ h ∈ S, ∀ A, MeasurableSet[m] A →
      ∫ ω in A, inner ℝ h (X ω) ∂P = ∫ ω in A, inner ℝ h (Y ω) ∂P) :
    P[X | m] =ᵐ[P] P[Y | m] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hY
    (fun A _ _ => integrable_condExp.integrableOn) (fun A hA _ => ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable
  rw [setIntegral_condExp hm hX hA, ← sub_eq_zero]
  refine hS _ fun h hh => ?_
  rw [inner_sub_right, ← integral_inner hX.integrableOn, ← integral_inner hY.integrableOn,
    heq h hh A hA, sub_self]

/-- **Conditional cell integrals in `L²(ν)` tested against sets of finite measure.** Two
`L²(ν)`-valued processes of finite energy on the cell `[p, q]` with

`𝔼[1_A ∫_p^q ∫_B V_s dν ds] = 𝔼[1_A ∫_p^q ∫_B Ψ_s dν ds]`

for all `A ∈ ℱ_p` and all measurable `B` of finite measure have the same conditional cell
integral on `[p, q]`. -/
theorem condExp_cell_ae_eq_of_setIntegral_indicator_eq [IsFiniteMeasure P] {E : Type*}
    [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν] {V Ψ : Ω → ℝ → Lp ℝ 2 ν} {p q : ℝ}
    (hV : StronglyMeasurable (Function.uncurry V)) (hΨ : StronglyMeasurable (Function.uncurry Ψ))
    (hVq : ∫⁻ ω, ∫⁻ s in Set.Icc p q, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤)
    (hΨq : ∫⁻ ω, ∫⁻ s in Set.Icc p q, ‖Ψ ω s‖ₑ ^ 2 ∂volume ∂P < ⊤)
    (heq : ∀ A, MeasurableSet[ℱ p] A → ∀ B, MeasurableSet B → ν B < ⊤ →
      ∫ ω in A, ∫ s in Set.Icc p q, ∫ e in B, V ω s e ∂ν ∂volume ∂P
        = ∫ ω in A, ∫ s in Set.Icc p q, ∫ e in B, Ψ ω s e ∂ν ∂volume ∂P) :
    P[fun ω => ∫ s in Set.Icc p q, V ω s | ℱ p]
      =ᵐ[P] P[fun ω => ∫ s in Set.Icc p q, Ψ ω s | ℱ p] := by
  refine condExp_ae_eq_of_setIntegral_inner_eq (ℱ.le p)
    ((memLp_setIntegral_Icc hV hVq).integrable one_le_two)
    ((memLp_setIntegral_Icc hΨ hΨq).integrable one_le_two)
    (S := {h | ∃ (B : Set E) (hB : MeasurableSet B) (hνB : ν B < ⊤),
      h = indicatorConstLp 2 hB hνB.ne (1 : ℝ)}) (fun x hx => ?_) ?_
  · refine (Lp.eq_zero_iff_ae_eq_zero).mpr ?_
    refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
      (fun B hB hνB => ?_) fun B hB hνB => ?_
    · haveI : IsFiniteMeasure (ν.restrict B) := ⟨by rwa [Measure.restrict_apply_univ]⟩
      exact ((Lp.memLp x).restrict B).integrable one_le_two
    · rw [← L2.inner_indicatorConstLp_one (𝕜 := ℝ) hB hνB.ne x]
      exact hx _ ⟨B, hB, hνB, rfl⟩
  · rintro _ ⟨B, hB, hνB, rfl⟩ A hA
    have hin : ∀ {F : Ω → ℝ → Lp ℝ 2 ν}, StronglyMeasurable (Function.uncurry F) →
        ∫⁻ ω, ∫⁻ s in Set.Icc p q, ‖F ω s‖ₑ ^ 2 ∂volume ∂P < ⊤ →
        ∫ ω in A, inner ℝ (indicatorConstLp 2 hB hνB.ne (1 : ℝ)) (∫ s in Set.Icc p q, F ω s) ∂P
          = ∫ ω in A, ∫ s in Set.Icc p q, ∫ e in B, F ω s e ∂ν ∂volume ∂P := by
      intro F hF hFq
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [ae_memLp_section hF hFq] with ω hω
      rw [← integral_inner (hω.integrable one_le_two)]
      exact integral_congr_ae (ae_of_all _ fun s => L2.inner_indicatorConstLp_one hB hνB.ne _)
    rw [hin hV hVq, hin hΨ hΨq]
    exact heq A hA B hB hνB

end LevyStochCalc.BSDEJ.HilbertCell
