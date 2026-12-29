/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.BSDEJ.HilbertCellLagged
import LevyStochCalc.BSDEJ.HilbertCellDefect
import LevyStochCalc.Probability.Progressive

/-!
# The cell defect of a progressively measurable process vanishes

For a progressively measurable process `V` with values in a real Hilbert space and of finite energy
`𝔼 ∫_0^T ‖V_s‖² ds` on the horizon, the cell defect of its conditional cell averages vanishes as
the grid is refined:

`∑_{i < N} 𝔼 ∫_{t_i}^{t_{i+1}} ‖V_s − V̌_i‖² ds → 0` as `N → ∞`.

By Pythagoras for the conditional cell average it suffices to exhibit, on each cell, one
square-integrable `ℱ_{t_i}`-measurable competitor. The competitor is the lagged cell average
`τ⁻¹ ∫_{t_{i−1}}^{t_i} V^M_r dr` of the radial truncation `V^M = V 1_{‖V‖ ≤ M}`, which is
`ℱ_{t_i}`-measurable by progressive measurability. Then

`∑_i 𝔼 ∫_{t_i}^{t_{i+1}} ‖V_s − V̌_i‖² ds`
`  ≤ 2 𝔼 ∫_0^T ‖V − V^M‖² + 2 ∑_i 𝔼 ∫_{t_i}^{t_{i+1}} ‖V^M_s − V̄^M_i‖² ds`;

the first term is small for large `M`, uniformly in `N`, by dominated convergence, and for fixed
`M` the second tends to `0` by the pathwise convergence of the lagged averages of the bounded
paths of `V^M` and dominated convergence on the sample space.

## Main definitions

* `truncProc M V` — the radial truncation `V 1_{‖V‖ ≤ M}`.

## Main statements

* `stronglyMeasurable_lagAvg` — the lagged cell average of a progressive process on the `i`-th
  cell is strongly `ℱ_{t_i}`-measurable.
* `tendsto_cellDefect` — the cell defect of a progressive process of finite energy vanishes.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LevyStochCalc.BSDEJ.HilbertCell

open LevyStochCalc.Probability (ProgressivelyMeasurable)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {ℱ : Filtration ℝ mΩ} {P : Measure Ω} {T : ℝ}
  {N : ℕ} {V : Ω → ℝ → H}

/-- **The cells cover the horizon, in expectation**: for `T ≥ 0` and `N ≥ 1`,
`∑_{i < N} 𝔼 ∫_{t_i}^{t_{i+1}} G = 𝔼 ∫_0^T G` for a jointly measurable `G ≥ 0`. -/
theorem sum_lintegral_cells {G : Ω → ℝ → ℝ≥0∞} (hG : Measurable fun p : Ω × ℝ => G p.1 p.2)
    (hT : 0 ≤ T) (hN : N ≠ 0) :
    ∑ i ∈ Finset.range N,
        ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)), G ω s ∂volume ∂P
      = ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, G ω s ∂volume ∂P := by
  rw [← lintegral_finsetSum' _ fun i _ => hG.lintegral_prod_right'.aemeasurable]
  exact lintegral_congr fun ω => sum_setLIntegral_cells hT hN _

/-- `∫ (2 a + 2 b) = 2 ∫ a + 2 ∫ b` for almost everywhere measurable `a`, `b`. -/
theorem lintegral_two_mul_add {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {a b : α → ℝ≥0∞} (ha : AEMeasurable a μ) (hb : AEMeasurable b μ) :
    ∫⁻ x, (2 * a x + 2 * b x) ∂μ = 2 * ∫⁻ x, a x ∂μ + 2 * ∫⁻ x, b x ∂μ := by
  rw [lintegral_add_left' (ha.const_mul 2), lintegral_const_mul'' _ ha,
    lintegral_const_mul'' _ hb]

/-! ### Radial truncation -/

/-- The radial truncation `V 1_{‖V‖ ≤ M}` of a process at level `M`. -/
noncomputable def truncProc (M : ℝ) (V : Ω → ℝ → H) : Ω → ℝ → H := fun ω s =>
  if ‖V ω s‖ ≤ M then V ω s else 0

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem norm_truncProc_le {M : ℝ} (hM : 0 ≤ M) (ω : Ω) (s : ℝ) : ‖truncProc M V ω s‖ ≤ M := by
  unfold truncProc
  split_ifs with h
  · exact h
  · simpa using hM

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem uncurry_truncProc (M : ℝ) :
    Function.uncurry (truncProc M V)
      = {p : Ω × ℝ | ‖Function.uncurry V p‖ ≤ M}.indicator (Function.uncurry V) := by
  funext p
  simp only [Function.uncurry, truncProc, Set.indicator, Set.mem_setOf_eq]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- The truncation of a jointly strongly measurable process is jointly strongly measurable. -/
theorem stronglyMeasurable_truncProc (hV : StronglyMeasurable (Function.uncurry V)) (M : ℝ) :
    StronglyMeasurable (Function.uncurry (truncProc M V)) := by
  rw [uncurry_truncProc]
  exact hV.indicator (measurableSet_le hV.norm.measurable measurable_const)

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- The truncation of a progressively measurable process is progressively measurable. -/
theorem progressivelyMeasurable_truncProc
    (hV : ProgressivelyMeasurable ℱ V) {M : ℝ} (hM : 0 ≤ M) :
    ProgressivelyMeasurable ℱ (truncProc M V) := by
  intro t
  letI : MeasurableSpace Ω := ℱ t
  have heq : (fun p : Ω × ℝ => (Set.Iic t).indicator (truncProc M V p.1) p.2)
      = {p : Ω × ℝ | ‖(Set.Iic t).indicator (V p.1) p.2‖ ≤ M}.indicator
          fun p => (Set.Iic t).indicator (V p.1) p.2 := by
    funext p
    by_cases hp : p.2 ∈ Set.Iic t
    · simp only [Set.indicator_apply, Set.mem_setOf_eq, truncProc, hp, if_true]
    · simp [Set.indicator_of_notMem hp, hM]
  rw [heq]
  exact (hV t).indicator (measurableSet_le (hV t).norm.measurable measurable_const)

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem enorm_sub_truncProc_le (M : ℝ) (ω : Ω) (s : ℝ) :
    ‖V ω s - truncProc M V ω s‖ₑ ≤ ‖V ω s‖ₑ := by
  unfold truncProc
  split_ifs <;> simp

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem sub_truncProc_eq_zero {M : ℝ} {ω : Ω} {s : ℝ} (h : ‖V ω s‖ ≤ M) :
    V ω s - truncProc M V ω s = 0 := by
  simp [truncProc, h]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- **The truncation error vanishes**: for `V` jointly strongly measurable of finite energy on
`[0, T]`, `𝔼 ∫_0^T ‖V − V^M‖² → 0` as `M → ∞`. -/
theorem tendsto_truncProc [IsFiniteMeasure P] (hV : StronglyMeasurable (Function.uncurry V))
    (hq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤) :
    Tendsto (fun M : ℕ => ∫⁻ ω, ∫⁻ s in Set.Icc 0 T,
      ‖V ω s - truncProc M V ω s‖ₑ ^ 2 ∂volume ∂P) atTop (𝓝 0) := by
  have hmV : Measurable fun p : Ω × ℝ => ‖V p.1 p.2‖ₑ ^ 2 := hV.enorm.pow_const 2
  have hmE : ∀ M : ℕ, Measurable fun p : Ω × ℝ => ‖V p.1 p.2 - truncProc M V p.1 p.2‖ₑ ^ 2 :=
    fun M => ((hV.sub (stronglyMeasurable_truncProc hV M)).enorm).pow_const 2
  have hmEs : ∀ (M : ℕ) (ω : Ω), Measurable fun s => ‖V ω s - truncProc M V ω s‖ₑ ^ 2 :=
    fun M ω => (hmE M).comp measurable_prodMk_left
  have hmEo : ∀ M : ℕ, Measurable fun ω => ∫⁻ s in Set.Icc 0 T,
      ‖V ω s - truncProc M V ω s‖ₑ ^ 2 := fun M => (hmE M).lintegral_prod_right'
  have hmVo : Measurable fun ω => ∫⁻ s in Set.Icc 0 T, ‖V ω s‖ₑ ^ 2 := hmV.lintegral_prod_right'
  have hpath : ∀ᵐ ω ∂P, Tendsto (fun M : ℕ => ∫⁻ s in Set.Icc 0 T,
      ‖V ω s - truncProc M V ω s‖ₑ ^ 2) atTop (𝓝 0) := by
    filter_upwards [ae_lt_top hmVo hq.ne] with ω hω
    have hlim : ∀ s, Tendsto (fun M : ℕ => ‖V ω s - truncProc M V ω s‖ₑ ^ 2) atTop (𝓝 0) := by
      intro s
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈‖V ω s‖⌉₊] with M hM
      have hle : ‖V ω s‖ ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hM)
      rw [sub_truncProc_eq_zero hle, enorm_zero, zero_pow two_ne_zero]
    have h := tendsto_lintegral_of_dominated_convergence (μ := volume.restrict (Set.Icc 0 T))
      (f := fun _ => 0) (fun s => ‖V ω s‖ₑ ^ 2) (fun M => hmEs M ω)
      (fun M => ae_of_all _ fun s => pow_le_pow_left' (enorm_sub_truncProc_le _ ω s) 2)
      hω.ne (ae_of_all _ hlim)
    simpa using h
  have h := tendsto_lintegral_of_dominated_convergence (μ := P) (f := fun _ => 0)
    (fun ω => ∫⁻ s in Set.Icc 0 T, ‖V ω s‖ₑ ^ 2) hmEo
    (fun M => ae_of_all _ fun ω => lintegral_mono fun s =>
      pow_le_pow_left' (enorm_sub_truncProc_le _ ω s) 2) hq.ne hpath
  simpa using h

/-! ### The lagged competitor -/

omit [CompleteSpace H] in
/-- **The lagged cell average of a progressive process is adapted**: on the `i`-th cell,
`ω ↦ τ⁻¹ ∫_{t_{i−1}}^{t_i} U_r(ω) dr` is strongly `ℱ_{t_i}`-measurable. -/
theorem stronglyMeasurable_lagAvg {U : Ω → ℝ → H}
    (hU : ProgressivelyMeasurable ℱ U) (i : ℕ) :
    StronglyMeasurable[ℱ (gridPt T N i)] fun ω => lagAvg T N (U ω) i := by
  unfold lagAvg
  split_ifs with hi
  · exact stronglyMeasurable_const
  refine StronglyMeasurable.const_smul ?_ _
  have heq : (fun ω => ∫ r in Set.Icc (gridPt T N (i - 1)) (gridPt T N i), U ω r)
      = fun ω => ∫ r in Set.Icc (gridPt T N (i - 1)) (gridPt T N i),
          (Set.Iic (gridPt T N i)).indicator (U ω) r := by
    funext ω
    refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
    exact (Set.indicator_of_mem (Set.mem_Iic.mpr hr.2) _).symm
  rw [heq]
  letI : MeasurableSpace Ω := ℱ (gridPt T N i)
  exact (hU (gridPt T N i)).integral_prod_right'

/-- The lagged competitor on the `i`-th cell: the lagged cell average of the truncation of `V` at
level `M`. -/
noncomputable def lagComp (T : ℝ) (M N i : ℕ) (V : Ω → ℝ → H) (ω : Ω) : H :=
  lagAvg T N (truncProc M V ω) i

/-- The lagged error `∑_{i < N} 𝔼 ∫_{t_i}^{t_{i+1}} ‖V^M_s − V̄^M_i‖² ds` of the truncation of `V`
at level `M` against its lagged cell averages. -/
noncomputable def lagError (P : Measure Ω) (T : ℝ) (M N : ℕ) (V : Ω → ℝ → H) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
    ‖truncProc M V ω s - lagComp T M N i V ω‖ₑ ^ 2 ∂volume ∂P

omit [CompleteSpace H] in
theorem norm_lagComp_le (hT : 0 ≤ T) (M N i : ℕ) (ω : Ω) : ‖lagComp T M N i V ω‖ ≤ M :=
  norm_lagAvg_le hT (Nat.cast_nonneg M) (norm_truncProc_le (Nat.cast_nonneg M) ω)

omit [CompleteSpace H] in
theorem stronglyMeasurable_lagComp (hVp : ProgressivelyMeasurable ℱ V)
    (M N i : ℕ) : StronglyMeasurable[ℱ (gridPt T N i)] (lagComp T M N i V) :=
  stronglyMeasurable_lagAvg (progressivelyMeasurable_truncProc hVp (Nat.cast_nonneg M)) i

omit [CompleteSpace H] in
theorem memLp_lagComp [IsFiniteMeasure P] (hT : 0 ≤ T)
    (hVp : ProgressivelyMeasurable ℱ V) (M N i : ℕ) :
    MemLp (lagComp T M N i V) 2 P :=
  MemLp.of_bound (((stronglyMeasurable_lagComp hVp M N i).mono (ℱ.le _)).aestronglyMeasurable) M
    (ae_of_all _ (norm_lagComp_le hT M N i))

omit [CompleteSpace H] in
theorem measurable_lagComp_integrand (hV : StronglyMeasurable (Function.uncurry V))
    (hVp : ProgressivelyMeasurable ℱ V) (M N i : ℕ) :
    Measurable fun p : Ω × ℝ => ‖truncProc M V p.1 p.2 - lagComp T M N i V p.1‖ₑ ^ 2 :=
  (((stronglyMeasurable_truncProc hV M).sub
    (((stronglyMeasurable_lagComp hVp M N i).mono (ℱ.le _)).comp_measurable
      measurable_fst)).enorm).pow_const 2

/-- **The cell defect is bounded by the truncation and lagged errors**: for `N ≥ 1`,
`∑_i 𝔼 ∫_{t_i}^{t_{i+1}} ‖V_s − V̌_i‖² ds ≤ 2 𝔼 ∫_0^T ‖V − V^M‖² + 2 ∑_i 𝔼 ∫_{t_i}^{t_{i+1}}
‖V^M_s − V̄^M_i‖² ds`. -/
theorem cellDefect_le_lagError [IsFiniteMeasure P] (hT : 0 < T)
    (hV : StronglyMeasurable (Function.uncurry V))
    (hVp : ProgressivelyMeasurable ℱ V)
    (hq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤) (M : ℕ) (hN : N ≠ 0) :
    cellDefect ℱ P T N V
      ≤ 2 * ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V ω s - truncProc M V ω s‖ₑ ^ 2 ∂volume ∂P
        + 2 * lagError P T M N V := by
  have hm₁ : Measurable fun p : Ω × ℝ => ‖V p.1 p.2 - truncProc M V p.1 p.2‖ₑ ^ 2 :=
    ((hV.sub (stronglyMeasurable_truncProc hV M)).enorm).pow_const 2
  have hm₁s : ∀ ω : Ω, Measurable fun s => ‖V ω s - truncProc M V ω s‖ₑ ^ 2 := fun ω =>
    ((stronglyMeasurable_section hV ω).sub
      (stronglyMeasurable_section (stronglyMeasurable_truncProc hV M) ω)).enorm.pow_const 2
  have hm₁o : ∀ S : Set ℝ, Measurable fun ω => ∫⁻ s in S,
      ‖V ω s - truncProc M V ω s‖ₑ ^ 2 := fun S => hm₁.lintegral_prod_right'
  have hcell : ∀ i ∈ Finset.range N,
      ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
          ‖V ω s - cellAvg ℱ P V (gridPt T N i) (gridPt T N (i + 1)) ω‖ₑ ^ 2 ∂volume ∂P
        ≤ 2 * ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
            ‖V ω s - truncProc M V ω s‖ₑ ^ 2 ∂volume ∂P
          + 2 * ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
            ‖truncProc M V ω s - lagComp T M N i V ω‖ₑ ^ 2 ∂volume ∂P := by
    intro i hi
    have hm₂s : ∀ ω : Ω, Measurable fun s => ‖truncProc M V ω s - lagComp T M N i V ω‖ₑ ^ 2 :=
      fun ω => ((stronglyMeasurable_section (stronglyMeasurable_truncProc hV M) ω).sub
        stronglyMeasurable_const).enorm.pow_const 2
    have hm₂o : Measurable fun ω => ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
        ‖truncProc M V ω s - lagComp T M N i V ω‖ₑ ^ 2 :=
      (measurable_lagComp_integrand hV hVp M N i).lintegral_prod_right'
    have hqi : ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
        ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤ :=
      (lintegral_cell_le_horizon (P := P) hT.le (Finset.mem_range.mp hi) V).trans_lt hq
    have hAm : AEStronglyMeasurable[ℱ (gridPt T N i)] (lagComp T M N i V) P :=
      (stronglyMeasurable_lagComp hVp M N i).aestronglyMeasurable
    have hA2 : MemLp (lagComp T M N i V) 2 P := memLp_lagComp hT.le hVp M N i
    refine (lintegral_cell_sq_le (ℱ := ℱ) hV hqi hAm hA2).trans ?_
    calc ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
          ‖V ω s - lagComp T M N i V ω‖ₑ ^ 2 ∂volume ∂P
        ≤ ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
            (2 * ‖V ω s - truncProc M V ω s‖ₑ ^ 2
              + 2 * ‖truncProc M V ω s - lagComp T M N i V ω‖ₑ ^ 2) ∂volume ∂P := by
          refine lintegral_mono fun ω => lintegral_mono fun s => ?_
          have h := enorm_add_sq_le (V ω s - truncProc M V ω s)
            (truncProc M V ω s - lagComp T M N i V ω)
          rwa [sub_add_sub_cancel] at h
      _ = _ := by
          have h1 : ∀ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
              (2 * ‖V ω s - truncProc M V ω s‖ₑ ^ 2
                + 2 * ‖truncProc M V ω s - lagComp T M N i V ω‖ₑ ^ 2)
              = 2 * (∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
                  ‖V ω s - truncProc M V ω s‖ₑ ^ 2)
                + 2 * ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
                  ‖truncProc M V ω s - lagComp T M N i V ω‖ₑ ^ 2 := fun ω =>
            lintegral_two_mul_add
              (μ := volume.restrict (Set.Icc (gridPt T N i) (gridPt T N (i + 1))))
              (hm₁s ω).aemeasurable (hm₂s ω).aemeasurable
          rw [lintegral_congr h1]
          exact lintegral_two_mul_add (μ := P)
            (hm₁o (Set.Icc (gridPt T N i) (gridPt T N (i + 1)))).aemeasurable hm₂o.aemeasurable
  refine (Finset.sum_le_sum hcell).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_lintegral_cells hm₁ hT.le hN, lagError]

/-- **The lagged error vanishes** for each truncation level: for `T > 0`,
`∑_i 𝔼 ∫_{t_i}^{t_{i+1}} ‖V^M_s − V̄^M_i‖² ds → 0` as `N → ∞`. -/
theorem tendsto_lagError [IsFiniteMeasure P] (hT : 0 < T)
    (hV : StronglyMeasurable (Function.uncurry V))
    (hVp : ProgressivelyMeasurable ℱ V) (M : ℕ) :
    Tendsto (fun N => lagError P T M N V) atTop (𝓝 0) := by
  have hm₂o : ∀ N i : ℕ, ∀ S : Set ℝ, Measurable fun ω => ∫⁻ s in S,
      ‖truncProc M V ω s - lagComp T M N i V ω‖ₑ ^ 2 := fun N i S =>
    (measurable_lagComp_integrand hV hVp M N i).lintegral_prod_right'
  have hpath : ∀ ω, Tendsto (fun N => ∑ i ∈ Finset.range N,
      ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
        ‖truncProc M V ω s - lagComp T M N i V ω‖ₑ ^ 2) atTop (𝓝 0) := fun ω =>
    tendsto_sum_lagAvg hT (stronglyMeasurable_section (stronglyMeasurable_truncProc hV M) ω)
      (norm_truncProc_le (Nat.cast_nonneg M) ω)
  have hmeas : ∀ N, Measurable fun ω => ∑ i ∈ Finset.range N,
      ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
        ‖truncProc M V ω s - lagComp T M N i V ω‖ₑ ^ 2 := fun N =>
    Finset.measurable_sum _ fun i _ => hm₂o N i _
  have hle : ∀ x : H, ‖x‖ ≤ M → ‖x‖ₑ ≤ ENNReal.ofReal M := fun x hx => by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hx
  have hpt : ∀ N i ω s, ‖truncProc M V ω s - lagComp T M N i V ω‖ₑ ^ 2
      ≤ 4 * ENNReal.ofReal M ^ 2 := fun N i ω s => by
    calc ‖truncProc M V ω s - lagComp T M N i V ω‖ₑ ^ 2
        ≤ 2 * ‖truncProc M V ω s‖ₑ ^ 2 + 2 * ‖lagComp T M N i V ω‖ₑ ^ 2 := enorm_sub_sq_le _ _
      _ ≤ 2 * ENNReal.ofReal M ^ 2 + 2 * ENNReal.ofReal M ^ 2 := by
          gcongr
          · exact hle _ (norm_truncProc_le (Nat.cast_nonneg M) ω s)
          · exact hle _ (norm_lagComp_le hT.le M N i ω)
      _ = 4 * ENNReal.ofReal M ^ 2 := by ring
  have hbd : ∀ N, ∀ᵐ ω ∂P, ∑ i ∈ Finset.range N,
      ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
        ‖truncProc M V ω s - lagComp T M N i V ω‖ₑ ^ 2
        ≤ 4 * ENNReal.ofReal M ^ 2 * ENNReal.ofReal T := by
    intro N
    refine ae_of_all _ fun ω => ?_
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    calc ∑ i ∈ Finset.range N, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
          ‖truncProc M V ω s - lagComp T M N i V ω‖ₑ ^ 2
        ≤ ∑ i ∈ Finset.range N, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
            4 * ENNReal.ofReal M ^ 2 :=
          Finset.sum_le_sum fun i _ => lintegral_mono fun s => hpt N i ω s
      _ = ∫⁻ s in Set.Icc 0 T, 4 * ENNReal.ofReal M ^ 2 :=
          sum_setLIntegral_cells hT.le hN.ne' _
      _ = 4 * ENNReal.ofReal M ^ 2 * ENNReal.ofReal T := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
  have h := tendsto_lintegral_of_dominated_convergence (μ := P) (f := fun _ => 0)
    (fun _ => 4 * ENNReal.ofReal M ^ 2 * ENNReal.ofReal T) hmeas hbd
    (by simp [lintegral_const, ENNReal.mul_eq_top]) (ae_of_all _ hpath)
  simp only [lintegral_zero] at h
  refine h.congr' (Eventually.of_forall fun N => ?_)
  simp only [lagError]
  rw [lintegral_finsetSum _ fun i _ => hm₂o N i _]

/-- **The cell defect of a progressive process of finite energy vanishes**: for `T > 0` and `V`
jointly strongly measurable, progressively measurable, with `𝔼 ∫_0^T ‖V_s‖² ds < ∞`,
`∑_{i < N} 𝔼 ∫_{t_i}^{t_{i+1}} ‖V_s − V̌_i‖² ds → 0` as `N → ∞`. -/
theorem tendsto_cellDefect [IsFiniteMeasure P] (hT : 0 < T)
    (hV : StronglyMeasurable (Function.uncurry V))
    (hVp : ProgressivelyMeasurable ℱ V)
    (hq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤) :
    Tendsto (fun N => cellDefect ℱ P T N V) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  have hε4 : 0 < ε / 4 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨M, hM⟩ := ((tendsto_order.mp (tendsto_truncProc (P := P) hV hq)).2 _ hε4).exists
  filter_upwards [(tendsto_order.mp (tendsto_lagError (P := P) hT hV hVp M)).2 _ hε4,
    eventually_ne_atTop 0] with N hN hN0
  calc cellDefect ℱ P T N V
      ≤ 2 * ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V ω s - truncProc M V ω s‖ₑ ^ 2 ∂volume ∂P
        + 2 * lagError P T M N V := cellDefect_le_lagError hT hV hVp hq M hN0
    _ ≤ 2 * (ε / 4) + 2 * (ε / 4) := by gcongr
    _ = ε := by
        rw [← two_mul, ← mul_assoc]
        norm_num
        exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)

end LevyStochCalc.BSDEJ.HilbertCell
