/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.BSDEJ.HilbertCellRate

/-!
# The residual of the conditional cell averages

For a progressively measurable process `V` of finite energy on `[0, T]` and the uniform grid with
`N` steps `τ = T / N`, the residual `W = V − ∑_i 1_{[t_i, t_{i+1})} V̌_i` is progressively
measurable, its energy is the cell defect of `V`, and its conditional cell integrals
`𝔼[∫_{t_i}^{t_{i+1}} W_s ds | ℱ_{t_i}]` vanish.

The integrals of such a process over distinct cells are orthogonal in `L²(P)`, so its tail
integrals satisfy `𝔼‖∫_u^T W_s ds‖² ≤ τ 𝔼 ∫_u^T ‖W_s‖² ds` for every `u ∈ [0, T]`, with the
factor `τ` in place of the factor `T − u` of the Cauchy–Schwarz inequality.

## Main definitions

* `cellResidual ℱ P T N V` — the residual.

## Main statements

* `lintegral_cellResidual_sq` — the energy of the residual is the cell defect.
* `condExp_cell_cellResidual` — its conditional cell integrals vanish.
* `lintegral_tail_sq_le` — the bound on the tail integrals.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LevyStochCalc.BSDEJ.HilbertCell

open LevyStochCalc.Probability (ProgressivelyMeasurable)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {ℱ : Filtration ℝ mΩ} {P : Measure Ω} {T : ℝ}
  {N : ℕ} {V W : Ω → ℝ → H} {a b c : ℝ}

/-! ### The residual -/

/-- The residual `V − ∑_{i < N} 1_{[t_i, t_{i+1})} V̌_i` of the conditional cell averages. -/
noncomputable def cellResidual (ℱ : Filtration ℝ mΩ) (P : Measure Ω) (T : ℝ) (N : ℕ)
    (V : Ω → ℝ → H) (ω : Ω) (s : ℝ) : H :=
  V ω s - ∑ i ∈ Finset.range N, (Set.Ico (gridPt T N i) (gridPt T N (i + 1))).indicator
    (fun _ => cellAvg ℱ P V (gridPt T N i) (gridPt T N (i + 1)) ω) s

omit [CompleteSpace H] in
theorem stronglyMeasurable_cellResidual (hV : StronglyMeasurable (Function.uncurry V)) :
    StronglyMeasurable (Function.uncurry (cellResidual ℱ P T N V)) := by
  refine hV.sub (Finset.stronglyMeasurable_fun_sum _ fun i _ => ?_)
  have h : StronglyMeasurable fun p : Ω × ℝ =>
      cellAvg ℱ P V (gridPt T N i) (gridPt T N (i + 1)) p.1 :=
    (stronglyMeasurable_cellAvg.mono (ℱ.le _)).comp_measurable measurable_fst
  exact h.indicator (s := Prod.snd ⁻¹' Set.Ico (gridPt T N i) (gridPt T N (i + 1)))
    (measurable_snd measurableSet_Ico)

omit [CompleteSpace H] in
/-- The residual of a progressively measurable process is progressively measurable. -/
theorem progressivelyMeasurable_cellResidual (hVp : ProgressivelyMeasurable ℱ V) :
    ProgressivelyMeasurable ℱ (cellResidual ℱ P T N V) := by
  intro t
  letI : MeasurableSpace Ω := ℱ t
  have heq : (fun p : Ω × ℝ => (Set.Iic t).indicator (cellResidual ℱ P T N V p.1) p.2)
      = fun p : Ω × ℝ => (Set.Iic t).indicator (V p.1) p.2
        - ∑ i ∈ Finset.range N, (Set.Ico (gridPt T N i) (gridPt T N (i + 1)) ∩ Set.Iic t).indicator
          (fun _ => cellAvg ℱ P V (gridPt T N i) (gridPt T N (i + 1)) p.1) p.2 := by
    funext p
    by_cases hp : p.2 ∈ Set.Iic t
    · simp only [Set.indicator_of_mem hp, cellResidual, Set.indicator_apply, Set.mem_inter_iff,
        hp, and_true]
    · simp only [Set.indicator_of_notMem hp, Set.indicator_apply, Set.mem_inter_iff, hp,
        and_false, if_false, Finset.sum_const_zero, sub_zero]
  rw [heq]
  refine (hVp t).sub (Finset.stronglyMeasurable_fun_sum _ fun i _ => ?_)
  rcases le_or_gt (gridPt T N i) t with hi | hi
  · have h : StronglyMeasurable fun p : Ω × ℝ =>
        cellAvg ℱ P V (gridPt T N i) (gridPt T N (i + 1)) p.1 :=
      (stronglyMeasurable_cellAvg.mono (ℱ.mono hi)).comp_measurable measurable_fst
    exact h.indicator
      (s := Prod.snd ⁻¹' (Set.Ico (gridPt T N i) (gridPt T N (i + 1)) ∩ Set.Iic t))
      (measurable_snd (measurableSet_Ico.inter measurableSet_Iic))
  · have h0 : Set.Ico (gridPt T N i) (gridPt T N (i + 1)) ∩ Set.Iic t = ∅ := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
      intro h
      linarith [h.1.1, h.2]
    simp only [h0, Set.indicator_empty]
    exact stronglyMeasurable_const

omit [CompleteSpace H] in
/-- On the `i`-th cell the residual is `V − V̌_i`. -/
theorem cellResidual_of_mem (hT : 0 < T) (hi : N ≠ 0) {i : ℕ} (hiN : i < N) {s : ℝ}
    (hs : s ∈ Set.Ico (gridPt T N i) (gridPt T N (i + 1))) (ω : Ω) :
    cellResidual ℱ P T N V ω s
      = V ω s - cellAvg ℱ P V (gridPt T N i) (gridPt T N (i + 1)) ω := by
  have hτ : 0 < T / N := div_pos hT (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi))
  rw [cellResidual, Finset.sum_eq_single i, Set.indicator_of_mem hs]
  · intro j _ hj
    refine Set.indicator_of_notMem (fun hjs => hj ?_) _
    exact (floor_div_eq_of_mem_Ico hτ hjs).symm.trans (floor_div_eq_of_mem_Ico hτ hs)
  · exact fun h => absurd (Finset.mem_range.mpr hiN) h

/-- **The energy of the residual is the cell defect.** -/
theorem lintegral_cellResidual_sq (hT : 0 < T) (hN : N ≠ 0)
    (hV : StronglyMeasurable (Function.uncurry V)) :
    ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖cellResidual ℱ P T N V ω s‖ₑ ^ 2 ∂volume ∂P
      = cellDefect ℱ P T N V := by
  rw [← sum_lintegral_cells (measurable_enorm_sq (stronglyMeasurable_cellResidual hV)) hT.le hN,
    cellDefect]
  refine Finset.sum_congr rfl fun i hi => lintegral_congr fun ω => ?_
  rw [← setLIntegral_congr Ico_ae_eq_Icc, ← setLIntegral_congr Ico_ae_eq_Icc]
  refine setLIntegral_congr_fun measurableSet_Ico fun s hs => ?_
  simp only [cellResidual_of_mem hT hN (Finset.mem_range.mp hi) hs]

/-- **The conditional cell integrals of the residual vanish.** -/
theorem condExp_cell_cellResidual [IsFiniteMeasure P] (hT : 0 < T) (hN : N ≠ 0)
    (hV : StronglyMeasurable (Function.uncurry V))
    (hVq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤) {i : ℕ} (hi : i < N) :
    P[fun ω => ∫ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
      cellResidual ℱ P T N V ω s | ℱ (gridPt T N i)] =ᵐ[P] 0 := by
  have hτ : 0 < T / N := div_pos hT (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))
  have hVc := (lintegral_cell_le_horizon hT.le hi V).trans_lt hVq
  set A := cellAvg ℱ P V (gridPt T N i) (gridPt T N (i + 1)) with hA
  have hA2 : MemLp A 2 P := memLp_cellAvg hV hVc
  have he : (fun ω => ∫ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
      cellResidual ℱ P T N V ω s)
      =ᵐ[P] (fun ω => ∫ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)), V ω s)
        - (T / N) • A := by
    filter_upwards [ae_memLp_section hV hVc] with ω h1
    have h2 : ∫ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)), cellResidual ℱ P T N V ω s
        = ∫ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)), (V ω s - A ω) := by
      rw [← setIntegral_congr_set Ico_ae_eq_Icc, ← setIntegral_congr_set Ico_ae_eq_Icc]
      exact setIntegral_congr_fun measurableSet_Ico fun s hs => cellResidual_of_mem hT hN hi hs ω
    rw [h2, integral_sub (h1.integrable one_le_two) (integrable_const _), setIntegral_const,
      Real.volume_real_Icc, gridPt_succ_sub, max_eq_left hτ.le]
    rfl
  have hcA : P[(T / N) • A | ℱ (gridPt T N i)] = (T / N) • A :=
    condExp_of_stronglyMeasurable (ℱ.le _) (stronglyMeasurable_cellAvg.const_smul _)
      ((hA2.integrable one_le_two).smul _)
  filter_upwards [condExp_congr_ae (m := ℱ (gridPt T N i)) he,
    condExp_sub ((memLp_setIntegral_Icc hV hVc).integrable one_le_two)
      ((hA2.integrable one_le_two).smul (T / N)) (ℱ (gridPt T N i))] with ω h1 h2
  rw [h1, h2, hcA, Pi.sub_apply, hA]
  simp only [cellAvg, gridPt_succ_sub, Pi.smul_apply, smul_smul]
  rw [mul_inv_cancel₀ hτ.ne', one_smul, sub_self, Pi.zero_apply]

/-! ### Tail integrals -/

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- The energy is additive over adjacent intervals. -/
theorem lintegral_Icc_add_Icc (hW : StronglyMeasurable (Function.uncurry W)) (hab : a ≤ b)
    (hbc : b ≤ c) :
    ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖W ω s‖ₑ ^ 2 ∂volume ∂P
        + ∫⁻ ω, ∫⁻ s in Set.Icc b c, ‖W ω s‖ₑ ^ 2 ∂volume ∂P
      = ∫⁻ ω, ∫⁻ s in Set.Icc a c, ‖W ω s‖ₑ ^ 2 ∂volume ∂P := by
  rw [← lintegral_add_left (measurable_enorm_sq hW).lintegral_prod_right']
  refine lintegral_congr fun ω => ?_
  rw [← setLIntegral_congr (Ico_ae_eq_Icc (a := a) (b := b)),
    ← lintegral_union measurableSet_Icc
      (Set.disjoint_left.mpr fun s h1 h2 => absurd h1.2 (not_lt.mpr h2.1)),
    Set.Ico_union_Icc_eq_Icc hab hbc]

omit [CompleteSpace H] in
/-- The path integral of a process of finite energy is additive over adjacent intervals. -/
theorem ae_setIntegral_Icc_add (hW : StronglyMeasurable (Function.uncurry W))
    (hq : ∫⁻ ω, ∫⁻ s in Set.Icc a c, ‖W ω s‖ₑ ^ 2 ∂volume ∂P < ⊤) (hab : a ≤ b) (hbc : b ≤ c) :
    ∀ᵐ ω ∂P, ∫ s in Set.Icc a c, W ω s
      = (∫ s in Set.Icc a b, W ω s) + ∫ s in Set.Icc b c, W ω s := by
  filter_upwards [ae_memLp_section hW hq] with ω h
  have hi : IntegrableOn (W ω) (Set.Icc a c) := h.integrable one_le_two
  rw [← setIntegral_congr_set (Ico_ae_eq_Icc (a := a) (b := b)),
    ← setIntegral_union (Set.disjoint_left.mpr fun s h1 h2 => absurd h1.2 (not_lt.mpr h2.1))
      measurableSet_Icc
      (hi.mono_set (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl hbc)))
      (hi.mono_set (Set.Icc_subset_Icc hab le_rfl)), Set.Ico_union_Icc_eq_Icc hab hbc]

omit [CompleteSpace H] in
/-- Pythagoras for two orthogonal `L²` functions. -/
theorem lintegral_enorm_add_sq_of_integral_inner_eq_zero {α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} {f g : α → H} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (h : ∫ x, inner ℝ (f x) (g x) ∂μ = 0) :
    ∫⁻ x, ‖f x + g x‖ₑ ^ 2 ∂μ = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ + ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ := by
  have h1 := lintegral_enorm_sq_eq_ofReal (hf.add hg)
  simp only [Pi.add_apply] at h1
  have i1 : Integrable (fun x => ‖f x‖ ^ 2) μ := hf.integrable_norm_pow two_ne_zero
  have i2 : Integrable (fun x => 2 * inner ℝ (f x) (g x)) μ :=
    (integrable_inner_of_memLp hf hg).const_mul 2
  have i3 : Integrable (fun x => ‖g x‖ ^ 2) μ := hg.integrable_norm_pow two_ne_zero
  have i12 : Integrable (fun x => ‖f x‖ ^ 2 + 2 * inner ℝ (f x) (g x)) μ := i1.add i2
  simp_rw [norm_add_sq_real] at h1
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, h, mul_zero, add_zero] at h1
  rw [h1, lintegral_enorm_sq_eq_ofReal hf, lintegral_enorm_sq_eq_ofReal hg,
    ENNReal.ofReal_add (integral_nonneg fun x => by positivity)
      (integral_nonneg fun x => by positivity)]

/-- **The tail integrals of a process with vanishing conditional cell integrals**: for
`u ∈ [0, T]`, `𝔼‖∫_u^T W_s ds‖² ≤ τ 𝔼 ∫_u^T ‖W_s‖² ds` with `τ = T / N`. -/
theorem lintegral_tail_sq_le [IsFiniteMeasure P] (hT : 0 < T) (hN : N ≠ 0)
    (hW : StronglyMeasurable (Function.uncurry W)) (hWp : ProgressivelyMeasurable ℱ W)
    (hWq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖W ω s‖ₑ ^ 2 ∂volume ∂P < ⊤)
    (h0 : ∀ i < N, P[fun ω => ∫ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)), W ω s
      | ℱ (gridPt T N i)] =ᵐ[P] 0) {u : ℝ} (hu : u ∈ Set.Icc 0 T) :
    ∫⁻ ω, ‖∫ s in Set.Icc u T, W ω s‖ₑ ^ 2 ∂P
      ≤ ENNReal.ofReal (T / N) * ∫⁻ ω, ∫⁻ s in Set.Icc u T, ‖W ω s‖ₑ ^ 2 ∂volume ∂P := by
  have hq : ∀ {p q : ℝ}, 0 ≤ p → q ≤ T →
      ∫⁻ ω, ∫⁻ s in Set.Icc p q, ‖W ω s‖ₑ ^ 2 ∂volume ∂P < ⊤ := fun hp hq' =>
    (lintegral_mono fun _ => lintegral_mono_set (Set.Icc_subset_Icc hp hq')).trans_lt hWq
  -- downward induction on the cell
  have key : ∀ k i, i + k = N →
      (∀ A : Ω → H, AEStronglyMeasurable[ℱ (gridPt T N i)] A P → MemLp A 2 P →
        ∫ ω, inner ℝ (A ω) (∫ s in Set.Icc (gridPt T N i) T, W ω s) ∂P = 0) ∧
      ∀ v, gridPt T N i ≤ v → v ≤ T → ∫⁻ ω, ‖∫ s in Set.Icc v T, W ω s‖ₑ ^ 2 ∂P
        ≤ ENNReal.ofReal (T / N) * ∫⁻ ω, ∫⁻ s in Set.Icc v T, ‖W ω s‖ₑ ^ 2 ∂volume ∂P := by
    intro k
    induction k with
    | zero =>
      intro i hi
      obtain rfl : i = N := by omega
      rw [gridPt_self T hN]
      refine ⟨fun A _ _ => by simp, fun v hv hv' => ?_⟩
      obtain rfl : v = T := le_antisymm hv' hv
      simp
    | succ k ih =>
      intro i hi
      have hiN : i < N := by omega
      obtain ⟨ih1, ih2⟩ := ih (i + 1) (by omega)
      set b := gridPt T N (i + 1) with hb
      have hab : gridPt T N i ≤ b := gridPt_mono hT.le N (Nat.le_succ i)
      have ha0 : 0 ≤ gridPt T N i := gridPt_nonneg hT.le N i
      have hbT : b ≤ T := gridPt_le hT.le hiN
      have hX2 : MemLp (fun ω => ∫ s in Set.Icc b T, W ω s) 2 P :=
        memLp_setIntegral_Icc hW (hq (ha0.trans hab) le_rfl)
      refine ⟨fun A hA hA2 => ?_, fun v hv hvT => ?_⟩
      · have hY2 : MemLp (fun ω => ∫ s in Set.Icc (gridPt T N i) b, W ω s) 2 P :=
          memLp_setIntegral_Icc hW (hq ha0 hbT)
        have he : (fun ω => inner ℝ (A ω) (∫ s in Set.Icc (gridPt T N i) T, W ω s))
            =ᵐ[P] fun ω => inner ℝ (A ω) (∫ s in Set.Icc (gridPt T N i) b, W ω s)
              + inner ℝ (A ω) (∫ s in Set.Icc b T, W ω s) := by
          filter_upwards [ae_setIntegral_Icc_add hW (hq ha0 le_rfl) hab hbT] with ω h
          rw [h, inner_add_right]
        rw [integral_congr_ae he, integral_add (integrable_inner_of_memLp hA2 hY2)
          (integrable_inner_of_memLp hA2 hX2), ih1 A (hA.mono (ℱ.mono hab)) hA2, add_zero,
          integral_inner_condExp (ℱ.le _) hA hA2 hY2]
        refine integral_eq_zero_of_ae ((h0 i hiN).mono fun ω hω => ?_)
        change inner ℝ (A ω) _ = (0 : ℝ)
        rw [hω, Pi.zero_apply, inner_zero_right]
      · rcases le_or_gt b v with hbv | hvb
        · exact ih2 v hbv hvT
        have hv0 : 0 ≤ v := ha0.trans hv
        have hY2 : MemLp (fun ω => ∫ s in Set.Icc v b, W ω s) 2 P :=
          memLp_setIntegral_Icc hW (hq hv0 hbT)
        have horth := ih1 _
          (stronglyMeasurable_setIntegral_Icc_right hWp).aestronglyMeasurable hY2
        have hstep : ∫⁻ ω, ‖∫ s in Set.Icc v b, W ω s‖ₑ ^ 2 ∂P
            ≤ ENNReal.ofReal (T / N)
              * ∫⁻ ω, ∫⁻ s in Set.Icc v b, ‖W ω s‖ₑ ^ 2 ∂volume ∂P := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono fun ω => (enorm_setIntegral_Icc_sq_le hW ω).trans ?_
          have : b - v ≤ T / N := by rw [← gridPt_succ_sub T N i]; linarith
          gcongr
        calc ∫⁻ ω, ‖∫ s in Set.Icc v T, W ω s‖ₑ ^ 2 ∂P
            = ∫⁻ ω, ‖(∫ s in Set.Icc v b, W ω s) + ∫ s in Set.Icc b T, W ω s‖ₑ ^ 2 ∂P :=
              lintegral_congr_ae ((ae_setIntegral_Icc_add hW (hq hv0 le_rfl) hvb.le hbT).mono
                fun ω h => by simp only [h])
          _ = ∫⁻ ω, ‖∫ s in Set.Icc v b, W ω s‖ₑ ^ 2 ∂P
                + ∫⁻ ω, ‖∫ s in Set.Icc b T, W ω s‖ₑ ^ 2 ∂P :=
              lintegral_enorm_add_sq_of_integral_inner_eq_zero hY2 hX2 horth
          _ ≤ _ := add_le_add hstep (ih2 b le_rfl hbT)
          _ = _ := by rw [← mul_add, lintegral_Icc_add_Icc hW hvb.le hbT]
  exact (key N 0 (Nat.zero_add N)).2 u (by rw [gridPt_zero]; exact hu.1) hu.2

end LevyStochCalc.BSDEJ.HilbertCell
