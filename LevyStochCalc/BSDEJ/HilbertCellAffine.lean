/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.BSDEJ.HilbertCellDefect

/-!
# The cell-projection defect under affine maps, isometries and modification

The cell-projection defect of a Hilbert-space-valued process `V` depends on `V` only up to
modification on a null set of `P ⊗ ds`, and for a scalar `r` and a vector `w`

`cellDefect (r V + w) = r² cellDefect V`,

since the conditional cell average commutes with affine maps. For the same reason a linear
isometry preserves the defect.

## Main statements

* `cellAvg_congr_ae`, `cellDefect_congr_ae` — invariance under modification.
* `cellAvg_smul_add_const`, `cellDefect_smul_add_const` — the action of an affine map.
* `cellDefect_linearIsometry_comp` — invariance under a linear isometry.
-/

open MeasureTheory Filter
open scoped ENNReal

namespace LevyStochCalc.BSDEJ.HilbertCell

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {ℱ : Filtration ℝ mΩ} {P : Measure Ω}
  {V V' : Ω → ℝ → H} {a b T : ℝ}

/-- Processes equal at almost every sample point and time of a cell have the same conditional
cell average. -/
theorem cellAvg_congr_ae
    (h : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), V ω s = V' ω s) :
    cellAvg ℱ P V a b =ᵐ[P] cellAvg ℱ P V' a b := by
  have h1 : (fun ω => ∫ s in Set.Icc a b, V ω s) =ᵐ[P] fun ω => ∫ s in Set.Icc a b, V' ω s :=
    h.mono fun ω hω => integral_congr_ae hω
  filter_upwards [condExp_congr_ae (m := ℱ a) h1] with ω hω
  simp only [cellAvg, Pi.smul_apply, hω]

/-- **Invariance of the cell-projection defect under modification.** -/
theorem cellDefect_congr_ae (hT : 0 ≤ T)
    (h : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), V ω s = V' ω s) (N : ℕ) :
    cellDefect ℱ P T N V = cellDefect ℱ P T N V' := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hcell : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc (gridPt T N i) (gridPt T N (i + 1)))),
      V ω s = V' ω s :=
    h.mono fun ω hω => ae_mono (Measure.restrict_mono
      (Icc_gridPt_subset hT (Finset.mem_range.mp hi)) le_rfl) hω
  refine lintegral_congr_ae ?_
  filter_upwards [hcell, cellAvg_congr_ae (ℱ := ℱ) hcell] with ω hω hA
  refine lintegral_congr_ae ?_
  filter_upwards [hω] with s hs
  rw [hs, hA]

/-- **The conditional cell average of `r V + w`** is `r V̌ + w`. -/
theorem cellAvg_smul_add_const [IsFiniteMeasure P] (hab : a < b)
    (hV : StronglyMeasurable (Function.uncurry V))
    (hq : ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤) (r : ℝ) (w : H) :
    cellAvg ℱ P (fun ω s => r • V ω s + w) a b
      =ᵐ[P] fun ω => r • cellAvg ℱ P V a b ω + w := by
  have hsm : Measurable fun ω => ∫⁻ s in Set.Icc a b, ‖V ω s‖ₑ ^ 2 :=
    (hV.enorm.pow_const 2).lintegral_prod_right'
  have hint : (fun ω => ∫ s in Set.Icc a b, (r • V ω s + w))
      =ᵐ[P] (r • fun ω => ∫ s in Set.Icc a b, V ω s) + fun _ => (b - a) • w := by
    filter_upwards [ae_lt_top hsm hq.ne] with ω hω
    have hi : Integrable (V ω) (volume.restrict (Set.Icc a b)) :=
      (memLp_two_of_lintegral_enorm_sq_lt_top
        (stronglyMeasurable_section hV ω).aestronglyMeasurable hω).integrable (by norm_num)
    change ∫ s in Set.Icc a b, ((r • V ω) s + w) = _
    rw [integral_add (hi.smul r) (integrable_const w)]
    simp [integral_smul, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  have hX : Integrable (fun ω => ∫ s in Set.Icc a b, V ω s) P :=
    (memLp_setIntegral_Icc hV hq).integrable (by norm_num)
  have hb : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  filter_upwards [condExp_congr_ae (m := ℱ a) hint,
    condExp_add (hX.smul r) (integrable_const ((b - a) • w)) (ℱ a),
    condExp_smul r (fun ω => ∫ s in Set.Icc a b, V ω s) (ℱ a) (μ := P)] with ω h1 h2 h3
  have h4 := congrFun (condExp_const (μ := P) (ℱ.le a) ((b - a) • w)) ω
  simp only [cellAvg, Pi.smul_apply]
  rw [h1, h2, Pi.add_apply, h3, h4, Pi.smul_apply, smul_add, smul_smul (b - a)⁻¹ (b - a),
    inv_mul_cancel₀ hb, one_smul, smul_comm]

/-- **The cell-projection defect of `r V + w`** is `r²` times that of `V`. -/
theorem cellDefect_smul_add_const [IsFiniteMeasure P] (hT : 0 < T)
    (hV : StronglyMeasurable (Function.uncurry V))
    (hq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤) (r : ℝ) (w : H) (N : ℕ) :
    cellDefect ℱ P T N (fun ω s => r • V ω s + w)
      = ENNReal.ofReal (r ^ 2) * cellDefect ℱ P T N V := by
  rw [cellDefect, cellDefect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hlt : gridPt T N i < gridPt T N (i + 1) := by
    have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le i).trans_lt hi'
    have := gridPt_succ_sub T N i
    have : 0 < T / N := by positivity
    linarith
  have hr : ‖r‖ₑ ^ 2 = ENNReal.ofReal (r ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  rw [← hr, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr_ae ?_
  filter_upwards [cellAvg_smul_add_const (ℱ := ℱ) hlt hV
    ((lintegral_cell_le_horizon hT.le hi' V).trans_lt hq) r w] with ω hω
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun s => ?_
  rw [hω, add_sub_add_right_eq_sub, ← smul_sub, enorm_smul, mul_pow]

/-- **Invariance of the cell-projection defect under a linear isometry.** -/
theorem cellDefect_linearIsometry_comp [IsFiniteMeasure P] {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G] (hT : 0 ≤ T)
    (hV : StronglyMeasurable (Function.uncurry V))
    (hq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤) (S : H →ₗᵢ[ℝ] G) (N : ℕ) :
    cellDefect ℱ P T N (fun ω s => S (V ω s)) = cellDefect ℱ P T N V := by
  refine Finset.sum_congr rfl fun i hi => ?_
  set a := gridPt T N i
  set b := gridPt T N (i + 1)
  have hq' : ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤ :=
    (lintegral_cell_le_horizon hT (Finset.mem_range.mp hi) V).trans_lt hq
  have hsm : Measurable fun ω => ∫⁻ s in Set.Icc a b, ‖V ω s‖ₑ ^ 2 :=
    (hV.enorm.pow_const 2).lintegral_prod_right'
  have hint : (fun ω => ∫ s in Set.Icc a b, S (V ω s))
      =ᵐ[P] S.toContinuousLinearMap ∘ fun ω => ∫ s in Set.Icc a b, V ω s := by
    filter_upwards [ae_lt_top hsm hq'.ne] with ω hω
    exact S.toContinuousLinearMap.integral_comp_comm ((memLp_two_of_lintegral_enorm_sq_lt_top
      (stronglyMeasurable_section hV ω).aestronglyMeasurable hω).integrable (by norm_num))
  refine lintegral_congr_ae ?_
  filter_upwards [condExp_congr_ae (m := ℱ a) hint, S.toContinuousLinearMap.comp_condExp_comm
    (m := ℱ a) ((memLp_setIntegral_Icc hV hq').integrable (by norm_num))] with ω h1 h2
  have hA : cellAvg ℱ P (fun ω s => S (V ω s)) a b ω = S (cellAvg ℱ P V a b ω) := by
    simp only [cellAvg, Pi.smul_apply, map_smul]
    rw [h1, ← h2]
    rfl
  refine lintegral_congr fun s => ?_
  rw [hA, ← map_sub, S.enorm_map]

end LevyStochCalc.BSDEJ.HilbertCell
