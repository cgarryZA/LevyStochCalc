/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.BSDEJ.HilbertCellPythagoras
import LevyStochCalc.BSDEJ.HilbertCellGrid

/-!
# The cell defect of a Hilbert-valued process

For a process `V` with values in a real Hilbert space and the uniform grid `t_i = i T / N` of
`[0, T]`, the cell defect is

`∑_{i < N} 𝔼 ∫_{t_i}^{t_{i+1}} ‖V_s − V̌_i‖² ds`,
`V̌_i = (t_{i+1} − t_i)⁻¹ 𝔼[∫_{t_i}^{t_{i+1}} V_s ds | ℱ_{t_i}]`,

the squared `L²(P ⊗ ds)` distance of `V` to its conditional cell averages. By Pythagoras it is at
most the energy `𝔼 ∫_0^T ‖V_s‖² ds`.

## Main definitions

* `cellDefect ℱ P T N V` — the cell defect.

## Main statements

* `lintegral_cell_le_horizon` — the energy on a cell is at most the energy on the horizon.
* `cellDefect_le` — the cell defect is at most the energy on the horizon.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace LevyStochCalc.BSDEJ.HilbertCell

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The cell defect `∑_{i < N} 𝔼 ∫_{t_i}^{t_{i+1}} ‖V_s − V̌_i‖² ds` of a process `V` on the
uniform grid with `N` steps on `[0, T]`, with `V̌_i` the conditional cell average. -/
noncomputable def cellDefect {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (ℱ : Filtration ℝ mΩ) (P : Measure Ω) (T : ℝ) (N : ℕ) (V : Ω → ℝ → H) :
    ℝ≥0∞ :=
  ∑ i ∈ Finset.range N, ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
    ‖V ω s - cellAvg ℱ P V (gridPt T N i) (gridPt T N (i + 1)) ω‖ₑ ^ 2 ∂volume ∂P

/-- The energy on a cell is at most the energy on the horizon. -/
theorem lintegral_cell_le_horizon {H : Type*} [NormedAddCommGroup H] {P : Measure Ω} {T : ℝ}
    {N i : ℕ} (hT : 0 ≤ T) (hi : i < N) (V : Ω → ℝ → H) :
    ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)), ‖V ω s‖ₑ ^ 2 ∂volume ∂P
      ≤ ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V ω s‖ₑ ^ 2 ∂volume ∂P :=
  lintegral_mono fun _ => lintegral_mono_set (Icc_gridPt_subset hT hi)

section CellDefect

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ℱ : Filtration ℝ mΩ} {P : Measure Ω} {T : ℝ} {N : ℕ} {V : Ω → ℝ → H}

omit [CompleteSpace H] in
/-- The integrand of a cell defect is jointly measurable. -/
theorem measurable_cellDefect_integrand (hV : StronglyMeasurable (Function.uncurry V)) (a b : ℝ) :
    Measurable fun p : Ω × ℝ => ‖V p.1 p.2 - cellAvg ℱ P V a b p.1‖ₑ ^ 2 :=
  ((hV.sub ((stronglyMeasurable_cellAvg.mono (ℱ.le a)).comp_measurable
    measurable_fst)).enorm).pow_const 2

/-- **The cell defect is at most the energy on the horizon**: for `T ≥ 0` and `V` jointly
strongly measurable of finite energy on `[0, T]`,
`∑_i 𝔼 ∫_{t_i}^{t_{i+1}} ‖V_s − V̌_i‖² ds ≤ 𝔼 ∫_0^T ‖V_s‖² ds`. -/
theorem cellDefect_le [IsFiniteMeasure P] (hT : 0 ≤ T)
    (hV : StronglyMeasurable (Function.uncurry V))
    (hq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤) :
    cellDefect ℱ P T N V ≤ ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V ω s‖ₑ ^ 2 ∂volume ∂P := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [cellDefect]
  have hcell : ∀ i ∈ Finset.range N,
      ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
          ‖V ω s - cellAvg ℱ P V (gridPt T N i) (gridPt T N (i + 1)) ω‖ₑ ^ 2 ∂volume ∂P
        ≤ ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)), ‖V ω s‖ₑ ^ 2 ∂volume ∂P := by
    intro i hi
    have h := lintegral_cell_sq_le (ℱ := ℱ) hV
      ((lintegral_cell_le_horizon hT (Finset.mem_range.mp hi) V).trans_lt hq)
      (A := fun _ => (0 : H)) stronglyMeasurable_const.aestronglyMeasurable (memLp_const 0)
    simpa only [sub_zero] using h
  have hm : ∀ i, Measurable fun ω =>
      ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)), ‖V ω s‖ₑ ^ 2 := fun i =>
    (hV.enorm.pow_const 2).lintegral_prod_right'
  refine (Finset.sum_le_sum hcell).trans (le_of_eq ?_)
  rw [← lintegral_finsetSum' _ fun i _ => (hm i).aemeasurable]
  refine lintegral_congr fun ω => ?_
  exact sum_setLIntegral_cells hT hN.ne' _

end CellDefect

end LevyStochCalc.BSDEJ.HilbertCell
