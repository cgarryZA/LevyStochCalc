/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.BSDEJ.HilbertCellAverage
import LevyStochCalc.BSDEJ.HilbertCellPythagoras

/-!
# The difference of two conditional cell integrals

For two processes `V, W` with values in a Hilbert space and of finite energy on a cell `[p, q]`,

`𝔼 ‖𝔼[∫_p^q V_s ds | ℱ_p] − 𝔼[∫_p^q W_s ds | ℱ_p]‖² ≤ (q − p) 𝔼 ∫_p^q ‖V_s − W_s‖² ds`.

## Main statements

* `lintegral_condExp_cell_sub_sq_le` — the bound above.
-/

open MeasureTheory Filter
open scoped ENNReal

namespace LevyStochCalc.BSDEJ.HilbertCell

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {H : Type*} [NormedAddCommGroup H]

/-- The squared `L²` seminorm is the integral of the squared norm. -/
theorem eLpNorm_two_sq_eq_lintegral (f : Ω → H) :
    eLpNorm f 2 P ^ 2 = ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp

variable [InnerProductSpace ℝ H] [CompleteSpace H] [IsFiniteMeasure P] {ℱ : Filtration ℝ mΩ}
  {V W : Ω → ℝ → H} {p q : ℝ}

/-- **The difference of two conditional cell integrals** has second moment at most the length of
the cell times the energy of the difference of the processes. -/
theorem lintegral_condExp_cell_sub_sq_le (hV : StronglyMeasurable (Function.uncurry V))
    (hW : StronglyMeasurable (Function.uncurry W))
    (hVq : ∫⁻ ω, ∫⁻ s in Set.Icc p q, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤)
    (hWq : ∫⁻ ω, ∫⁻ s in Set.Icc p q, ‖W ω s‖ₑ ^ 2 ∂volume ∂P < ⊤) :
    ∫⁻ ω, ‖(P[fun ω => ∫ s in Set.Icc p q, V ω s | ℱ p]) ω
        - (P[fun ω => ∫ s in Set.Icc p q, W ω s | ℱ p]) ω‖ₑ ^ 2 ∂P
      ≤ ENNReal.ofReal (q - p)
        * ∫⁻ ω, ∫⁻ s in Set.Icc p q, ‖V ω s - W ω s‖ₑ ^ 2 ∂volume ∂P := by
  have h1 := (memLp_setIntegral_Icc hV hVq).integrable one_le_two
  have h2 := (memLp_setIntegral_Icc hW hWq).integrable one_le_two
  have hVW : StronglyMeasurable (Function.uncurry fun ω s => V ω s - W ω s) := hV.sub hW
  have hsub : ∀ᵐ ω ∂P, (∫ s in Set.Icc p q, V ω s) - ∫ s in Set.Icc p q, W ω s
      = ∫ s in Set.Icc p q, (V ω s - W ω s) := by
    filter_upwards [ae_memLp_section hV hVq, ae_memLp_section hW hWq] with ω e1 e2
    exact (integral_sub (e1.integrable one_le_two) (e2.integrable one_le_two)).symm
  calc _ = eLpNorm (P[(fun ω => ∫ s in Set.Icc p q, V ω s)
            - fun ω => ∫ s in Set.Icc p q, W ω s | ℱ p]) 2 P ^ 2 := by
        rw [eLpNorm_two_sq_eq_lintegral]
        refine lintegral_congr_ae ?_
        filter_upwards [condExp_sub h1 h2 (ℱ p)] with ω hω
        rw [hω, Pi.sub_apply]
    _ ≤ eLpNorm ((fun ω => ∫ s in Set.Icc p q, V ω s)
            - fun ω => ∫ s in Set.Icc p q, W ω s) 2 P ^ 2 :=
        pow_le_pow_left' (eLpNorm_condExp_le_eLpNorm _ one_le_two) 2
    _ = ∫⁻ ω, ‖∫ s in Set.Icc p q, (V ω s - W ω s)‖ₑ ^ 2 ∂P := by
        rw [eLpNorm_two_sq_eq_lintegral]
        refine lintegral_congr_ae ?_
        filter_upwards [hsub] with ω hω
        rw [Pi.sub_apply, hω]
    _ ≤ ∫⁻ ω, ENNReal.ofReal (q - p) * ∫⁻ s in Set.Icc p q, ‖V ω s - W ω s‖ₑ ^ 2 ∂volume ∂P :=
        lintegral_mono fun ω => enorm_setIntegral_Icc_sq_le hVW ω
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end LevyStochCalc.BSDEJ.HilbertCell
