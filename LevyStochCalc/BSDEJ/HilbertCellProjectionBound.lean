/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.BSDEJ.HilbertCellRate

/-!
# The energy of a weak projection of a bounded family

Let `V` be a progressively measurable Hilbert-valued process of finite energy whose conditional
cell integrals are those of a family `Ψ` with `𝔼‖Ψ_t‖² ≤ B²`. Then `𝔼 ∫_a^b ‖V_s‖² ds` is the
pairing of `V` with `Ψ` on `[a, b]`, and the Cauchy–Schwarz inequality gives

`𝔼 ∫_a^b ‖V_s‖² ds ≤ B² (b − a)`.

## Main statements

* `lintegral_sq_le_of_projection` — the bound on every interval.
-/

open MeasureTheory Filter
open scoped ENNReal

namespace LevyStochCalc.BSDEJ.HilbertCell

open LevyStochCalc.Probability (ProgressivelyMeasurable)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {ℱ : Filtration ℝ mΩ} {P : Measure Ω} {T : ℝ}
  {V Ψ : Ω → ℝ → H} {a b B : ℝ}

/-- **The energy of a weak projection of a family bounded in mean square** is at most `B²` times
the length of the interval. -/
theorem lintegral_sq_le_of_projection [IsFiniteMeasure P] (hT : 0 < T)
    (hV : StronglyMeasurable (Function.uncurry V)) (hVp : ProgressivelyMeasurable ℱ V)
    (hVq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤)
    (hΨ : StronglyMeasurable (Function.uncurry Ψ))
    (hB : ∀ t ∈ Set.Icc 0 T, ∫⁻ ω, ‖Ψ ω t‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (B ^ 2))
    (hproj : ∀ p q, 0 ≤ p → p < q → q ≤ T →
      P[fun ω => ∫ s in Set.Icc p q, V ω s | ℱ p]
        =ᵐ[P] P[fun ω => ∫ s in Set.Icc p q, Ψ ω s | ℱ p])
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖V ω s‖ₑ ^ 2 ∂volume ∂P ≤ ENNReal.ofReal (B ^ 2 * (b - a)) := by
  have hsub : Set.Icc a b ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ha hb
  have hτ0 : 0 ≤ b - a := sub_nonneg.mpr hab
  have hΨq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖Ψ ω s‖ₑ ^ 2 ∂volume ∂P < ⊤ :=
    (lintegral_cell_le_of_forall_le hΨ hT.le hB).trans_lt ENNReal.ofReal_lt_top
  have hΨc := lintegral_cell_le_of_forall_le hΨ hab fun s hs => hB s (hsub hs)
  have hVL := memLp_prod_restrict hV
    ((lintegral_mono fun _ => lintegral_mono_set hsub).trans_lt hVq)
  have hΨL := memLp_prod_restrict hΨ (hΨc.trans_lt ENNReal.ofReal_lt_top)
  set μ := P.prod (volume.restrict (Set.Icc a b))
  set v := √(∫ p, ‖V p.1 p.2‖ ^ 2 ∂μ) with hv
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hv2 : v ^ 2 = ∫ p, ‖V p.1 p.2‖ ^ 2 ∂μ :=
    Real.sq_sqrt (integral_nonneg fun p => by positivity)
  have hc : √(∫ p, ‖Ψ p.1 p.2‖ ^ 2 ∂μ) ≤ √((b - a) * B ^ 2) := by
    refine Real.sqrt_le_sqrt (integral_norm_sq_le_of_lintegral hΨL (by positivity) ?_)
    rwa [lintegral_prod_restrict_enorm_sq hΨ]
  have hself : v ^ 2 = ∫ p, inner ℝ (Ψ p.1 p.2) (V p.1 p.2) ∂μ := by
    rw [hv2, ← integral_inner_eq_of_condExp_cell_eq hT hV hΨ hVq hΨq hproj hV hVp hVq ha hb]
    exact integral_congr_ae (ae_of_all _ fun p => (real_inner_self_eq_norm_sq _).symm)
  have hle : v * v ≤ √((b - a) * B ^ 2) * v := by
    rw [← sq, hself]
    exact (le_abs_self _).trans ((abs_integral_inner_le_sqrt hΨL hVL).trans
      (mul_le_mul_of_nonneg_right hc hv0))
  have hvb : v ≤ √((b - a) * B ^ 2) := by
    rcases hv0.eq_or_lt with h0 | h0
    · rw [← h0]; exact Real.sqrt_nonneg _
    · exact le_of_mul_le_mul_right hle h0
  rw [← lintegral_prod_restrict_enorm_sq hV, lintegral_enorm_sq_eq_ofReal hVL, ← hv2]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ hv0 hvb 2).trans (le_of_eq ?_))
  rw [Real.sq_sqrt (by positivity), mul_comm]

end LevyStochCalc.BSDEJ.HilbertCell
