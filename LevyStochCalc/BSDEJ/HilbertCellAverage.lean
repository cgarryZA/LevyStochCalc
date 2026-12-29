/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Process.Filtration

/-!
# The conditional cell average of a process

For a process `V` with values in a real Hilbert space `H`, a filtration `ℱ` and a cell `[a, b]`,
the conditional cell average is

`V̌ = (b − a)⁻¹ 𝔼[∫_a^b V_s ds | ℱ_a]`,

It is strongly `ℱ_a`-measurable, and square integrable as soon as `V` is jointly strongly
measurable with finite energy `𝔼 ∫_a^b ‖V_s‖² ds` on the cell.

## Main definitions

* `cellAvg ℱ P V a b` — the conditional cell average `(b − a)⁻¹ 𝔼[∫_a^b V_s ds | ℱ_a]`.

## Main statements

* `sq_setLIntegral_le` — the Cauchy–Schwarz inequality `(∫_S g)² ≤ |S| ∫_S g²`.
* `memLp_two_of_lintegral_enorm_sq_lt_top` — a function of finite `∫ ‖f‖²` lies in `L²`.
* `memLp_setIntegral_Icc` — the cell integral `ω ↦ ∫_a^b V_s(ω) ds` lies in `L²`.
* `stronglyMeasurable_cellAvg`, `memLp_cellAvg` — `V̌` is strongly `ℱ_a`-measurable and square
  integrable.
-/

open MeasureTheory Filter
open scoped ENNReal

namespace LevyStochCalc.BSDEJ.HilbertCell

section CauchySchwarz

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-- **The Cauchy–Schwarz inequality on a set**: `(∫_S g)² ≤ μ(S) ∫_S g²`. -/
theorem sq_setLIntegral_le {g : α → ℝ≥0∞} (S : Set α) (hg : AEMeasurable g (μ.restrict S)) :
    (∫⁻ x in S, g x ∂μ) ^ 2 ≤ μ S * ∫⁻ x in S, g x ^ 2 ∂μ := by
  have hsqr : ∀ x : ℝ≥0∞, x ^ (2 : ℝ) = x ^ 2 := fun x => by
    rw [← ENNReal.rpow_natCast x 2]
    norm_num
  have hhalf : ∀ x : ℝ≥0∞, (x ^ ((1 : ℝ) / 2)) ^ 2 = x := fun x => by
    rw [← ENNReal.rpow_natCast (x ^ ((1 : ℝ) / 2)) 2, ← ENNReal.rpow_mul]
    norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict S) Real.HolderConjugate.two_two hg
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, lintegral_const, Measure.restrict_apply_univ, hsqr, one_pow,
    one_mul] at h
  calc (∫⁻ x in S, g x ∂μ) ^ 2
      ≤ ((∫⁻ x in S, g x ^ 2 ∂μ) ^ ((1 : ℝ) / 2) * μ S ^ ((1 : ℝ) / 2)) ^ 2 :=
        pow_le_pow_left' h 2
    _ = μ S * ∫⁻ x in S, g x ^ 2 ∂μ := by rw [mul_pow, hhalf, hhalf, mul_comm]

/-- **The squared norm of an integral over a set** is at most the measure of the set times the
integral of the squared norm. -/
theorem enorm_setIntegral_sq_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : α → F} (S : Set α) (hf : AEStronglyMeasurable f (μ.restrict S)) :
    ‖∫ x in S, f x ∂μ‖ₑ ^ 2 ≤ μ S * ∫⁻ x in S, ‖f x‖ₑ ^ 2 ∂μ :=
  (pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) 2).trans
    (sq_setLIntegral_le S hf.enorm)

/-- A function whose squared norm has finite lower integral lies in `L²`. -/
theorem memLp_two_of_lintegral_enorm_sq_lt_top {F : Type*} [NormedAddCommGroup F] {f : α → F}
    (hf : AEStronglyMeasurable f μ) (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ < ⊤) : MemLp f 2 μ := by
  refine ⟨hf, (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top).mpr
    ?_⟩
  simpa using h

/-- `(a + b)² ≤ 2 a² + 2 b²` in `[0, ∞]`. -/
theorem add_sq_le_two_mul_add (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := 2) (by norm_num)
  norm_num at h
  simpa [mul_add] using h

/-- `‖x + y‖² ≤ 2 ‖x‖² + 2 ‖y‖²`. -/
theorem enorm_add_sq_le {F : Type*} [NormedAddCommGroup F] (x y : F) :
    ‖x + y‖ₑ ^ 2 ≤ 2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2 :=
  (pow_le_pow_left' (enorm_add_le x y) 2).trans (add_sq_le_two_mul_add _ _)

/-- `‖x − y‖² ≤ 2 ‖x‖² + 2 ‖y‖²`. -/
theorem enorm_sub_sq_le {F : Type*} [NormedAddCommGroup F] (x y : F) :
    ‖x - y‖ₑ ^ 2 ≤ 2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2 := by
  simpa [sub_eq_add_neg] using enorm_add_sq_le x (-y)

end CauchySchwarz

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {H : Type*} [NormedAddCommGroup H]
  [NormedSpace ℝ H] [CompleteSpace H]

/-- **The conditional cell average** `(b − a)⁻¹ 𝔼[∫_a^b V_s ds | ℱ_a]` of the process `V` on the
cell `[a, b]`. -/
noncomputable def cellAvg (ℱ : Filtration ℝ mΩ) (P : Measure Ω) (V : Ω → ℝ → H) (a b : ℝ) :
    Ω → H :=
  (b - a)⁻¹ • P[fun ω => ∫ s in Set.Icc a b, V ω s | ℱ a]

variable {ℱ : Filtration ℝ mΩ} {P : Measure Ω} {V : Ω → ℝ → H} {a b : ℝ}

omit [CompleteSpace H] in
/-- The conditional cell average is strongly measurable for the σ-algebra at the left end of the
cell. -/
theorem stronglyMeasurable_cellAvg : StronglyMeasurable[ℱ a] (cellAvg ℱ P V a b) :=
  stronglyMeasurable_condExp.const_smul _

omit [CompleteSpace H] in
/-- The cell integral of a jointly strongly measurable process is strongly measurable. -/
theorem stronglyMeasurable_setIntegral_Icc (hV : StronglyMeasurable (Function.uncurry V)) :
    StronglyMeasurable fun ω => ∫ s in Set.Icc a b, V ω s :=
  hV.integral_prod_right

omit [NormedSpace ℝ H] [CompleteSpace H] in
/-- A section `s ↦ V_s(ω)` of a jointly strongly measurable process is strongly measurable. -/
theorem stronglyMeasurable_section (hV : StronglyMeasurable (Function.uncurry V)) (ω : Ω) :
    StronglyMeasurable (V ω) :=
  hV.comp_measurable (measurable_const.prodMk measurable_id)

omit [CompleteSpace H] in
/-- **Cauchy–Schwarz for the cell integral**:
`‖∫_a^b V_s(ω) ds‖² ≤ (b − a) ∫_a^b ‖V_s(ω)‖² ds`. -/
theorem enorm_setIntegral_Icc_sq_le (hV : StronglyMeasurable (Function.uncurry V)) (ω : Ω) :
    ‖∫ s in Set.Icc a b, V ω s‖ₑ ^ 2
      ≤ ENNReal.ofReal (b - a) * ∫⁻ s in Set.Icc a b, ‖V ω s‖ₑ ^ 2 := by
  have h := enorm_setIntegral_sq_le (μ := volume) (Set.Icc a b)
    (stronglyMeasurable_section hV ω).aestronglyMeasurable
  rwa [Real.volume_Icc] at h

omit [CompleteSpace H] in
/-- **The cell integral is square integrable**: for `V` jointly strongly measurable with
`𝔼 ∫_a^b ‖V_s‖² ds < ∞`, `ω ↦ ∫_a^b V_s(ω) ds` lies in `L²`. -/
theorem memLp_setIntegral_Icc (hV : StronglyMeasurable (Function.uncurry V))
    (hq : ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤) :
    MemLp (fun ω => ∫ s in Set.Icc a b, V ω s) 2 P := by
  refine memLp_two_of_lintegral_enorm_sq_lt_top
    (stronglyMeasurable_setIntegral_Icc hV).aestronglyMeasurable ?_
  calc ∫⁻ ω, ‖∫ s in Set.Icc a b, V ω s‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (b - a) * ∫⁻ s in Set.Icc a b, ‖V ω s‖ₑ ^ 2 ∂volume ∂P :=
        lintegral_mono fun ω => enorm_setIntegral_Icc_sq_le hV ω
    _ = ENNReal.ofReal (b - a) * ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖V ω s‖ₑ ^ 2 ∂volume ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hq

/-- **The conditional cell average is square integrable**: for `V` jointly strongly measurable
with `𝔼 ∫_a^b ‖V_s‖² ds < ∞`, `V̌` lies in `L²`. -/
theorem memLp_cellAvg (hV : StronglyMeasurable (Function.uncurry V))
    (hq : ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤) :
    MemLp (cellAvg ℱ P V a b) 2 P :=
  ((memLp_setIntegral_Icc hV hq).condExp (m := ℱ a) one_le_two).const_smul _

end LevyStochCalc.BSDEJ.HilbertCell
