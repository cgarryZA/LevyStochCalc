/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Brownian.DeterministicIntegrand
import LevyStochCalc.Brownian.HorizonPullOut
import LevyStochCalc.Brownian.ItoLocalityStrict

/-!
# Itô integrals over the future of a time `p`

Let `G` be an admissible integrand vanishing up to time `p`. Bounded weights known at time `p` pass
through its Itô integral, and the integral is orthogonal to every square-integrable variable known
at time `p`.

## Main statements

* `HorizonIntegrand.integral_mulPast` — the pull-out of a weight known at time `p`.
* `HorizonIntegrand.integral_eq_add_of_future` — the splitting at time `p`.
* `HorizonIntegrand.integral_mul_integral_eq_zero_of_past` — the orthogonality to the past.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace LevyStochCalc.Brownian.Ito.HorizonIntegrand

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ mΩ} {T p : ℝ} {η : Ω → ℝ}

/-- The admissible integrand `η · 1_{(p, T]} · G`, for a bounded `ℱ_p`-measurable weight `η`. -/
noncomputable def mulPast (hp : 0 ≤ p) (hpT : p < T) (hηb : ∃ M : ℝ, ∀ ω, |η ω| ≤ M)
    (hηm : StronglyMeasurable[ℱ p] η) (G : HorizonIntegrand P ℱ T) :
    HorizonIntegrand P ℱ T where
  toFun ω s := η ω * indIoc Ω p T ω s * G.toFun ω s
  measurable_uncurry :=
    ((((hηm.mono (ℱ.le p)).measurable).comp measurable_fst).mul
      (measurable_uncurry_indIoc p T)).mul G.measurable_uncurry
  progressive := (progressivelyMeasurable_mul_indIoc ℱ hp hpT hηb
    (hηm.mono (ℱ.le p)).measurable hηm).mul G.progressive
  vanishing ω s hs := by rw [G.vanishing ω s hs, mul_zero]
  energy_ne_top := G.energy_ne_top_of_abs_le (c := hηb.choose) fun ω s => by
    rw [abs_mul, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc |η ω| * |indIoc Ω p T ω s| ≤ |η ω| * 1 :=
          mul_le_mul_of_nonneg_left (indIoc_le_one p T ω s) (abs_nonneg _)
      _ ≤ |hηb.choose| := by rw [mul_one]; exact (hηb.choose_spec ω).trans (le_abs_self _)

omit [IsProbabilityMeasure P] in
/-- An integrand vanishing up to time `p` is supported on `(p, T]`. -/
theorem indIoc_mul_toFun (G : HorizonIntegrand P ℱ T) (hz : ∀ ω, ∀ s ≤ p, G.toFun ω s = 0)
    (ω : Ω) (s : ℝ) : indIoc Ω p T ω s * G.toFun ω s = G.toFun ω s := by
  by_cases hs : s ∈ Set.Ioc p T
  · rw [show indIoc Ω p T ω s = 1 from Set.indicator_of_mem hs _, one_mul]
  · have h0 : G.toFun ω s = 0 := by
      by_cases hsp : s ≤ p
      · exact hz ω s hsp
      · exact G.vanishing ω s fun h => hs ⟨not_le.mp hsp, h.2⟩
    rw [h0, mul_zero]

/-- **A weight known at time `p` passes through the Itô integral** of an integrand vanishing up to
time `p`. -/
theorem integral_mulPast (W : BrownianMotion P) (hℱ : IsBrownianFiltration W ℱ)
    (hp : 0 ≤ p) (hpT : p < T) (hηb : ∃ M : ℝ, ∀ ω, |η ω| ≤ M)
    (hηm : StronglyMeasurable[ℱ p] η) (G : HorizonIntegrand P ℱ T)
    (hz : ∀ ω, ∀ s ≤ p, G.toFun ω s = 0) :
    (G.mulPast hp hpT hηb hηm).integral W hℱ =ᵐ[P] fun ω => η ω * G.integral W hℱ ω := by
  have he : (fun ω s => indIoc Ω p T ω s * G.toFun ω s) = G.toFun :=
    funext fun ω => funext fun s => G.indIoc_mul_toFun hz ω s
  have hm : Measurable (Function.uncurry fun ω s => indIoc Ω p T ω s * G.toFun ω s) :=
    by rw [he]; exact G.measurable_uncurry
  have hpm : Probability.ProgressivelyMeasurable ℱ fun ω s => indIoc Ω p T ω s * G.toFun ω s :=
    by rw [he]; exact G.progressive
  have hq : ∀ T', 0 < T' → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T',
      (‖indIoc Ω p T ω s * G.toFun ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤ := fun T' hT' => by
    simp only [G.indIoc_mul_toFun hz]
    exact G.sq_int_global T' hT'
  have hT : 0 < T := hp.trans_lt hpT
  have h := mul_stochasticIntegralBrownian_indIoc W ℱ hℱ hp hpT hηb
    (hηm.mono (ℱ.le p)).measurable hηm G.toFun G.measurable_uncurry G.progressive
    G.sq_int_global hm hpm hq (G.mulPast hp hpT hηb hηm).measurable_uncurry
    (G.mulPast hp hpT hηb hηm).progressive (G.mulPast hp hpT hηb hηm).sq_int_global hT
  have h2 := stochasticIntegralBrownian_congr_ae W ℱ hℱ hm hpm hq G.measurable_uncurry
    G.progressive G.sq_int_global hT (Filter.Eventually.of_forall fun ω =>
      Filter.Eventually.of_forall fun s => G.indIoc_mul_toFun hz ω s)
  filter_upwards [h, h2] with ω e1 e2
  exact e1.symm.trans (congrArg (η ω * ·) e2)

/-- **The splitting of an Itô integral at time `p`** into its value at time `p` and the integral
of the integrand after `p`. -/
theorem integral_eq_add_of_future (W : BrownianMotion P) (hℱ : IsBrownianFiltration W ℱ)
    (hp : 0 ≤ p) (hpT : p < T) (G R : HorizonIntegrand P ℱ T)
    (hR : ∀ ω s, R.toFun ω s = indIoc Ω p T ω s * G.toFun ω s) :
    G.integral W hℱ =ᵐ[P] fun ω => stochasticIntegralBrownian W ℱ hℱ G.toFun
      G.measurable_uncurry G.progressive G.sq_int_global p ω + R.integral W hℱ ω := by
  have he : R.toFun = fun ω s => indIoc Ω p T ω s * G.toFun ω s :=
    funext fun ω => funext fun s => hR ω s
  have hm : Measurable (Function.uncurry fun ω s => indIoc Ω p T ω s * G.toFun ω s) := by
    rw [← he]; exact R.measurable_uncurry
  have hpm : Probability.ProgressivelyMeasurable ℱ
      fun ω s => indIoc Ω p T ω s * G.toFun ω s := by
    rw [← he]; exact R.progressive
  have hq : ∀ T', 0 < T' → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T',
      (‖indIoc Ω p T ω s * G.toFun ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤ := fun T' hT' => by
    simp only [← hR]
    exact R.sq_int_global T' hT'
  have hT : 0 < T := hp.trans_lt hpT
  have h1 := stochasticIntegralBrownian_indicator_Ioc W ℱ hℱ G.toFun G.measurable_uncurry
    G.progressive G.sq_int_global hp hpT hm hpm hq hT
  have h2 := stochasticIntegralBrownian_congr_ae W ℱ hℱ R.measurable_uncurry R.progressive
    R.sq_int_global hm hpm hq hT (Filter.Eventually.of_forall fun ω =>
      Filter.Eventually.of_forall fun s => hR ω s)
  filter_upwards [h1, h2] with ω e1 e2
  rw [min_self, min_eq_left hpT.le] at e1
  have e3 := e2.trans e1
  simp only [HorizonIntegrand.integral]
  linarith

/-- **The Itô integral of an integrand vanishing up to time `p` is orthogonal to the past**: to
every square-integrable variable measurable at time `p`. -/
theorem integral_mul_integral_eq_zero_of_past (W : BrownianMotion P)
    (hℱ : IsBrownianFiltration W ℱ) (hp : 0 ≤ p) (hpT : p ≤ T) (G : HorizonIntegrand P ℱ T)
    (hz : ∀ ω, ∀ s ≤ p, G.toFun ω s = 0) {X : Ω → ℝ}
    (hX : AEStronglyMeasurable[ℱ p] X P) (hX2 : MemLp X 2 P) :
    ∫ ω, X ω * G.integral W hℱ ω ∂P = 0 := by
  have hG2 := HorizonIntegrand.memLp W hℱ G
  have hc : P[G.integral W hℱ | ℱ p] =ᵐ[P] 0 := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le p) (hG2.integrable one_le_two)
      (fun _ _ _ => integrableOn_zero) (fun A hA _ => ?_)
      aestronglyMeasurable_zero).symm
    have h := setIntegral_stochasticIntegralBrownian_eq_zero W hℱ G.measurable_uncurry
      G.progressive G.sq_int_global hp hpT hz hA
    rw [show ∫ ω in A, G.integral W hℱ ω ∂P = 0 from h]
    simp
  have hpull := condExp_mul_of_aestronglyMeasurable_left hX (hX2.integrable_mul hG2)
    (hG2.integrable one_le_two)
  calc ∫ ω, X ω * G.integral W hℱ ω ∂P
      = ∫ ω, (P[X * G.integral W hℱ | ℱ p]) ω ∂P := (integral_condExp (ℱ.le p)).symm
    _ = ∫ _, (0 : ℝ) ∂P := integral_congr_ae (by
        filter_upwards [hpull, hc] with ω h1 h2
        rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero])
    _ = 0 := MeasureTheory.integral_zero _ _

end LevyStochCalc.Brownian.Ito.HorizonIntegrand
