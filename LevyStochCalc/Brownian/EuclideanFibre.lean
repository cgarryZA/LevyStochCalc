/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Brownian.ItoRange
import LevyStochCalc.Poisson.WeightedFibre
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# A family of Brownian integrands as a Euclidean-valued process

The `d` Brownian integrands `Z^1, …, Z^d` of a vector Itô integral form a process with values in
the Euclidean space `ℝ^d`, progressively measurable and of finite energy; so does `c(s) Z_s` for a
deterministic weight `c`, monotone on the horizon.

## Main definitions

* `HorizonIntegrand.euclidean` — the process `(ω, s) ↦ (Z^j_s(ω))_j`.

## Main statements

* `stronglyMeasurable_smul_euclidean`, `progressivelyMeasurable_smul_euclidean`,
  `lintegral_smul_euclidean_sq_lt_top` — measurability and finite energy of `c(s) Z_s`.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace LevyStochCalc.Brownian.Ito.HorizonIntegrand

open Poisson.Compensated Probability

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
  {d : ℕ} {c : ℝ → ℝ}

/-- A family of `d` admissible integrands as a process with values in `ℝ^d`. -/
noncomputable def euclidean (Z : ∀ _ : Fin d, HorizonIntegrand P ℱ T) (ω : Ω) (s : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j => (Z j).toFun ω s

@[simp] theorem euclidean_apply (Z : ∀ _ : Fin d, HorizonIntegrand P ℱ T) (ω : Ω) (s : ℝ)
    (j : Fin d) : euclidean Z ω s j = (Z j).toFun ω s := rfl

/-- The process vanishes off the horizon. -/
theorem euclidean_eq_zero (Z : ∀ _ : Fin d, HorizonIntegrand P ℱ T) (ω : Ω) {s : ℝ}
    (hs : s ∉ Set.Icc 0 T) : euclidean Z ω s = 0 := by
  ext j
  exact (Z j).vanishing ω s hs

/-- Off the horizon the weight is immaterial. -/
theorem indicator_smul_euclidean (Z : ∀ _ : Fin d, HorizonIntegrand P ℱ T) (c : ℝ → ℝ) :
    (fun ω s => (Set.Icc 0 T).indicator c s • euclidean Z ω s)
      = fun ω s => c s • euclidean Z ω s := by
  funext ω s
  by_cases hs : s ∈ Set.Icc 0 T
  · rw [Set.indicator_of_mem hs]
  · rw [euclidean_eq_zero Z ω hs, smul_zero, smul_zero]

/-- The process is jointly strongly measurable. -/
theorem stronglyMeasurable_euclidean (Z : ∀ _ : Fin d, HorizonIntegrand P ℱ T) :
    StronglyMeasurable (Function.uncurry (euclidean Z)) :=
  (PiLp.continuous_toLp 2 fun _ : Fin d => ℝ).comp_stronglyMeasurable
    (measurable_pi_lambda _ fun j => (Z j).measurable_uncurry).stronglyMeasurable

/-- The process is progressively measurable. -/
theorem progressivelyMeasurable_euclidean (Z : ∀ _ : Fin d, HorizonIntegrand P ℱ T) :
    ProgressivelyMeasurable ℱ (euclidean Z) := by
  intro t
  have hp := fun j => ((Z j).progressive t).measurable
  have heq : (fun p : Ω × ℝ => (Set.Iic t).indicator (euclidean Z p.1) p.2)
      = fun p => WithLp.toLp 2 fun j => (Set.Iic t).indicator ((Z j).toFun p.1) p.2 := by
    funext p
    by_cases hp : p.2 ∈ Set.Iic t
    · simp only [Set.indicator_of_mem hp]
      rfl
    · simp only [Set.indicator_of_notMem hp]
      rfl
  rw [heq]
  exact (PiLp.continuous_toLp 2 fun _ : Fin d => ℝ).comp_stronglyMeasurable
    (@measurable_pi_lambda _ _ _ ((ℱ t).prod inferInstance) _ _ hp).stronglyMeasurable

/-- The squared norm of the process is the sum of the squares of its coordinates. -/
theorem enorm_euclidean_sq (Z : ∀ _ : Fin d, HorizonIntegrand P ℱ T) (ω : Ω) (s : ℝ) :
    ‖euclidean Z ω s‖ₑ ^ 2 = ∑ j, (‖(Z j).toFun ω s‖₊ : ℝ≥0∞) ^ 2 := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rfl

/-- The process has finite energy on the horizon. -/
theorem lintegral_euclidean_sq_lt_top (Z : ∀ _ : Fin d, HorizonIntegrand P ℱ T) :
    ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖euclidean Z ω s‖ₑ ^ 2 ∂volume ∂P < ⊤ := by
  have hm : ∀ j, Measurable fun q : Ω × ℝ => (‖(Z j).toFun q.1 q.2‖₊ : ℝ≥0∞) ^ 2 := fun j =>
    (Z j).measurable_uncurry.nnnorm.coe_nnreal_ennreal.pow_const 2
  simp only [enorm_euclidean_sq]
  have h1 : ∀ ω, ∫⁻ s in Set.Icc 0 T, ∑ j, (‖(Z j).toFun ω s‖₊ : ℝ≥0∞) ^ 2
      = ∑ j, ∫⁻ s in Set.Icc 0 T, (‖(Z j).toFun ω s‖₊ : ℝ≥0∞) ^ 2 := fun ω =>
    lintegral_finsetSum _ fun j _ => (hm j).comp measurable_prodMk_left
  simp only [h1]
  rw [lintegral_finsetSum _ fun j _ => (hm j).lintegral_prod_right']
  exact ENNReal.sum_lt_top.mpr fun j _ => (Z j).energy_ne_top.lt_top

/-- The weighted process is jointly strongly measurable. -/
theorem stronglyMeasurable_smul_euclidean (Z : ∀ _ : Fin d, HorizonIntegrand P ℱ T) (hT : 0 ≤ T)
    (hc : MonotoneOn c (Set.Icc 0 T)) :
    StronglyMeasurable (Function.uncurry fun ω s => c s • euclidean Z ω s) := by
  rw [← indicator_smul_euclidean]
  exact ((measurable_indicator_Icc_of_monotoneOn hT hc).comp measurable_snd).stronglyMeasurable.smul
    (stronglyMeasurable_euclidean Z)

/-- The weighted process is progressively measurable. -/
theorem progressivelyMeasurable_smul_euclidean (Z : ∀ _ : Fin d, HorizonIntegrand P ℱ T)
    (hT : 0 ≤ T) (hc : MonotoneOn c (Set.Icc 0 T)) :
    ProgressivelyMeasurable ℱ fun ω s => c s • euclidean Z ω s := by
  rw [← indicator_smul_euclidean]
  intro t
  have heq : (fun p : Ω × ℝ => (Set.Iic t).indicator
        (fun s => (Set.Icc 0 T).indicator c s • euclidean Z p.1 s) p.2)
      = fun p => (Set.Icc 0 T).indicator c p.2 • (Set.Iic t).indicator (euclidean Z p.1) p.2 := by
    funext p
    by_cases hp : p.2 ∈ Set.Iic t
    · simp only [Set.indicator_of_mem hp]
    · simp only [Set.indicator_of_notMem hp, smul_zero]
  rw [heq]
  exact ((measurable_indicator_Icc_of_monotoneOn hT hc).stronglyMeasurable.comp_measurable
    (@measurable_snd Ω ℝ (ℱ t) _)).smul (progressivelyMeasurable_euclidean Z t)

/-- The weighted process has finite energy on the horizon. -/
theorem lintegral_smul_euclidean_sq_lt_top (Z : ∀ _ : Fin d, HorizonIntegrand P ℱ T)
    (hc : MonotoneOn c (Set.Icc 0 T)) :
    ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖c s • euclidean Z ω s‖ₑ ^ 2 ∂volume ∂P < ⊤ := by
  have hb : ∀ s ∈ Set.Icc 0 T, |c s| ≤ max |c 0| |c T| := fun s hs => by
    have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hs.1.trans hs.2⟩
    have h1 : T ∈ Set.Icc 0 T := ⟨hs.1.trans hs.2, le_rfl⟩
    exact abs_le_max_abs_abs (hc h0 hs hs.1) (hc hs h1 hs.2)
  set C := max |c 0| |c T|
  have hle : ∀ ω, ∫⁻ s in Set.Icc 0 T, ‖c s • euclidean Z ω s‖ₑ ^ 2
      ≤ ENNReal.ofReal C ^ 2 * ∫⁻ s in Set.Icc 0 T, ‖euclidean Z ω s‖ₑ ^ 2 := fun ω => by
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
    rw [enorm_smul, mul_pow]
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hb s hs)
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_const_mul' _ _ (by finiteness)]
  exact ENNReal.mul_lt_top (by finiteness) (lintegral_euclidean_sq_lt_top Z)

end LevyStochCalc.Brownian.Ito.HorizonIntegrand
