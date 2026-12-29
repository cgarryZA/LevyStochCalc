/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Brownian.DeterministicCharacter
import LevyStochCalc.Brownian.ItoIncrement
import LevyStochCalc.Probability.CondGaussianVector

/-!
# The increment of a multidimensional Brownian motion as a Gaussian vector

The increment `(W^1_q − W^1_p, …, W^d_q − W^d_p)` of a multidimensional Brownian motion, for a
filtration `ℱ` for which every coordinate is a Brownian motion, is centred Gaussian with
independent coordinates of variance `q − p` and is independent of `ℱ_p`.

## Main definitions

* `HorizonIntegrand.window` — the indicator of `(p, q]` as an admissible integrand on `[0, T]`.

## Main statements

* `HorizonIntegrand.integral_window` — its Itô integral is the increment `W_q − W_p`.
* `isCondGaussianVector_increment` — the law of the vector of increments.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace LevyStochCalc.Brownian.Ito

open Multidim.MultidimBrownianMotion

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ mΩ} {T p q : ℝ}

/-- The increment of a Brownian motion over a window has moments of order two. -/
theorem memLp_two_increment (W : BrownianMotion P) (hp : 0 ≤ p) (hpq : p < q) :
    MemLp (fun ω => W.W q ω - W.W p ω) 2 P :=
  memLp_increment W hp hpq 2 (by simp)

namespace HorizonIntegrand

/-- The indicator of the window `(p, q] ⊆ [0, T]` as an admissible integrand. -/
noncomputable def window (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ mΩ) (hp : 0 ≤ p)
    (hq : q ≤ T) : HorizonIntegrand P ℱ T :=
  ofKernel P ℱ (h := (Set.Ioc p q).indicator fun _ => 1)
    (measurable_const.indicator measurableSet_Ioc)
    (fun _ hs => Set.indicator_of_notMem (fun h => hs ⟨hp.trans h.1.le, h.2.trans hq⟩) _)
    ((memLp_const 1).indicator measurableSet_Ioc)

theorem window_toFun (hp : 0 ≤ p) (hq : q ≤ T) (ω : Ω) (s : ℝ) :
    (window P ℱ hp hq).toFun ω s = (Set.Ioc p q).indicator (fun _ => 1) s := rfl

/-- **The Itô integral of the indicator of a window** is the increment over the window. -/
theorem integral_window (W : BrownianMotion P) (hℱ : IsBrownianFiltration W ℱ) (hp : 0 ≤ p)
    (hpq : p < q) (hq : q ≤ T) :
    (window P ℱ hp hq).integral W hℱ =ᵐ[P] fun ω => W.W q ω - W.W p ω := by
  have h := stochasticIntegralBrownian_indIoc W ℱ hℱ hp hpq
    (window P ℱ hp hq).measurable_uncurry (window P ℱ hp hq).progressive
    (window P ℱ hp hq).sq_int_global (hp.trans (hpq.le.trans hq))
  rwa [min_eq_left hq, min_eq_left (hpq.le.trans hq)] at h

end HorizonIntegrand

/-- **The increments of a multidimensional Brownian motion** over `(p, q]` form a centred
Gaussian vector with independent coordinates of variance `q − p`, independent of `ℱ_p`. -/
theorem isCondGaussianVector_increment {d : ℕ} (W : Multidim.MultidimBrownianMotion P d)
    (hcoord : ∀ k : Fin d, IsBrownianFiltration (W.W k) ℱ) (hp : 0 ≤ p) (hpq : p < q) :
    Probability.IsCondGaussianVector (ℱ p) P (fun i ω => (W.W i).W q ω - (W.W i).W p ω)
      (q - p).toNNReal := by
  intro A hA u
  have hq : 0 < q := hp.trans_lt hpq
  set G : ∀ _ : Fin d, HorizonIntegrand P ℱ q := fun i =>
    (HorizonIntegrand.window P ℱ hp le_rfl).smul (u i)
  have hG : ∀ i ω s, (G i).toFun ω s = u i * (Set.Ioc p q).indicator (fun _ => 1) s :=
    fun _ _ _ => rfl
  have hGi : ∀ᵐ ω ∂P, vectorIntegral W hcoord G ω
      = ∑ i, u i * ((W.W i).W q ω - (W.W i).W p ω) := by
    have h1 : ∀ᵐ ω ∂P, ∀ i, (G i).integral (W.W i) (hcoord i) ω
        = u i * ((W.W i).W q ω - (W.W i).W p ω) := ae_all_iff.mpr fun i => by
      filter_upwards [HorizonIntegrand.integral_smul (W.W i) (hcoord i) hq (u i)
        (HorizonIntegrand.window P ℱ hp le_rfl),
        HorizonIntegrand.integral_window (W.W i) (hcoord i) hp hpq le_rfl] with ω e1 e2
      rw [e1, e2]
    filter_upwards [h1] with ω hω
    exact Finset.sum_congr rfl fun i _ => hω i
  have key := setIntegral_character_vectorIntegral W hcoord hp hpq G hG
    (fun i s hs => by rw [Set.indicator_of_notMem fun h => absurd h.1 (not_lt.mpr hs), mul_zero])
    hA
  have hv : ∀ i, ∫ s in Set.Icc 0 q, (u i * (Set.Ioc p q).indicator (fun _ => (1 : ℝ)) s) ^ 2
      = u i ^ 2 * (q - p) := fun i => by
    have e : ∀ s, (u i * (Set.Ioc p q).indicator (fun _ => (1 : ℝ)) s) ^ 2
        = (Set.Ioc p q).indicator (fun _ => u i ^ 2) s := fun s => by
      by_cases hs : s ∈ Set.Ioc p q <;> simp [hs]
    simp_rw [e]
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr
      (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left hp)), setIntegral_const,
      Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hpq.le), smul_eq_mul,
      mul_comm]
  simp_rw [hv] at key
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr hpq.le),
    ← setIntegral_congr_ae (f := fun ω => Complex.exp ((vectorIntegral W hcoord G ω : ℂ)
      * Complex.I)) (ℱ.le p A hA) (hGi.mono fun ω hω _ => by rw [hω]), key, ← Finset.sum_mul]
  congr 3
  ring

end LevyStochCalc.Brownian.Ito
