/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Brownian.DeterministicCharacter
import LevyStochCalc.Probability.GaussianPairPairing

/-!
# Pairs of Itô integrals of deterministic kernels

Two vector Itô integrals `X = ∑_k ∫_0^T h_k dW^k` and `S = ∑_k ∫_0^T g_k dW^k` of deterministic
square-integrable kernels vanishing up to time `p` form, conditionally on `ℱ_p`, a centred
Gaussian pair with covariances `∑_k ∫ h_k²`, `∑_k ∫ h_k g_k` and `∑_k ∫ g_k²`.

## Main statements

* `isCondGaussianPair_vectorIntegral` — the statement above.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace LevyStochCalc.Brownian.Ito

open Multidim.MultidimBrownianMotion

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  (W : Multidim.MultidimBrownianMotion P d) {ℱ : Filtration ℝ mΩ}
  (hcoord : ∀ k : Fin d, IsBrownianFiltration (W.W k) ℱ) {T p : ℝ}

/-- **Itô integrals of deterministic kernels vanishing up to time `p`** are jointly Gaussian and
independent of `ℱ_p`. -/
theorem isCondGaussianPair_vectorIntegral (hp : 0 ≤ p) (hpT : p < T)
    (H G : ∀ _ : Fin d, HorizonIntegrand P ℱ T) {h g : Fin d → ℝ → ℝ}
    (hH : ∀ k ω s, (H k).toFun ω s = h k s) (hG : ∀ k ω s, (G k).toFun ω s = g k s)
    (hh : ∀ k, ∀ s ≤ p, h k s = 0) (hg : ∀ k, ∀ s ≤ p, g k s = 0) :
    Probability.IsCondGaussianPair (ℱ p) P (vectorIntegral W hcoord H) (vectorIntegral W hcoord G)
      (∑ k, ∫ s in Set.Icc 0 T, h k s ^ 2) (∑ k, ∫ s in Set.Icc 0 T, h k s * g k s)
      (∑ k, ∫ s in Set.Icc 0 T, g k s ^ 2) := by
  intro A hA u w
  have hT : 0 < T := hp.trans_lt hpT
  set R : ∀ _ : Fin d, HorizonIntegrand P ℱ T := fun k => ((H k).smul u).add ((G k).smul w) with hR
  have hRe : ∀ k ω s, (R k).toFun ω s = u * h k s + w * g k s := fun k ω s => by
    rw [← hH k ω s, ← hG k ω s]
    rfl
  have hRi : ∀ᵐ ω ∂P, vectorIntegral W hcoord R ω
      = u * vectorIntegral W hcoord H ω + w * vectorIntegral W hcoord G ω := by
    have h1 : ∀ᵐ ω ∂P, ∀ k, (R k).integral (W.W k) (hcoord k) ω
        = u * (H k).integral (W.W k) (hcoord k) ω + w * (G k).integral (W.W k) (hcoord k) ω := by
      refine ae_all_iff.mpr fun k => ?_
      filter_upwards [HorizonIntegrand.integral_add (W.W k) (hcoord k) hT ((H k).smul u)
        ((G k).smul w), HorizonIntegrand.integral_smul (W.W k) (hcoord k) hT u (H k),
        HorizonIntegrand.integral_smul (W.W k) (hcoord k) hT w (G k)] with ω e1 e2 e3
      rw [e1, e2, e3]
    filter_upwards [h1] with ω hω
    simp only [vectorIntegral, hω, Finset.sum_add_distrib, Finset.mul_sum]
  have key := setIntegral_character_vectorIntegral W hcoord hp hpT R hRe
    (fun k s hs => by rw [hh k s hs, hg k s hs, mul_zero, mul_zero, add_zero]) hA
  have hl : ∫ ω in A, Complex.exp ((vectorIntegral W hcoord R ω : ℂ) * Complex.I) ∂P
      = ∫ ω in A, Complex.exp (((u * vectorIntegral W hcoord H ω
          + w * vectorIntegral W hcoord G ω : ℝ) : ℂ) * Complex.I) ∂P :=
    integral_congr_ae (ae_restrict_of_ae (hRi.mono fun ω hω => by simp only [hω]))
  have hv : ∀ k, ∫ s in Set.Icc 0 T, (u * h k s + w * g k s) ^ 2
      = u ^ 2 * (∫ s in Set.Icc 0 T, h k s ^ 2)
        + 2 * u * w * (∫ s in Set.Icc 0 T, h k s * g k s)
        + w ^ 2 * ∫ s in Set.Icc 0 T, g k s ^ 2 := fun k => by
    have m1 := (H k).memLp_kernel (hH k)
    have m2 := (G k).memLp_kernel (hG k)
    have i1 : Integrable (fun s => u ^ 2 * h k s ^ 2) (volume.restrict (Set.Icc 0 T)) :=
      m1.integrable_sq.const_mul _
    have i2 : Integrable (fun s => 2 * u * w * (h k s * g k s))
      (volume.restrict (Set.Icc 0 T)) := (m1.integrable_mul m2).const_mul _
    have i3 : Integrable (fun s => w ^ 2 * g k s ^ 2) (volume.restrict (Set.Icc 0 T)) :=
      m2.integrable_sq.const_mul _
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
    refine Eq.trans ?_ (integral_add (i1.add i2) i3)
    exact integral_congr_ae (ae_of_all _ fun s => by ring)
  rw [← hl, key]
  simp only [hv, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 3
  ring

end LevyStochCalc.Brownian.Ito
