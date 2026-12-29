/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Brownian.ItoRange

/-!
# Deterministic Itô integrands

A deterministic function, measurable, square integrable on `[0, T]` and vanishing off it, is an
admissible integrand for every filtration; conversely the kernel of a deterministic admissible
integrand has these properties. An Itô integral whose integrand vanishes up to time `p` integrates
to zero over every set known at time `p`.

## Main statements

* `HorizonIntegrand.ofKernel` — a deterministic kernel as an admissible integrand.
* `HorizonIntegrand.measurable_kernel`, `HorizonIntegrand.memLp_kernel` — the converse.
* `setIntegral_stochasticIntegralBrownian_eq_zero` — the mean over a set known at time `p`.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace LevyStochCalc.Brownian.Ito

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ mΩ} {T : ℝ}

/-- The energy of a deterministic process is its squared `L²(0, T)` seminorm. -/
theorem energy_deterministic (h : ℝ → ℝ) :
    energy P T (fun _ s => h s) = eLpNorm h 2 (volume.restrict (Set.Icc 0 T)) ^ 2 := by
  rw [energy, eLpNorm_sq_eq_lintegral, lintegral_const, measure_univ, mul_one]

namespace HorizonIntegrand

/-- A deterministic kernel, measurable, vanishing off `[0, T]` and square integrable, as an
admissible integrand. -/
def ofKernel (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ mΩ) {h : ℝ → ℝ}
    (hm : Measurable h) (hvan : ∀ s ∉ Set.Icc 0 T, h s = 0)
    (h2 : MemLp h 2 (volume.restrict (Set.Icc 0 T))) : HorizonIntegrand P ℱ T where
  toFun := fun _ s => h s
  measurable_uncurry := hm.comp measurable_snd
  progressive := fun t => ((hm.indicator measurableSet_Iic).comp
    (@measurable_snd Ω ℝ (ℱ t) _)).stronglyMeasurable
  vanishing := fun _ s hs => hvan s hs
  energy_ne_top := by
    rw [energy_deterministic]
    exact ENNReal.pow_ne_top h2.2.ne

/-- The kernel of a deterministic admissible integrand is measurable. -/
theorem measurable_kernel (G : HorizonIntegrand P ℱ T) {h : ℝ → ℝ}
    (hG : ∀ ω s, G.toFun ω s = h s) : Measurable h := by
  obtain ⟨ω⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  rw [show h = fun s => G.toFun ω s from funext fun s => (hG ω s).symm]
  exact G.measurable_uncurry.comp measurable_prodMk_left

/-- The kernel of a deterministic admissible integrand vanishes off the horizon. -/
theorem kernel_vanishing (G : HorizonIntegrand P ℱ T) {h : ℝ → ℝ}
    (hG : ∀ ω s, G.toFun ω s = h s) (s : ℝ) (hs : s ∉ Set.Icc 0 T) : h s = 0 := by
  obtain ⟨ω⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  rw [← hG ω s, G.vanishing ω s hs]

/-- The kernel of a deterministic admissible integrand is square integrable. -/
theorem memLp_kernel (G : HorizonIntegrand P ℱ T) {h : ℝ → ℝ}
    (hG : ∀ ω s, G.toFun ω s = h s) : MemLp h 2 (volume.restrict (Set.Icc 0 T)) := by
  refine ⟨(G.measurable_kernel hG).aestronglyMeasurable, lt_top_iff_ne_top.mpr fun htop =>
    G.energy_ne_top ?_⟩
  rw [show G.toFun = fun _ s => h s from funext fun ω => funext fun s => hG ω s,
    energy_deterministic, htop]
  simp

end HorizonIntegrand

/-- **An Itô integral whose integrand vanishes up to time `p`** integrates to zero over every set
of `ℱ_p`, at each time `t ≥ p`. -/
theorem setIntegral_stochasticIntegralBrownian_eq_zero (W : BrownianMotion P)
    (hℱ : IsBrownianFiltration W ℱ) {H : Ω → ℝ → ℝ} (hm : Measurable (Function.uncurry H))
    (hp : Probability.ProgressivelyMeasurable ℱ H)
    (hq : ∀ T, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, (‖H ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    {p t : ℝ} (hp0 : 0 ≤ p) (hpt : p ≤ t) (hH : ∀ ω, ∀ s ≤ p, H ω s = 0) {A : Set Ω}
    (hA : MeasurableSet[ℱ p] A) :
    ∫ ω in A, stochasticIntegralBrownian W ℱ hℱ H hm hp hq t ω ∂P = 0 := by
  have hmart := martingale_stochasticIntegralBrownian W ℱ hℱ H hm hp hq
  have h0 : stochasticIntegralBrownian W ℱ hℱ H hm hp hq p =ᵐ[P] 0 := by
    have h2 := stochasticIntegralBrownian_lintegral_sq W ℱ hℱ H hm hp hq hp0
    have hz : ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) p, (‖H ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P = 0 := by
      refine (lintegral_congr fun ω => ?_).trans lintegral_zero
      refine (setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_).trans lintegral_zero
      simp [hH ω s hs.2]
    rw [hz] at h2
    have hae := (stochasticIntegralBrownian_memLp W ℱ hℱ H hm hp hq p).1.aemeasurable
    filter_upwards [(lintegral_eq_zero_iff'
      (hae.nnnorm.coe_nnreal_ennreal.pow_const 2)).mp h2] with ω hω
    simpa using hω
  rw [← setIntegral_condExp (ℱ.le p) (hmart.integrable t) hA,
    setIntegral_congr_ae (g := fun _ => (0 : ℝ)) (ℱ.le p A hA) ?_, integral_zero]
  filter_upwards [hmart.condExp_ae_eq hpt, h0] with ω h1 h2 _
  rw [h1, h2, Pi.zero_apply]

end LevyStochCalc.Brownian.Ito
