/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Driver.Shift.Germ
import LevyStochCalc.Driver.JointPRPProcess
import LevyStochCalc.Brownian.ItoTimeShift
import LevyStochCalc.Brownian.MultidimIto
import LevyStochCalc.Poisson.CompensatedTimeShift

/-!
# Stochastic integrals against a restarted Lévy driver

The Itô integral and the compensated integral against a Lévy driver restarted at `s ≥ 0`, of
integrands agreeing with `Z (s + r)` and `U (s + r)` on `[0, t]`, are the increments over
`(s, s + t]` of the integrals of `Z` and `U` against the original driver. The filtration of the
restarted integrals is any filtration `𝒢` equal to `r ↦ ℱ (s + r⁺)`; for the right-continuous
augmentation `ℱ` of the joint filtration with an independent initial σ-algebra, `𝒢` is the same
construction for the restarted driver, with the past up to `s` as initial σ-algebra. Conversely
the integral processes of integrands of the restarted driver are, at every time, the integrals
against the original driver of the integrands moved to start at `s`.

## Main statements

* `LevyStochCalc.Driver.LevyDriver.stochasticIntegral_shift_W`: the Itô integral.
* `LevyStochCalc.Driver.LevyDriver.stochasticIntegral_shift_N`: the compensated integral.
* `LevyStochCalc.Driver.horizonProcess_unshift`: the Itô integral process at every time.
* `LevyStochCalc.Driver.markedHorizonProcess_unshift`: the compensated integral process at every
  time.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace LevyStochCalc.Driver

open Brownian.Ito Poisson.Compensated LevyStochCalc.Probability

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}
  {ℱ 𝒢 : Filtration ℝ ‹MeasurableSpace Ω›} {s t : ℝ}

/-- The Itô integral over `[0, t]` against the Brownian motion restarted at `s ≥ 0` of an integrand
agreeing with `r ↦ H (s + r)` on `[0, t]` is the increment over `(s, s + t]` of the integral of
`H`. -/
theorem stochasticIntegralBrownian_shift (W : Brownian.BrownianMotion P)
    (hℱ : Brownian.IsBrownianFiltration W ℱ) (hs : 0 ≤ s) (h𝒢 : shiftFiltration ℱ s = 𝒢)
    (h𝒢W : Brownian.IsBrownianFiltration (W.shift s hs) 𝒢) {H K : Ω → ℝ → ℝ}
    (hm : Measurable (Function.uncurry H)) (hp : ProgressivelyMeasurable ℱ H)
    (hq : ∀ T, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T, (‖H ω r‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    (hm' : Measurable (Function.uncurry K)) (hp' : ProgressivelyMeasurable 𝒢 K)
    (hq' : ∀ T, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T, (‖K ω r‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    (ht : 0 ≤ t) (hK : ∀ ω, ∀ r ∈ Set.Icc (0 : ℝ) t, K ω r = H ω (s + r)) :
    stochasticIntegralBrownian (W.shift s hs) 𝒢 h𝒢W K hm' hp' hq' t
      =ᵐ[P] fun ω => stochasticIntegralBrownian W ℱ hℱ H hm hp hq (s + t) ω
        - stochasticIntegralBrownian W ℱ hℱ H hm hp hq s ω := by
  subst h𝒢
  rcases eq_or_lt_of_le ht with rfl | ht
  · filter_upwards [stochasticIntegralBrownian_ae_zero_of_nonpos (W.shift s hs) _ h𝒢W K hm' hp' hq'
      le_rfl] with ω hω
    rw [hω, add_zero, sub_self]
    rfl
  · refine (stochasticIntegralBrownian_congr_ae (W.shift s hs) _ h𝒢W hm' hp' hq'
      (measurable_uncurry_restart hm s) hp.restart (sq_int_global_restart hs hq) ht
      (Filter.Eventually.of_forall fun ω => ?_)).trans
      (stochasticIntegralBrownian_restart W hℱ hs hm hp hq _ _ _ ht)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    rw [hK ω r hr, Set.indicator_of_mem (show r ∈ Set.Ici (0 : ℝ) from hr.1)]

namespace LevyDriver

variable (D : LevyDriver.{u, v, w} P d ν)

/-- **The Itô integral against the restarted driver.** The integral over `[0, t]` against the
Brownian motion of the driver restarted at `s ≥ 0` of an integrand agreeing with `r ↦ Z (s + r)`
on `[0, t]` is the increment over `(s, s + t]` of the integral of `Z`. -/
theorem stochasticIntegral_shift_W (hℱ : ∀ i, Brownian.IsBrownianFiltration (D.W.W i) ℱ)
    (hs : 0 ≤ s) (h𝒢 : shiftFiltration ℱ s = 𝒢)
    (h𝒢W : ∀ i, Brownian.IsBrownianFiltration ((D.shift s hs).W.W i) 𝒢)
    {Z Z' : ℝ → Ω → (Fin d → ℝ)}
    (hm : ∀ i : Fin d, Measurable (Function.uncurry fun ω r => Z r ω i))
    (hp : ∀ i : Fin d, ProgressivelyMeasurable ℱ fun ω r => Z r ω i)
    (hq : ∀ i : Fin d, ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T,
      (‖Z r ω i‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    (hm' : ∀ i : Fin d, Measurable (Function.uncurry fun ω r => Z' r ω i))
    (hp' : ∀ i : Fin d, ProgressivelyMeasurable 𝒢 fun ω r => Z' r ω i)
    (hq' : ∀ i : Fin d, ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T,
      (‖Z' r ω i‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    (ht : 0 ≤ t) (hZ : ∀ ω, ∀ r ∈ Set.Icc (0 : ℝ) t, Z' r ω = Z (s + r) ω) :
    (D.shift s hs).W.stochasticIntegral 𝒢 h𝒢W Z' hm' hp' hq' t
      =ᵐ[P] fun ω => D.W.stochasticIntegral ℱ hℱ Z hm hp hq (s + t) ω
        - D.W.stochasticIntegral ℱ hℱ Z hm hp hq s ω := by
  have h := fun i : Fin d => stochasticIntegralBrownian_shift (D.W.W i) (hℱ i) hs h𝒢 (h𝒢W i)
    (hm i) (hp i) (hq i) (hm' i) (hp' i) (hq' i) ht fun ω r hr => congrFun (hZ ω r hr) i
  filter_upwards [Filter.eventually_all.2 h] with ω hω
  exact (Finset.sum_congr rfl fun i _ => hω i).trans (Finset.sum_sub_distrib _ _)

/-- **The compensated integral against the restarted driver.** The integral over `[0, t]` against
the compensated measure of the driver restarted at `s ≥ 0` of a marked integrand agreeing with
`r ↦ φ (s + r)` on `[0, t]` is the increment over `(s, s + t]` of the integral of `φ`. -/
theorem stochasticIntegral_shift_N (hℱ : Poisson.IsPoissonFiltration D.N ℱ)
    (hs : 0 ≤ s) (h𝒢 : shiftFiltration ℱ s = 𝒢)
    (h𝒢N : Poisson.IsPoissonFiltration (D.shift s hs).N 𝒢) {φ ψ : Ω → ℝ → E → ℝ}
    (hm : Measurable fun p : Ω × ℝ × E => φ p.1 p.2.1 p.2.2)
    (hp : MarkedProgressivelyMeasurable ℱ φ)
    (hq : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T, ∫⁻ e,
      (‖φ ω r e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤)
    (hm' : Measurable fun p : Ω × ℝ × E => ψ p.1 p.2.1 p.2.2)
    (hp' : MarkedProgressivelyMeasurable 𝒢 ψ)
    (hq' : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T, ∫⁻ e,
      (‖ψ ω r e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤)
    (ht : 0 ≤ t) (hψ : ∀ ω, ∀ r ∈ Set.Icc (0 : ℝ) t, ∀ e, ψ ω r e = φ ω (s + r) e) :
    Poisson.Compensated.stochasticIntegral (D.shift s hs).N 𝒢 h𝒢N ψ hm' hp' hq' t
      =ᵐ[P] fun ω => Poisson.Compensated.stochasticIntegral D.N ℱ hℱ φ hm hp hq (s + t) ω
        - Poisson.Compensated.stochasticIntegral D.N ℱ hℱ φ hm hp hq s ω := by
  subst h𝒢
  rcases eq_or_lt_of_le ht with rfl | ht
  · filter_upwards [Poisson.Compensated.stochasticIntegral_ae_zero_of_nonpos (D.shift s hs).N h𝒢N
      hm' hp' hq' le_rfl] with ω hω
    rw [hω, add_zero, sub_self]
    rfl
  · refine (Poisson.Compensated.stochasticIntegral_congr_ae (D.shift s hs).N h𝒢N _ _ hm'
      (measurable_marked_restart hm s) hp' hp.restart hq' (sq_int_global_marked_restart hs hq) ht
      (Ito.markedEnergyMeasure_ae_eq_of_ae_ae (P := P) (ν := ν) hm'
        (ψ := fun ω r e => (Set.Ici (0 : ℝ)).indicator (fun r => φ ω (s + r) e) r)
        (measurable_marked_restart hm s) t
        (Filter.Eventually.of_forall fun ω => ?_))).trans
      (Poisson.Compensated.stochasticIntegral_restart D.N hℱ hs hm hp hq _ _ _ ht)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr e
    rw [hψ ω r hr e, Set.indicator_of_mem (show r ∈ Set.Ici (0 : ℝ) from hr.1)]

end LevyDriver

/-- **The Itô integral process of a moved integrand.** At every time `t`, the integral over
`[0, t]` against the restarted Brownian motion is the integral over `[0, s + t]` of the integrand
moved to start at `s`. -/
theorem horizonProcess_unshift {T : ℝ} (W : Brownian.BrownianMotion P)
    (hℱ : Brownian.IsBrownianFiltration W ℱ) (hs : 0 ≤ s)
    (G : HorizonIntegrand P (shiftFiltration ℱ s) T) (ht : 0 < t) :
    horizonProcess W hℱ (G.unshift hs) (s + t)
      =ᵐ[P] horizonProcess (W.shift s hs) (hℱ.shift hs) G t :=
  stochasticIntegralBrownian_unshift W hℱ hs G.measurable_uncurry G.progressive G.sq_int_global
    (fun ω r hr => G.vanishing ω r fun h => absurd h.1 hr.not_ge) _ _ _ ht

/-- **The compensated integral process of a moved integrand.** At every time `t`, the integral over
`[0, t]` against the restarted compensated measure is the integral over `[0, s + t]` of the marked
integrand moved to start at `s`. -/
theorem markedHorizonProcess_unshift {T : ℝ} (N : Poisson.PoissonRandomMeasure.{u, v, w} P ν)
    (hℱ : Poisson.IsPoissonFiltration N ℱ) (hs : 0 ≤ s)
    (K : MarkedHorizonIntegrand P ν (shiftFiltration ℱ s) T) (ht : 0 < t) :
    markedHorizonProcess N hℱ (K.unshift hs) (s + t)
      =ᵐ[P] markedHorizonProcess (N.shift s hs) (hℱ.shift hs) K t :=
  stochasticIntegral_unshift N hℱ hs K.measurable_uncurry K.progressive K.sq_int_global
    (fun ω r e hr => K.vanishing ω r e fun h => absurd h.1 hr.not_ge) _ _ _ ht

end LevyStochCalc.Driver
