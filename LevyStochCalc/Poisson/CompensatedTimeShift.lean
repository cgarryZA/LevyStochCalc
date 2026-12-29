/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Poisson.TimeShift
import LevyStochCalc.Poisson.CompensatedCountPairing
import LevyStochCalc.Ito.CompensatedLocalityWindow
import LevyStochCalc.Probability.TimeShiftEnergy

/-!
# The compensated integral of a restarted Poisson random measure

Let `N` be a Poisson random measure for `ℱ` and `Nˢ` the measure of its atoms after `s ≥ 0`, with
times measured from `s` and the filtration `t ↦ ℱ (s + t⁺)`. An admissible marked integrand `ψ` of
the restarted filtration that vanishes before time `0`, moved to start at `s`, satisfies

`∫₀^{s+t} ∫ ψ(r − s, e) dÑ = ∫₀ᵗ ∫ ψ dÑˢ`,

and an admissible marked integrand `φ` of `ℱ` satisfies

`∫₀ᵗ ∫ φ(s + r, e) dÑˢ = ∫₀^{s+t} ∫ φ dÑ − ∫₀ˢ ∫ φ dÑ`.

## Main statements

* `LevyStochCalc.Poisson.Compensated.stochasticIntegral_unshift`: the first identity.
* `LevyStochCalc.Poisson.Compensated.stochasticIntegral_restart`: the second identity.
* `LevyStochCalc.Poisson.Compensated.MarkedHorizonIntegrand.integral_unshift`: the first identity
  on a horizon.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace LevyStochCalc.Poisson.Compensated

open LevyStochCalc.Brownian.Ito (indIoc)

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {s : ℝ}

section Integrand

/-- A jointly measurable marked process moved in time is jointly measurable. -/
theorem measurable_marked_unshift {ψ : Ω → ℝ → E → ℝ}
    (hm : Measurable fun p : Ω × ℝ × E => ψ p.1 p.2.1 p.2.2) (s : ℝ) :
    Measurable fun p : Ω × ℝ × E => ψ p.1 (p.2.1 - s) p.2.2 :=
  hm.comp (by fun_prop : Measurable fun p : Ω × ℝ × E =>
    ((p.1, p.2.1 - s, p.2.2) : Ω × ℝ × E))

/-- A jointly measurable marked process read from the time `s` on is jointly measurable. -/
theorem measurable_marked_restart {φ : Ω → ℝ → E → ℝ}
    (hm : Measurable fun p : Ω × ℝ × E => φ p.1 p.2.1 p.2.2) (s : ℝ) :
    Measurable fun p : Ω × ℝ × E =>
      (Set.Ici (0 : ℝ)).indicator (fun r => φ p.1 (s + r) p.2.2) p.2.1 := by
  have h1 : Measurable fun p : Ω × ℝ × E => φ p.1 (s + p.2.1) p.2.2 :=
    hm.comp (by fun_prop : Measurable fun p : Ω × ℝ × E =>
      ((p.1, s + p.2.1, p.2.2) : Ω × ℝ × E))
  exact h1.indicator (s := (fun p : Ω × ℝ × E => p.2.1) ⁻¹' Set.Ici (0 : ℝ))
    ((measurable_fst.comp measurable_snd) measurableSet_Ici)

omit [IsProbabilityMeasure P] [SigmaFinite ν] in
/-- The energy over `[0, s + t]` of the difference of two marked processes moved in time. -/
theorem lintegral_sq_sub_marked_unshift {ψ χ : Ω → ℝ → E → ℝ} (hs : 0 ≤ s) (t : ℝ)
    (h0 : ∀ ω r e, r < 0 → ψ ω r e = 0) (h0' : ∀ ω r e, r < 0 → χ ω r e = 0) :
    ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) (s + t), ∫⁻ e,
        (‖ψ ω (r - s) e - χ ω (r - s) e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P
      = ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) t, ∫⁻ e,
        (‖ψ ω r e - χ ω r e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P :=
  lintegral_congr fun ω => Probability.setLIntegral_Icc_comp_sub hs t
    (F := fun r => ∫⁻ e, (‖ψ ω r e - χ ω r e‖₊ : ℝ≥0∞) ^ 2 ∂ν) fun r hr => by
      simp [h0 ω r _ hr, h0' ω r _ hr]

omit [IsProbabilityMeasure P] [SigmaFinite ν] in
/-- The energy over `[0, s + t]` of a marked process moved to start at `s`. -/
theorem lintegral_sq_marked_unshift {ψ : Ω → ℝ → E → ℝ} (hs : 0 ≤ s) (t : ℝ)
    (h0 : ∀ ω r e, r < 0 → ψ ω r e = 0) :
    ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) (s + t), ∫⁻ e,
        (‖ψ ω (r - s) e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P
      = ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) t, ∫⁻ e, (‖ψ ω r e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P :=
  lintegral_congr fun ω => Probability.setLIntegral_Icc_comp_sub hs t
    (F := fun r => ∫⁻ e, (‖ψ ω r e‖₊ : ℝ≥0∞) ^ 2 ∂ν) fun r hr => by simp [h0 ω r _ hr]

omit [IsProbabilityMeasure P] [SigmaFinite ν] in
/-- A marked process of finite energy on every horizon, moved to start at `s`, has finite energy
on every horizon. -/
theorem sq_int_global_marked_unshift {ψ : Ω → ℝ → E → ℝ} (hs : 0 ≤ s)
    (h0 : ∀ ω r e, r < 0 → ψ ω r e = 0)
    (hq : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T, ∫⁻ e,
      (‖ψ ω r e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤) :
    ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T, ∫⁻ e,
      (‖ψ ω (r - s) e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤ := fun T hT => by
  refine lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono_set
    (Set.Icc_subset_Icc_right (show T ≤ s + T by linarith))) ?_
  rw [lintegral_sq_marked_unshift hs T h0]
  exact hq T hT

omit [IsProbabilityMeasure P] [SigmaFinite ν] in
/-- A marked process of finite energy on every horizon, read from the time `s` on, has finite
energy on every horizon. -/
theorem sq_int_global_marked_restart {φ : Ω → ℝ → E → ℝ} (hs : 0 ≤ s)
    (hq : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T, ∫⁻ e,
      (‖φ ω r e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤) :
    ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T, ∫⁻ e,
      (‖(Set.Ici (0 : ℝ)).indicator (fun r => φ ω (s + r) e) r‖₊ : ℝ≥0∞) ^ 2
        ∂ν ∂volume ∂P < ⊤ := by
  intro T hT
  rw [← lintegral_sq_marked_unshift
    (ψ := fun ω r e => (Set.Ici (0 : ℝ)).indicator (fun r => φ ω (s + r) e) r) hs T
    fun ω r e hr => Set.indicator_of_notMem (not_le.2 hr) _]
  refine lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun r => lintegral_mono fun e => ?_)
    (hq (s + T) (by linarith))
  by_cases hr : r - s ∈ Set.Ici (0 : ℝ)
  · rw [Set.indicator_of_mem hr, add_sub_cancel]
  · rw [Set.indicator_of_notMem hr]
    simp

end Integrand

section Step

variable (N : PoissonRandomMeasure.{u, v, w} P ν) (hℱ : IsPoissonFiltration N ℱ)

/-- Finite sums of admissible marked integrands are admissible, and their integral is the sum of
the integrals. -/
theorem exists_markedHorizonIntegrand_sum {ι : Type*} {T : ℝ} (hT : 0 < T) (S : Finset ι)
    {f : ι → Ω → ℝ → E → ℝ} {I : ι → Ω → ℝ}
    (h : ∀ j ∈ S, ∃ K : MarkedHorizonIntegrand P ν ℱ T, K.toFun = f j ∧
      K.integral N hℱ =ᵐ[P] I j) :
    ∃ K : MarkedHorizonIntegrand P ν ℱ T, (K.toFun = fun ω r e => ∑ j ∈ S, f j ω r e) ∧
      K.integral N hℱ =ᵐ[P] fun ω => ∑ j ∈ S, I j ω := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨MarkedHorizonIntegrand.zero P ν ℱ T, ?_, ?_⟩
    · funext ω r e
      simp [MarkedHorizonIntegrand.zero]
    · filter_upwards [MarkedHorizonIntegrand.integral_zero N hℱ hT] with ω hω
      simpa using hω
  | insert j S hj ih =>
    obtain ⟨K₁, h1, h1'⟩ := h j (Finset.mem_insert_self j S)
    obtain ⟨K₂, h2, h2'⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨K₁.add K₂, ?_, ?_⟩
    · funext ω r e
      change K₁.toFun ω r e + K₂.toFun ω r e = _
      rw [h1, h2, Finset.sum_insert hj]
    · filter_upwards [MarkedHorizonIntegrand.integral_add N hℱ hT K₁ K₂, h1', h2'] with ω e e1 e2
      rw [e, e1, e2, Finset.sum_insert hj]

/-- **A mark-step integrand moved to start at `a ≥ 0`** is an admissible integrand, and its
compensated integral is the sum of its coefficients times the compensated masses of the moved
cells. -/
theorem MarkStep.exists_horizonIntegrand_moved {g : TimeGrid} (G : MarkStep Ω E ν g) {a T : ℝ}
    (ha : 0 ≤ a) (haT : 0 < T) (hg : a + g.horizon ≤ T)
    (hG : ∀ i, i < g.N₀ → ∀ k, StronglyMeasurable[ℱ (a + g.p i)] (G.ξ i k)) :
    ∃ K : MarkedHorizonIntegrand P ν ℱ T,
      (∀ ω r e, K.toFun ω r e = G.eval (r - a) e ω) ∧
      K.integral N hℱ =ᵐ[P] fun ω => ∑ i ∈ Finset.range g.N₀, ∑ k, G.ξ i k ω
        * N.compensated (Set.Ioc (a + g.p i) (a + g.p (i + 1)) ×ˢ G.B k) ω := by
  obtain ⟨K, hK, hKi⟩ := exists_markedHorizonIntegrand_sum N hℱ haT (Finset.range g.N₀)
    (f := fun i ω r e => ∑ k, G.ξ i k ω
      * (Set.Ioc (a + g.p i) (a + g.p (i + 1)) ×ˢ G.B k).indicator (fun _ => (1 : ℝ)) (r, e))
    (I := fun i ω => ∑ k, G.ξ i k ω
      * N.compensated (Set.Ioc (a + g.p i) (a + g.p (i + 1)) ×ˢ G.B k) ω) fun i hi =>
    exists_markedHorizonIntegrand_sum N hℱ haT Finset.univ
      (f := fun k ω r e => G.ξ i k ω
        * (Set.Ioc (a + g.p i) (a + g.p (i + 1)) ×ˢ G.B k).indicator (fun _ => (1 : ℝ)) (r, e))
      (I := fun k ω => G.ξ i k ω
        * N.compensated (Set.Ioc (a + g.p i) (a + g.p (i + 1)) ×ˢ G.B k) ω) fun k _ => by
      have hi' := Finset.mem_range.1 hi
      obtain ⟨M, hM⟩ := G.ξ_bounded i k
      have hp0 : 0 ≤ a + g.p i := add_nonneg ha (g.p_nonneg hi'.le)
      have hpT : a + g.p (i + 1) ≤ T :=
        (add_le_add_right (g.p_mono hi' le_rfl) a).trans hg
      have hsub : Set.Ioc (a + g.p i) (a + g.p (i + 1)) ×ˢ G.B k
          ⊆ Set.Ioc (a + g.p i) T ×ˢ Set.univ :=
        Set.prod_mono (Set.Ioc_subset_Ioc_right hpT) (Set.subset_univ _)
      exact ⟨MarkedHorizonIntegrand.countWeight (P := P) hp0
        (measurableSet_Ioc.prod (G.B_measurable k)) hsub
        (referenceIntensity_Ioc_prod_ne_top (G.B_finite k)) (hG i hi' k) hM, rfl,
        MarkedHorizonIntegrand.integral_countWeight N hℱ haT hp0
          ((add_le_add_right (g.p_mono hi'.le le_rfl) a).trans hg) _ hsub _ (hG i hi' k) hM⟩
  refine ⟨K, fun ω r e => ?_, hKi⟩
  rw [hK, MarkStep.eval]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hiff : r ∈ Set.Ioc (a + g.p i) (a + g.p (i + 1)) ↔
      r - a ∈ Set.Ioc (g.p i) (g.p (i + 1)) := by
    simp only [Set.mem_Ioc, lt_sub_iff_add_lt', sub_le_iff_le_add']
  by_cases h1 : r - a ∈ Set.Ioc (g.p i) (g.p (i + 1)) <;> by_cases h2 : e ∈ G.B k
  · rw [Set.indicator_of_mem (Set.mk_mem_prod (hiff.2 h1) h2), Set.indicator_of_mem h1,
      Set.indicator_of_mem h2, one_mul]
  · rw [Set.indicator_of_notMem fun h => h2 h.2, Set.indicator_of_notMem h2]
    ring
  · rw [Set.indicator_of_notMem fun h => h1 (hiff.1 h.1), Set.indicator_of_notMem h1]
    ring
  · rw [Set.indicator_of_notMem fun h => h2 h.2, Set.indicator_of_notMem h2]
    ring

end Step

/-- **The compensated integral of a restarted Poisson random measure.** An admissible marked
integrand `ψ` of the filtration restarted at `s ≥ 0` that vanishes before time `0`, moved to start
at `s`, has over `[0, s + t]` the integral of `ψ` over `[0, t]` against the restarted compensated
measure. -/
theorem stochasticIntegral_unshift (N : PoissonRandomMeasure.{u, v, w} P ν)
    (hℱ : IsPoissonFiltration N ℱ) (hs : 0 ≤ s) {ψ : Ω → ℝ → E → ℝ}
    (hm : Measurable fun p : Ω × ℝ × E => ψ p.1 p.2.1 p.2.2)
    (hp : Probability.MarkedProgressivelyMeasurable (Probability.shiftFiltration ℱ s) ψ)
    (hq : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T, ∫⁻ e,
      (‖ψ ω r e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤)
    (h0 : ∀ ω r e, r < 0 → ψ ω r e = 0)
    (hm' : Measurable fun p : Ω × ℝ × E => ψ p.1 (p.2.1 - s) p.2.2)
    (hp' : Probability.MarkedProgressivelyMeasurable ℱ fun ω r e => ψ ω (r - s) e)
    (hq' : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T, ∫⁻ e,
      (‖ψ ω (r - s) e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤) {t : ℝ} (ht : 0 < t) :
    stochasticIntegral N ℱ hℱ (fun ω r e => ψ ω (r - s) e) hm' hp' hq' (s + t)
      =ᵐ[P] stochasticIntegral (N.shift s hs) (Probability.shiftFiltration ℱ s) (hℱ.shift hs)
        ψ hm hp hq t := by
  have hst : 0 < s + t := by linarith
  refine Probability.ae_eq_of_forall_lintegral_sq_lt
    (stochasticIntegral_memLp N ℱ hℱ _ hm' hp' hq' _).aestronglyMeasurable
    (stochasticIntegral_memLp (N.shift s hs) _ (hℱ.shift hs) ψ hm hp hq _).aestronglyMeasurable
    fun ε hε => ?_
  obtain ⟨g, hgT, G, hGa, hGε⟩ : ∃ g : TimeGrid, g.horizon ≤ t ∧ ∃ G : MarkStep Ω E ν g,
      G.Adapted (Probability.shiftFiltration ℱ s) ∧ ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) t, ∫⁻ e,
        (‖ψ ω r e - G.eval r e ω‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ε := by
    obtain ⟨ℓ, -, G, h⟩ := exists_markStep_close (N.shift s hs)
      (Probability.shiftFiltration ℱ s) ψ hm hp ht (hq t ht) 0 hε
    exact ⟨_, (TimeGrid.dyadic_horizon t ht ℓ).le, G, h⟩
  have hswap : ∀ x y : ℝ, (‖x - y‖₊ : ℝ≥0∞) ^ 2 = (‖y - x‖₊ : ℝ≥0∞) ^ 2 := fun x y => by
    rw [← nnnorm_neg, neg_sub]
  have hev : ∀ ω r e, r < 0 → G.eval r e ω = 0 := fun ω r e hr =>
    Finset.sum_eq_zero fun i hi => by
      rw [Set.indicator_of_notMem fun h => absurd h.1
        (not_lt.2 (hr.le.trans (g.p_nonneg (Finset.mem_range.1 hi).le))), zero_mul]
  obtain ⟨K, hK, hKi⟩ := G.exists_horizonIntegrand_moved N hℱ hs hst
    (add_le_add_right hgT s) fun i hi k => by
    have h := hGa i hi k
    rwa [Probability.shiftFiltration_of_nonneg ℱ s (g.p_nonneg hi.le)] at h
  obtain ⟨L, hL, hLi⟩ := G.exists_horizonIntegrand_moved (N.shift s hs) (hℱ.shift hs) le_rfl ht
    (by rwa [zero_add])
    fun i hi k => by
      rw [zero_add]
      exact hGa i hi k
  have hKL : K.integral N hℱ =ᵐ[P] L.integral (N.shift s hs) (hℱ.shift hs) := by
    filter_upwards [hKi, hLi] with ω e1 e2
    rw [e1, e2]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k _ => ?_
    rw [zero_add, zero_add, N.shift_compensated_Ioc hs
      (g.p_nonneg (Finset.mem_range.1 hi).le) _ (G.B_measurable k)]
  refine ⟨K.integral N hℱ, (MarkedHorizonIntegrand.memLp N hℱ K).aestronglyMeasurable, ?_, ?_⟩
  · refine (le_of_eq (itoIsometry_diff_compensated N ℱ hℱ K.toFun _ K.measurable_uncurry hm'
      K.progressive hp' K.sq_int_global hq' (s + t) hst)).trans ?_
    simp_rw [hK]
    rw [lintegral_sq_sub_marked_unshift (ψ := fun ω r e => G.eval r e ω) hs t hev h0]
    simp_rw [hswap _ (ψ _ _ _)]
    exact hGε.le
  · have hiso := itoIsometry_diff_compensated (N.shift s hs) _ (hℱ.shift hs) L.toFun ψ
      L.measurable_uncurry hm L.progressive hp L.sq_int_global hq t ht
    refine (lintegral_congr_ae ?_).trans_le (hiso.le.trans ?_)
    · filter_upwards [hKL] with ω hω
      rw [hω]
      rfl
    · simp_rw [hL, sub_zero, hswap _ (ψ _ _ _)]
      exact hGε.le

/-- **Restarting a compensated integral.** The integral over `[0, t]` against the Poisson random
measure restarted at `s ≥ 0` of an admissible marked integrand read from the time `s` on is the
increment of its integral over `(s, s + t]`. -/
theorem stochasticIntegral_restart (N : PoissonRandomMeasure.{u, v, w} P ν)
    (hℱ : IsPoissonFiltration N ℱ) (hs : 0 ≤ s) {φ : Ω → ℝ → E → ℝ}
    (hm : Measurable fun p : Ω × ℝ × E => φ p.1 p.2.1 p.2.2)
    (hp : Probability.MarkedProgressivelyMeasurable ℱ φ)
    (hq : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T, ∫⁻ e,
      (‖φ ω r e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤)
    (hm' : Measurable fun p : Ω × ℝ × E =>
      (Set.Ici (0 : ℝ)).indicator (fun r => φ p.1 (s + r) p.2.2) p.2.1)
    (hp' : Probability.MarkedProgressivelyMeasurable (Probability.shiftFiltration ℱ s)
      fun ω r e => (Set.Ici (0 : ℝ)).indicator (fun r => φ ω (s + r) e) r)
    (hq' : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T, ∫⁻ e,
      (‖(Set.Ici (0 : ℝ)).indicator (fun r => φ ω (s + r) e) r‖₊ : ℝ≥0∞) ^ 2
        ∂ν ∂volume ∂P < ⊤) {t : ℝ} (ht : 0 < t) :
    stochasticIntegral (N.shift s hs) (Probability.shiftFiltration ℱ s) (hℱ.shift hs)
        (fun ω r e => (Set.Ici (0 : ℝ)).indicator (fun r => φ ω (s + r) e) r) hm' hp' hq' t
      =ᵐ[P] fun ω => stochasticIntegral N ℱ hℱ φ hm hp hq (s + t) ω
        - stochasticIntegral N ℱ hℱ φ hm hp hq s ω := by
  have hst : 0 < s + t := by linarith
  have h0 : ∀ (ω : Ω) (r : ℝ) (e : E), r < 0 →
      (Set.Ici (0 : ℝ)).indicator (fun r => φ ω (s + r) e) r = 0 := fun ω r e hr =>
    Set.indicator_of_notMem (not_le.2 hr) _
  have hmu := measurable_marked_unshift
    (ψ := fun ω r e => (Set.Ici (0 : ℝ)).indicator (fun r => φ ω (s + r) e) r) hm' s
  have h1 := stochasticIntegral_unshift N hℱ hs hm' hp' hq' h0
    hmu (hp'.unshift h0) (sq_int_global_marked_unshift hs h0 hq') ht
  have h2 := stochasticIntegral_indicator_Ioc N hℱ hm hp hq hs (show s < s + t by linarith)
  have h3 := stochasticIntegral_congr_ae N hℱ _ _
    hmu (measurable_indIoc_mul hm s (s + t)) (hp'.unshift h0)
    (markedProgressivelyMeasurable_indIoc_mul hp s (s + t))
    (sq_int_global_marked_unshift hs h0 hq') (sq_int_global_indIoc_mul hq s (s + t)) hst
    (LevyStochCalc.Ito.markedEnergyMeasure_ae_eq_of_ae_ae hmu
      (measurable_indIoc_mul hm s (s + t)) (s + t) (Filter.Eventually.of_forall fun ω => by
      have hnull : (volume.restrict (Set.Icc (0 : ℝ) (s + t))) {s} = 0 :=
        le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) bot_le
      filter_upwards [compl_mem_ae_iff.mpr hnull, ae_restrict_mem measurableSet_Icc] with
        r hr hrt e
      have hne : r ≠ s := by simpa using hr
      change (Set.Ici (0 : ℝ)).indicator (fun r => φ ω (s + r) e) (r - s)
        = (Set.Ioc s (s + t)).indicator (fun _ => (1 : ℝ)) r * φ ω r e
      rcases lt_or_gt_of_ne hne with h | h
      · rw [h0 ω _ e (by linarith), Set.indicator_of_notMem fun h' : r ∈ Set.Ioc s (s + t) =>
          absurd h'.1 (not_lt.2 h.le), zero_mul]
      · rw [Set.indicator_of_mem (show r - s ∈ Set.Ici (0 : ℝ) from sub_nonneg.2 h.le),
          Set.indicator_of_mem (show r ∈ Set.Ioc s (s + t) from ⟨h, hrt.2⟩), one_mul,
          add_sub_cancel]))
  filter_upwards [h1, h2, h3] with ω e1 e2 e3
  rw [← e1, e3, e2]

namespace MarkedHorizonIntegrand

/-- An admissible marked integrand on `[0, T]` for the filtration restarted at `s ≥ 0`, moved to
start at `s`, as an admissible marked integrand on `[0, s + T]`. -/
noncomputable def unshift {T : ℝ} (hs : 0 ≤ s)
    (G : MarkedHorizonIntegrand P ν (Probability.shiftFiltration ℱ s) T) :
    MarkedHorizonIntegrand P ν ℱ (s + T) where
  toFun ω r e := G.toFun ω (r - s) e
  measurable_uncurry := measurable_marked_unshift G.measurable_uncurry s
  progressive := G.progressive.unshift fun ω r e hr =>
    G.vanishing ω r e fun h => absurd h.1 hr.not_ge
  vanishing ω r e hr := by
    by_cases h : r < s
    · exact G.vanishing ω _ e fun h' => by linarith [h'.1]
    · exact G.vanishing ω _ e fun h' => hr ⟨hs.trans (not_lt.1 h), by linarith [h'.2]⟩
  energy_ne_top := by
    rw [markedEnergy, lintegral_sq_marked_unshift hs T fun ω r e hr =>
      G.vanishing ω r e fun h => absurd h.1 hr.not_ge]
    exact G.energy_ne_top

/-- The integral on a horizon against the restarted compensated measure is the integral of the
moved integrand against the original one. -/
theorem integral_unshift {T : ℝ} (N : PoissonRandomMeasure.{u, v, w} P ν)
    (hℱ : IsPoissonFiltration N ℱ) (hs : 0 ≤ s) (hT : 0 < T)
    (G : MarkedHorizonIntegrand P ν (Probability.shiftFiltration ℱ s) T) :
    (G.unshift hs).integral N hℱ =ᵐ[P] G.integral (N.shift s hs) (hℱ.shift hs) :=
  stochasticIntegral_unshift N hℱ hs G.measurable_uncurry G.progressive G.sq_int_global
    (fun ω r e hr => G.vanishing ω r e fun h => absurd h.1 hr.not_ge) _ _ _ hT

end MarkedHorizonIntegrand

end LevyStochCalc.Poisson.Compensated
