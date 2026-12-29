/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Brownian.TimeShift
import LevyStochCalc.Brownian.ItoRange
import LevyStochCalc.Brownian.ItoAlgebraAssociativity
import LevyStochCalc.Brownian.ItoLocalityStrict
import LevyStochCalc.Brownian.ItoDensityUnbounded
import LevyStochCalc.Brownian.ItoIncrementMomentBounds
import LevyStochCalc.Probability.TimeShiftEnergy

/-!
# The Itô integral of a restarted Brownian motion

Let `W` be a Brownian motion for `ℱ` and `Wˢ` the Brownian motion restarted at `s ≥ 0`, with the
filtration `t ↦ ℱ (s + t⁺)`. An admissible integrand `G` of the restarted filtration that vanishes
before time `0`, moved to start at `s`, satisfies

`∫₀^{s+t} G(r − s) dW_r = ∫₀ᵗ G dWˢ`,

and an admissible integrand `H` of `ℱ` satisfies

`∫₀ᵗ H(s + r) dWˢ_r = ∫₀^{s+t} H dW − ∫₀ˢ H dW`.

## Main statements

* `LevyStochCalc.Brownian.Ito.stochasticIntegralBrownian_unshift`: the first identity.
* `LevyStochCalc.Brownian.Ito.stochasticIntegralBrownian_restart`: the second identity.
* `LevyStochCalc.Brownian.Ito.HorizonIntegrand.integral_unshift`: the first identity on a
  horizon.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace LevyStochCalc.Brownian.Ito

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {s : ℝ}

section Integrand

/-- A jointly measurable process moved in time is jointly measurable. -/
theorem measurable_uncurry_unshift {G : Ω → ℝ → ℝ} (hm : Measurable (Function.uncurry G)) (s : ℝ) :
    Measurable (Function.uncurry fun ω r => G ω (r - s)) :=
  hm.comp (by fun_prop : Measurable fun p : Ω × ℝ => ((p.1, p.2 - s) : Ω × ℝ))

/-- A jointly measurable process read from the time `s` on is jointly measurable. -/
theorem measurable_uncurry_restart {H : Ω → ℝ → ℝ} (hm : Measurable (Function.uncurry H)) (s : ℝ) :
    Measurable (Function.uncurry fun ω => (Set.Ici (0 : ℝ)).indicator fun r => H ω (s + r)) := by
  have h1 : Measurable fun p : Ω × ℝ => H p.1 (s + p.2) :=
    hm.comp (by fun_prop : Measurable fun p : Ω × ℝ => ((p.1, s + p.2) : Ω × ℝ))
  exact h1.indicator (s := Prod.snd ⁻¹' Set.Ici (0 : ℝ)) (measurable_snd measurableSet_Ici)

omit [IsProbabilityMeasure P] in
/-- The energy over `[0, s + t]` of the difference of two processes moved in time. -/
theorem lintegral_sq_sub_unshift {G K : Ω → ℝ → ℝ} (hs : 0 ≤ s) (t : ℝ)
    (h0 : ∀ ω r, r < 0 → G ω r = 0) (h0' : ∀ ω r, r < 0 → K ω r = 0) :
    ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) (s + t), (‖G ω (r - s) - K ω (r - s)‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P
      = ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) t, (‖G ω r - K ω r‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P :=
  lintegral_congr fun ω => Probability.setLIntegral_Icc_comp_sub hs t
    (F := fun r => (‖G ω r - K ω r‖₊ : ℝ≥0∞) ^ 2) fun r hr => by simp [h0 ω r hr, h0' ω r hr]

omit [IsProbabilityMeasure P] in
/-- The energy over `[0, s + t]` of a process moved to start at `s`. -/
theorem lintegral_sq_unshift {G : Ω → ℝ → ℝ} (hs : 0 ≤ s) (t : ℝ)
    (h0 : ∀ ω r, r < 0 → G ω r = 0) :
    ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) (s + t), (‖G ω (r - s)‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P
      = ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) t, (‖G ω r‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P :=
  lintegral_congr fun ω => Probability.setLIntegral_Icc_comp_sub hs t
    (F := fun r => (‖G ω r‖₊ : ℝ≥0∞) ^ 2) fun r hr => by simp [h0 ω r hr]

omit [IsProbabilityMeasure P] in
/-- A process of finite energy on every horizon, moved to start at `s`, has finite energy on every
horizon. -/
theorem sq_int_global_unshift {G : Ω → ℝ → ℝ} (hs : 0 ≤ s) (h0 : ∀ ω r, r < 0 → G ω r = 0)
    (hq : ∀ T, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T, (‖G ω r‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤) :
    ∀ T, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T,
      (‖G ω (r - s)‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤ := fun T hT => by
  refine lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono_set
    (Set.Icc_subset_Icc_right (show T ≤ s + T by linarith))) ?_
  rw [lintegral_sq_unshift hs T h0]
  exact hq T hT

omit [IsProbabilityMeasure P] in
/-- A process of finite energy on every horizon, read from the time `s` on, has finite energy on
every horizon. -/
theorem sq_int_global_restart {H : Ω → ℝ → ℝ} (hs : 0 ≤ s)
    (hq : ∀ T, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T, (‖H ω r‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤) :
    ∀ T, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T,
      (‖(Set.Ici (0 : ℝ)).indicator (fun r => H ω (s + r)) r‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤ := by
  intro T hT
  rw [← lintegral_sq_unshift (G := fun ω => (Set.Ici (0 : ℝ)).indicator fun r => H ω (s + r)) hs T
    fun ω r hr => Set.indicator_of_notMem (not_le.2 hr) _]
  refine lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun r => ?_)
    (hq (s + T) (by linarith))
  by_cases hr : r - s ∈ Set.Ici (0 : ℝ)
  · rw [Set.indicator_of_mem hr, add_sub_cancel]
  · rw [Set.indicator_of_notMem hr]
    simp

end Integrand

namespace SimplePredictable

/-- A simple integrand moved to start at `s > 0`, with a zero coefficient on `(0, s]`. -/
noncomputable def unshift {t : ℝ} (H : SimplePredictable Ω t) (hs : 0 < s) :
    SimplePredictable Ω (s + t) where
  N := H.N + 1
  partition := Fin.cons 0 fun i => s + H.partition i
  partition_zero := rfl
  partition_le_T := by
    rw [← Fin.succ_last, Fin.cons_succ]
    exact add_le_add_right H.partition_le_T s
  partition_strictMono := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, H.partition_zero, add_zero]
      exact hs
    · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
      exact add_lt_add_right (H.partition_strictMono Fin.castSucc_lt_succ) s
  ξ := Fin.cons (fun _ => 0) H.ξ
  ξ_bounded i := Fin.cases ⟨0, fun ω => abs_zero.le⟩ (fun j => by simpa using H.ξ_bounded j) i
  ξ_measurable i := Fin.cases measurable_const
    (fun j => by simpa using H.ξ_measurable j) i

theorem unshift_partition_zero {t : ℝ} (H : SimplePredictable Ω t) (hs : 0 < s) :
    (H.unshift hs).partition (0 : Fin (H.N + 1)).castSucc = 0 := rfl

theorem unshift_partition_castSucc {t : ℝ} (H : SimplePredictable Ω t) (hs : 0 < s)
    (i : Fin H.N) :
    (H.unshift hs).partition (i.succ : Fin (H.N + 1)).castSucc = s + H.partition i.castSucc := rfl

theorem unshift_partition_succ {t : ℝ} (H : SimplePredictable Ω t) (hs : 0 < s)
    (i : Fin H.N) :
    (H.unshift hs).partition (i.succ : Fin (H.N + 1)).succ = s + H.partition i.succ := rfl

theorem unshift_eval {t : ℝ} (H : SimplePredictable Ω t) (hs : 0 < s) (r : ℝ) (ω : Ω) :
    (H.unshift hs).eval r ω = H.eval (r - s) ω := by
  refine (Fin.sum_univ_succ (n := H.N) fun i : Fin (H.N + 1) =>
    if (H.unshift hs).partition i.castSucc < r ∧ r ≤ (H.unshift hs).partition i.succ
      then (H.unshift hs).ξ i ω else 0).trans ?_
  have hz : (if (H.unshift hs).partition (0 : Fin (H.N + 1)).castSucc < r
      ∧ r ≤ (H.unshift hs).partition (0 : Fin (H.N + 1)).succ
      then (H.unshift hs).ξ (0 : Fin (H.N + 1)) ω else 0) = 0 := ite_self (0 : ℝ)
  rw [hz, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [H.unshift_partition_castSucc hs, H.unshift_partition_succ hs]
  simp only [lt_sub_iff_add_lt', sub_le_iff_le_add']
  rfl

/-- A simple integrand vanishes at the nonpositive times. -/
theorem eval_of_nonpos {t : ℝ} (H : SimplePredictable Ω t) {r : ℝ} (hr : r ≤ 0) (ω : Ω) :
    H.eval r ω = 0 := by
  refine Finset.sum_eq_zero fun i _ => if_neg fun h => ?_
  have h1 : H.partition 0 ≤ H.partition i.castSucc :=
    H.partition_strictMono.monotone (Fin.zero_le _)
  rw [H.partition_zero] at h1
  linarith [h.1]

/-- The elementary integral of a simple integrand moved to start at `s` is the elementary integral
against the restarted Brownian motion. -/
theorem simpleIntegral_unshift (W : BrownianMotion P) {t : ℝ} (ht : 0 ≤ t)
    (H : SimplePredictable Ω t) (hs : 0 < s) (ω : Ω) :
    simpleIntegral W (H.unshift hs) (s + t) ω = simpleIntegral (W.shift s hs.le) H t ω := by
  refine (Fin.sum_univ_succ (n := H.N) fun i : Fin (H.N + 1) => (H.unshift hs).ξ i ω
    * (W.W (min ((H.unshift hs).partition i.succ) (s + t)) ω
      - W.W (min ((H.unshift hs).partition i.castSucc) (s + t)) ω)).trans ?_
  have hz : (H.unshift hs).ξ (0 : Fin (H.N + 1)) ω = 0 := rfl
  rw [hz, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [H.unshift_partition_castSucc hs, H.unshift_partition_succ hs,
    W.shift_sub hs.le (le_min (H.partition_nonneg _) ht) (le_min (H.partition_nonneg _) ht),
    min_add_add_left, min_add_add_left]
  rfl

/-- For a simple integrand adapted to the filtration restarted at `s ≥ 0` there is an adapted
simple integrand with the values moved to start at `s` and the same elementary integral. -/
theorem exists_unshift (W : BrownianMotion P) {t : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (H : SimplePredictable Ω t)
    (hH : ∀ i : Fin H.N, StronglyMeasurable[Probability.shiftFiltration ℱ s
      (H.partition i.castSucc)] (H.ξ i)) :
    ∃ K : SimplePredictable Ω (s + t),
      (∀ i : Fin K.N, StronglyMeasurable[ℱ (K.partition i.castSucc)] (K.ξ i)) ∧
      (∀ r ω, K.eval r ω = H.eval (r - s) ω) ∧
      ∀ ω, simpleIntegral W K (s + t) ω = simpleIntegral (W.shift s hs) H t ω := by
  have hH' : ∀ i : Fin H.N, StronglyMeasurable[ℱ (s + H.partition i.castSucc)] (H.ξ i) :=
    fun i => by
      have h := hH i
      rwa [Probability.shiftFiltration_of_nonneg ℱ s (H.partition_nonneg _)] at h
  rcases eq_or_lt_of_le hs with rfl | hs'
  · refine ⟨{ H with partition_le_T := by simpa using H.partition_le_T }, fun i => ?_,
      fun r ω => by rw [sub_zero]; rfl, fun ω => ?_⟩
    · have h := hH' i
      rwa [zero_add] at h
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [W.shift_sub le_rfl (le_min (H.partition_nonneg _) ht)
        (le_min (H.partition_nonneg _) ht)]
      simp only [zero_add]
  · refine ⟨H.unshift hs', fun i => ?_, H.unshift_eval hs', H.simpleIntegral_unshift W ht hs'⟩
    exact Fin.cases (motive := fun i : Fin (H.N + 1) =>
      StronglyMeasurable[ℱ ((H.unshift hs').partition i.castSucc)] ((H.unshift hs').ξ i))
      stronglyMeasurable_const (fun j => hH' j) i

end SimplePredictable

/-- **The Itô integral of a restarted Brownian motion.** An admissible integrand `G` of the
filtration restarted at `s ≥ 0` that vanishes before time `0`, moved to start at `s`, has over
`[0, s + t]` the integral of `G` over `[0, t]` against the restarted Brownian motion. -/
theorem stochasticIntegralBrownian_unshift (W : BrownianMotion P)
    (hℱ : IsBrownianFiltration W ℱ) (hs : 0 ≤ s) {G : Ω → ℝ → ℝ}
    (hm : Measurable (Function.uncurry G))
    (hp : Probability.ProgressivelyMeasurable (Probability.shiftFiltration ℱ s) G)
    (hq : ∀ T, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T, (‖G ω r‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    (h0 : ∀ ω r, r < 0 → G ω r = 0)
    (hm' : Measurable (Function.uncurry fun ω r => G ω (r - s)))
    (hp' : Probability.ProgressivelyMeasurable ℱ fun ω r => G ω (r - s))
    (hq' : ∀ T, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T,
      (‖G ω (r - s)‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤) {t : ℝ} (ht : 0 < t) :
    stochasticIntegralBrownian W ℱ hℱ (fun ω r => G ω (r - s)) hm' hp' hq' (s + t)
      =ᵐ[P] stochasticIntegralBrownian (W.shift s hs) (Probability.shiftFiltration ℱ s)
        (hℱ.shift hs) G hm hp hq t := by
  have hst : 0 < s + t := by linarith
  obtain ⟨Hn, hadapt, htend⟩ := adaptedSimple_dense_L2_brownian
    (Probability.shiftFiltration ℱ s) ht G hm hp (hq t ht)
  refine Probability.ae_eq_of_forall_lintegral_sq_lt
    (stochasticIntegralBrownian_memLp W ℱ hℱ _ hm' hp' hq' _).aestronglyMeasurable
    (stochasticIntegralBrownian_memLp (W.shift s hs) _ (hℱ.shift hs) G hm hp hq
      _).aestronglyMeasurable fun ε hε => ?_
  obtain ⟨n, hn⟩ := (htend.eventually (Iio_mem_nhds hε)).exists
  obtain ⟨K, hKa, hKe, hKi⟩ := (Hn n).exists_unshift W ht.le hs (hadapt n)
  have hswap : ∀ x y : ℝ, (‖x - y‖₊ : ℝ≥0∞) ^ 2 = (‖y - x‖₊ : ℝ≥0∞) ^ 2 := fun x y => by
    rw [← nnnorm_neg, neg_sub]
  refine ⟨simpleIntegral (W.shift s hs) (Hn n) t, ?_, ?_, ?_⟩
  · refine (Finset.measurable_sum _ fun k _ => ?_).aestronglyMeasurable
    exact ((Hn n).ξ_measurable k).mul
      (((W.shift s hs).measurable_eval _).sub ((W.shift s hs).measurable_eval _))
  · simp_rw [← hKi]
    rw [isometry_simple_sub_stochasticIntegralBrownian W ℱ hℱ K hKa _ hm' hp' hq' hst]
    simp_rw [hKe]
    rw [lintegral_sq_sub_unshift (G := fun ω r => (Hn n).eval r ω) hs t
      (fun ω r hr => (Hn n).eval_of_nonpos hr.le ω) h0]
    simp_rw [hswap _ (G _ _)]
    exact hn.le
  · rw [isometry_simple_sub_stochasticIntegralBrownian (W.shift s hs) _ (hℱ.shift hs) (Hn n)
      (hadapt n) G hm hp hq ht]
    simp_rw [hswap _ (G _ _)]
    exact hn.le

/-- **Restarting an Itô integral.** The integral over `[0, t]` against the Brownian motion
restarted at `s ≥ 0` of an admissible integrand read from the time `s` on is the increment of its
integral over `(s, s + t]`. -/
theorem stochasticIntegralBrownian_restart (W : BrownianMotion P)
    (hℱ : IsBrownianFiltration W ℱ) (hs : 0 ≤ s) {H : Ω → ℝ → ℝ}
    (hm : Measurable (Function.uncurry H)) (hp : Probability.ProgressivelyMeasurable ℱ H)
    (hq : ∀ T, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T, (‖H ω r‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    (hm' : Measurable (Function.uncurry fun ω =>
      (Set.Ici (0 : ℝ)).indicator fun r => H ω (s + r)))
    (hp' : Probability.ProgressivelyMeasurable (Probability.shiftFiltration ℱ s) fun ω =>
      (Set.Ici (0 : ℝ)).indicator fun r => H ω (s + r))
    (hq' : ∀ T, 0 < T → ∫⁻ ω, ∫⁻ r in Set.Icc (0 : ℝ) T,
      (‖(Set.Ici (0 : ℝ)).indicator (fun r => H ω (s + r)) r‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    {t : ℝ} (ht : 0 < t) :
    stochasticIntegralBrownian (W.shift s hs) (Probability.shiftFiltration ℱ s) (hℱ.shift hs)
        (fun ω => (Set.Ici (0 : ℝ)).indicator fun r => H ω (s + r)) hm' hp' hq' t
      =ᵐ[P] fun ω => stochasticIntegralBrownian W ℱ hℱ H hm hp hq (s + t) ω
        - stochasticIntegralBrownian W ℱ hℱ H hm hp hq s ω := by
  have hst : 0 < s + t := by linarith
  have h0 : ∀ (ω : Ω) (r : ℝ), r < 0 →
      (Set.Ici (0 : ℝ)).indicator (fun r => H ω (s + r)) r = 0 := fun ω r hr =>
    Set.indicator_of_notMem (not_le.2 hr) _
  have h1 := stochasticIntegralBrownian_unshift W hℱ hs hm' hp' hq' h0
    (measurable_uncurry_unshift hm' s) (hp'.unshift h0) (sq_int_global_unshift hs h0 hq') ht
  have h2 := stochasticIntegralBrownian_indicator_Ioc W ℱ hℱ H hm hp hq hs
    (show s < s + t by linarith) (measurable_uncurry_indicator_Ioc_mul H hm s (s + t))
    (progressivelyMeasurable_indicator_Ioc_mul ℱ H hp s (s + t))
    (lintegral_sq_indicator_Ioc_mul_lt_top H hq s (s + t)) hst
  have h3 := stochasticIntegralBrownian_congr_ae W ℱ hℱ
    (measurable_uncurry_unshift hm' s) (hp'.unshift h0) (sq_int_global_unshift hs h0 hq')
    (measurable_uncurry_indicator_Ioc_mul H hm s (s + t))
    (progressivelyMeasurable_indicator_Ioc_mul ℱ H hp s (s + t))
    (lintegral_sq_indicator_Ioc_mul_lt_top H hq s (s + t)) hst
    (Filter.Eventually.of_forall fun ω => by
      have hnull : (volume.restrict (Set.Icc (0 : ℝ) (s + t))) {s} = 0 :=
        le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) bot_le
      filter_upwards [compl_mem_ae_iff.mpr hnull, ae_restrict_mem measurableSet_Icc] with r hr hrt
      have hne : r ≠ s := by simpa using hr
      rcases lt_or_gt_of_ne hne with h | h
      · rw [h0 ω _ (by linarith), Set.indicator_of_notMem fun h' : r ∈ Set.Ioc s (s + t) =>
          absurd h'.1 (not_lt.2 h.le), zero_mul]
      · rw [Set.indicator_of_mem (show r - s ∈ Set.Ici (0 : ℝ) from sub_nonneg.2 h.le),
          Set.indicator_of_mem (show r ∈ Set.Ioc s (s + t) from ⟨h, hrt.2⟩), one_mul,
          add_sub_cancel])
  filter_upwards [h1, h2, h3] with ω e1 e2 e3
  rw [← e1, e3, e2, min_self, min_eq_left (by linarith : s ≤ s + t)]

namespace HorizonIntegrand

/-- An admissible integrand on `[0, T]` for the filtration restarted at `s ≥ 0`, moved to start at
`s`, as an admissible integrand on `[0, s + T]`. -/
noncomputable def unshift {T : ℝ} (hs : 0 ≤ s)
    (G : HorizonIntegrand P (Probability.shiftFiltration ℱ s) T) :
    HorizonIntegrand P ℱ (s + T) where
  toFun ω r := G.toFun ω (r - s)
  measurable_uncurry := measurable_uncurry_unshift G.measurable_uncurry s
  progressive := G.progressive.unshift fun ω r hr => G.vanishing ω r fun h => absurd h.1 hr.not_ge
  vanishing ω r hr := by
    by_cases h : r < s
    · exact G.vanishing ω _ fun h' => by linarith [h'.1]
    · exact G.vanishing ω _ fun h' => hr ⟨hs.trans (not_lt.1 h), by linarith [h'.2]⟩
  energy_ne_top := by
    rw [energy, lintegral_sq_unshift hs T fun ω r hr =>
      G.vanishing ω r fun h => absurd h.1 hr.not_ge]
    exact G.energy_ne_top

/-- The integral on a horizon against the restarted Brownian motion is the integral of the moved
integrand against the original one. -/
theorem integral_unshift {T : ℝ} (W : BrownianMotion P) (hℱ : IsBrownianFiltration W ℱ)
    (hs : 0 ≤ s) (hT : 0 < T) (G : HorizonIntegrand P (Probability.shiftFiltration ℱ s) T) :
    (G.unshift hs).integral W hℱ =ᵐ[P] G.integral (W.shift s hs) (hℱ.shift hs) :=
  stochasticIntegralBrownian_unshift W hℱ hs G.measurable_uncurry G.progressive G.sq_int_global
    (fun ω r hr => G.vanishing ω r fun h => absurd h.1 hr.not_ge) _ _ _ hT

end HorizonIntegrand

end LevyStochCalc.Brownian.Ito
