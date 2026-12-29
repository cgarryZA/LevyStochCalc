/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Brownian.MultidimFiltered
import LevyStochCalc.Probability.ShiftFiltration

/-!
# A Brownian motion restarted at a deterministic time

For a Brownian motion `W` and a time `s ≥ 0`, the process `t ↦ W (s + t⁺) − W s` is again a
Brownian motion, and if `W` is a Brownian motion for `ℱ` then the restarted process is one for the
filtration `t ↦ ℱ (s + t⁺)`. The coordinates of a multidimensional Brownian motion restart
together.

## Main definitions

* `LevyStochCalc.Brownian.BrownianMotion.shift`: the restarted Brownian motion.
* `LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion.shift`: its multidimensional form.

## Main statements

* `LevyStochCalc.Brownian.IsBrownianFiltration.shift`: the restarted Brownian motion is a
  Brownian motion for the restarted filtration.
* `LevyStochCalc.Brownian.BrownianMotion.shift_shift`: restarting twice is restarting once.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace LevyStochCalc.Brownian

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The Brownian motion `t ↦ W (s + t⁺) − W s` obtained by restarting `W` at the time `s ≥ 0`. -/
noncomputable def BrownianMotion.shift (W : BrownianMotion P) (s : ℝ) (hs : 0 ≤ s) :
    BrownianMotion P where
  W t ω := W.W (s + max t 0) ω - W.W s ω
  measurable_eval t := (W.measurable_eval _).sub (W.measurable_eval _)
  joint_measurable := by
    have h : Measurable fun p : ℝ × Ω => ((s + max p.1 0, p.2) : ℝ × Ω) := by fun_prop
    exact (W.joint_measurable.comp h).sub ((W.measurable_eval s).comp measurable_snd)
  initial_zero := by simp
  increment_gaussian := by
    intro a b ha hab
    have h := W.increment_gaussian (add_nonneg hs ha) (add_lt_add_right hab s)
    have he : (fun ω => W.W (s + max b 0) ω - W.W s ω - (W.W (s + max a 0) ω - W.W s ω))
        = fun ω => W.W (s + b) ω - W.W (s + a) ω := by
      funext ω
      rw [max_eq_left ha, max_eq_left (ha.trans hab.le), sub_sub_sub_cancel_right]
    rw [he, h]
    congr 1
    exact NNReal.eq (add_sub_add_left_eq_sub b a s)
  continuous_paths := by
    filter_upwards [W.continuous_paths] with ω hω
    exact (hω.comp (by fun_prop : Continuous fun t : ℝ => s + max t 0)).sub continuous_const
  negative_zero := by
    intro t ht
    simp [max_eq_right ht.le]
  joint_increment_independent := by
    intro a b ha hab
    have he : (fun ω => W.W (s + max b 0) ω - W.W s ω - (W.W (s + max a 0) ω - W.W s ω))
        = fun ω => W.W (s + b) ω - W.W (s + a) ω := by
      funext ω
      rw [max_eq_left ha, max_eq_left (ha.trans hab.le), sub_sub_sub_cancel_right]
    rw [he]
    refine indep_of_indep_of_le_left
      (W.joint_increment_independent (add_nonneg hs ha) (add_lt_add_right hab s)) ?_
    refine iSup₂_le fun j hj => ?_
    have hm : ∀ u ≤ s + a, Measurable[⨆ j ∈ Set.Iic (s + a),
        MeasurableSpace.comap (W.W j) inferInstance] (W.W u) := fun u hu =>
      Measurable.of_comap_le (le_iSup₂_of_le u (Set.mem_Iic.2 hu) le_rfl)
    exact ((hm _ (add_le_add_right (max_le hj ha) s)).sub
      (hm s (le_add_of_nonneg_right ha))).comap_le

theorem BrownianMotion.shift_apply (W : BrownianMotion P) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) (ω : Ω) :
    (W.shift s hs).W t ω = W.W (s + max t 0) ω - W.W s ω := rfl

/-- The increments of the restarted Brownian motion between nonnegative times. -/
theorem BrownianMotion.shift_sub (W : BrownianMotion P) {s : ℝ} (hs : 0 ≤ s) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ω : Ω) :
    (W.shift s hs).W b ω - (W.shift s hs).W a ω = W.W (s + b) ω - W.W (s + a) ω := by
  rw [W.shift_apply, W.shift_apply, max_eq_left ha, max_eq_left hb, sub_sub_sub_cancel_right]

theorem BrownianMotion.ext_path {W W' : BrownianMotion P} (h : W.W = W'.W) : W = W' := by
  cases W
  cases W'
  subst h
  rfl

/-- Restarting at `s` and then at `r` is restarting at `s + r`. -/
theorem BrownianMotion.shift_shift (W : BrownianMotion P) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    (W.shift s hs).shift r hr = W.shift (s + r) (add_nonneg hs hr) := by
  refine BrownianMotion.ext_path ?_
  funext t ω
  rw [shift_apply, shift_sub W hs hr (add_nonneg hr (le_max_right t 0)), shift_apply, add_assoc]

/-- The σ-algebra of the restarted Brownian motion is contained in that of the original. -/
theorem sigmaBrownian_shift_le (W : BrownianMotion P) {s : ℝ} (hs : 0 ≤ s) :
    sigmaBrownian (W.shift s hs) ≤ sigmaBrownian W :=
  iSup_le fun t => comap_increment_le_sigmaBrownian W s (s + max t 0)

/-- A Brownian motion for `ℱ`, restarted at `s`, is a Brownian motion for `ℱ` restarted at
`s`. -/
theorem IsBrownianFiltration.shift {W : BrownianMotion P} {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
    (h : IsBrownianFiltration W ℱ) {s : ℝ} (hs : 0 ≤ s) :
    IsBrownianFiltration (W.shift s hs) (Probability.shiftFiltration ℱ s) where
  measurable t := (h.measurable _).sub
    ((h.measurable s).mono (ℱ.mono (le_add_of_nonneg_right (le_max_right t 0))) le_rfl)
  indep_future r hr := by
    rw [Probability.shiftFiltration_of_nonneg ℱ s hr]
    refine indep_of_indep_of_le_right (h.indep_future (add_nonneg hs hr))
      (iSup₂_le fun t ht => ?_)
    have he : (fun ω => (W.shift s hs).W t ω - (W.shift s hs).W r ω)
        = fun ω => W.W (s + t) ω - W.W (s + r) ω :=
      funext fun ω => W.shift_sub hs hr (hr.trans (Set.mem_Ioi.1 ht).le) ω
    rw [he]
    exact le_iSup₂_of_le (s + t) (add_lt_add_right (Set.mem_Ioi.1 ht) s) le_rfl

namespace Multidim

variable {d : ℕ}

/-- The multidimensional Brownian motion restarted at the time `s ≥ 0`, coordinate by
coordinate. -/
noncomputable def MultidimBrownianMotion.shift (W : MultidimBrownianMotion P d) (s : ℝ)
    (hs : 0 ≤ s) : MultidimBrownianMotion P d where
  W i := (W.W i).shift s hs
  components_independent := by
    have hg : Measurable fun (p : ℝ → ℝ) (t : ℝ) => p (s + max t 0) - p s := by fun_prop
    exact W.components_independent.comp (fun _ p t => p (s + max t 0) - p s) fun _ => hg
  joint_continuous_paths := by
    filter_upwards [W.joint_continuous_paths] with ω hω
    exact (hω.comp (by fun_prop : Continuous fun t : ℝ => s + max t 0)).sub continuous_const

theorem MultidimBrownianMotion.shift_W (W : MultidimBrownianMotion P d) {s : ℝ} (hs : 0 ≤ s)
    (i : Fin d) : (W.shift s hs).W i = (W.W i).shift s hs := rfl

/-- Restarting at `s` and then at `r` is restarting at `s + r`. -/
theorem MultidimBrownianMotion.shift_shift (W : MultidimBrownianMotion P d) {s r : ℝ}
    (hs : 0 ≤ s) (hr : 0 ≤ r) :
    (W.shift s hs).shift r hr = W.shift (s + r) (add_nonneg hs hr) := by
  have h : ((W.shift s hs).shift r hr).W = (W.shift (s + r) (add_nonneg hs hr)).W :=
    funext fun i => (W.W i).shift_shift hs hr
  revert h
  generalize (W.shift s hs).shift r hr = A
  generalize W.shift (s + r) (add_nonneg hs hr) = B
  intro h
  cases A
  cases B
  subst h
  rfl

end Multidim

end LevyStochCalc.Brownian
