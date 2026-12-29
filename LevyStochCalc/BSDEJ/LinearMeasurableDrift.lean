/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.BSDEJ.LinearEstimate
import LevyStochCalc.BSDEJ.ProgressiveDrift

/-!
# The Brownian–Poisson `L²` estimate for a jointly measurable drift

In the linear backward equation

`Y_t = ξ + ∫_t^T φ_s ds − ∫_t^T Z_s dW_s − ∫_t^T ∫_E U_s(e) Ñ(ds, de)`

let the drift `φ` be jointly measurable and square integrable on `Ω × [0, T]`, not necessarily
progressive. The equation makes the primitive `A_t = ∫_0^t φ_s ds` adapted up to null sets: it is
`Y_0 − Y_t` plus increments of the two stochastic integrals, almost surely. So `φ` has a
progressive modification with the same integrals and the same energy
(`exists_progressive_modification_of_adapted_integral`), and the estimate
`LinearBSDEJ.brownianPoisson_estimate` for a progressive drift applies.

## Main definitions

* `esq` — the squared Euclidean norm of a coordinate vector, in `ℝ≥0∞`.

## Main statements

* `exists_linearBSDEJ_of_measurable` — a solution `Y` given on `[0, T]` only, of the equation
  with a jointly measurable square-integrable drift, solves the linear backward equation with a
  progressive drift of the same energy, equal to it almost everywhere.
* `brownianPoisson_estimate_of_measurable` — the estimate for a jointly measurable
  square-integrable drift and a solution `Y` given on `[0, T]` only.
* `brownianPoisson_estimate_vec_of_measurable` — the same for `ℝᵐ`-valued `Y`, coordinatewise.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LevyStochCalc.BSDEJ.Linear

open LevyStochCalc.BSDEJ.Solves

/-- A path right-continuous on `[0, T)`, frozen outside `[0, T]`, is right-continuous
everywhere. -/
theorem tendsto_comp_clamp_nhdsGT_of_Ico {f : ℝ → ℝ} {T : ℝ}
    (hf : ∀ t ∈ Set.Ico (0 : ℝ) T, Tendsto f (𝓝[>] t) (𝓝 (f t))) (t : ℝ) :
    Tendsto (fun s => f (max 0 (min s T))) (𝓝[>] t) (𝓝 (f (max 0 (min t T)))) := by
  rcases lt_or_ge t 0 with ht | ht
  · have h0 : max 0 (min t T) = 0 := max_eq_left ((min_le_left _ _).trans ht.le)
    rw [h0]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    rw [max_eq_left ((min_le_left _ _).trans hs.2.le)]
  rcases lt_or_ge t T with htT | htT
  · have hc : max 0 (min t T) = t := by rw [min_eq_left htT.le, max_eq_right ht]
    rw [hc]
    refine (hf t ⟨ht, htT⟩).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT htT] with s hs
    rw [min_eq_left hs.2.le, max_eq_right (ht.trans hs.1.le)]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
    rw [min_eq_right (htT.trans hs.le), min_eq_right htT]

/-- The squared supremum over `[0, T]` of a process with measurable slices on `[0, T]` and paths
right-continuous on `[0, T)` is measurable. -/
theorem measurable_biSup_sq_of_Ico {Ω : Type*} [MeasurableSpace Ω] {Y : ℝ → Ω → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hm : ∀ t ∈ Set.Icc (0 : ℝ) T, Measurable (Y t))
    (hrc : ∀ ω, ∀ t ∈ Set.Ico (0 : ℝ) T, Tendsto (fun s => Y s ω) (𝓝[>] t) (𝓝 (Y t ω))) :
    Measurable fun ω => ⨆ t ∈ Set.Icc (0 : ℝ) T, (‖Y t ω‖₊ : ℝ≥0∞) ^ 2 := by
  have hcl : ∀ t : ℝ, max 0 (min t T) ∈ Set.Icc (0 : ℝ) T := fun t =>
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have h := measurable_biSup_sq_of_rightContinuous hT (M := fun t => Y (max 0 (min t T)))
    (fun t => hm _ (hcl t)) fun ω t => tendsto_comp_clamp_nhdsGT_of_Ico (hrc ω) t
  have heq : (fun ω => ⨆ t ∈ Set.Icc (0 : ℝ) T, (‖Y t ω‖₊ : ℝ≥0∞) ^ 2)
      = fun ω => ⨆ t ∈ Set.Icc (0 : ℝ) T, (‖Y (max 0 (min t T)) ω‖₊ : ℝ≥0∞) ^ 2 :=
    funext fun ω => iSup_congr fun t => iSup_congr fun ht => by
      rw [min_eq_left ht.2, max_eq_right ht.1]
  rw [heq]
  exact h

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ}
  {T : ℝ} {ξ : Ω → ℝ} {φ : Ω → ℝ → ℝ} {Y : ℝ → Ω → ℝ} {Z : ℝ → Ω → (Fin d → ℝ)}
  {U : ℝ → Ω → E → ℝ}

/-- **A progressive version of a jointly measurable drift.** Over a right-continuous filtration
carrying the driver, whose null sets lie in its time-`0` field and whose time-`0` field lies in
its fields at negative times, let `Y` be adapted on `[0, T]` with right-continuous paths on
`[0, T)`, `Z, U` progressive of finite energy and vanishing off `[0, T]`, `ξ` square integrable and
`φ` jointly measurable of finite energy on `[0, T]`, and let the linear backward equation hold at
every `t ∈ [0, T]` almost surely. Then a progressive drift `ψ` with the energy of `φ`, equal to
`φ` at almost every time of `[0, T]` on almost every path, and a process `Y'` equal to `Y` at every
time of `[0, T]`, solve the linear backward equation. -/
theorem exists_linearBSDEJ_of_measurable [ℱ.IsRightContinuous]
    (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) (hT : 0 < T)
    (hZm : ∀ i : Fin d, Measurable (Function.uncurry fun ω s => Z s ω i))
    (hZp : ∀ i : Fin d, Probability.ProgressivelyMeasurable ℱ fun ω s => Z s ω i)
    (hZv : ∀ ω s, s ∉ Set.Icc (0 : ℝ) T → Z s ω = 0)
    (hZs : ∀ i : Fin d, Brownian.Ito.energy P T (fun ω s => Z s ω i) ≠ ⊤)
    (hUm : Measurable fun p : Ω × ℝ × E => U p.2.1 p.1 p.2.2)
    (hUp : Probability.MarkedProgressivelyMeasurable ℱ fun ω s e => U s ω e)
    (hUv : ∀ ω s e, s ∉ Set.Icc (0 : ℝ) T → U s ω e = 0)
    (hUs : Poisson.Compensated.markedEnergy P ν T (fun ω s e => U s ω e) ≠ ⊤)
    (hφm : Measurable (Function.uncurry φ)) (hφs : Brownian.Ito.energy P T φ ≠ ⊤)
    (hξ : MemLp ξ 2 P) (hYa : ∀ t ∈ Set.Icc (0 : ℝ) T, Measurable[ℱ t] (Y t))
    (hYr : ∀ ω, ∀ t ∈ Set.Ico (0 : ℝ) T, Tendsto (fun s => Y s ω) (𝓝[>] t) (𝓝 (Y t ω)))
    (heq : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ᵐ ω ∂P,
      Y t ω = ξ ω + (∫ s in Set.Icc t T, φ ω s)
        - (Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W ℱ hℱW Z hZm hZp
              (sq_int_global_of_vanishing hZv hZs) T ω
            - Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W ℱ hℱW Z hZm hZp
              (sq_int_global_of_vanishing hZv hZs) t ω)
        - (Poisson.Compensated.stochasticIntegral D.N ℱ hℱN (fun ω' s e => U s ω' e) hUm hUp
              (marked_sq_int_global_of_vanishing hUv hUs) T ω
            - Poisson.Compensated.stochasticIntegral D.N ℱ hℱN (fun ω' s e => U s ω' e) hUm hUp
              (marked_sq_int_global_of_vanishing hUv hUs) t ω)) :
    ∃ (ψ : Ω → ℝ → ℝ) (Y' : ℝ → Ω → ℝ), LinearBSDEJ D ℱ hℱW hℱN T ξ ψ Y' Z U
      ∧ Brownian.Ito.energy P T ψ = Brownian.Ito.energy P T φ
      ∧ (∀ᵐ ω ∂P, ψ ω =ᵐ[volume.restrict (Set.Icc (0 : ℝ) T)] φ ω)
      ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, Y' t = Y t := by
  classical
  have hrc : ℱ.rightCont = ℱ := Filtration.IsRightContinuous.eq
  have hneg : ∀ t : ℝ, t ≤ 0 → ℱ 0 ≤ ℱ t := fun t ht => by
    simpa only [hrc] using hℱ0 t ht
  have hT0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  have hSae : ∀ᵐ ω ∂P, ω ∈ integrablePaths φ T := ae_mem_integrablePaths hφm hφs
  -- the drift cut to `[0, T]`
  set φ₀ : Ω → ℝ → ℝ := fun ω s => (Set.Icc (0 : ℝ) T).indicator (φ ω) s with hφ₀
  have hφ₀m : Measurable (Function.uncurry φ₀) :=
    hφm.indicator (measurable_snd measurableSet_Icc)
  have hφ₀E : Brownian.Ito.energy P T φ₀ = Brownian.Ito.energy P T φ :=
    lintegral_congr fun ω => setLIntegral_congr_fun measurableSet_Icc fun s hs => by
      simp only [hφ₀, Set.indicator_of_mem hs]
  -- the stochastic integrals, and the primitive of the drift, are adapted
  set I := Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W ℱ hℱW Z hZm hZp
    (sq_int_global_of_vanishing hZv hZs) with hIdef
  set J := Poisson.Compensated.stochasticIntegral D.N ℱ hℱN (fun ω' s e => U s ω' e) hUm hUp
    (marked_sq_int_global_of_vanishing hUv hUs) with hJdef
  have hIa : ∀ t, Measurable[ℱ t] (I t) := fun t =>
    (Brownian.Multidim.MultidimBrownianMotion.stronglyAdapted_stochasticIntegral D.W ℱ hℱW Z hZm
      hZp (sq_int_global_of_vanishing hZv hZs) t).measurable
  have hJa : ∀ t, Measurable[ℱ t] (J t) := fun t => by
    have h := Poisson.Compensated.stochasticIntegral_adapted D.N ℱ hℱN (fun ω' s e => U s ω' e)
      hUm hUp (marked_sq_int_global_of_vanishing hUv hUs) t
    rw [hrc] at h
    exact h
  have hint : ∀ ω ∈ integrablePaths φ T, ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
      IntervalIntegrable (φ ω) volume a b :=
    fun ω hω a b ha hab hb => (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((show IntegrableOn (φ ω) (Set.Icc (0 : ℝ) T) volume from hω).mono_set
        (Set.Icc_subset_Icc ha hb))
  have hIcc : ∀ ω a b, a ≤ b → ∫ s in Set.Icc a b, φ ω s = ∫ s in a..b, φ ω s :=
    fun ω a b hab => by rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
  have hA : ∀ t ∈ Set.Icc (0 : ℝ) T,
      AEStronglyMeasurable[ℱ.rightCont t] (fun ω => ∫ s in Set.Icc (0 : ℝ) t, φ₀ ω s) P := by
    intro t ht
    rw [hrc]
    have h0 : ℱ 0 ≤ ℱ t := ℱ.mono ht.1
    have hg : Measurable[ℱ t] fun ω => Y 0 ω - Y t ω - I 0 ω + I t ω - J 0 ω + J t ω :=
      (((((hYa 0 hT0).mono h0 le_rfl).sub (hYa t ht)).sub ((hIa 0).mono h0 le_rfl)).add
        (hIa t)).sub ((hJa 0).mono h0 le_rfl) |>.add (hJa t)
    refine ⟨_, hg.stronglyMeasurable, ?_⟩
    filter_upwards [heq t ht, heq 0 hT0, hSae] with ω h1 h2 hω
    have e1 : ∫ s in Set.Icc (0 : ℝ) t, φ₀ ω s = ∫ s in Set.Icc (0 : ℝ) t, φ ω s :=
      setIntegral_congr_fun measurableSet_Icc fun s hs =>
        Set.indicator_of_mem (show s ∈ Set.Icc (0 : ℝ) T from ⟨hs.1, hs.2.trans ht.2⟩) _
    have e4 := intervalIntegral.integral_add_adjacent_intervals
      (hint ω hω 0 t le_rfl ht.1 ht.2) (hint ω hω t T ht.1 ht.2 le_rfl)
    rw [hIcc ω t T ht.2] at h1
    rw [hIcc ω 0 T hT.le] at h2
    rw [e1, hIcc ω 0 t ht.1]
    linarith
  -- the progressive modification of the drift
  obtain ⟨ψ, hψm, hψp, hψz, hψE, hψe⟩ :=
    Generator.exists_progressive_modification_of_adapted_integral hφ₀m
      (fun ω s hs => Set.indicator_of_notMem hs _) (hφ₀E ▸ hφs) hA hnull hT.le
  have hψφ : ∀ᵐ ω ∂P, ψ ω =ᵐ[volume.restrict (Set.Icc (0 : ℝ) T)] φ ω := by
    filter_upwards [Measure.ae_ae_of_ae_prod hψe] with ω hω
    filter_upwards [ae_restrict_mem measurableSet_Icc, hω] with s hs h
    rw [h]
    simp only [hφ₀, Set.indicator_of_mem hs]
  -- the solution frozen outside `[0, T]`
  set Y' : ℝ → Ω → ℝ := fun t ω => Y (max 0 (min t T)) ω with hY'
  have hclamp : ∀ t ∈ Set.Icc (0 : ℝ) T, max 0 (min t T) = t := fun t ht => by
    rw [min_eq_left ht.2, max_eq_right ht.1]
  have hlin : LinearBSDEJ D ℱ hℱW hℱN T ξ ψ Y' Z U :=
    { Z_meas := hZm
      Z_prog := hZp
      Z_vanish := hZv
      Z_sq := hZs
      U_meas := hUm
      U_prog := hUp
      U_vanish := hUv
      U_sq := hUs
      φ_meas := hψm
      φ_prog := hψp
      φ_vanish := hψz
      φ_sq := by rw [hψE, hφ₀E]; exact hφs
      ξ_sq := hξ
      Y_adapted := fun t => by
        change Measurable[ℱ t] (Y (max 0 (min t T)))
        rcases lt_or_ge t 0 with ht | ht
        · rw [max_eq_left ((min_le_left _ _).trans ht.le)]
          exact (hYa 0 hT0).mono (hneg t ht.le) le_rfl
        rcases le_or_gt t T with htT | htT
        · rw [hclamp t ⟨ht, htT⟩]
          exact hYa t ⟨ht, htT⟩
        · rw [min_eq_right htT.le, max_eq_right hT.le]
          exact (hYa T ⟨hT.le, le_rfl⟩).mono (ℱ.mono htT.le) le_rfl
      Y_rightCont := fun ω t => tendsto_comp_clamp_nhdsGT_of_Ico (hYr ω) t
      eqn := fun t ht => by
        filter_upwards [heq t ht, hψφ] with ω h hω
        change Y (max 0 (min t T)) ω = _
        rw [hclamp t ht, integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
          (Set.Icc_subset_Icc ht.1 le_rfl) hω)]
        exact h }
  exact ⟨ψ, Y', hlin, hψE.trans hφ₀E, hψφ,
    fun t ht => funext fun ω => by simp only [hY', hclamp t ht]⟩

/-- **The Brownian–Poisson `L²` estimate for a jointly measurable drift**. Over a
right-continuous filtration carrying the driver, whose null sets lie in its time-`0` field, whose
time-`0` field lies in its fields at negative times, and which admits a cross witness, let `Y` be
adapted on `[0, T]` with right-continuous paths on `[0, T)`, `Z, U` progressive of finite energy
and vanishing off `[0, T]`, `ξ` square integrable and `φ` jointly measurable of finite energy on
`[0, T]`, and let the linear backward equation hold at every `t ∈ [0, T]` almost surely. Then
`𝔼 sup_{t ≤ T} |Y_t|² + 𝔼 ∫_0^T |Z_s|² ds + 𝔼 ∫_0^T ∫_E U_s(e)² ν(de) ds
  ≤ (13 e^T + 3T) (𝔼|ξ|² + 𝔼 ∫_0^T φ_s² ds)`. -/
theorem brownianPoisson_estimate_of_measurable [ℱ.IsRightContinuous] (𝒲 : D.CrossWitness ℱ)
    (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) (hT : 0 < T)
    (hZm : ∀ i : Fin d, Measurable (Function.uncurry fun ω s => Z s ω i))
    (hZp : ∀ i : Fin d, Probability.ProgressivelyMeasurable ℱ fun ω s => Z s ω i)
    (hZv : ∀ ω s, s ∉ Set.Icc (0 : ℝ) T → Z s ω = 0)
    (hZs : ∀ i : Fin d, Brownian.Ito.energy P T (fun ω s => Z s ω i) ≠ ⊤)
    (hUm : Measurable fun p : Ω × ℝ × E => U p.2.1 p.1 p.2.2)
    (hUp : Probability.MarkedProgressivelyMeasurable ℱ fun ω s e => U s ω e)
    (hUv : ∀ ω s e, s ∉ Set.Icc (0 : ℝ) T → U s ω e = 0)
    (hUs : Poisson.Compensated.markedEnergy P ν T (fun ω s e => U s ω e) ≠ ⊤)
    (hφm : Measurable (Function.uncurry φ)) (hφs : Brownian.Ito.energy P T φ ≠ ⊤)
    (hξ : MemLp ξ 2 P) (hYa : ∀ t ∈ Set.Icc (0 : ℝ) T, Measurable[ℱ t] (Y t))
    (hYr : ∀ ω, ∀ t ∈ Set.Ico (0 : ℝ) T, Tendsto (fun s => Y s ω) (𝓝[>] t) (𝓝 (Y t ω)))
    (heq : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ᵐ ω ∂P,
      Y t ω = ξ ω + (∫ s in Set.Icc t T, φ ω s)
        - (Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W ℱ hℱW Z hZm hZp
              (sq_int_global_of_vanishing hZv hZs) T ω
            - Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W ℱ hℱW Z hZm hZp
              (sq_int_global_of_vanishing hZv hZs) t ω)
        - (Poisson.Compensated.stochasticIntegral D.N ℱ hℱN (fun ω' s e => U s ω' e) hUm hUp
              (marked_sq_int_global_of_vanishing hUv hUs) T ω
            - Poisson.Compensated.stochasticIntegral D.N ℱ hℱN (fun ω' s e => U s ω' e) hUm hUp
              (marked_sq_int_global_of_vanishing hUv hUs) t ω)) :
    ∫⁻ ω, (⨆ t ∈ Set.Icc (0 : ℝ) T, (‖Y t ω‖₊ : ℝ≥0∞) ^ 2) ∂P
        + (∑ i : Fin d, Brownian.Ito.energy P T (fun ω s => Z s ω i))
        + Poisson.Compensated.markedEnergy P ν T (fun ω s e => U s ω e)
      ≤ ENNReal.ofReal (13 * Real.exp T + 3 * T)
        * (∫⁻ ω, (‖ξ ω‖₊ : ℝ≥0∞) ^ 2 ∂P + Brownian.Ito.energy P T φ) := by
  obtain ⟨ψ, Y', hlin, hE, -, hY'⟩ := exists_linearBSDEJ_of_measurable hℱ0 hnull hT hZm hZp hZv
    hZs
    hUm hUp hUv hUs hφm hφs hξ hYa hYr heq
  have key := hlin.brownianPoisson_estimate 𝒲 hℱ0 hnull hT
  have hsup : ∫⁻ ω, (⨆ t ∈ Set.Icc (0 : ℝ) T, (‖Y' t ω‖₊ : ℝ≥0∞) ^ 2) ∂P
      = ∫⁻ ω, (⨆ t ∈ Set.Icc (0 : ℝ) T, (‖Y t ω‖₊ : ℝ≥0∞) ^ 2) ∂P := by
    refine lintegral_congr fun ω => iSup_congr fun t => iSup_congr fun ht => ?_
    simp only [hY' t ht]
  rw [hsup, hE] at key
  exact key

/-- The squared Euclidean norm `∑ᵢ xᵢ²` of a coordinate vector, in `ℝ≥0∞`. -/
noncomputable def esq {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ≥0∞ :=
  ∑ i, (‖x i‖₊ : ℝ≥0∞) ^ 2

/-- **The Brownian–Poisson `L²` estimate in `ℝᵐ`, for a jointly measurable drift**,
under the hypotheses of `brownianPoisson_estimate_of_measurable` for each coordinate `k`:
`𝔼 sup_{t ≤ T} |Y_t|² + 𝔼 ∫_0^T (|Z_s|²_F + ‖U_s‖²_{L²(ν)}) ds
  ≤ (13 e^T + 3T) (𝔼|ξ|² + 𝔼 ∫_0^T |φ_s|² ds)`. -/
theorem brownianPoisson_estimate_vec_of_measurable [ℱ.IsRightContinuous] (𝒲 : D.CrossWitness ℱ)
    (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) (hT : 0 < T)
    {m : ℕ} {ξ : Fin m → Ω → ℝ} {φ : Fin m → Ω → ℝ → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
    {Z : Fin m → ℝ → Ω → (Fin d → ℝ)} {U : Fin m → ℝ → Ω → E → ℝ}
    (hZm : ∀ k (i : Fin d), Measurable (Function.uncurry fun ω s => Z k s ω i))
    (hZp : ∀ k (i : Fin d), Probability.ProgressivelyMeasurable ℱ fun ω s => Z k s ω i)
    (hZv : ∀ k ω s, s ∉ Set.Icc (0 : ℝ) T → Z k s ω = 0)
    (hZs : ∀ k (i : Fin d), Brownian.Ito.energy P T (fun ω s => Z k s ω i) ≠ ⊤)
    (hUm : ∀ k, Measurable fun p : Ω × ℝ × E => U k p.2.1 p.1 p.2.2)
    (hUp : ∀ k, Probability.MarkedProgressivelyMeasurable ℱ fun ω s e => U k s ω e)
    (hUv : ∀ k ω s e, s ∉ Set.Icc (0 : ℝ) T → U k s ω e = 0)
    (hUs : ∀ k, Poisson.Compensated.markedEnergy P ν T (fun ω s e => U k s ω e) ≠ ⊤)
    (hφm : ∀ k, Measurable (Function.uncurry (φ k)))
    (hφs : ∀ k, Brownian.Ito.energy P T (φ k) ≠ ⊤) (hξ : ∀ k, MemLp (ξ k) 2 P)
    (hYa : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) T, Measurable[ℱ t] (Y k t))
    (hYr : ∀ k ω, ∀ t ∈ Set.Ico (0 : ℝ) T, Tendsto (fun s => Y k s ω) (𝓝[>] t) (𝓝 (Y k t ω)))
    (heq : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ᵐ ω ∂P,
      Y k t ω = ξ k ω + (∫ s in Set.Icc t T, φ k ω s)
        - (Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W ℱ hℱW (Z k) (hZm k)
              (hZp k) (sq_int_global_of_vanishing (hZv k) (hZs k)) T ω
            - Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W ℱ hℱW (Z k)
              (hZm k) (hZp k) (sq_int_global_of_vanishing (hZv k) (hZs k)) t ω)
        - (Poisson.Compensated.stochasticIntegral D.N ℱ hℱN (fun ω' s e => U k s ω' e) (hUm k)
              (hUp k) (marked_sq_int_global_of_vanishing (hUv k) (hUs k)) T ω
            - Poisson.Compensated.stochasticIntegral D.N ℱ hℱN (fun ω' s e => U k s ω' e)
              (hUm k) (hUp k) (marked_sq_int_global_of_vanishing (hUv k) (hUs k)) t ω)) :
    ∫⁻ ω, (⨆ t ∈ Set.Icc (0 : ℝ) T, esq fun k => Y k t ω) ∂P
        + (∑ k, ∑ i : Fin d, Brownian.Ito.energy P T (fun ω s => Z k s ω i))
        + ∑ k, Poisson.Compensated.markedEnergy P ν T (fun ω s e => U k s ω e)
      ≤ ENNReal.ofReal (13 * Real.exp T + 3 * T)
        * (∫⁻ ω, (esq fun k => ξ k ω) ∂P + ∑ k, Brownian.Ito.energy P T (φ k)) := by
  have key := fun k => brownianPoisson_estimate_of_measurable 𝒲 hℱ0 hnull hT (hZm k) (hZp k)
    (hZv k) (hZs k) (hUm k) (hUp k) (hUv k) (hUs k) (hφm k) (hφs k) (hξ k) (hYa k) (hYr k)
    (heq k)
  have hsm : ∀ k, Measurable fun ω => ⨆ t ∈ Set.Icc (0 : ℝ) T, (‖Y k t ω‖₊ : ℝ≥0∞) ^ 2 :=
    fun k => measurable_biSup_sq_of_Ico hT.le (fun t ht => (hYa k t ht).mono (ℱ.le t) le_rfl)
      (hYr k)
  have hsup : ∫⁻ ω, (⨆ t ∈ Set.Icc (0 : ℝ) T, esq fun k => Y k t ω) ∂P
      ≤ ∑ k, ∫⁻ ω, (⨆ t ∈ Set.Icc (0 : ℝ) T, (‖Y k t ω‖₊ : ℝ≥0∞) ^ 2) ∂P := by
    rw [← lintegral_finsetSum _ fun k _ => hsm k]
    refine lintegral_mono fun ω => iSup₂_le fun t ht => ?_
    exact Finset.sum_le_sum fun k _ =>
      le_iSup₂ (f := fun t (_ : t ∈ Set.Icc (0 : ℝ) T) => (‖Y k t ω‖₊ : ℝ≥0∞) ^ 2) t ht
  have hξe : ∫⁻ ω, (esq fun k => ξ k ω) ∂P
      = ∑ k, ∫⁻ ω, (‖ξ k ω‖₊ : ℝ≥0∞) ^ 2 ∂P := by
    simp only [esq]
    exact lintegral_finsetSum' _ fun k _ =>
      (hξ k).aestronglyMeasurable.aemeasurable.nnnorm.coe_nnreal_ennreal.pow_const 2
  calc _ ≤ ∑ k, (∫⁻ ω, (⨆ t ∈ Set.Icc (0 : ℝ) T, (‖Y k t ω‖₊ : ℝ≥0∞) ^ 2) ∂P
          + (∑ i : Fin d, Brownian.Ito.energy P T (fun ω s => Z k s ω i))
          + Poisson.Compensated.markedEnergy P ν T (fun ω s e => U k s ω e)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        gcongr
    _ ≤ ∑ k, ENNReal.ofReal (13 * Real.exp T + 3 * T)
          * (∫⁻ ω, (‖ξ k ω‖₊ : ℝ≥0∞) ^ 2 ∂P + Brownian.Ito.energy P T (φ k)) :=
        Finset.sum_le_sum fun k _ => key k
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib, hξe]

end LevyStochCalc.BSDEJ.Linear
