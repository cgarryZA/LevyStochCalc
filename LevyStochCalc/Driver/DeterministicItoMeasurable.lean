/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Brownian.HorizonFiltrationChange
import LevyStochCalc.Brownian.HorizonSimpleApprox
import LevyStochCalc.Driver.JointRange
import LevyStochCalc.Probability.AugmentationLpMeas

/-!
# Measurability of the Itô integral of a deterministic integrand

The enlargement of a filtration carrying the whole Brownian path contains, up to null sets, every
Brownian increment at time `0`. The Itô integral of a deterministic integrand is a limit of linear
combinations of increments, hence almost everywhere equal to a function measurable at time `0` of
that enlargement.

## Main statements

* `LevyDriver.aestronglyMeasurable_ito_deterministic` — one Brownian coordinate.
* `LevyDriver.aestronglyMeasurable_vectorIntegral_deterministic` — the vector integral.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

universe u v w

namespace LevyStochCalc.Driver.LevyDriver

open Brownian.Ito Brownian.Multidim.MultidimBrownianMotion Poisson

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}
  {D : LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ mΩ} {T : ℝ}

/-- The natural filtration of a Brownian coordinate lies, up to null sets, in the time-`0` field of
the enlargement carrying the whole Brownian path. -/
theorem naturalFiltration_le_aug_poissonLarger (𝒲 : CrossWitness D ℱ) (i : Fin d) (t : ℝ) :
    Brownian.Martingale.naturalFiltration (D.W.W i) t
      ≤ Probability.aug (𝒲.poissonLarger 0) mΩ P := by
  change ⨆ j ≤ t, MeasurableSpace.comap ((D.W.W i).W j) inferInstance ≤ _
  refine iSup₂_le fun j _ => ?_
  rintro _ ⟨A, hA, rfl⟩
  have hm := 𝒲.measurable_increment i 0 0 j
  refine Probability.measurableSet_aug_of_ae_eq ((D.W.W i).measurable_eval j hA)
    (Probability.le_aug (𝒲.poissonLarger.le 0) _ (hm hA)) ?_
  refine measure_symmDiff_eq_zero_iff.mpr ?_
  filter_upwards [(D.W.W i).initial_zero] with ω hω
  refine propext ?_
  change (D.W.W i).W j ω ∈ A ↔ (D.W.W i).W j ω - (D.W.W i).W 0 ω ∈ A
  rw [hω, sub_zero]

/-- **The Itô integral of a deterministic integrand** is almost everywhere equal to a function
measurable at time `0` of the enlargement carrying the whole Brownian path. -/
theorem aestronglyMeasurable_ito_deterministic (𝒲 : CrossWitness D ℱ) (hT : 0 < T) (i : Fin d)
    (hℱ : Brownian.IsBrownianFiltration (D.W.W i) ℱ) (G : HorizonIntegrand P ℱ T) {h : ℝ → ℝ}
    (hG : ∀ ω s, G.toFun ω s = h s) :
    AEStronglyMeasurable[𝒲.poissonLarger 0] (G.integral (D.W.W i) hℱ) P := by
  have h𝒮 := Brownian.isBrownianFiltration_natural (D.W.W i)
  have hle : ∀ t, Brownian.Martingale.naturalFiltration (D.W.W i) t ≤ ℱ t := fun t =>
    iSup₂_le fun j hj => (hℱ.measurable j).comap_le.trans (ℱ.mono hj)
  have hfun : G.toFun = fun _ s => h s := funext fun ω => funext fun s => hG ω s
  have hm : Measurable h := by
    obtain ⟨ω⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
    have h1 := G.measurable_uncurry.comp (measurable_prodMk_left (x := ω))
    simpa only [hfun, Function.uncurry, Function.comp_def] using h1
  let G' : HorizonIntegrand P (Brownian.Martingale.naturalFiltration (D.W.W i)) T :=
    { toFun := fun _ s => h s
      measurable_uncurry := hm.comp measurable_snd
      progressive := fun t => ((hm.indicator measurableSet_Iic).comp
        (@measurable_snd Ω ℝ (Brownian.Martingale.naturalFiltration (D.W.W i) t)
          _)).stronglyMeasurable
      vanishing := fun ω s hs => by rw [← hG ω s, G.vanishing ω s hs]
      energy_ne_top := hfun ▸ G.energy_ne_top }
  have hGG : G'.ofLE hle = G := by
    cases G
    simp only at hfun
    subst hfun
    rfl
  have hint : G.integral (D.W.W i) hℱ =ᵐ[P] G'.integral (D.W.W i) h𝒮 := by
    rw [← hGG]
    exact HorizonIntegrand.integral_ofLE (D.W.W i) h𝒮 hℱ hle G'
  refine AEStronglyMeasurable.congr ?_ hint.symm
  refine (Probability.aestronglyMeasurable_aug_iff (𝒲.poissonLarger.le 0)).mp ?_
  obtain ⟨Hn, had, -, hlim⟩ := G'.exists_simple_tendsto (D.W.W i) h𝒮 hT
  have haug := fun t => naturalFiltration_le_aug_poissonLarger 𝒲 i t
  have hWm : ∀ t, Measurable[Probability.aug (𝒲.poissonLarger 0) mΩ P] ((D.W.W i).W t) :=
    fun t => (h𝒮.measurable t).mono (haug t) le_rfl
  have hsm : ∀ n, StronglyMeasurable[Probability.aug (𝒲.poissonLarger 0) mΩ P]
      (simpleIntegral (D.W.W i) (Hn n) T) := fun n =>
    Finset.stronglyMeasurable_fun_sum _ fun j _ =>
      ((had n j).mono (haug _)).mul ((hWm _).sub (hWm _)).stronglyMeasurable
  have hme : TendstoInMeasure P (fun n => simpleIntegral (D.W.W i) (Hn n) T) atTop
      (G'.integral (D.W.W i) h𝒮) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
      (fun n => ((hsm n).mono Probability.aug_le).aestronglyMeasurable)
      (HorizonIntegrand.memLp (D.W.W i) h𝒮 G').1 hlim
  obtain ⟨ns, -, hns⟩ := hme.exists_seq_tendsto_ae
  refine ⟨fun ω => limsup (fun n => simpleIntegral (D.W.W i) (Hn (ns n)) T ω) atTop,
    (Measurable.limsup fun n => (hsm (ns n)).measurable).stronglyMeasurable, ?_⟩
  filter_upwards [hns] with ω hω
  exact hω.limsup_eq.symm

/-- **The vector Itô integral of deterministic integrands** is almost everywhere equal to a
function measurable at time `0` of the enlargement carrying the whole Brownian path. -/
theorem aestronglyMeasurable_vectorIntegral_deterministic (𝒲 : CrossWitness D ℱ) (hT : 0 < T)
    (hcoord : ∀ i : Fin d, Brownian.IsBrownianFiltration (D.W.W i) ℱ)
    (G : ∀ _ : Fin d, HorizonIntegrand P ℱ T) {h : Fin d → ℝ → ℝ}
    (hG : ∀ i ω s, (G i).toFun ω s = h i s) :
    AEStronglyMeasurable[𝒲.poissonLarger 0] (vectorIntegral D.W hcoord G) P := by
  choose f hf hfe using fun i =>
    aestronglyMeasurable_ito_deterministic 𝒲 hT i (hcoord i) (G i) (hG i)
  refine ⟨fun ω => ∑ i, f i ω, Finset.stronglyMeasurable_fun_sum _ fun i _ => hf i, ?_⟩
  filter_upwards [ae_all_iff.mpr hfe] with ω hω
  exact Finset.sum_congr rfl fun i _ => hω i

end LevyStochCalc.Driver.LevyDriver
