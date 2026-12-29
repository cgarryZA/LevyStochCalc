/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Poisson.DeterministicKernel
import LevyStochCalc.Poisson.WeightedFibre

/-!
# Product kernels with a monotone time profile

For `γ : ℝ → ℝ` nonnegative and nondecreasing on `[0, T]` and `a ∈ L²(ν)`, the kernel
`(s, e) ↦ γ(s) a(e)` on `[0, T] × E`, extended by `0`, is a deterministic marked integrand.

## Main statements

* `MarkedHorizonIntegrand.exists_eq_mul` — the product kernel as a marked integrand.
-/

open MeasureTheory
open scoped ENNReal

namespace LevyStochCalc.Poisson.Compensated

universe u v

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {ν : Measure E} [SigmaFinite ν] {T : ℝ}

/-- **The product kernel `γ(s) a(e)` as a marked integrand**, for `γ` nonnegative and
nondecreasing on `[0, T]` and `a ∈ L²(ν)`. -/
theorem MarkedHorizonIntegrand.exists_eq_mul (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ mΩ) (hT : 0 ≤ T) {γ : ℝ → ℝ} (hγ0 : 0 ≤ γ 0)
    (hγ : MonotoneOn γ (Set.Icc 0 T)) {a : E → ℝ} (ham : Measurable a) (ha : MemLp a 2 ν) :
    ∃ J : MarkedHorizonIntegrand P ν ℱ T,
      ∀ ω, ∀ s ∈ Set.Icc 0 T, ∀ e, J.toFun ω s e = γ s * a e := by
  set k : ℝ × E → ℝ := fun z => (Set.Icc 0 T).indicator γ z.1 * a z.2
  have hγm := measurable_indicator_Icc_of_monotoneOn hT hγ
  have hk : Measurable k := (hγm.comp measurable_fst).mul (ham.comp measurable_snd)
  have hvan : ∀ z : ℝ × E, z.1 ∉ Set.Icc (0 : ℝ) T → k z = 0 := fun z hz => by
    simp only [k, Set.indicator_of_notMem hz, zero_mul]
  have hb : ∀ s, ‖(Set.Icc 0 T).indicator γ s‖ ≤ γ T := fun s => by
    have hγT : 0 ≤ γ T := hγ0.trans (hγ ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT)
    by_cases hs : s ∈ Set.Icc 0 T
    · rw [Set.indicator_of_mem hs, Real.norm_of_nonneg (hγ0.trans (hγ ⟨le_rfl, hT⟩ hs hs.1))]
      exact hγ hs ⟨hT, le_rfl⟩ hs.2
    · rwa [Set.indicator_of_notMem hs, norm_zero]
  have hk2 : MemLp k 2 (referenceIntensity ν) := by
    have h0 : k = (Set.Icc (0 : ℝ) T ×ˢ Set.univ).indicator k := by
      funext z
      by_cases hz : z.1 ∈ Set.Icc (0 : ℝ) T
      · exact (Set.indicator_of_mem (Set.mk_mem_prod hz (Set.mem_univ z.2)) k).symm
      · exact (hvan z hz).trans (Set.indicator_of_notMem (fun h => hz h.1) k).symm
    rw [h0, memLp_indicator_iff_restrict (measurableSet_Icc.prod MeasurableSet.univ),
      referenceIntensity_restrict_Icc]
    refine (ha.comp_snd (volume.restrict (Set.Icc (0 : ℝ) T))).of_le_mul (c := γ T)
      hk.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [norm_mul]
    gcongr
    exact hb _
  refine ⟨MarkedHorizonIntegrand.ofKernel P ℱ hk hvan hk2, fun ω s hs e => ?_⟩
  change (Set.Icc 0 T).indicator γ s * a e = _
  rw [Set.indicator_of_mem hs]

end LevyStochCalc.Poisson.Compensated
