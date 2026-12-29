/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.BSDEJ.AddOnePointRate
import LevyStochCalc.BSDEJ.HilbertCellProjectionBound

/-!
# The energy of the jump integrand of a Lipschitz function

Let `L = ℓ + ∫_0^T ∫_E γ(s) a(e) Ñ(ds, de)` with `a ∈ L²(ν)`, let `F` be `K`-Lipschitz, and let
`F(L) = Y₀ + ∫_0^T Z dW + ∫_0^T ∫_E U dÑ`. For weights `c, γ` nonnegative and nondecreasing on
`[0, T]` the `L²(ν)`-valued process `c(s) U_s` satisfies, for `0 ≤ a' ≤ b' ≤ T`,

`𝔼 ∫_{a'}^{b'} ‖c(s) U_s‖² ds ≤ (K c(T) γ(T) ‖a‖)² (b' − a')`.

## Main statements

* `lintegral_smul_fibre_sq_le` — the bound above.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace LevyStochCalc.BSDEJ.HilbertCell

open Brownian.Ito Poisson Poisson.Compensated Driver Driver.LevyDriver
open LevyStochCalc.Probability

universe u v w

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  [MeasurableSpace.CountablyGenerated E] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : Measure E} [SigmaFinite ν] {d : ℕ} {D : LevyDriver.{u, v, w} P d ν}
  {ℱ : Filtration ℝ mΩ} {T : ℝ}

/-- **The energy of the weighted jump integrand `c(s) U_s`** of `F(L)` on `[a', b'] ⊆ [0, T]` is at
most `(K c(T) γ(T) ‖a‖)² (b' − a')`. -/
theorem lintegral_smul_fibre_sq_le
    (hcoord : ∀ k : Fin d, Brownian.IsBrownianFiltration (D.W.W k) ℱ)
    (hℱN : IsPoissonFiltration D.N ℱ) (𝒲 : CrossWitness D ℱ) (hT : 0 < T)
    {J U : MarkedHorizonIntegrand P ν ℱ T} {Z : ∀ _ : Fin d, HorizonIntegrand P ℱ T}
    {γ c : ℝ → ℝ} {a : E → ℝ} (ha : MemLp a 2 ν)
    (hJ : ∀ ω, ∀ s ∈ Set.Icc 0 T, ∀ e, J.toFun ω s e = γ s * a e) {ℓ L Y₀ : Ω → ℝ}
    (hℓ : AEStronglyMeasurable[𝒲.poissonLarger 0] ℓ P) (hℓ2 : MemLp ℓ 2 P)
    (hL : L =ᵐ[P] fun ω => ℓ ω + J.integral D.N hℱN ω) {F : ℝ → ℝ} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hY₀ : AEStronglyMeasurable[ℱ 0] Y₀ P) (hY₀2 : MemLp Y₀ 2 P)
    (hrep : (fun ω => F (L ω)) =ᵐ[P] fun ω => Y₀ ω + jointIntegral hcoord hℱN Z U ω)
    (hγ0 : 0 ≤ γ 0) (hγ : MonotoneOn γ (Set.Icc 0 T)) (hc0 : 0 ≤ c 0)
    (hc : MonotoneOn c (Set.Icc 0 T)) {a' b' : ℝ} (ha' : 0 ≤ a')
    (hab : a' ≤ b') (hb' : b' ≤ T) :
    ∫⁻ ω, ∫⁻ s in Set.Icc a' b', ‖c s • U.fibre ω s‖ₑ ^ 2 ∂volume ∂P
      ≤ ENNReal.ofReal ((K * (c T * γ T) * ‖ha.toLp a‖) ^ 2 * (b' - a')) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hTT : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  have hcs : ∀ s ∈ Set.Icc 0 T, 0 ≤ c s := fun s hs => hc0.trans (hc h0 hs hs.1)
  have hγs : ∀ s ∈ Set.Icc 0 T, 0 ≤ γ s := fun s hs => hγ0.trans (hγ h0 hs hs.1)
  set A : ℝ := ‖ha.toLp a‖
  set c' : ℝ → ℝ := (Set.Icc 0 T).indicator c
  have hc'm : Measurable c' := measurable_indicator_Icc_of_monotoneOn hT.le hc
  have hc'e : ∀ s ∈ Set.Icc 0 T, c' s = c s := fun s hs => Set.indicator_of_mem hs c
  have hc'b : ∀ s, ‖c' s‖ ≤ c T := fun s => by
    by_cases hs : s ∈ Set.Icc 0 T
    · rw [hc'e s hs, Real.norm_of_nonneg (hcs s hs)]
      exact hc hs hTT hs.2
    · rw [show c' s = 0 from Set.indicator_of_notMem hs c, norm_zero]
      exact hcs T hTT
  -- the kernel
  set k : ℝ × E → ℝ := fun z => (Set.Icc 0 T).indicator γ z.1 * a z.2
  have hJk : ∀ ω s e, J.toFun ω s e = k (s, e) := fun ω s e => by
    by_cases hs : s ∈ Set.Icc 0 T
    · simp only [k, Set.indicator_of_mem hs, hJ ω s hs e]
    · simp only [k, Set.indicator_of_notMem hs, zero_mul, J.vanishing ω s e hs]
  have hk : Measurable k := J.measurable_kernel hJk
  have hke : ∀ s ∈ Set.Icc 0 T, ∀ e, k (s, e) = γ s * a e := fun s hs e => by
    simp only [k, Set.indicator_of_mem hs]
  -- the family of add-one-point differences
  have hL2 : MemLp L 2 P := (hℓ2.add (MarkedHorizonIntegrand.memLp D.N hℱN J)).ae_eq hL.symm
  set L' : Ω → ℝ := hL2.1.mk L
  have hL'm : Measurable L' := hL2.1.stronglyMeasurable_mk.measurable
  set Ψ : Ω → ℝ → Lp ℝ 2 ν := fun ω s =>
    l2Class ν fun e => c' s * (F (L' ω + k (s, e)) - F (L' ω))
  have hΨe : ∀ ω, ∀ s ∈ Set.Icc 0 T,
      Ψ ω s = l2Class ν fun e => c s * (F (L' ω + γ s * a e) - F (L' ω)) := fun ω s hs => by
    simp only [Ψ, hc'e s hs, hke s hs]
  have hΨm : StronglyMeasurable (Function.uncurry Ψ) := by
    refine stronglyMeasurable_l2Class
      (w := fun (q : Ω × ℝ) e => c' q.2 * (F (L' q.1 + k (q.2, e)) - F (L' q.1))) ?_
    have hFm := hF.continuous.measurable
    have hLp : Measurable fun p : (Ω × ℝ) × E => L' p.1.1 :=
      hL'm.comp (measurable_fst.comp measurable_fst)
    have hkp : Measurable fun p : (Ω × ℝ) × E => k (p.1.2, p.2) :=
      hk.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact (hc'm.comp (measurable_snd.comp measurable_fst)).mul
      ((hFm.comp (hLp.add hkp)).sub (hFm.comp hLp))
  have hcγ : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, s ≤ t → c s * γ s ≤ c t * γ t :=
    fun s hs t ht hst => mul_le_mul (hc hs ht hst) (hγ hs ht hst) (hγs s hs) (hcs t ht)
  have hΨb : ∀ t ∈ Set.Icc 0 T,
      ∫⁻ ω, ‖Ψ ω t‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal ((K * (c t * γ t) * A) ^ 2) := fun t ht => by
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal ((K * (c t * γ t) * A) ^ 2))
      fun ω => ?_).trans (by simp)
    rw [hΨe ω t ht]
    refine enorm_l2Class_sq_le_of_abs_le ha
      (mul_nonneg K.2 (mul_nonneg (hcs t ht) (hγs t ht))) fun e => ?_
    simpa using abs_weighted_addOnePoint_sub_le hF le_rfl (hcs t ht) le_rfl (hγs t ht)
      (L' ω) (a e)
  have hA0 : 0 ≤ A := norm_nonneg _
  have hmono : MonotoneOn (fun t => K * (c t * γ t) * A) (Set.Icc 0 T) := fun s hs t ht hst =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcγ s hs t ht hst) K.2) hA0
  have hg0 : ∀ t ∈ Set.Icc 0 T, 0 ≤ K * (c t * γ t) * A := fun t ht =>
    mul_nonneg (mul_nonneg K.2 (mul_nonneg (hcs t ht) (hγs t ht))) hA0
  have hΨq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖Ψ ω s‖ₑ ^ 2 ∂volume ∂P < ⊤ :=
    (lintegral_cell_le_of_forall_le hΨm hT.le fun t ht => (hΨb t ht).trans
      (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hg0 t ht) (hmono ht hTT ht.2) 2))).trans_lt
      ENNReal.ofReal_lt_top
  -- the weighted fibre process
  have hVe : (fun ω s => c s • U.fibre ω s) = fun ω s => c' s • U.fibre ω s :=
    (U.indicator_smul_fibre c).symm
  have hVm := U.stronglyMeasurable_smul_fibre hT.le hc
  have hVp := U.progressivelyMeasurable_smul_fibre hT.le hc
  have hVq := U.lintegral_smul_fibre_sq_lt_top hc
  rw [hVe] at hVm hVp
  simp only [congrFun (congrFun hVe _) _] at hVq ⊢
  -- the conditional cell integrals
  have hproj : ∀ p q, 0 ≤ p → p < q → q ≤ T →
      P[fun ω => ∫ s in Set.Icc p q, c' s • U.fibre ω s | ℱ p]
        =ᵐ[P] P[fun ω => ∫ s in Set.Icc p q, Ψ ω s | ℱ p] := by
    intro p q hp hpq hq
    refine condExp_cell_ae_eq_addOnePoint hcoord hℱN 𝒲 hT hJk hℓ hℓ2 hL hF hY₀ hY₀2 hrep
      (c := c') (MemLp.of_bound hc'm.aestronglyMeasurable (c T) (ae_of_all _ hc'b)) hVm hΨm
      hVq hΨq ?_ ?_ hp hpq hq
    · filter_upwards [U.ae_fibre_eq] with ω hω
      filter_upwards [hω] with s hs
      filter_upwards [hs, Lp.coeFn_smul (c' s) (U.fibre ω s)] with e he h2
      rw [h2, Pi.smul_apply, he, smul_eq_mul]
    · filter_upwards [hL2.1.ae_eq_mk] with ω hω
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [hΨe ω s hs, hω, hc'e s hs]
      simp only [hke s hs]
      exact coeFn_l2Class (memLp_weighted_addOnePoint ha hF _ _ _)
  exact lintegral_sq_le_of_projection hT hVm hVp hVq hΨm (fun t ht => (hΨb t ht).trans
    (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hg0 t ht) (hmono ht hTT ht.2) 2))) hproj ha' hab
    hb'

end LevyStochCalc.BSDEJ.HilbertCell
