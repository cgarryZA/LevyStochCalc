/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Brownian.HorizonPast
import LevyStochCalc.Driver.JointRange
import LevyStochCalc.Driver.RepresentationStability
import LevyStochCalc.Ito.CompensatedLocalityWindow

/-!
# Joint integrals over a window

An admissible integrand on `[0, T]` can be cut to a window `(a, b]`. The integral of an integrand
that vanishes after a time `r ≤ T` is measurable at time `r`, and the joint integral over the
Brownian motion and the compensated Poisson random measure of a Lévy driver is an isometry:

`𝔼 (∫_0^T Z dW + ∫_0^T ∫_E U dÑ)² = ∑_i 𝔼 ∫_0^T |Z^i_s|² ds + 𝔼 ∫_0^T ∫_E |U_s(e)|² ν(de) ds`.

## Main definitions

* `HorizonIntegrand.cut`, `MarkedHorizonIntegrand.cut` — the integrand cut to a window.

## Main statements

* `LevyDriver.lintegral_sq_jointIntegral` — the isometry.
* `LevyDriver.jointIntegral_congr` — integrands equal at almost every time have equal integrals.
* `LevyDriver.aestronglyMeasurable_jointIntegral_of_vanishing` — measurability at time `r`.
* `LevyDriver.jointIntegral_ae_eq_cut` — splitting at two times.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal

universe u v w

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {ℱ : Filtration ℝ mΩ} {T r : ℝ}

namespace LevyStochCalc.Brownian.Ito.HorizonIntegrand

/-- An admissible integrand cut to the window `(a, b]`. -/
noncomputable def cut (G : HorizonIntegrand P ℱ T) (a b : ℝ) : HorizonIntegrand P ℱ T where
  toFun ω s := indIoc Ω a b ω s * G.toFun ω s
  measurable_uncurry := (measurable_uncurry_indIoc a b).mul G.measurable_uncurry
  progressive := by
    intro t
    have heq : (fun z : Ω × ℝ => (Set.Iic t).indicator
          (fun s => indIoc Ω a b z.1 s * G.toFun z.1 s) z.2)
        = (Prod.snd ⁻¹' Set.Ioc a b).indicator
          fun z : Ω × ℝ => (Set.Iic t).indicator (G.toFun z.1) z.2 := by
      funext z
      by_cases h1 : z.2 ∈ Set.Iic t <;> by_cases h2 : z.2 ∈ Set.Ioc a b <;>
        simp [indIoc, h1, h2]
    rw [heq]
    exact (G.progressive t).indicator
      ((@measurable_snd Ω ℝ (ℱ t) _) measurableSet_Ioc)
  vanishing ω s hs := by rw [G.vanishing ω s hs, mul_zero]
  energy_ne_top := G.energy_ne_top_of_abs_le (c := 1) fun ω s => by
    rw [abs_mul, one_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (indIoc_le_one a b ω s)

/-- **Integrands equal at almost every time have equal integrals.** -/
theorem integral_congr (W : BrownianMotion P) (hℱ : IsBrownianFiltration W ℱ) (hT : 0 < T)
    {G₁ G₂ : HorizonIntegrand P ℱ T}
    (h : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), G₁.toFun ω s = G₂.toFun ω s) :
    G₁.integral W hℱ =ᵐ[P] G₂.integral W hℱ :=
  stochasticIntegralBrownian_congr_ae W ℱ hℱ G₁.measurable_uncurry G₁.progressive
    G₁.sq_int_global G₂.measurable_uncurry G₂.progressive G₂.sq_int_global hT h

/-- The Itô integral of an integrand vanishing after `r` is measurable at time `r`. -/
theorem aestronglyMeasurable_integral_of_vanishing (W : BrownianMotion P)
    (hℱ : IsBrownianFiltration W ℱ) (hr : 0 ≤ r) (hrT : r ≤ T) (hT : 0 < T)
    (G : HorizonIntegrand P ℱ T) (hz : ∀ ω s, r < s → G.toFun ω s = 0) :
    AEStronglyMeasurable[ℱ r] (G.integral W hℱ) P := by
  rcases hrT.eq_or_lt with rfl | hlt
  · exact G.aestronglyMeasurable W hℱ
  have h1 := integral_eq_add_of_future W hℱ hr hlt G (HorizonIntegrand.zero P ℱ T)
    fun ω s => by
      by_cases hs : r < s
      · rw [hz ω s hs, mul_zero]; rfl
      · rw [show indIoc Ω r T ω s = 0 from
          Set.indicator_of_notMem (fun h => hs h.1) _, zero_mul]; rfl
  have h2 := HorizonIntegrand.integral_zero W hℱ hT
  have h3 := stochasticIntegralBrownian_ae_eq W ℱ hℱ G.toFun G.measurable_uncurry G.progressive
    G.sq_int_global r
  refine (stochasticIntegralBrownian_aesm W ℱ hℱ G.toFun G.measurable_uncurry G.progressive
    G.sq_int_global r).congr ?_
  filter_upwards [h1, h2, h3] with ω e1 e2 e3
  rw [e1, e2, Pi.zero_apply, add_zero, e3]

end LevyStochCalc.Brownian.Ito.HorizonIntegrand

namespace LevyStochCalc.Poisson.Compensated.MarkedHorizonIntegrand

open LevyStochCalc.Brownian.Ito (indIoc indIoc_le_one)

/-- An admissible marked integrand cut to the window `(a, b]`. -/
noncomputable def cut (G : MarkedHorizonIntegrand P ν ℱ T) (a b : ℝ) :
    MarkedHorizonIntegrand P ν ℱ T where
  toFun ω s e := indIoc Ω a b ω s * G.toFun ω s e
  measurable_uncurry := measurable_indIoc_mul G.measurable_uncurry a b
  progressive := markedProgressivelyMeasurable_indIoc_mul G.progressive a b
  vanishing ω s e hs := by rw [G.vanishing ω s e hs, mul_zero]
  energy_ne_top := by
    refine ne_top_of_le_ne_top G.energy_ne_top (lintegral_mono fun ω => lintegral_mono fun s =>
      lintegral_mono fun e => pow_le_pow_left' ?_ 2)
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (indIoc_le_one a b ω s)

/-- **Marked integrands equal at almost every time have equal integrals.** -/
theorem integral_congr (N : PoissonRandomMeasure.{u, v, w} P ν) (hℱ : IsPoissonFiltration N ℱ)
    (hT : 0 < T) {G₁ G₂ : MarkedHorizonIntegrand P ν ℱ T}
    (h : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), ∀ e, G₁.toFun ω s e = G₂.toFun ω s e) :
    G₁.integral N hℱ =ᵐ[P] G₂.integral N hℱ :=
  stochasticIntegral_congr_ae N hℱ G₁.toFun G₂.toFun G₁.measurable_uncurry
    G₂.measurable_uncurry G₁.progressive G₂.progressive G₁.sq_int_global G₂.sq_int_global hT
    (LevyStochCalc.Ito.markedEnergyMeasure_ae_eq_of_ae_ae G₁.measurable_uncurry
      G₂.measurable_uncurry T h)

/-- The compensated integral of an integrand vanishing after `r` is measurable at time `r`. -/
theorem aestronglyMeasurable_integral_of_vanishing (N : PoissonRandomMeasure.{u, v, w} P ν)
    (hℱ : IsPoissonFiltration N ℱ) (hr : 0 ≤ r) (hrT : r ≤ T) (hT : 0 < T)
    (G : MarkedHorizonIntegrand P ν ℱ T) (hz : ∀ ω s e, r < s → G.toFun ω s e = 0) :
    AEStronglyMeasurable[ℱ r] (G.integral N hℱ) P := by
  rcases hr.eq_or_lt with rfl | hr0
  · have h : G.integral N hℱ =ᵐ[P] (MarkedHorizonIntegrand.zero P ν ℱ T).integral N hℱ := by
      refine integral_congr N hℱ hT (ae_of_all _ fun ω => ?_)
      have hnull : (volume.restrict (Set.Icc (0 : ℝ) T)) {(0 : ℝ)} = 0 := by simp
      filter_upwards [compl_mem_ae_iff.mpr hnull, ae_restrict_mem measurableSet_Icc]
        with s hs0 hs e
      exact hz ω s e (lt_of_le_of_ne hs.1 (Ne.symm (by simpa using hs0)))
    exact (aestronglyMeasurable_const (b := (0 : ℝ))).congr
      (h.trans (MarkedHorizonIntegrand.integral_zero N hℱ hT)).symm
  have h1 := stochasticIntegral_ae_eq_of_vanishing_gt N hℱ G.measurable_uncurry G.progressive
    G.sq_int_global hr0 hrT hz
  exact ((process_stronglyAdapted N ℱ hℱ G.toFun G.measurable_uncurry G.progressive
    G.sq_int_global r).aestronglyMeasurable).congr
    ((stochasticIntegral_ae_eq_process N ℱ hℱ G.toFun G.measurable_uncurry G.progressive
      G.sq_int_global r).symm.trans h1.symm)

end LevyStochCalc.Poisson.Compensated.MarkedHorizonIntegrand

namespace LevyStochCalc.Driver.LevyDriver

open Brownian.Ito Brownian.Multidim.MultidimBrownianMotion Poisson Poisson.Compensated

variable {d : ℕ} {D : LevyDriver.{u, v, w} P d ν}
  (hcoord : ∀ k : Fin d, Brownian.IsBrownianFiltration (D.W.W k) ℱ)
  (hℱN : IsPoissonFiltration D.N ℱ)
  {Z Z' : ∀ _ : Fin d, HorizonIntegrand P ℱ T} {U U' : MarkedHorizonIntegrand P ν ℱ T}

/-- **The isometry of the joint integral.** -/
theorem lintegral_sq_jointIntegral (𝒲 : CrossWitness D ℱ) (hT : 0 < T)
    (Z : ∀ _ : Fin d, HorizonIntegrand P ℱ T) (U : MarkedHorizonIntegrand P ν ℱ T) :
    ∫⁻ ω, ‖jointIntegral hcoord hℱN Z U ω‖ₑ ^ 2 ∂P
      = ∑ i, ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖(Z i).toFun ω s‖ₑ ^ 2 ∂volume ∂P
        + ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ∫⁻ e, ‖U.toFun ω s e‖ₑ ^ 2 ∂ν ∂volume ∂P := by
  haveI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  set X : Option (Fin d) → Ω → ℝ := fun i =>
    i.elim (U.integral D.N hℱN) fun i => (Z i).integral (D.W.W i) (hcoord i) with hX
  have hX2 : ∀ i, MemLp (X i) 2 P := fun i => by
    match i with
    | none => exact MarkedHorizonIntegrand.memLp D.N hℱN U
    | some i => exact HorizonIntegrand.memLp (D.W.W i) (hcoord i) (Z i)
  set l : ∀ i, jointRange hcoord hℱN hT i := fun i => ⟨(hX2 i).toLp (X i), by
    match i with
    | none => exact ⟨U, MemLp.coeFn_toLp _⟩
    | some i => exact ⟨Z i, MemLp.coeFn_toLp _⟩⟩ with hl
  have hsq : ∀ {f : Ω → ℝ} (hf : MemLp f 2 P),
      ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P = ENNReal.ofReal (‖hf.toLp f‖ ^ 2) := fun {f} hf => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Lp.enorm_toLp]
    exact (eLpNorm_sq_eq_lintegral P f).symm
  have hsum : (memLp_jointIntegral hcoord hℱN Z U).toLp (jointIntegral hcoord hℱN Z U)
      = ∑ i, ((l i : jointRange hcoord hℱN hT i) : Lp ℝ 2 P) := by
    refine Lp.ext ?_
    have h1 : ∀ᵐ ω ∂P, ∀ i, ((l i : Lp ℝ 2 P) : Ω → ℝ) ω = X i ω :=
      ae_all_iff.mpr fun i => (hX2 i).coeFn_toLp
    filter_upwards [MemLp.coeFn_toLp (memLp_jointIntegral hcoord hℱN Z U), h1,
      Lp.coeFn_finsetSum Finset.univ fun i => (l i : Lp ℝ 2 P)] with ω e1 e2 e3
    rw [e1, e3, Finset.sum_apply, Finset.sum_congr rfl fun i _ => e2 i, Fintype.sum_option]
    simp only [hX, jointIntegral, vectorIntegral, Option.elim]
    ring
  have hpyth := (orthogonalFamily_jointRange hcoord hℱN 𝒲 hT).norm_sum l Finset.univ
  simp only [Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype] at hpyth
  rw [hsq (memLp_jointIntegral hcoord hℱN Z U), hsum, hpyth,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, Fintype.sum_option, add_comm]
  have hterm : ∀ i, ENNReal.ofReal (‖l i‖ ^ 2) = ∫⁻ ω, ‖X i ω‖ₑ ^ 2 ∂P := fun i =>
    (hsq (hX2 i)).symm
  simp only [hterm]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => isometry_stochasticIntegralBrownian (D.W.W i) ℱ
      (hcoord i) (Z i).toFun (Z i).measurable_uncurry (Z i).progressive (Z i).sq_int_global hT
  · exact isometry_stochasticIntegral D.N ℱ hℱN U.toFun U.measurable_uncurry U.progressive
      U.sq_int_global T hT

/-- **Integrands equal at almost every time have equal joint integrals.** -/
theorem jointIntegral_congr (hT : 0 < T)
    (hZ : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
      (Z i).toFun ω s = (Z' i).toFun ω s)
    (hU : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), ∀ e, U.toFun ω s e = U'.toFun ω s e) :
    jointIntegral hcoord hℱN Z U =ᵐ[P] jointIntegral hcoord hℱN Z' U' := by
  filter_upwards [ae_all_iff.mpr fun i =>
    HorizonIntegrand.integral_congr (D.W.W i) (hcoord i) hT (hZ i),
    MarkedHorizonIntegrand.integral_congr D.N hℱN hT hU] with ω h1 h2
  simp only [jointIntegral, vectorIntegral, h1, h2]

/-- The joint integral of integrands vanishing after `r` is measurable at time `r`. -/
theorem aestronglyMeasurable_jointIntegral_of_vanishing (hr : 0 ≤ r) (hrT : r ≤ T) (hT : 0 < T)
    (hZ : ∀ i ω s, r < s → (Z i).toFun ω s = 0) (hU : ∀ ω s e, r < s → U.toFun ω s e = 0) :
    AEStronglyMeasurable[ℱ r] (jointIntegral hcoord hℱN Z U) P := by
  have h1 := fun i => HorizonIntegrand.aestronglyMeasurable_integral_of_vanishing (D.W.W i)
    (hcoord i) hr hrT hT (Z i) (hZ i)
  choose g hg hge using h1
  refine AEStronglyMeasurable.add ⟨fun ω => ∑ i, g i ω,
    Finset.stronglyMeasurable_fun_sum _ fun i _ => hg i, ?_⟩
    (MarkedHorizonIntegrand.aestronglyMeasurable_integral_of_vanishing D.N hℱN hr hrT hT U hU)
  filter_upwards [ae_all_iff.mpr hge] with ω hω
  exact Finset.sum_congr rfl fun i _ => hω i

/-- **The joint integral of integrands vanishing up to time `r` is orthogonal to the past.** -/
theorem integral_mul_jointIntegral_eq_zero_of_past (hr : 0 ≤ r) (hrT : r ≤ T) (hT : 0 < T)
    (hZ : ∀ i ω, ∀ s ≤ r, (Z i).toFun ω s = 0) (hU : ∀ ω s e, s ≤ r → U.toFun ω s e = 0)
    {X : Ω → ℝ} (hX : AEStronglyMeasurable[ℱ r] X P) (hX2 : MemLp X 2 P) :
    ∫ ω, X ω * jointIntegral hcoord hℱN Z U ω ∂P = 0 := by
  have hi : ∀ i ∈ Finset.univ,
      Integrable (fun ω => X ω * (Z i).integral (D.W.W i) (hcoord i) ω) P := fun i _ =>
    hX2.integrable_mul (HorizonIntegrand.memLp (D.W.W i) (hcoord i) (Z i))
  have hu : Integrable (fun ω => X ω * U.integral D.N hℱN ω) P :=
    hX2.integrable_mul (MarkedHorizonIntegrand.memLp D.N hℱN U)
  simp only [jointIntegral, vectorIntegral, mul_add, Finset.mul_sum]
  rw [integral_add (integrable_finsetSum _ hi) hu, integral_finsetSum _ hi,
    U.integral_mul_integral_eq_zero_of_past D.N hℱN hT hr hrT hU hX hX2,
    Finset.sum_eq_zero fun i _ => (Z i).integral_mul_integral_eq_zero_of_past (D.W.W i)
      (hcoord i) hr hrT (hZ i) hX hX2, add_zero]

/-- The joint integral of a sum. -/
theorem jointIntegral_add (hT : 0 < T) :
    jointIntegral hcoord hℱN (fun i => (Z i).add (Z' i)) (U.add U')
      =ᵐ[P] fun ω => jointIntegral hcoord hℱN Z U ω + jointIntegral hcoord hℱN Z' U' ω := by
  filter_upwards [ae_all_iff.mpr fun i =>
    HorizonIntegrand.integral_add (D.W.W i) (hcoord i) hT (Z i) (Z' i),
    MarkedHorizonIntegrand.integral_add D.N hℱN hT U U'] with ω h1 h2
  simp only [jointIntegral, vectorIntegral, h1, h2, Finset.sum_add_distrib]
  ring

/-- **Splitting a joint integral at two times** `p ≤ q`. -/
theorem jointIntegral_ae_eq_cut (hT : 0 < T) {p q : ℝ} (hpq : p ≤ q) :
    jointIntegral hcoord hℱN Z U
      =ᵐ[P] fun ω => jointIntegral hcoord hℱN (fun i => (Z i).cut 0 p) (U.cut 0 p) ω
        + jointIntegral hcoord hℱN (fun i => (Z i).cut p q) (U.cut p q) ω
        + jointIntegral hcoord hℱN (fun i => (Z i).cut q T) (U.cut q T) ω := by
  have hind : ∀ (ω : Ω), ∀ s ∈ Set.Icc 0 T, s ≠ 0 →
      indIoc Ω 0 p ω s + indIoc Ω p q ω s + indIoc Ω q T ω s = 1 := by
    intro ω s hs hs0
    have h0 : 0 < s := lt_of_le_of_ne hs.1 hs0.symm
    simp only [indIoc, Set.indicator_apply, Set.mem_Ioc]
    rcases le_or_gt s p with h | h
    · simp [h, h0, not_lt.mpr h, not_lt.mpr (h.trans hpq)]
    · rcases le_or_gt s q with h' | h'
      · simp [h, h', not_le.mpr h, not_lt.mpr h']
      · simp [h, h', not_le.mpr h, not_le.mpr h', hs.2]
  have hnull : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), s ∈ Set.Icc 0 T ∧ s ≠ 0 := by
    have h : (volume.restrict (Set.Icc (0 : ℝ) T)) {(0 : ℝ)} = 0 := by simp
    filter_upwards [compl_mem_ae_iff.mpr h, ae_restrict_mem measurableSet_Icc] with s hs0 hs
    exact ⟨hs, by simpa using hs0⟩
  have hc := jointIntegral_congr hcoord hℱN hT (Z := Z) (U := U)
    (Z' := fun i => (((Z i).cut 0 p).add ((Z i).cut p q)).add ((Z i).cut q T))
    (U' := ((U.cut 0 p).add (U.cut p q)).add (U.cut q T))
    (fun i => ae_of_all _ fun ω => hnull.mono fun s hs => by
      change (Z i).toFun ω s = indIoc Ω 0 p ω s * (Z i).toFun ω s
        + indIoc Ω p q ω s * (Z i).toFun ω s + indIoc Ω q T ω s * (Z i).toFun ω s
      rw [← add_mul, ← add_mul, hind ω s hs.1 hs.2, one_mul])
    (ae_of_all _ fun ω => hnull.mono fun s hs e => by
      change U.toFun ω s e = indIoc Ω 0 p ω s * U.toFun ω s e
        + indIoc Ω p q ω s * U.toFun ω s e + indIoc Ω q T ω s * U.toFun ω s e
      rw [← add_mul, ← add_mul, hind ω s hs.1 hs.2, one_mul])
  filter_upwards [hc, jointIntegral_add hcoord hℱN hT
      (Z := fun i => ((Z i).cut 0 p).add ((Z i).cut p q)) (Z' := fun i => (Z i).cut q T)
      (U := (U.cut 0 p).add (U.cut p q)) (U' := U.cut q T),
    jointIntegral_add hcoord hℱN hT (Z := fun i => (Z i).cut 0 p) (Z' := fun i => (Z i).cut p q)
      (U := U.cut 0 p) (U' := U.cut p q)] with ω h1 h2 h3
  rw [h1, h2, h3]

end LevyStochCalc.Driver.LevyDriver
