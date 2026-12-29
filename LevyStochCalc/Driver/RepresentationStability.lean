/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Brownian.HorizonPast
import LevyStochCalc.Driver.CellConditionalIsometryPoisson
import LevyStochCalc.Driver.GaussianShiftRepresentation
import LevyStochCalc.Ito.SecondMomentToolkit
import LevyStochCalc.Poisson.CompensatedCountPairing

/-!
# Stability of the integrands of a representation

Let `X = Y₀ + ∫_0^T Z dW + ∫_0^T ∫_E U dÑ` over a Lévy driver, with `Y₀` square integrable and
measurable at time `p`. The integrands after `p` are controlled by the second moment of `X`:

`𝔼 ∫_p^T |Z^j_s|² ds ≤ 𝔼 |X|²` and `𝔼 ∫_p^T ‖U_s‖²_{L²(ν)} ds ≤ 𝔼 |X|²`.

Applied to a difference, two square-integrable variables at distance `ε` in `L²` have integrands
after `p` at distance at most `ε`.

## Main statements

* `LevyDriver.lintegral_brownianIntegrand_sq_le`, `LevyDriver.lintegral_jumpIntegrand_sq_le` — the
  bounds for one representation.
* `LevyDriver.lintegral_brownianIntegrand_sub_sq_le`,
  `LevyDriver.lintegral_jumpIntegrand_sub_sq_le` — the bounds for two representations.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

universe u v w

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {ℱ : Filtration ℝ mΩ} {T p : ℝ}

namespace LevyStochCalc.Poisson.Compensated.MarkedHorizonIntegrand

/-- The compensated integral of an integrand vanishing up to time `p` is orthogonal to every
square-integrable variable measurable at time `p`. -/
theorem integral_mul_integral_eq_zero_of_past
    (N : PoissonRandomMeasure.{u, v, w} P ν) (hℱ : IsPoissonFiltration N ℱ)
    (hT : 0 < T) (hp : 0 ≤ p) (hpT : p ≤ T) (G : MarkedHorizonIntegrand P ν ℱ T)
    (hz : ∀ ω s e, s ≤ p → G.toFun ω s e = 0) {X : Ω → ℝ} (hX : AEStronglyMeasurable[ℱ p] X P)
    (hX2 : MemLp X 2 P) : ∫ ω, X ω * G.integral N hℱ ω ∂P = 0 := by
  have hG2 := memLp N hℱ G
  have hc : P[G.integral N hℱ | ℱ p] =ᵐ[P] 0 := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le p) (hG2.integrable one_le_two)
      (fun _ _ _ => integrableOn_zero) (fun A hA _ => ?_) aestronglyMeasurable_zero).symm
    have hm : StronglyMeasurable[ℱ p] (A.indicator fun _ => (1 : ℝ)) :=
      stronglyMeasurable_const.indicator hA
    have hb : ∀ ω, |A.indicator (fun _ => (1 : ℝ)) ω| ≤ 1 := fun ω => by
      by_cases h : ω ∈ A <;> simp [h]
    have h1 := integral_mulLeft N hℱ hT G hp hpT hz hm hb
    have h2 := integral_mean_zero N hℱ hT.le
      (G.mulLeft hz hm hb)
    rw [integral_congr_ae h1] at h2
    refine (MeasureTheory.integral_zero _ _).trans ?_
    rw [← integral_indicator (ℱ.le p A hA), ← h2]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases h : ω ∈ A <;> simp [h]
  have hpull := condExp_mul_of_aestronglyMeasurable_left hX (hX2.integrable_mul hG2)
    (hG2.integrable one_le_two)
  calc ∫ ω, X ω * G.integral N hℱ ω ∂P
      = ∫ ω, (P[X * G.integral N hℱ | ℱ p]) ω ∂P := (integral_condExp (ℱ.le p)).symm
    _ = ∫ _, (0 : ℝ) ∂P := integral_congr_ae (by
        filter_upwards [hpull, hc] with ω h1 h2
        rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero])
    _ = 0 := MeasureTheory.integral_zero _ _

end LevyStochCalc.Poisson.Compensated.MarkedHorizonIntegrand

namespace LevyStochCalc.Driver.LevyDriver

open Brownian.Ito Brownian.Multidim.MultidimBrownianMotion Poisson Poisson.Compensated

omit [IsProbabilityMeasure P] in
/-- If `𝔼[X V] = 𝔼[V²]` then `𝔼[V²] ≤ 𝔼[X²]`. -/
private theorem lintegral_sq_le_of_integral_mul_eq {X V : Ω → ℝ} (hX : MemLp X 2 P)
    (hV : MemLp V 2 P) (h : ∫ ω, X ω * V ω ∂P = ∫ ω, V ω ^ 2 ∂P) :
    ∫⁻ ω, ‖V ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, ‖X ω‖ₑ ^ 2 ∂P := by
  have h1 : 0 ≤ ∫ ω, (X ω - V ω) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have h2 : ∫ ω, (X ω - V ω) ^ 2 ∂P
      = ∫ ω, X ω ^ 2 ∂P - 2 * ∫ ω, X ω * V ω ∂P + ∫ ω, V ω ^ 2 ∂P := by
    have i1 : Integrable (fun ω => 2 * (X ω * V ω)) P := (hX.integrable_mul hV).const_mul 2
    rw [← integral_const_mul, ← integral_sub hX.integrable_sq i1]
    refine Eq.trans ?_ (integral_add (hX.integrable_sq.sub i1) hV.integrable_sq)
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  have hc : ∀ {R : Ω → ℝ}, MemLp R 2 P →
      ∫⁻ ω, ‖R ω‖ₑ ^ 2 ∂P = ENNReal.ofReal (∫ ω, R ω ^ 2 ∂P) := fun {R} hR => by
    rw [ofReal_integral_eq_lintegral_ofReal hR.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
    refine lintegral_congr fun ω => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  rw [hc hX, hc hV]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- An extended-nonnegative function cut to `(p, T]`, integrated over `[0, T]`. -/
private theorem setLIntegral_Icc_indIoc (hp : 0 ≤ p) {f g : ℝ → ℝ≥0∞}
    (h1 : ∀ s ∈ Set.Ioc p T, g s = f s) (h0 : ∀ s ∉ Set.Ioc p T, g s = 0) :
    ∫⁻ s in Set.Icc 0 T, g s = ∫⁻ s in Set.Ioc p T, f s := by
  have hg : g = (Set.Ioc p T).indicator f := by
    funext s
    by_cases hs : s ∈ Set.Ioc p T
    · rw [Set.indicator_of_mem hs, h1 s hs]
    · rw [Set.indicator_of_notMem hs, h0 s hs]
  rw [hg, lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left hp))]

variable {d : ℕ} {D : LevyDriver.{u, v, w} P d ν}
  (hcoord : ∀ k : Fin d, Brownian.IsBrownianFiltration (D.W.W k) ℱ)
  (hℱN : IsPoissonFiltration D.N ℱ)

section One

variable {Z : ∀ _ : Fin d, HorizonIntegrand P ℱ T} {U : MarkedHorizonIntegrand P ν ℱ T}
  {X Y₀ : Ω → ℝ}

/-- **The energy of a Brownian integrand after `p`** is at most the second moment of the
represented variable. -/
theorem lintegral_brownianIntegrand_sq_le (𝒲 : CrossWitness D ℱ) (hp : 0 ≤ p) (hpT : p < T)
    (hY₀ : AEStronglyMeasurable[ℱ p] Y₀ P) (hY₀2 : MemLp Y₀ 2 P)
    (hrep : X =ᵐ[P] fun ω => Y₀ ω + jointIntegral hcoord hℱN Z U ω) (j : Fin d) :
    ∫⁻ ω, ∫⁻ s in Set.Ioc p T, ‖(Z j).toFun ω s‖ₑ ^ 2 ∂volume ∂P ≤ ∫⁻ ω, ‖X ω‖ₑ ^ 2 ∂P := by
  have hT : 0 < T := hp.trans_lt hpT
  have hX2 : MemLp X 2 P := (hY₀2.add (memLp_jointIntegral hcoord hℱN Z U)).ae_eq hrep.symm
  set H := (Z j).mulPast (η := fun _ => (1 : ℝ)) hp hpT ⟨1, fun _ => by simp⟩
    stronglyMeasurable_const with hH
  have hHe : ∀ ω s, H.toFun ω s = 1 * indIoc Ω p T ω s * (Z j).toFun ω s := fun _ _ => rfl
  have h1 : ∀ ω, ∀ s ∈ Set.Ioc p T, H.toFun ω s = (Z j).toFun ω s := fun ω s hs => by
    rw [hHe, show indIoc Ω p T ω s = 1 from Set.indicator_of_mem hs _, one_mul, one_mul]
  have h0 : ∀ ω, ∀ s ∉ Set.Ioc p T, H.toFun ω s = 0 := fun ω s hs => by
    rw [hHe, show indIoc Ω p T ω s = 0 from Set.indicator_of_notMem hs _, mul_zero, zero_mul]
  have hz : ∀ ω, ∀ s ≤ p, H.toFun ω s = 0 := fun ω s hs =>
    h0 ω s fun h => absurd h.1 (not_lt.mpr hs)
  set V : Ω → ℝ := H.integral (D.W.W j) (hcoord j)
  have hV2 : MemLp V 2 P := HorizonIntegrand.memLp (D.W.W j) (hcoord j) H
  have hiso : ∫⁻ ω, ‖V ω‖ₑ ^ 2 ∂P
      = ∫⁻ ω, ∫⁻ s in Set.Ioc p T, ‖(Z j).toFun ω s‖ₑ ^ 2 ∂volume ∂P := by
    refine (isometry_stochasticIntegralBrownian (D.W.W j) ℱ (hcoord j) H.toFun
      H.measurable_uncurry H.progressive H.sq_int_global hT).trans ?_
    refine lintegral_congr fun ω => setLIntegral_Icc_indIoc hp (fun s hs => ?_) fun s hs => ?_
    · rw [h1 ω s hs, enorm_eq_nnnorm]
    · rw [h0 ω s hs]
      simp
  rw [← hiso]
  refine lintegral_sq_le_of_integral_mul_eq hX2 hV2 ?_
  have hpol : ∫ ω, V ω * V ω ∂P
      = ∫ ω, ∫ s in Set.Icc 0 T, H.toFun ω s * H.toFun ω s ∂volume ∂P :=
    LevyStochCalc.Ito.SecondMoment.integral_mul_stochasticIntegralBrownian (D.W.W j) ℱ (hcoord j)
      H.measurable_uncurry H.progressive H.sq_int_global H.measurable_uncurry
      H.progressive H.sq_int_global hT
  have hpair := integral_mul_integral_mul_jointIntegral hcoord hℱN 𝒲 Z U hp hpT j H hz
    (G := fun _ => 1) measurable_const (M := 1) (fun _ => by simp) hY₀ hY₀2
  calc ∫ ω, X ω * V ω ∂P
      = ∫ ω, 1 * V ω * (Y₀ ω + jointIntegral hcoord hℱN Z U ω) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hrep] with ω hω
        rw [hω]
        ring
    _ = ∫ ω, ∫ s in Set.Icc 0 T, H.toFun ω s * H.toFun ω s ∂volume ∂P := by
        rw [hpair]
        refine integral_congr_ae (ae_of_all _ fun ω => integral_congr_ae (ae_of_all _ fun s => ?_))
        by_cases hs : s ∈ Set.Ioc p T
        · simp only [h1 ω s hs, one_mul]
        · simp only [h0 ω s hs, zero_mul, mul_zero]
    _ = ∫ ω, V ω ^ 2 ∂P := by
        rw [← hpol]
        simp only [sq]

/-- **The energy of the jump integrand after `p`** is at most the second moment of the represented
variable. -/
theorem lintegral_jumpIntegrand_sq_le (𝒲 : CrossWitness D ℱ) (hp : 0 ≤ p) (hpT : p < T)
    (hY₀ : AEStronglyMeasurable[ℱ p] Y₀ P) (hY₀2 : MemLp Y₀ 2 P)
    (hrep : X =ᵐ[P] fun ω => Y₀ ω + jointIntegral hcoord hℱN Z U ω) :
    ∫⁻ ω, ∫⁻ s in Set.Ioc p T, ∫⁻ e, ‖U.toFun ω s e‖ₑ ^ 2 ∂ν ∂volume ∂P
      ≤ ∫⁻ ω, ‖X ω‖ₑ ^ 2 ∂P := by
  have hT : 0 < T := hp.trans_lt hpT
  have hX2 : MemLp X 2 P := (hY₀2.add (memLp_jointIntegral hcoord hℱN Z U)).ae_eq hrep.symm
  set H : MarkedHorizonIntegrand P ν ℱ T := cellIntegrand P ν ℱ U.measurable_uncurry U.progressive
    U.sq_int_global hp hpT with hH
  have hHe : ∀ ω s e, H.toFun ω s e = indIoc Ω p T ω s * U.toFun ω s e := fun _ _ _ => rfl
  have h1 : ∀ ω, ∀ s ∈ Set.Ioc p T, ∀ e, H.toFun ω s e = U.toFun ω s e := fun ω s hs e => by
    rw [hHe, show indIoc Ω p T ω s = 1 from Set.indicator_of_mem hs _, one_mul]
  have h0 : ∀ ω, ∀ s ∉ Set.Ioc p T, ∀ e, H.toFun ω s e = 0 := fun ω s hs e => by
    rw [hHe, show indIoc Ω p T ω s = 0 from Set.indicator_of_notMem hs _, zero_mul]
  have hz : ∀ ω s e, s ≤ p → H.toFun ω s e = 0 := fun ω s e hs =>
    h0 ω s (fun h => absurd h.1 (not_lt.mpr hs)) e
  set V : Ω → ℝ := H.integral D.N hℱN with hV
  have hV2 : MemLp V 2 P := MarkedHorizonIntegrand.memLp D.N hℱN H
  have hiso : ∫⁻ ω, ‖V ω‖ₑ ^ 2 ∂P
      = ∫⁻ ω, ∫⁻ s in Set.Ioc p T, ∫⁻ e, ‖U.toFun ω s e‖ₑ ^ 2 ∂ν ∂volume ∂P := by
    refine (isometry_stochasticIntegral D.N ℱ hℱN H.toFun H.measurable_uncurry H.progressive
      H.sq_int_global T hT).trans ?_
    refine lintegral_congr fun ω => setLIntegral_Icc_indIoc hp (fun s hs => ?_) fun s hs => ?_
    · simp only [h1 ω s hs, enorm_eq_nnnorm]
    · simp [h0 ω s hs]
  rw [← hiso]
  refine lintegral_sq_le_of_integral_mul_eq hX2 hV2 ?_
  set I : Fin d → Ω → ℝ := fun i => (Z i).integral (D.W.W i) (hcoord i) with hI
  have hI2 : ∀ i, MemLp (I i) 2 P := fun i =>
    HorizonIntegrand.memLp (D.W.W i) (hcoord i) (Z i)
  have hU2 := MarkedHorizonIntegrand.memLp D.N hℱN U
  have hZV : ∀ i ∈ Finset.univ, ∫ ω, I i ω * V ω ∂P = 0 := fun i _ =>
    integral_stochasticIntegral_mul_compensated_eq_zero 𝒲 hcoord hℱN (Z i).measurable_uncurry
      (Z i).progressive (Z i).sq_int_global H.measurable_uncurry H.progressive H.sq_int_global
      hT.le
  have hYV : ∫ ω, Y₀ ω * V ω ∂P = 0 :=
    H.integral_mul_integral_eq_zero_of_past D.N hℱN hT hp hpT.le hz hY₀ hY₀2
  have hUV : ∫ ω, U.integral D.N hℱN ω * V ω ∂P = ∫ ω, V ω ^ 2 ∂P := by
    rw [hV, MarkedHorizonIntegrand.integral_mul_integral D.N hℱN hT,
      MarkedHorizonIntegrand.integral_sq_integral D.N hℱN hT]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    by_cases hs : q.2.1 ∈ Set.Ioc p T
    · simp only [h1 q.1 _ hs, sq]
    · simp only [h0 q.1 _ hs, mul_zero, sq]
  have hiZ : ∀ i ∈ Finset.univ, Integrable (fun ω => I i ω * V ω) P := fun i _ =>
    (hI2 i).integrable_mul hV2
  have hiU : Integrable (fun ω => U.integral D.N hℱN ω * V ω) P := hU2.integrable_mul hV2
  have hiY : Integrable (fun ω => Y₀ ω * V ω) P := hY₀2.integrable_mul hV2
  have hiZU : Integrable (fun ω => ∑ i, I i ω * V ω + U.integral D.N hℱN ω * V ω) P :=
    (integrable_finsetSum _ hiZ).add hiU
  calc ∫ ω, X ω * V ω ∂P
      = ∫ ω, (Y₀ ω * V ω + (∑ i, I i ω * V ω + U.integral D.N hℱN ω * V ω)) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hrep] with ω hω
        rw [hω, jointIntegral, vectorIntegral, ← Finset.sum_mul]
        ring
    _ = _ := by
        rw [integral_add hiY hiZU, hYV, integral_add (integrable_finsetSum _ hiZ) hiU,
          integral_finsetSum _ hiZ, Finset.sum_eq_zero hZV, zero_add, zero_add, hUV]

end One

section Two

variable {Z Z' : ∀ _ : Fin d, HorizonIntegrand P ℱ T} {U U' : MarkedHorizonIntegrand P ν ℱ T}
  {X X' Y₀ Y₀' : Ω → ℝ}

/-- The difference of two representations is the representation of the difference. -/
theorem sub_ae_eq_add_jointIntegral (hT : 0 < T)
    (hrep : X =ᵐ[P] fun ω => Y₀ ω + jointIntegral hcoord hℱN Z U ω)
    (hrep' : X' =ᵐ[P] fun ω => Y₀' ω + jointIntegral hcoord hℱN Z' U' ω) :
    (fun ω => X ω - X' ω) =ᵐ[P] fun ω => (Y₀ ω - Y₀' ω)
      + jointIntegral hcoord hℱN (fun i => (Z i).add ((Z' i).smul (-1)))
        (U.add (U'.smul (-1))) ω := by
  have hz : ∀ᵐ ω ∂P, ∀ i, ((Z i).add ((Z' i).smul (-1))).integral (D.W.W i) (hcoord i) ω
      = (Z i).integral (D.W.W i) (hcoord i) ω - (Z' i).integral (D.W.W i) (hcoord i) ω := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [HorizonIntegrand.integral_add (D.W.W i) (hcoord i) hT (Z i)
      ((Z' i).smul (-1)), HorizonIntegrand.integral_smul (D.W.W i) (hcoord i) hT (-1) (Z' i)]
      with ω e1 e2
    rw [e1, e2]
    ring
  filter_upwards [hrep, hrep', hz, MarkedHorizonIntegrand.integral_add D.N hℱN hT U
    (U'.smul (-1)), MarkedHorizonIntegrand.integral_smul D.N hℱN hT (-1) U'] with ω e1 e2 e3 e4 e5
  simp only [e1, e2, jointIntegral, vectorIntegral, e3, e4, e5, Finset.sum_sub_distrib]
  ring

/-- **Stability of the Brownian integrands.** Two represented variables at distance `ε` in `L²`
have Brownian integrands after `p` at distance at most `ε`. -/
theorem lintegral_brownianIntegrand_sub_sq_le (𝒲 : CrossWitness D ℱ) (hp : 0 ≤ p) (hpT : p < T)
    (hY₀ : AEStronglyMeasurable[ℱ p] Y₀ P) (hY₀2 : MemLp Y₀ 2 P)
    (hrep : X =ᵐ[P] fun ω => Y₀ ω + jointIntegral hcoord hℱN Z U ω)
    (hY₀' : AEStronglyMeasurable[ℱ p] Y₀' P) (hY₀2' : MemLp Y₀' 2 P)
    (hrep' : X' =ᵐ[P] fun ω => Y₀' ω + jointIntegral hcoord hℱN Z' U' ω) (j : Fin d) :
    ∫⁻ ω, ∫⁻ s in Set.Ioc p T, ‖(Z j).toFun ω s - (Z' j).toFun ω s‖ₑ ^ 2 ∂volume ∂P
      ≤ ∫⁻ ω, ‖X ω - X' ω‖ₑ ^ 2 ∂P := by
  refine le_trans (le_of_eq ?_) (lintegral_brownianIntegrand_sq_le hcoord hℱN 𝒲 hp hpT
    (hY₀.sub hY₀') (hY₀2.sub hY₀2')
    (sub_ae_eq_add_jointIntegral hcoord hℱN (hp.trans_lt hpT) hrep hrep') j)
  refine lintegral_congr fun ω => lintegral_congr fun s => ?_
  simp only [HorizonIntegrand.add, HorizonIntegrand.smul, neg_one_mul, ← sub_eq_add_neg]

/-- **Stability of the jump integrand.** Two represented variables at distance `ε` in `L²` have
jump integrands after `p` at distance at most `ε`. -/
theorem lintegral_jumpIntegrand_sub_sq_le (𝒲 : CrossWitness D ℱ) (hp : 0 ≤ p) (hpT : p < T)
    (hY₀ : AEStronglyMeasurable[ℱ p] Y₀ P) (hY₀2 : MemLp Y₀ 2 P)
    (hrep : X =ᵐ[P] fun ω => Y₀ ω + jointIntegral hcoord hℱN Z U ω)
    (hY₀' : AEStronglyMeasurable[ℱ p] Y₀' P) (hY₀2' : MemLp Y₀' 2 P)
    (hrep' : X' =ᵐ[P] fun ω => Y₀' ω + jointIntegral hcoord hℱN Z' U' ω) :
    ∫⁻ ω, ∫⁻ s in Set.Ioc p T, ∫⁻ e, ‖U.toFun ω s e - U'.toFun ω s e‖ₑ ^ 2 ∂ν ∂volume ∂P
      ≤ ∫⁻ ω, ‖X ω - X' ω‖ₑ ^ 2 ∂P := by
  refine le_trans (le_of_eq ?_) (lintegral_jumpIntegrand_sq_le hcoord hℱN 𝒲 hp hpT
    (hY₀.sub hY₀') (hY₀2.sub hY₀2')
    (sub_ae_eq_add_jointIntegral hcoord hℱN (hp.trans_lt hpT) hrep hrep'))
  refine lintegral_congr fun ω => lintegral_congr fun s => lintegral_congr fun e => ?_
  simp only [MarkedHorizonIntegrand.add, MarkedHorizonIntegrand.smul, neg_one_mul,
    ← sub_eq_add_neg]

end Two

end LevyStochCalc.Driver.LevyDriver
