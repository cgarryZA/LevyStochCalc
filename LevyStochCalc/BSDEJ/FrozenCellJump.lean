/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.BSDEJ.FrozenCell
import LevyStochCalc.BSDEJ.HilbertCellConstant

/-!
# The jump integrand on a cell with frozen coefficients, compared with a base point

On a cell `(p, q]` let

`L = ℓ + ∑_i (W^i_q − W^i_p) σ_i + ∫_p^q ∫_E a(e) Ñ(ds, de)`

in `ℝⁿ`, with `ℓ` measurable at time `p` and `σ_1, …, σ_d`, `a` deterministic. Let `F : ℝⁿ → ℝ` be
`K`-Lipschitz and let `F(L) = Y₀ + ∫_0^T Z dW + ∫_0^T ∫_E U dÑ`. For every square-integrable
`L²(ν)`-valued `u` measurable at time `p`,

`𝔼 ∫_p^q ‖U_s − u‖² ds ≤ (q − p) 𝔼‖(F(L + a) − F(L)) − u‖²`.

If `ν` is finite and `u = F(ξ + a) − F(ξ)` for a random vector `ξ` measurable at time `p`, the
right side is at most `(q − p) (2K)² ν(E) 𝔼‖L − ξ‖²`.

## Main statements

* `lintegral_cell_jumpIntegrand_sub_sq_le` — the bound for a general `u`.
* `lintegral_cell_jumpIntegrand_sub_addOnePointClass_sq_le` — the bound for a base point.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal
open LevyStochCalc.Probability (stronglyMeasurable_l2Class)

namespace LevyStochCalc.BSDEJ.HilbertCell

open Brownian.Ito Poisson Poisson.Compensated Driver Driver.LevyDriver

universe u v w

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  [MeasurableSpace.CountablyGenerated E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} {d n : ℕ}
  {T p q : ℝ} {a : E → EuclideanSpace ℝ (Fin n)} {ℱ : Filtration ℝ mΩ}
  {ℓ L ξ : Ω → EuclideanSpace ℝ (Fin n)} {Y₀ : Ω → ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
  {K : ℝ≥0}

omit [IsProbabilityMeasure P] in
/-- The class of the add-one-point difference is strongly measurable in the base point. -/
theorem stronglyMeasurable_addOnePointClass_base [SigmaFinite ν] (hF : Continuous F)
    (ham : Measurable a) :
    StronglyMeasurable fun x : EuclideanSpace ℝ (Fin n) => addOnePointClass ν F a x :=
  stronglyMeasurable_l2Class (w := fun (x : EuclideanSpace ℝ (Fin n)) e => F (x + a e) - F x)
    ((hF.measurable.comp (measurable_fst.add (ham.comp measurable_snd))).sub
      (hF.measurable.comp measurable_fst))

/-- The class of the add-one-point difference at a random base point is square integrable. -/
theorem memLp_addOnePointClass [SigmaFinite ν] (hF : LipschitzWith K F) (ham : Measurable a)
    (ha : MemLp a 2 ν) (hL : AEStronglyMeasurable L P) :
    MemLp (fun ω => addOnePointClass ν F a (L ω)) 2 P := by
  have hm : AEStronglyMeasurable (fun ω => addOnePointClass ν F a (L ω)) P :=
    ⟨fun ω => addOnePointClass ν F a (hL.mk L ω),
      (stronglyMeasurable_addOnePointClass_base hF.continuous ham).comp_measurable
        hL.stronglyMeasurable_mk.measurable, hL.ae_eq_mk.mono fun ω hω => congrArg _ hω⟩
  refine memLp_two_of_lintegral_enorm_sq_lt_top hm ?_
  refine (lintegral_mono fun ω => enorm_addOnePointClass_sq_le hF a (L ω)).trans_lt ?_
  rw [lintegral_const, ← eLpNorm_two_sq_eq_lintegral]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
    (ENNReal.pow_lt_top ha.2)) (measure_lt_top _ _)

variable [SigmaFinite ν] {D : LevyDriver.{u, v, w} P d ν}
  (hcoord : ∀ k : Fin d, Brownian.IsBrownianFiltration (D.W.W k) ℱ)
  (hℱN : IsPoissonFiltration D.N ℱ)
  {Z : ∀ _ : Fin d, HorizonIntegrand P ℱ T} {U : MarkedHorizonIntegrand P ν ℱ T}
  {J : Fin n → MarkedHorizonIntegrand P ν ℱ T} {σ : Fin d → EuclideanSpace ℝ (Fin n)}

/-- **The jump integrand on a cell with frozen coefficients**: for
`L = ℓ + ∑_i (W^i_q − W^i_p) σ_i + ∫_p^q ∫_E a dÑ` and `u` square integrable with values in `L²(ν)`
and measurable at time `p`, `𝔼 ∫_p^q ‖U_s − u‖² ds ≤ (q − p) 𝔼‖(F(L + a) − F(L)) − u‖²`. -/
theorem lintegral_cell_jumpIntegrand_sub_sq_le (𝒲 : CrossWitness D ℱ) (hp : 0 ≤ p)
    (hpq : p < q) (hq : q ≤ T) (ham : Measurable a) (ha : MemLp a 2 ν)
    (hJ : ∀ i ω s e, (J i).toFun ω s e = (Set.Ioc p q).indicator (fun _ => a e i) s)
    (hℓ : AEStronglyMeasurable[ℱ p] ℓ P) (hℓ2 : MemLp ℓ 2 P)
    (hL : ∀ i, (fun ω => L ω i) =ᵐ[P] fun ω =>
      (ℓ ω + ∑ i, ((D.W.W i).W q ω - (D.W.W i).W p ω) • σ i) i + (J i).integral D.N hℱN ω)
    (hF : LipschitzWith K F) (hY₀ : AEStronglyMeasurable[ℱ p] Y₀ P) (hY₀2 : MemLp Y₀ 2 P)
    (hrep : (fun ω => F (L ω)) =ᵐ[P] fun ω => Y₀ ω + jointIntegral hcoord hℱN Z U ω)
    {u : Ω → Lp ℝ 2 ν} (hu : AEStronglyMeasurable[ℱ p] u P) (hu2 : MemLp u 2 P) :
    ∫⁻ ω, ∫⁻ s in Set.Icc p q, ‖U.fibre ω s - u ω‖ₑ ^ 2 ∂volume ∂P
      ≤ ENNReal.ofReal (q - p) * ∫⁻ ω, ‖addOnePointClass ν F a (L ω) - u ω‖ₑ ^ 2 ∂P := by
  have hℓS2 := hℓ2.add (memLp_sum_increment_smul D hp hpq σ)
  have hLm : AEStronglyMeasurable L P := (memLp_of_eq_add_compensatedIntegral hℱN hℓS2 hL).1
  set k : ℝ × E → EuclideanSpace ℝ (Fin n) := fun z =>
    (Set.Ioc p q).indicator (fun _ => a z.2) z.1
  have hJk : ∀ i ω s e, (J i).toFun ω s e = k (s, e) i := fun i ω s e => by
    rw [hJ i ω s e]
    by_cases hs : s ∈ Set.Ioc p q <;> simp [k, hs]
  refine lintegral_cell_sub_sq_le_of_condExp_tail (T := T) U.stronglyMeasurable_fibre
    U.progressivelyMeasurable_fibre U.lintegral_fibre_sq_lt_top hp hpq hq
    (memLp_addOnePointClass hF ham ha hLm) hu hu2 fun r hr hrq => ?_
  exact condExp_cell_ae_eq_addOnePointClass hcoord hℱN 𝒲 hJk (hp.trans hr) hrq hq
    (fun s hs e => Set.indicator_of_mem (Set.Ioc_subset_Ioc_left hr hs) _)
    ((hℓ.mono ((ℱ.mono hr).trans (𝒲.poisson_le r))).add
      (stronglyMeasurable_sum_increment_smul 𝒲 σ r p q).aestronglyMeasurable)
    hℓS2 hL hF (hY₀.mono (ℱ.mono hr)) hY₀2 hrep

/-- **The jump integrand compared with a base point**: for a finite intensity `ν` and `ξ` measurable
at time `p`, `𝔼 ∫_p^q ‖U_s − (F(ξ + a) − F(ξ))‖² ds ≤ (q − p) (2K)² ν(E) 𝔼‖L − ξ‖²`. -/
theorem lintegral_cell_jumpIntegrand_sub_addOnePointClass_sq_le (𝒲 : CrossWitness D ℱ)
    (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ T) (ham : Measurable a) (ha : MemLp a 2 ν)
    (hJ : ∀ i ω s e, (J i).toFun ω s e = (Set.Ioc p q).indicator (fun _ => a e i) s)
    (hℓ : AEStronglyMeasurable[ℱ p] ℓ P) (hℓ2 : MemLp ℓ 2 P)
    (hL : ∀ i, (fun ω => L ω i) =ᵐ[P] fun ω =>
      (ℓ ω + ∑ i, ((D.W.W i).W q ω - (D.W.W i).W p ω) • σ i) i + (J i).integral D.N hℱN ω)
    (hF : LipschitzWith K F) (hY₀ : AEStronglyMeasurable[ℱ p] Y₀ P) (hY₀2 : MemLp Y₀ 2 P)
    (hrep : (fun ω => F (L ω)) =ᵐ[P] fun ω => Y₀ ω + jointIntegral hcoord hℱN Z U ω)
    (hξ : AEStronglyMeasurable[ℱ p] ξ P) :
    ∫⁻ ω, ∫⁻ s in Set.Icc p q, ‖U.fibre ω s - addOnePointClass ν F a (ξ ω)‖ₑ ^ 2 ∂volume ∂P
      ≤ ENNReal.ofReal (q - p)
        * ((2 * K) ^ 2 * ν Set.univ * ∫⁻ ω, ‖L ω - ξ ω‖ₑ ^ 2 ∂P) := by
  have hum : AEStronglyMeasurable[ℱ p] (fun ω => addOnePointClass ν F a (ξ ω)) P :=
    ⟨fun ω => addOnePointClass ν F a (hξ.mk ξ ω),
      (stronglyMeasurable_addOnePointClass_base hF.continuous ham).comp_measurable
        hξ.stronglyMeasurable_mk.measurable, hξ.ae_eq_mk.mono fun ω hω => congrArg _ hω⟩
  refine (lintegral_cell_jumpIntegrand_sub_sq_le hcoord hℱN 𝒲 hp hpq hq ham ha hJ hℓ hℓ2 hL hF hY₀
    hY₀2 hrep hum (memLp_addOnePointClass hF ham ha (hξ.mono (ℱ.le p)))).trans ?_
  refine mul_le_mul_right ?_ _
  have hLm : AEStronglyMeasurable L P := (memLp_of_eq_add_compensatedIntegral hℱN
    (hℓ2.add (memLp_sum_increment_smul D hp hpq σ)) hL).1
  have hem : AEMeasurable (fun ω => ‖L ω - ξ ω‖ₑ ^ 2) P :=
    (hLm.sub (hξ.mono (ℱ.le p))).enorm.pow_const 2
  rw [← lintegral_const_mul'' _ hem]
  refine lintegral_mono fun ω => (enorm_addOnePointClass_sub_sq_le hF ha _ _).trans (le_of_eq ?_)
  rw [mul_pow]
  ring

end LevyStochCalc.BSDEJ.HilbertCell
