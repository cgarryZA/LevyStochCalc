/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.BSDEJ.HilbertCellPythagoras
import LevyStochCalc.Driver.WindowIntegral

/-!
# The residual of a square-integrable variable on a cell

Let `X = Y₀ + ∫_0^T Z dW + ∫_0^T ∫_E U dÑ` be square integrable and measurable at time `q`, and
let `G`, `H` be admissible integrands supported in the cell `(p, q]`. Then

`𝔼 (X − 𝔼[X | ℱ_p] − ∫ G dW − ∫∫ H dÑ)²
  = ∑_i 𝔼 ∫_p^q |Z^i_s − G^i_s|² ds + 𝔼 ∫_p^q ‖U_s − H_s‖²_{L²(ν)} ds`.

The representation of `X` may start and end anywhere outside the cell: the part before `p` is
`𝔼[X | ℱ_p]` and the part after `q` vanishes.

## Main statements

* `ae_eq_zero_of_integral_mul_self_eq_zero` — a variable orthogonal to itself vanishes.
* `lintegral_cell_residual_sq_eq` — the identity.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace LevyStochCalc.BSDEJ.HilbertCell

open Brownian.Ito Poisson Poisson.Compensated Driver Driver.LevyDriver

universe u v w

/-- A square-integrable variable orthogonal to itself vanishes. -/
theorem ae_eq_zero_of_integral_mul_self_eq_zero {α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} {f : α → ℝ} (hf : MemLp f 2 μ) (h : ∫ x, f x * f x ∂μ = 0) : f =ᵐ[μ] 0 := by
  have h1 := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg (f x))
    (hf.integrable_mul hf)).mp h
  exact h1.mono fun x hx => mul_self_eq_zero.mp hx

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}
  {T p q : ℝ} {D : LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ mΩ}
  (hcoord : ∀ k : Fin d, Brownian.IsBrownianFiltration (D.W.W k) ℱ)
  (hℱN : IsPoissonFiltration D.N ℱ)
  {Z G : ∀ _ : Fin d, HorizonIntegrand P ℱ T} {U H : MarkedHorizonIntegrand P ν ℱ T}
  {X Y₀ : Ω → ℝ}

/-- A function cut to `(p, q]` and integrated over `[0, T]`. -/
private theorem setLIntegral_cut (hp : 0 ≤ p) (hq : q ≤ T) {f g : ℝ → ℝ≥0∞}
    (h1 : ∀ s ∈ Set.Ioc p q, g s = f s) (h0 : ∀ s ∉ Set.Ioc p q, g s = 0) :
    ∫⁻ s in Set.Icc 0 T, g s = ∫⁻ s in Set.Icc p q, f s := by
  have hg : g = (Set.Ioc p q).indicator f := by
    funext s
    by_cases hs : s ∈ Set.Ioc p q
    · rw [Set.indicator_of_mem hs, h1 s hs]
    · rw [Set.indicator_of_notMem hs, h0 s hs]
  rw [hg, lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc hp hq)),
    setLIntegral_congr Ioc_ae_eq_Icc]

/-- **The residual of a square-integrable variable on a cell**: for
`X = Y₀ + ∫_0^T Z dW + ∫_0^T ∫_E U dÑ` measurable at time `q` and `G`, `H` supported in `(p, q]`,
the second moment of `X − 𝔼[X | ℱ_p] − ∫ G dW − ∫∫ H dÑ` is the energy on the cell of
`(Z − G, U − H)`. -/
theorem lintegral_cell_residual_sq_eq (𝒲 : CrossWitness D ℱ) (hT : 0 < T) (hp : 0 ≤ p)
    (hpq : p ≤ q) (hq : q ≤ T) (hX : AEStronglyMeasurable[ℱ q] X P)
    (hY₀ : AEStronglyMeasurable[ℱ p] Y₀ P) (hY₀2 : MemLp Y₀ 2 P)
    (hrep : X =ᵐ[P] fun ω => Y₀ ω + jointIntegral hcoord hℱN Z U ω)
    (hG : ∀ i ω, ∀ s ∉ Set.Ioc p q, (G i).toFun ω s = 0)
    (hH : ∀ ω, ∀ s ∉ Set.Ioc p q, ∀ e, H.toFun ω s e = 0) :
    ∫⁻ ω, ‖X ω - (P[X | ℱ p]) ω - jointIntegral hcoord hℱN G H ω‖ₑ ^ 2 ∂P
      = ∑ i, ∫⁻ ω, ∫⁻ s in Set.Icc p q, ‖(Z i).toFun ω s - (G i).toFun ω s‖ₑ ^ 2 ∂volume ∂P
        + ∫⁻ ω, ∫⁻ s in Set.Icc p q, ∫⁻ e, ‖U.toFun ω s e - H.toFun ω s e‖ₑ ^ 2
            ∂ν ∂volume ∂P := by
  have hX2 : MemLp X 2 P := (hY₀2.add (memLp_jointIntegral hcoord hℱN Z U)).ae_eq hrep.symm
  have hc2 : MemLp (P[X | ℱ p]) 2 P := hX2.condExp one_le_two
  have hcm : AEStronglyMeasurable[ℱ p] (P[X | ℱ p]) P :=
    stronglyMeasurable_condExp.aestronglyMeasurable
  have hind0 : ∀ {x y s : ℝ} (ω : Ω), s ∉ Set.Ioc x y → indIoc Ω x y ω s = 0 := fun ω hs =>
    Set.indicator_of_notMem hs _
  -- the part before `p`, the part on the cell and the part after `q`
  set A : Ω → ℝ := fun ω => Y₀ ω + jointIntegral hcoord hℱN (fun i => (Z i).cut 0 p) (U.cut 0 p) ω
    - (P[X | ℱ p]) ω with hA
  set M := jointIntegral hcoord hℱN G H with hM
  set S := jointIntegral hcoord hℱN (fun i => ((Z i).cut p q).add ((G i).smul (-1)))
    ((U.cut p q).add (H.smul (-1))) with hS
  set B := jointIntegral hcoord hℱN (fun i => (Z i).cut q T) (U.cut q T) with hB
  have hAm : AEStronglyMeasurable[ℱ p] A P := by
    refine (hY₀.add (aestronglyMeasurable_jointIntegral_of_vanishing hcoord hℱN hp
      (hpq.trans hq) hT (fun i ω s hs => ?_) fun ω s e hs => ?_)).sub hcm
    · exact (congrArg (· * _) (hind0 ω fun h => absurd h.2 (not_le.mpr hs))).trans (zero_mul _)
    · exact (congrArg (· * _) (hind0 ω fun h => absurd h.2 (not_le.mpr hs))).trans (zero_mul _)
  have hA2 : MemLp A 2 P := (hY₀2.add (memLp_jointIntegral hcoord hℱN _ _)).sub hc2
  have hM2 : MemLp M 2 P := memLp_jointIntegral hcoord hℱN _ _
  have hS2 : MemLp S 2 P := memLp_jointIntegral hcoord hℱN _ _
  have hB2 : MemLp B 2 P := memLp_jointIntegral hcoord hℱN _ _
  have hSZ : ∀ i ω, ∀ s ∉ Set.Ioc p q,
      (((Z i).cut p q).add ((G i).smul (-1))).toFun ω s = 0 := fun i ω s hs => by
    change indIoc Ω p q ω s * (Z i).toFun ω s + -1 * (G i).toFun ω s = 0
    rw [hind0 ω hs, hG i ω s hs, zero_mul, mul_zero, add_zero]
  have hSU : ∀ ω, ∀ s ∉ Set.Ioc p q, ∀ e,
      ((U.cut p q).add (H.smul (-1))).toFun ω s e = 0 := fun ω s hs e => by
    change indIoc Ω p q ω s * U.toFun ω s e + -1 * H.toFun ω s e = 0
    rw [hind0 ω hs, hH ω s hs e, zero_mul, mul_zero, add_zero]
  have hdec : ∀ᵐ ω ∂P, X ω - (P[X | ℱ p]) ω - M ω = A ω + S ω + B ω := by
    have h1 := sub_ae_eq_add_jointIntegral hcoord hℱN hT
      (X := jointIntegral hcoord hℱN (fun i => (Z i).cut p q) (U.cut p q)) (X' := M)
      (Y₀ := fun _ => 0) (Y₀' := fun _ => 0) (ae_of_all _ fun ω => (zero_add _).symm)
      (ae_of_all _ fun ω => (zero_add _).symm)
    filter_upwards [hrep, h1, jointIntegral_ae_eq_cut hcoord hℱN hT (Z := Z) (U := U) hpq]
      with ω e1 e2 e3
    simp only [sub_zero, zero_add] at e2
    rw [e1, e3, hA, hS, ← e2]
    ring
  -- the part after `q` vanishes
  have hB0 : B =ᵐ[P] 0 := by
    have hBm : AEStronglyMeasurable[ℱ q] B P := by
      have hMm : AEStronglyMeasurable[ℱ q] M P :=
        aestronglyMeasurable_jointIntegral_of_vanishing hcoord hℱN (hp.trans hpq) hq hT
          (fun i ω s hs => hG i ω s fun h => absurd h.2 (not_le.mpr hs))
          fun ω s e hs => hH ω s (fun h => absurd h.2 (not_le.mpr hs)) e
      have hSm : AEStronglyMeasurable[ℱ q] S P :=
        aestronglyMeasurable_jointIntegral_of_vanishing hcoord hℱN (hp.trans hpq) hq hT
          (fun i ω s hs => hSZ i ω s fun h => absurd h.2 (not_le.mpr hs))
          fun ω s e hs => hSU ω s (fun h => absurd h.2 (not_le.mpr hs)) e
      refine ((((hX.sub (hcm.mono (ℱ.mono hpq))).sub hMm).sub
        (hAm.mono (ℱ.mono hpq))).sub hSm).congr ?_
      filter_upwards [hdec] with ω hω
      simp only [Pi.sub_apply]
      rw [hω]
      ring
    refine ae_eq_zero_of_integral_mul_self_eq_zero hB2
      (integral_mul_jointIntegral_eq_zero_of_past hcoord hℱN (hp.trans hpq) hq hT
        (fun i ω s hs => ?_) (fun ω s e hs => ?_) hBm hB2)
    · exact (congrArg (· * _) (hind0 ω fun h => absurd h.1 (not_lt.mpr hs))).trans (zero_mul _)
    · exact (congrArg (· * _) (hind0 ω fun h => absurd h.1 (not_lt.mpr hs))).trans (zero_mul _)
  -- the part before `p` is the conditional mean
  have hA0 : A =ᵐ[P] 0 := by
    refine ae_eq_zero_of_integral_mul_self_eq_zero hA2 ?_
    have h1 : ∫ ω, A ω * M ω ∂P = 0 :=
      integral_mul_jointIntegral_eq_zero_of_past hcoord hℱN hp (hpq.trans hq) hT
        (fun i ω s hs => hG i ω s fun h => absurd h.1 (not_lt.mpr hs))
        (fun ω s e hs => hH ω s (fun h => absurd h.1 (not_lt.mpr hs)) e) hAm hA2
    have h2 : ∫ ω, A ω * S ω ∂P = 0 :=
      integral_mul_jointIntegral_eq_zero_of_past hcoord hℱN hp (hpq.trans hq) hT
        (fun i ω s hs => hSZ i ω s fun h => absurd h.1 (not_lt.mpr hs))
        (fun ω s e hs => hSU ω s (fun h => absurd h.1 (not_lt.mpr hs)) e) hAm hA2
    have h3 : ∫ ω, A ω * X ω ∂P = ∫ ω, A ω * (P[X | ℱ p]) ω ∂P := by
      have h := integral_inner_condExp (ℱ.le p) hAm hA2 hX2
      simp only [Real.inner_apply] at h
      exact h
    have i1 : Integrable (fun ω => A ω * X ω) P := hA2.integrable_mul hX2
    have i2 : Integrable (fun ω => A ω * (P[X | ℱ p]) ω) P := hA2.integrable_mul hc2
    have i3 : Integrable (fun ω => A ω * M ω) P := hA2.integrable_mul hM2
    have i4 : Integrable (fun ω => A ω * S ω) P := hA2.integrable_mul hS2
    calc ∫ ω, A ω * A ω ∂P
        = ∫ ω, (A ω * X ω - A ω * (P[X | ℱ p]) ω - A ω * M ω - A ω * S ω) ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [hdec, hB0] with ω e1 e2
          rw [e2, Pi.zero_apply, add_zero] at e1
          rw [← mul_sub, ← mul_sub, ← mul_sub, e1, add_sub_cancel_right]
      _ = 0 := by
          rw [integral_sub (f := fun ω => A ω * X ω - A ω * (P[X | ℱ p]) ω - A ω * M ω)
              ((i1.sub i2).sub i3) i4,
            integral_sub (f := fun ω => A ω * X ω - A ω * (P[X | ℱ p]) ω) (i1.sub i2) i3,
            integral_sub i1 i2, h1, h2, h3]
          ring
  have hR : ∀ᵐ ω ∂P, X ω - (P[X | ℱ p]) ω - M ω = S ω := by
    filter_upwards [hdec, hA0, hB0] with ω e1 e2 e3
    rw [e1, e2, e3, Pi.zero_apply, zero_add, add_zero]
  have hind1 : ∀ {s : ℝ} (ω : Ω), s ∈ Set.Ioc p q → indIoc Ω p q ω s = 1 := fun ω hs =>
    Set.indicator_of_mem hs _
  rw [lintegral_congr_ae (hR.mono fun ω hω => by rw [hω]), hS,
    lintegral_sq_jointIntegral hcoord hℱN 𝒲 hT]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => lintegral_congr fun ω =>
      setLIntegral_cut hp hq (fun s hs => ?_) fun s hs => ?_
    · change ‖indIoc Ω p q ω s * (Z i).toFun ω s + -1 * (G i).toFun ω s‖ₑ ^ 2 = _
      rw [hind1 ω hs, one_mul, neg_one_mul, ← sub_eq_add_neg]
    · rw [hSZ i ω s hs]
      simp
  · refine lintegral_congr fun ω => setLIntegral_cut hp hq (fun s hs => ?_) fun s hs => ?_
    · refine lintegral_congr fun e => ?_
      change ‖indIoc Ω p q ω s * U.toFun ω s e + -1 * H.toFun ω s e‖ₑ ^ 2 = _
      rw [hind1 ω hs, one_mul, neg_one_mul, ← sub_eq_add_neg]
    · simp [hSU ω s hs]

end LevyStochCalc.BSDEJ.HilbertCell
