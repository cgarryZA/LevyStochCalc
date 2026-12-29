/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.BSDEJ.HilbertCellDifference
import LevyStochCalc.BSDEJ.HilbertCellProjection
import LevyStochCalc.Driver.AddOnePointVector
import LevyStochCalc.Driver.RepresentationStability
import LevyStochCalc.Poisson.IntegrandFibre

/-!
# One-cell identity for the jump integrand of a Lipschitz function of a random vector

Let `L = ℓ + ∫_0^T ∫_E k dÑ` in `ℝⁿ` with a deterministic kernel `k` and `ℓ` measurable at time `p`
of the enlargement carrying the Brownian motion, let `F : ℝⁿ → ℝ` be `K`-Lipschitz, and let
`F(L) = Y₀ + ∫_0^T Z dW + ∫_0^T ∫_E U dÑ`. On a cell `[p, q]`, as an identity in `L²(ν)`,

`𝔼[∫_p^q U_s ds | ℱ_p] = 𝔼[∫_p^q (F(L + k(s, ·)) − F(L)) ds | ℱ_p]`,

and for `k(s, e) = a(e)` on the cell the right side is `(q − p) 𝔼[F(L + a) − F(L) | ℱ_p]`. If `U`
is instead the jump integrand of a variable `X`, the two sides differ in mean square by at most
`(q − p) 𝔼|X − F(L)|²`.

## Main definitions

* `addOnePointClass` — the class in `L²(ν)` of `e ↦ F(x + a(e)) − F(x)`.

## Main statements

* `enorm_addOnePointClass_sub_sq_le` — the dependence of the class on the base point.
* `condExp_cell_ae_eq_addOnePoint_vector` — the identity for a kernel depending on the time.
* `condExp_cell_ae_eq_addOnePointClass` — the identity for a kernel constant on the cell.
* `lintegral_condExp_cell_sub_addOnePointClass_sq_le` — the identity up to an error.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace LevyStochCalc.BSDEJ.HilbertCell

open Brownian.Ito Poisson Poisson.Compensated Driver Driver.LevyDriver
open LevyStochCalc.Probability

universe u v w

section Class

variable {E : Type*} [MeasurableSpace E] {V : Type*} [NormedAddCommGroup V] {F : V → ℝ} {K : ℝ≥0}
  {a : E → V}

/-- The class in `L²(ν)` of the add-one-point difference `e ↦ F(x + a(e)) − F(x)`. -/
noncomputable def addOnePointClass (ν : Measure E) (F : V → ℝ) (a : E → V) (x : V) : Lp ℝ 2 ν :=
  l2Class ν fun e => F (x + a e) - F x

variable {ν : Measure E}

/-- The add-one-point difference is square integrable when the shift is. -/
theorem memLp_addOnePoint_mark (hF : LipschitzWith K F) (ha : MemLp a 2 ν) (x : V) :
    MemLp (fun e => F (x + a e) - F x) 2 ν :=
  (ha.norm.const_mul (K : ℝ)).mono' ((hF.continuous.comp_aestronglyMeasurable
    (aestronglyMeasurable_const.add ha.1)).sub aestronglyMeasurable_const)
    (ae_of_all _ fun e => by
      rw [Real.norm_eq_abs]
      exact abs_comp_add_sub_le_norm hF _ _)

/-- The class of the add-one-point difference is represented by it. -/
theorem coeFn_addOnePointClass (hF : LipschitzWith K F) (ha : MemLp a 2 ν) (x : V) :
    addOnePointClass ν F a x =ᵐ[ν] fun e => F (x + a e) - F x :=
  coeFn_l2Class (memLp_addOnePoint_mark hF ha x)

/-- The squared norm of the class of the add-one-point difference is at most `K² ∫ ‖a‖² dν`. -/
theorem enorm_addOnePointClass_sq_le (hF : LipschitzWith K F) (a : E → V) (x : V) :
    ‖addOnePointClass ν F a x‖ₑ ^ 2 ≤ (K : ℝ≥0∞) ^ 2 * ∫⁻ e, ‖a e‖ₑ ^ 2 ∂ν := by
  refine (enorm_l2Class_sq_le _).trans ?_
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.coe_ne_top)]
  refine lintegral_mono fun e => ?_
  rw [← mul_pow]
  refine pow_le_pow_left' ?_ 2
  have h := hF.edist_le_mul (x + a e) x
  rwa [edist_eq_enorm_sub, edist_eq_enorm_sub, add_sub_cancel_left] at h

/-- The class of the add-one-point difference is Lipschitz in the base point:
`‖(F(x + a) − F(x)) − (F(y + a) − F(y))‖² ≤ (2 K ‖x − y‖)² ν(E)`. -/
theorem enorm_addOnePointClass_sub_sq_le (hF : LipschitzWith K F) (ha : MemLp a 2 ν) (x y : V) :
    ‖addOnePointClass ν F a x - addOnePointClass ν F a y‖ₑ ^ 2
      ≤ (2 * K * ‖x - y‖ₑ) ^ 2 * ν Set.univ := by
  rw [addOnePointClass, addOnePointClass, l2Class_sub (memLp_addOnePoint_mark hF ha x)
    (memLp_addOnePoint_mark hF ha y)]
  refine (enorm_l2Class_sq_le _).trans ?_
  rw [← lintegral_const]
  refine lintegral_mono fun e => pow_le_pow_left' ?_ 2
  have h1 := hF.edist_le_mul (x + a e) (y + a e)
  have h2 := hF.edist_le_mul x y
  rw [edist_add_right, edist_eq_enorm_sub, edist_eq_enorm_sub] at h1
  rw [edist_eq_enorm_sub, edist_eq_enorm_sub] at h2
  rw [show F (x + a e) - F x - (F (y + a e) - F y) = (F (x + a e) - F (y + a e)) - (F x - F y) by
    ring, mul_assoc, two_mul]
  exact enorm_sub_le.trans (add_le_add h1 h2)

end Class

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  [MeasurableSpace.CountablyGenerated E] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E}
  [SigmaFinite ν] {d n : ℕ} {D : LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ mΩ} {T : ℝ}

/-- The class of the add-one-point difference at a measurable base point, for a jointly measurable
kernel, is jointly strongly measurable in the sample point and the time. -/
theorem stronglyMeasurable_addOnePointClass {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : Continuous F)
    {L : Ω → EuclideanSpace ℝ (Fin n)} (hL : Measurable L) {k : ℝ × E → EuclideanSpace ℝ (Fin n)}
    (hk : Measurable k) :
    StronglyMeasurable (Function.uncurry fun ω s =>
      addOnePointClass ν F (fun e => k (s, e)) (L ω)) := by
  refine stronglyMeasurable_l2Class
    (w := fun (q : Ω × ℝ) e => F (L q.1 + k (q.2, e)) - F (L q.1)) ?_
  have hLp : Measurable fun p : (Ω × ℝ) × E => L p.1.1 :=
    hL.comp (measurable_fst.comp measurable_fst)
  have hkp : Measurable fun p : (Ω × ℝ) × E => k (p.1.2, p.2) :=
    hk.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact (hF.measurable.comp (hLp.add hkp)).sub (hF.measurable.comp hLp)

/-- **The one-cell identity for the jump integrand of `F(L)`**: for `0 ≤ p < q ≤ T`, as elements
of `L²(ν)`, `𝔼[∫_p^q U_s ds | ℱ_p] = 𝔼[∫_p^q (F(L + k(s, ·)) − F(L)) ds | ℱ_p]`. -/
theorem condExp_cell_ae_eq_addOnePoint_vector
    (hcoord : ∀ k : Fin d, Brownian.IsBrownianFiltration (D.W.W k) ℱ)
    (hℱN : IsPoissonFiltration D.N ℱ) (𝒲 : CrossWitness D ℱ)
    {J : Fin n → MarkedHorizonIntegrand P ν ℱ T} {U : MarkedHorizonIntegrand P ν ℱ T}
    {Z : ∀ _ : Fin d, HorizonIntegrand P ℱ T} {k : ℝ × E → EuclideanSpace ℝ (Fin n)}
    (hJ : ∀ i ω s e, (J i).toFun ω s e = k (s, e) i) {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q)
    (hq : q ≤ T) {ℓ L : Ω → EuclideanSpace ℝ (Fin n)} {Y₀ : Ω → ℝ}
    (hℓ : AEStronglyMeasurable[𝒲.poissonLarger p] ℓ P) (hℓ2 : MemLp ℓ 2 P)
    (hL : ∀ i, (fun ω => L ω i) =ᵐ[P] fun ω => ℓ ω i + (J i).integral D.N hℱN ω)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F)
    (hY₀ : AEStronglyMeasurable[ℱ p] Y₀ P) (hY₀2 : MemLp Y₀ 2 P)
    (hrep : (fun ω => F (L ω)) =ᵐ[P] fun ω => Y₀ ω + jointIntegral hcoord hℱN Z U ω) :
    P[fun ω => ∫ s in Set.Icc p q, U.fibre ω s | ℱ p]
      =ᵐ[P] P[fun ω => ∫ s in Set.Icc p q,
        addOnePointClass ν F (fun e => k (s, e)) (L ω) | ℱ p] := by
  have hT : 0 < T := hp.trans_lt (hpq.trans_le hq)
  have hsub : Set.Icc p q ⊆ Set.Icc 0 T := Set.Icc_subset_Icc hp hq
  have hL2 : MemLp L 2 P := memLp_of_eq_add_compensatedIntegral hℱN hℓ2 hL
  have hkm : Measurable k := measurable_vectorKernel hJ
  set L' : Ω → EuclideanSpace ℝ (Fin n) := hL2.1.mk L
  have hL'm : Measurable L' := hL2.1.stronglyMeasurable_mk.measurable
  set Ψ : Ω → ℝ → Lp ℝ 2 ν := fun ω s => addOnePointClass ν F (fun e => k (s, e)) (L' ω)
  have hΨm : StronglyMeasurable (Function.uncurry Ψ) :=
    stronglyMeasurable_addOnePointClass hF.continuous hL'm hkm
  have hΨL : (fun ω => ∫ s in Set.Icc p q, addOnePointClass ν F (fun e => k (s, e)) (L ω))
      =ᵐ[P] fun ω => ∫ s in Set.Icc p q, Ψ ω s := by
    filter_upwards [hL2.1.ae_eq_mk] with ω hω
    simp only [Ψ, L', ← hω]
  refine EventuallyEq.trans ?_ (condExp_congr_ae hΨL).symm
  -- the restriction of the reference intensity to the cell
  have hμ := referenceIntensity_restrict_Ioc_prod (ν := ν) hp q Set.univ
  rw [Measure.restrict_univ] at hμ
  have hk2 : MemLp k 2 ((volume.restrict (Set.Ioc p q)).prod ν) := by
    rw [← hμ]
    exact (memLp_vectorKernel hJ).restrict _
  have hkq : ∫⁻ s in Set.Icc p q, ∫⁻ e, ‖k (s, e)‖ₑ ^ 2 ∂ν < ⊤ := by
    have h := lintegral_prod (μ := volume.restrict (Set.Ioc p q)) (ν := ν)
      (fun z => ‖k z‖ₑ ^ 2) (hkm.enorm.pow_const 2).aemeasurable
    rw [setLIntegral_congr Ioc_ae_eq_Icc.symm, ← h, ← eLpNorm_two_sq_eq_lintegral]
    exact ENNReal.pow_lt_top hk2.2
  have hΨq : ∫⁻ ω, ∫⁻ s in Set.Icc p q, ‖Ψ ω s‖ₑ ^ 2 ∂volume ∂P < ⊤ := by
    refine (lintegral_mono (g := fun _ => (K : ℝ≥0∞) ^ 2
      * ∫⁻ s in Set.Icc p q, ∫⁻ e, ‖k (s, e)‖ₑ ^ 2 ∂ν) fun ω => ?_).trans_lt ?_
    · rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.coe_ne_top)]
      exact lintegral_mono fun s => enorm_addOnePointClass_sq_le hF _ _
    · rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hkq
  have hksec : ∀ᵐ s ∂(volume.restrict (Set.Icc p q)), MemLp (fun e => k (s, e)) 2 ν := by
    filter_upwards [ae_lt_top ((hkm.enorm.pow_const 2).lintegral_prod_right') hkq.ne] with s hs
    exact memLp_two_of_lintegral_enorm_sq_lt_top
      (hkm.comp measurable_prodMk_left).aestronglyMeasurable hs
  refine condExp_cell_ae_eq_of_setIntegral_indicator_eq U.stronglyMeasurable_fibre hΨm
    ((lintegral_mono fun _ => lintegral_mono_set hsub).trans_lt U.lintegral_fibre_sq_lt_top)
    hΨq fun A hA B hB hνB => ?_
  haveI : IsFiniteMeasure (ν.restrict B) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  set C : Set (ℝ × E) := Set.Ioc p q ×ˢ B with hC
  have hCT : C ⊆ Set.Ioc p T ×ˢ Set.univ :=
    Set.prod_mono (Set.Ioc_subset_Ioc_right hq) (Set.subset_univ B)
  have hC0 : C ⊆ Set.Icc (0 : ℝ) T ×ˢ Set.univ := hCT.trans
    (Set.prod_mono ((Set.Ioc_subset_Ioc_left hp).trans Set.Ioc_subset_Icc_self) le_rfl)
  have hμC : (referenceIntensity ν).restrict C
      = (volume.restrict (Set.Ioc p q)).prod (ν.restrict B) :=
    referenceIntensity_restrict_Ioc_prod hp q B
  haveI : IsFiniteMeasure ((referenceIntensity ν).restrict C) := by rw [hμC]; infer_instance
  have hCfin : referenceIntensity ν C ≠ ⊤ := by
    rw [← Measure.restrict_apply_univ]
    exact measure_ne_top _ _
  have hGm : Measurable[ℱ p] (A.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hA
  have hGb : ∀ ω, |A.indicator (fun _ => (1 : ℝ)) ω| ≤ 1 := fun ω => by
    by_cases h : ω ∈ A <;> simp [h]
  have hU1 := (memLp_integrand_restrict (P := P) U hC0).integrable one_le_two
  have hΨ1 := (memLp_addOnePoint_vector (P := P) hF hL2.1
    ((memLp_vectorKernel hJ).restrict C)).integrable one_le_two
  have key := integral_mul_jumpIntegrand_eq_vector hcoord hℱN 𝒲 hT hJ hp (hpq.le.trans hq) hℓ hℓ2
    hL hF hY₀ hY₀2 hrep (measurableSet_Ioc.prod hB) hCT hCfin hGm hGb
  have hconv : ∀ {R : Ω × ℝ × E → ℝ}, Integrable R (P.prod ((referenceIntensity ν).restrict C)) →
      ∫ ω in A, ∫ s in Set.Icc p q, ∫ e in B, R (ω, s, e) ∂ν ∂volume ∂P
        = ∫ q, A.indicator (fun _ => (1 : ℝ)) q.1 * R q
            ∂(P.prod ((referenceIntensity ν).restrict C)) := by
    intro R hR
    have hR' : Integrable (fun q : Ω × ℝ × E => A.indicator (fun _ => (1 : ℝ)) q.1 * R q)
        (P.prod ((referenceIntensity ν).restrict C)) := hR.bdd_mul (c := 1)
      ((hGm.mono (ℱ.le p) le_rfl).comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun q : Ω × ℝ × E => hGb q.1)
    rw [integral_prod _ hR', ← integral_indicator (ℱ.le p A hA)]
    refine integral_congr_ae ?_
    filter_upwards [hR.prod_right_ae] with ω hω
    by_cases h : ω ∈ A
    · simp only [Set.indicator_of_mem h, one_mul]
      rw [hμC] at hω ⊢
      rw [integral_prod _ hω, integral_Icc_eq_integral_Ioc]
    · simp only [Set.indicator_of_notMem h, zero_mul, integral_zero]
  have hcongr : ∀ {R R' : Ω → ℝ → E → ℝ},
      (∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc p q)), R ω s =ᵐ[ν] R' ω s) →
      ∫ ω in A, ∫ s in Set.Icc p q, ∫ e in B, R ω s e ∂ν ∂volume ∂P
        = ∫ ω in A, ∫ s in Set.Icc p q, ∫ e in B, R' ω s e ∂ν ∂volume ∂P := by
    intro R R' h
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [h] with ω hω
    refine integral_congr_ae ?_
    filter_upwards [hω] with s hs
    exact integral_congr_ae (ae_restrict_of_ae hs)
  rw [hcongr (R := fun ω s => U.fibre ω s) (R' := U.toFun)
      (by
        filter_upwards [U.ae_fibre_eq] with ω hω
        exact ae_mono (Measure.restrict_mono hsub le_rfl) hω),
    hcongr (R := fun ω s => Ψ ω s) (R' := fun ω s e => F (L ω + k (s, e)) - F (L ω))
      (by
        filter_upwards [hL2.1.ae_eq_mk] with ω hω
        filter_upwards [hksec] with s hs
        rw [hω]
        exact coeFn_addOnePointClass hF hs _)]
  exact (hconv hU1).trans (key.trans (hconv hΨ1).symm)

/-- **The one-cell identity for a kernel constant on the cell**: if `k(s, e) = a(e)` for
`s ∈ (p, q]`, then `𝔼[∫_p^q U_s ds | ℱ_p] = 𝔼[(q − p) (F(L + a) − F(L)) | ℱ_p]` in `L²(ν)`. -/
theorem condExp_cell_ae_eq_addOnePointClass
    (hcoord : ∀ k : Fin d, Brownian.IsBrownianFiltration (D.W.W k) ℱ)
    (hℱN : IsPoissonFiltration D.N ℱ) (𝒲 : CrossWitness D ℱ)
    {J : Fin n → MarkedHorizonIntegrand P ν ℱ T} {U : MarkedHorizonIntegrand P ν ℱ T}
    {Z : ∀ _ : Fin d, HorizonIntegrand P ℱ T} {k : ℝ × E → EuclideanSpace ℝ (Fin n)}
    (hJ : ∀ i ω s e, (J i).toFun ω s e = k (s, e) i) {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q)
    (hq : q ≤ T) {a : E → EuclideanSpace ℝ (Fin n)} (hka : ∀ s ∈ Set.Ioc p q, ∀ e, k (s, e) = a e)
    {ℓ L : Ω → EuclideanSpace ℝ (Fin n)} {Y₀ : Ω → ℝ}
    (hℓ : AEStronglyMeasurable[𝒲.poissonLarger p] ℓ P) (hℓ2 : MemLp ℓ 2 P)
    (hL : ∀ i, (fun ω => L ω i) =ᵐ[P] fun ω => ℓ ω i + (J i).integral D.N hℱN ω)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F)
    (hY₀ : AEStronglyMeasurable[ℱ p] Y₀ P) (hY₀2 : MemLp Y₀ 2 P)
    (hrep : (fun ω => F (L ω)) =ᵐ[P] fun ω => Y₀ ω + jointIntegral hcoord hℱN Z U ω) :
    P[fun ω => ∫ s in Set.Icc p q, U.fibre ω s | ℱ p]
      =ᵐ[P] P[fun ω => (q - p) • addOnePointClass ν F a (L ω) | ℱ p] := by
  refine (condExp_cell_ae_eq_addOnePoint_vector hcoord hℱN 𝒲 hJ hp hpq hq hℓ hℓ2 hL hF hY₀ hY₀2
    hrep).trans (condExp_congr_ae (ae_of_all _ fun ω => ?_))
  simp only
  rw [integral_Icc_eq_integral_Ioc, setIntegral_congr_fun (g := fun _ => addOnePointClass ν F a
    (L ω)) measurableSet_Ioc fun s hs => by simp only [hka s hs], setIntegral_const, Measure.real,
    Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hpq.le)]

/-- **The one-cell identity up to an error.** Let `U` be the jump integrand of a variable `X`, and
let `F(L)`, for `L = ℓ + ∫_0^T ∫_E k dÑ` with `k(s, e) = a(e)` on the cell `(p, q]`, have a
representation. Then the second moment in `L²(ν)` of
`𝔼[∫_p^q U_s ds | ℱ_p] − 𝔼[(q − p) (F(L + a) − F(L)) | ℱ_p]` is at most `(q − p) 𝔼|X − F(L)|²`. -/
theorem lintegral_condExp_cell_sub_addOnePointClass_sq_le
    (hcoord : ∀ k : Fin d, Brownian.IsBrownianFiltration (D.W.W k) ℱ)
    (hℱN : IsPoissonFiltration D.N ℱ) (𝒲 : CrossWitness D ℱ)
    {J : Fin n → MarkedHorizonIntegrand P ν ℱ T} {U U' : MarkedHorizonIntegrand P ν ℱ T}
    {Z Z' : ∀ _ : Fin d, HorizonIntegrand P ℱ T} {k : ℝ × E → EuclideanSpace ℝ (Fin n)}
    (hJ : ∀ i ω s e, (J i).toFun ω s e = k (s, e) i) {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q)
    (hq : q ≤ T) {a : E → EuclideanSpace ℝ (Fin n)} (hka : ∀ s ∈ Set.Ioc p q, ∀ e, k (s, e) = a e)
    {ℓ L : Ω → EuclideanSpace ℝ (Fin n)} {X Y₀ Y₀' : Ω → ℝ}
    (hℓ : AEStronglyMeasurable[𝒲.poissonLarger p] ℓ P) (hℓ2 : MemLp ℓ 2 P)
    (hL : ∀ i, (fun ω => L ω i) =ᵐ[P] fun ω => ℓ ω i + (J i).integral D.N hℱN ω)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F)
    (hY₀ : AEStronglyMeasurable[ℱ p] Y₀ P) (hY₀2 : MemLp Y₀ 2 P)
    (hrep : X =ᵐ[P] fun ω => Y₀ ω + jointIntegral hcoord hℱN Z U ω)
    (hY₀' : AEStronglyMeasurable[ℱ p] Y₀' P) (hY₀2' : MemLp Y₀' 2 P)
    (hrep' : (fun ω => F (L ω)) =ᵐ[P] fun ω => Y₀' ω + jointIntegral hcoord hℱN Z' U' ω) :
    ∫⁻ ω, ‖(P[fun ω => ∫ s in Set.Icc p q, U.fibre ω s | ℱ p]) ω
        - (P[fun ω => (q - p) • addOnePointClass ν F a (L ω) | ℱ p]) ω‖ₑ ^ 2 ∂P
      ≤ ENNReal.ofReal (q - p) * ∫⁻ ω, ‖X ω - F (L ω)‖ₑ ^ 2 ∂P := by
  have hpT : p < T := hpq.trans_le hq
  have hsub : Set.Icc p q ⊆ Set.Icc 0 T := Set.Icc_subset_Icc hp hq
  have hfin : ∀ R : MarkedHorizonIntegrand P ν ℱ T,
      ∫⁻ ω, ∫⁻ s in Set.Icc p q, ‖R.fibre ω s‖ₑ ^ 2 ∂volume ∂P < ⊤ := fun R =>
    (lintegral_mono fun _ => lintegral_mono_set hsub).trans_lt R.lintegral_fibre_sq_lt_top
  have h1 := lintegral_condExp_cell_sub_sq_le (ℱ := ℱ) U.stronglyMeasurable_fibre
    U'.stronglyMeasurable_fibre (hfin U) (hfin U')
  have h2 := condExp_cell_ae_eq_addOnePointClass hcoord hℱN 𝒲 hJ hp hpq hq hka hℓ hℓ2 hL hF hY₀'
    hY₀2' hrep'
  refine (le_of_eq (lintegral_congr_ae ?_)).trans (h1.trans ?_)
  · filter_upwards [h2] with ω hω
    rw [hω]
  refine mul_le_mul_right (le_trans ?_ (lintegral_jumpIntegrand_sub_sq_le hcoord hℱN 𝒲 hp hpT hY₀
    hY₀2 hrep hY₀' hY₀2' hrep')) _
  refine lintegral_mono_ae ?_
  filter_upwards [U.ae_fibre_eq, U'.ae_fibre_eq] with ω e1 e2
  rw [setLIntegral_congr Ioc_ae_eq_Icc.symm]
  refine (lintegral_mono_ae ?_).trans (lintegral_mono_set (Set.Ioc_subset_Ioc_right hq))
  have hsub' : Set.Ioc p q ⊆ Set.Icc 0 T := Set.Ioc_subset_Icc_self.trans hsub
  filter_upwards [ae_mono (Measure.restrict_mono hsub' le_rfl) e1,
    ae_mono (Measure.restrict_mono hsub' le_rfl) e2] with s e3 e4
  rw [Lp.enorm_def, eLpNorm_two_sq]
  refine le_of_eq (lintegral_congr_ae ?_)
  filter_upwards [Lp.coeFn_sub (U.fibre ω s) (U'.fibre ω s), e3, e4] with e e5 e6 e7
  rw [e5, Pi.sub_apply, e6, e7]

end LevyStochCalc.BSDEJ.HilbertCell
