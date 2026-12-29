/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Poisson.AddOnePoint
import LevyStochCalc.Probability.WeightedCharacter
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The add-one-point pairing for a vector kernel

Let `N` be a Poisson random measure with intensity `ds ν`, and let `L = ℓ + ∫_0^T ∫_E k dÑ` be a
random vector of `ℝⁿ`, with a deterministic kernel `k : ℝ × E → ℝⁿ` whose coordinates are in
`L²(ds ν)` and `ℓ` square integrable and measurable at time `p`. For `F : ℝⁿ → ℝ` Lipschitz, `G`
bounded and measurable at time `p`, and `C` a region after `p` of finite intensity,

`𝔼[G F(L) Ñ(C)] = 𝔼[G ∫_C (F(L + k) - F(L)) d(ds ν)]`.

For `F = cos ⟪u, ·⟫` and `F = sin ⟪u, ·⟫` this is the identity for the scalar kernel `⟪u, k⟫`;
these functions determine weighted expectations.

## Main statements

* `Compensated.MarkedHorizonIntegrand.exists_sum_smul` — linear combinations of marked integrands.
* `IsPoissonFiltration.integral_mul_comp_vector_mul_compensated` — the pairing over a region.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace LevyStochCalc.Poisson

universe u v w

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {ℱ : Filtration ℝ mΩ} {T : ℝ}

/-- A linear combination of admissible marked integrands is admissible, and its compensated
integral is the linear combination of the compensated integrals. -/
theorem Compensated.MarkedHorizonIntegrand.exists_sum_smul (N : PoissonRandomMeasure.{u, v, w} P ν)
    (hℱ : IsPoissonFiltration N ℱ) (hT : 0 < T) {ι : Type*} (S : Finset ι)
    (J : ι → Compensated.MarkedHorizonIntegrand P ν ℱ T) (c : ι → ℝ) :
    ∃ R : Compensated.MarkedHorizonIntegrand P ν ℱ T,
      (∀ ω s e, R.toFun ω s e = ∑ i ∈ S, c i * (J i).toFun ω s e) ∧
      R.integral N hℱ =ᵐ[P] fun ω => ∑ i ∈ S, c i * (J i).integral N hℱ ω := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      refine ⟨.zero P ν ℱ T, fun _ _ _ => by simp [Compensated.MarkedHorizonIntegrand.zero], ?_⟩
      filter_upwards [Compensated.MarkedHorizonIntegrand.integral_zero N hℱ hT] with ω hω
      simpa using hω
  | insert i S hi ih =>
      obtain ⟨R, hR, hRi⟩ := ih
      refine ⟨((J i).smul (c i)).add R, fun ω s e => ?_, ?_⟩
      · rw [Finset.sum_insert hi, ← hR]
        rfl
      · filter_upwards [hRi, Compensated.MarkedHorizonIntegrand.integral_add N hℱ hT
          ((J i).smul (c i)) R, Compensated.MarkedHorizonIntegrand.integral_smul N hℱ hT (c i)
          (J i)] with ω h1 h2 h3
        rw [h2, h3, h1, Finset.sum_insert hi]

section Lipschitz

variable {V : Type*} [NormedAddCommGroup V]

/-- The increment of a Lipschitz function on a normed space under a shift is bounded by the
shift. -/
theorem abs_comp_add_sub_le_norm {F : V → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F) (x y : V) :
    |F (x + y) - F x| ≤ K * ‖y‖ := by
  have h := hF.dist_le_mul (x + y) x
  rwa [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at h

/-- A Lipschitz function of a square-integrable random vector is square integrable. -/
theorem memLp_two_comp_lipschitz_vector {F : V → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F)
    {X : Ω → V} (hX : MemLp X 2 P) : MemLp (fun ω => F (X ω)) 2 P := by
  refine ((memLp_const |F 0|).add (hX.norm.const_mul (K : ℝ))).mono'
    (hF.continuous.comp_aestronglyMeasurable hX.1) (ae_of_all _ fun ω => ?_)
  have h := abs_comp_add_sub_le_norm hF 0 (X ω)
  rw [zero_add] at h
  have h2 := abs_sub_abs_le_abs_sub (F (X ω)) (F 0)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  linarith

omit [IsProbabilityMeasure P] in
/-- The add-one-point increment of a continuous function is jointly almost everywhere strongly
measurable. -/
theorem aestronglyMeasurable_addOnePoint_vector {F : V → ℝ} (hF : Continuous F) {L : Ω → V}
    (hL : AEStronglyMeasurable L P) {k : ℝ × E → V} {μ : Measure (ℝ × E)} [SFinite μ]
    (hk : AEStronglyMeasurable k μ) :
    AEStronglyMeasurable (fun q : Ω × ℝ × E => F (L q.1 + k q.2) - F (L q.1)) (P.prod μ) :=
  (hF.comp_aestronglyMeasurable (hL.comp_fst.add hk.comp_snd)).sub
    (hF.comp_aestronglyMeasurable hL.comp_fst)

/-- A bounded weight times the add-one-point increment is integrable on the product when the
kernel is integrable. -/
theorem integrable_mul_addOnePoint_vector {F : V → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F)
    {L : Ω → V} (hL : AEStronglyMeasurable L P) {k : ℝ × E → V} {μ : Measure (ℝ × E)}
    [SFinite μ] (hkμ : Integrable k μ) {G : Ω → ℝ} (hG : Measurable G) {M : ℝ}
    (hGb : ∀ ω, |G ω| ≤ M) :
    Integrable (fun q : Ω × ℝ × E => G q.1 * (F (L q.1 + k q.2) - F (L q.1))) (P.prod μ) := by
  have hdom : Integrable (fun q : Ω × ℝ × E => K * ‖k q.2‖) (P.prod μ) :=
    (hkμ.norm.comp_snd P).const_mul (K : ℝ)
  refine Integrable.bdd_mul (c := M) (hdom.mono'
    (aestronglyMeasurable_addOnePoint_vector hF.continuous hL hkμ.1)
    (ae_of_all _ fun q => ?_)) (hG.comp measurable_fst).aestronglyMeasurable
    (ae_of_all _ fun q => hGb q.1)
  rw [Real.norm_eq_abs]
  exact abs_comp_add_sub_le_norm hF _ _

/-- The add-one-point increment is square integrable on the product when the kernel is. -/
theorem memLp_addOnePoint_vector {F : V → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F) {L : Ω → V}
    (hL : AEStronglyMeasurable L P) {k : ℝ × E → V} {μ : Measure (ℝ × E)} [SFinite μ]
    (hk2 : MemLp k 2 μ) :
    MemLp (fun q : Ω × ℝ × E => F (L q.1 + k q.2) - F (L q.1)) 2 (P.prod μ) :=
  ((hk2.comp_snd P).norm.const_mul (K : ℝ)).mono'
    (aestronglyMeasurable_addOnePoint_vector hF.continuous hL hk2.1)
    (ae_of_all _ fun q => by
      rw [Real.norm_eq_abs]
      exact abs_comp_add_sub_le_norm hF _ _)

end Lipschitz

section Kernel

variable {n : ℕ} {J : Fin n → Compensated.MarkedHorizonIntegrand P ν ℱ T}
  {k : ℝ × E → EuclideanSpace ℝ (Fin n)}

omit [SigmaFinite ν] in
/-- The vector kernel of deterministic admissible integrands is measurable. -/
theorem measurable_vectorKernel (hJ : ∀ i ω s e, (J i).toFun ω s e = k (s, e) i) :
    Measurable k :=
  (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp
    (measurable_pi_lambda _ fun i => (J i).measurable_kernel (hJ i))

/-- The vector kernel of deterministic admissible integrands is square integrable for the
reference intensity. -/
theorem memLp_vectorKernel (hJ : ∀ i ω s e, (J i).toFun ω s e = k (s, e) i) :
    MemLp k 2 (referenceIntensity ν) :=
  MemLp.of_eval_piLp fun i => (J i).memLp_kernel (hJ i)

/-- A random vector equal to `ℓ + ∫_0^T ∫_E k dÑ` is square integrable. -/
theorem memLp_of_eq_add_compensatedIntegral {N : PoissonRandomMeasure.{u, v, w} P ν}
    (hℱ : IsPoissonFiltration N ℱ) {ℓ L : Ω → EuclideanSpace ℝ (Fin n)} (hℓ2 : MemLp ℓ 2 P)
    (hL : ∀ i, (fun ω => L ω i) =ᵐ[P] fun ω => ℓ ω i + (J i).integral N hℱ ω) : MemLp L 2 P :=
  MemLp.of_eval_piLp fun i => ((hℓ2.eval_piLp i).add
    (Compensated.MarkedHorizonIntegrand.memLp N hℱ (J i))).ae_eq (hL i).symm

end Kernel

/-- For a Lipschitz `F`, the pairing `𝔼[G F(L) Ñ(C)] = 𝔼[G ∫_C (F(L + k) - F(L))]` is the equality
of the weighted expectations of `F(L)` with weight `G N(C)` and of `F(L + k)` with weight `G`. -/
private theorem pairing_iff {V : Type*} [NormedAddCommGroup V] {F : V → ℝ} {K : ℝ≥0}
    (hF : LipschitzWith K F) {L : Ω → V} (hL2 : MemLp L 2 P) {k : ℝ × E → V}
    {μ : Measure (ℝ × E)} [IsFiniteMeasure μ] (hk : Integrable k μ) {G Q : Ω → ℝ}
    (hG : Measurable G) {M : ℝ} (hGb : ∀ ω, |G ω| ≤ M) (hQ : MemLp Q 2 P) :
    Integrable (fun ω => G ω * (Q ω + μ.real Set.univ) * F (L ω)) P ∧
    Integrable (fun q : Ω × ℝ × E => G q.1 * F (L q.1 + k q.2)) (P.prod μ) ∧
    (∫ ω, G ω * (Q ω + μ.real Set.univ) * F (L ω) ∂P
        = ∫ q, G q.1 * F (L q.1 + k q.2) ∂(P.prod μ) ↔
      ∫ ω, G ω * F (L ω) * Q ω ∂P
        = ∫ q, G q.1 * (F (L q.1 + k q.2) - F (L q.1)) ∂(P.prod μ)) := by
  have hFL := memLp_two_comp_lipschitz_vector hF hL2
  have hGF : Integrable (fun ω => G ω * F (L ω)) P :=
    (hFL.integrable one_le_two).bdd_mul hG.aestronglyMeasurable (ae_of_all _ hGb)
  have hGFQ : Integrable (fun ω => G ω * F (L ω) * Q ω) P := by
    refine ((hFL.integrable_mul hQ).bdd_mul hG.aestronglyMeasurable (ae_of_all _ hGb)).congr
      (ae_of_all _ fun ω => ?_)
    simp only [Pi.mul_apply]
    ring
  have hd := integrable_mul_addOnePoint_vector hF hL2.1 hk hG hGb
  have hs : Integrable (fun q : Ω × ℝ × E => G q.1 * F (L q.1)) (P.prod μ) := hGF.comp_fst μ
  have e1 : (fun ω => G ω * (Q ω + μ.real Set.univ) * F (L ω))
      = fun ω => G ω * F (L ω) * Q ω + μ.real Set.univ * (G ω * F (L ω)) := by
    funext ω
    ring
  have e2 : (fun q : Ω × ℝ × E => G q.1 * F (L q.1 + k q.2))
      = fun q => G q.1 * (F (L q.1 + k q.2) - F (L q.1)) + G q.1 * F (L q.1) := by
    funext q
    ring
  have e3 : ∫ q : Ω × ℝ × E, G q.1 * F (L q.1) ∂(P.prod μ)
      = μ.real Set.univ * ∫ ω, G ω * F (L ω) ∂P := by
    rw [integral_fun_fst (μ := P) (ν := μ) fun ω => G ω * F (L ω), smul_eq_mul]
  rw [e1, e2]
  refine ⟨hGFQ.add (hGF.const_mul _), hd.add hs, ?_⟩
  rw [integral_add hGFQ (hGF.const_mul _), integral_add hd hs, e3, integral_const_mul]
  exact add_left_inj _

/-- **The add-one-point pairing for a vector kernel, over two filtrations.** For
`L = ℓ + ∫_0^T ∫_E k dÑ` in `ℝⁿ` with a deterministic kernel `k` whose coordinates are integrated
over a filtration `ℱ`, `F : ℝⁿ → ℝ` Lipschitz, a region `C` after `p` of finite intensity, and `ℓ`
square integrable and `G` bounded, both measurable at time `p` of a filtration `𝒢` for which `N` is
a Poisson random measure,
`𝔼[G F(L) Ñ(C)] = 𝔼[∫_C G (F(L + k) - F(L)) d(ds ν)]`. -/
theorem IsPoissonFiltration.integral_mul_comp_vector_mul_compensated {𝒢 : Filtration ℝ mΩ}
    {N : PoissonRandomMeasure.{u, v, w} P ν} (h𝒢 : IsPoissonFiltration N 𝒢)
    (hℱ : IsPoissonFiltration N ℱ) (hT : 0 < T) {n : ℕ}
    (J : Fin n → Compensated.MarkedHorizonIntegrand P ν ℱ T) {k : ℝ × E → EuclideanSpace ℝ (Fin n)}
    (hJ : ∀ i ω s e, (J i).toFun ω s e = k (s, e) i) {p : ℝ} (hp : 0 ≤ p) {C : Set (ℝ × E)}
    (hC : MeasurableSet C) (hCp : C ⊆ Set.Ioi p ×ˢ Set.univ) (hCfin : referenceIntensity ν C ≠ ⊤)
    {G : Ω → ℝ} (hG : Measurable[𝒢 p] G) {M : ℝ} (hGb : ∀ ω, |G ω| ≤ M)
    {ℓ L : Ω → EuclideanSpace ℝ (Fin n)} (hℓ : AEStronglyMeasurable[𝒢 p] ℓ P) (hℓ2 : MemLp ℓ 2 P)
    (hL : ∀ i, (fun ω => L ω i) =ᵐ[P] fun ω => ℓ ω i + (J i).integral N hℱ ω)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F) :
    ∫ ω, G ω * F (L ω) * N.compensated C ω ∂P
      = ∫ q, G q.1 * (F (L q.1 + k q.2) - F (L q.1))
          ∂(P.prod ((referenceIntensity ν).restrict C)) := by
  set μ := (referenceIntensity ν).restrict C with hμ
  haveI : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hCfin.lt_top⟩
  have hGm : Measurable G := hG.mono (𝒢.le p) le_rfl
  have hL2 : MemLp L 2 P := memLp_of_eq_add_compensatedIntegral hℱ hℓ2 hL
  have hki : Integrable k μ := ((memLp_vectorKernel hJ).restrict C).integrable one_le_two
  have hQ : MemLp (N.compensated C) 2 P := Compensated.compensated_memLp N hC hCfin
  -- the identity for a Lipschitz function of one linear form
  have hchar : ∀ (f : ℝ → ℝ), LipschitzWith 1 f → ∀ u : EuclideanSpace ℝ (Fin n),
      ∫ ω, G ω * (N.compensated C ω + μ.real Set.univ) * f ⟪u, L ω⟫ ∂P
        = ∫ q, G q.1 * f ⟪u, L q.1 + k q.2⟫ ∂(P.prod μ) := by
    intro f hf u
    have hfu : LipschitzWith (1 * ‖u‖₊) fun x : EuclideanSpace ℝ (Fin n) => f ⟪u, x⟫ := by
      refine hf.comp (LipschitzWith.of_dist_le_mul fun x y => ?_)
      rw [Real.dist_eq, ← inner_sub_right, dist_eq_norm]
      exact abs_real_inner_le_norm u (x - y)
    refine (pairing_iff hfu hL2 hki hGm hGb hQ).2.2.mpr ?_
    obtain ⟨R, hR, hRi⟩ := Compensated.MarkedHorizonIntegrand.exists_sum_smul N hℱ hT
      Finset.univ J fun i => u i
    have hin : ∀ x : EuclideanSpace ℝ (Fin n), ⟪u, x⟫ = ∑ i, u i * x i := fun x => by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    have hRk : ∀ ω s e, R.toFun ω s e = (fun z => ⟪u, k z⟫) (s, e) := fun ω s e => by
      simp only [hR, hin, hJ]
    have hLu : (fun ω => ⟪u, L ω⟫) =ᵐ[P] fun ω => ⟪u, ℓ ω⟫ + R.integral N hℱ ω := by
      filter_upwards [ae_all_iff.mpr hL, hRi] with ω h1 h2
      rw [h2, hin, hin, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [h1 i, mul_add]
    have h := h𝒢.integral_mul_comp_mul_compensated_of_isPoissonFiltration hℱ hT R
      (k := fun z => ⟪u, k z⟫) hRk hp hC hCp
      hCfin hG hGb (ℓ := fun ω => ⟪u, ℓ ω⟫) (aestronglyMeasurable_const.inner hℓ)
      (hℓ2.const_inner u) hLu hf
    rw [h, integral_mul_setIntegral_addOnePoint hf hGm hGb (hL2.const_inner u).1
      (R.measurable_kernel hRk) (hki.const_inner u)]
    simp only [inner_add_right]
  obtain ⟨i1, i2, hiff⟩ := pairing_iff hF hL2 hki hGm hGb hQ
  refine hiff.mp ?_
  refine Probability.integral_mul_comp_eq_of_forall_cos_sin
    (X₂ := fun q : Ω × ℝ × E => L q.1 + k q.2) ?_ ?_ hL2.1.aemeasurable
    (hL2.1.comp_fst.add hki.1.comp_snd).aemeasurable (hchar _ Real.lipschitzWith_cos)
    (hchar _ Real.lipschitzWith_sin) hF.continuous.measurable i1 i2
  · exact ((hQ.integrable one_le_two).add (integrable_const _)).bdd_mul hGm.aestronglyMeasurable
      (ae_of_all _ hGb)
  · exact (Integrable.of_bound hGm.aestronglyMeasurable M (ae_of_all _ hGb)).comp_fst μ

end LevyStochCalc.Poisson
