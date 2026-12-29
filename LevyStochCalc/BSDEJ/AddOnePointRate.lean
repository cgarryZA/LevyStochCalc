/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.BSDEJ.AddOnePointCell
import LevyStochCalc.BSDEJ.HilbertCellAffine
import LevyStochCalc.BSDEJ.HilbertCellRateVariation
import LevyStochCalc.Poisson.IntegrandFibre
import LevyStochCalc.Poisson.ProductKernel

/-!
# The cell-projection rate of the jump integrand of a Lipschitz function

Let `L = ℓ + ∫_0^T ∫_E γ(s) a(e) Ñ(ds, de)` with `a ∈ L²(ν)`, let `F` be `K`-Lipschitz, and let
`F(L) = Y₀ + ∫_0^T Z dW + ∫_0^T ∫_E U dÑ`. For weights `c, γ` nonnegative and nondecreasing on
`[0, T]`, the `L²(ν)`-valued process `V_s = c(s) U_s` has a cell-projection defect of first order
in the step size:

`∑_{i < N} 𝔼 ∫_{t_i}^{t_{i+1}} ‖V_s − V̌_i‖² ds ≤ (K c(T) γ(T) ‖a‖)² T / N`.

The conditional cell integrals of `V` are those of `Ψ_s(e) = c(s) (F(L + γ(s) a(e)) − F(L))`,
which satisfies `‖Ψ_t − Ψ_s‖ ≤ K ‖a‖ (c(t) γ(t) − c(s) γ(s))` for `s ≤ t`: it is of bounded
variation in time although `U` itself has no regularity in time. The intensity `ν` may have
infinite mass.

## Main statements

* `abs_weighted_addOnePoint_sub_le` — the increment of `Ψ`, pointwise in the mark.
* `cellDefect_smul_fibre_le` — the rate for `c(s) U_s`.
* `cellDefect_le_of_ae_eq_affine` — the rate for any `L²(ν)`-valued process represented by
  `r c(s) U_s(e) + w(e)`.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace LevyStochCalc.BSDEJ.HilbertCell

open Brownian.Ito Poisson Poisson.Compensated Driver Driver.LevyDriver
open LevyStochCalc.Probability

universe u v w

/-- **The increment of a weighted add-one-point difference.** For `F` `K`-Lipschitz,
`0 ≤ c ≤ c'` and `0 ≤ g ≤ g'`, the difference of `c' (F(x + g' y) − F(x))` and
`c (F(x + g y) − F(x))` is at most `K (c' g' − c g) |y|`. -/
theorem abs_weighted_addOnePoint_sub_le {F : ℝ → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F)
    {c c' g g' : ℝ} (hc : 0 ≤ c) (hcc : c ≤ c') (hg : 0 ≤ g) (hgg : g ≤ g') (x y : ℝ) :
    |c' * (F (x + g' * y) - F x) - c * (F (x + g * y) - F x)|
      ≤ K * (c' * g' - c * g) * |y| := by
  have h1 : |F (x + g' * y) - F x| ≤ K * (g' * |y|) := by
    have h := hF.dist_le_mul (x + g' * y) x
    rwa [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_mul,
      abs_of_nonneg (hg.trans hgg)] at h
  have h2 : |F (x + g' * y) - F (x + g * y)| ≤ K * ((g' - g) * |y|) := by
    have h := hF.dist_le_mul (x + g' * y) (x + g * y)
    rwa [Real.dist_eq, Real.dist_eq, add_sub_add_left_eq_sub, ← sub_mul, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hgg)] at h
  calc |c' * (F (x + g' * y) - F x) - c * (F (x + g * y) - F x)|
      = |(c' - c) * (F (x + g' * y) - F x) + c * (F (x + g' * y) - F (x + g * y))| := by
        congr 1; ring
    _ ≤ (c' - c) * |F (x + g' * y) - F x| + c * |F (x + g' * y) - F (x + g * y)| := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hcc), abs_of_nonneg hc]
    _ ≤ (c' - c) * (K * (g' * |y|)) + c * (K * ((g' - g) * |y|)) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hcc))
          (mul_le_mul_of_nonneg_left h2 hc)
    _ = K * (c' * g' - c * g) * |y| := by ring

section Family

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {a : E → ℝ}

/-- The class of a function dominated by `C |a|` has norm at most `C ‖a‖`. -/
theorem enorm_l2Class_sq_le_of_abs_le (ha : MemLp a 2 ν) {u : E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ e, |u e| ≤ C * |a e|) :
    ‖l2Class ν u‖ₑ ^ 2 ≤ ENNReal.ofReal ((C * ‖ha.toLp a‖) ^ 2) := by
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul hC, ofReal_norm, Lp.enorm_toLp]
  exact pow_le_pow_left' ((enorm_l2Class_le u).trans
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ h) 2)) 2

/-- The weighted add-one-point difference is square integrable in the mark. -/
theorem memLp_weighted_addOnePoint (ha : MemLp a 2 ν) {F : ℝ → ℝ} {K : ℝ≥0}
    (hF : LipschitzWith K F) (c g x : ℝ) :
    MemLp (fun e => c * (F (x + g * a e) - F x)) 2 ν := by
  refine MemLp.const_mul ?_ c
  refine ha.of_le_mul (c := K * |g|) ((hF.continuous.comp_aestronglyMeasurable
    (aestronglyMeasurable_const.add (ha.1.const_mul g))).sub aestronglyMeasurable_const)
    (ae_of_all _ fun e => ?_)
  have h := hF.dist_le_mul (x + g * a e) x
  rwa [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_mul, ← mul_assoc] at h

end Family

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  [MeasurableSpace.CountablyGenerated E] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : Measure E} [SigmaFinite ν] {d : ℕ} {D : LevyDriver.{u, v, w} P d ν}
  {ℱ : Filtration ℝ mΩ} {T : ℝ}

/-- **The cell-projection rate of the weighted jump integrand `c(s) U_s`** of `F(L)`, for
`L = ℓ + ∫_0^T ∫_E γ(s) a(e) Ñ(ds, de)`, with `F` `K`-Lipschitz and `c, γ` nonnegative and
nondecreasing on `[0, T]`: on the uniform grid with `N` steps the defect is at most
`(K c(T) γ(T) ‖a‖)² T / N`. -/
theorem cellDefect_smul_fibre_le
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
    (hc : MonotoneOn c (Set.Icc 0 T)) (N : ℕ) :
    cellDefect ℱ P T N (fun ω s => c s • U.fibre ω s)
      ≤ ENNReal.ofReal ((K * (c T * γ T) * ‖ha.toLp a‖) ^ 2 * (T / N)) := by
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
  have hΨv : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∫⁻ ω, ‖Ψ ω t - Ψ ω s‖ₑ ^ 2 ∂P
      ≤ ENNReal.ofReal ((K * (c t * γ t) * A - K * (c s * γ s) * A) ^ 2) := by
    intro s t hs hst ht
    have hs' : s ∈ Set.Icc 0 T := ⟨hs, hst.trans ht⟩
    have ht' : t ∈ Set.Icc 0 T := ⟨hs.trans hst, ht⟩
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal
      ((K * (c t * γ t) * A - K * (c s * γ s) * A) ^ 2))
      fun ω => ?_).trans (by simp)
    rw [hΨe ω t ht', hΨe ω s hs', l2Class_sub (memLp_weighted_addOnePoint ha hF _ _ _)
      (memLp_weighted_addOnePoint ha hF _ _ _), ← sub_mul, ← mul_sub]
    exact enorm_l2Class_sq_le_of_abs_le ha
      (mul_nonneg K.2 (sub_nonneg.mpr (hcγ s hs' t ht' hst)))
      fun e => abs_weighted_addOnePoint_sub_le hF (hcs s hs') (hc hs' ht' hst) (hγs s hs')
        (hγ hs' ht' hst) (L' ω) (a e)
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
  rw [hVe] at hVm hVp ⊢
  simp only [congrFun (congrFun hVe _) _] at hVq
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
  have h := cellDefect_le_of_projection_variation hT (hg0 0 h0) hVm hVp hVq hΨm (hΨb 0 h0)
    hmono hΨv hproj N
  refine h.trans (le_of_eq ?_)
  rw [add_sub_cancel]

/-- **The cell-projection rate of an affine function of the jump integrand of `F(L)`**: any
`L²(ν)`-valued process `V` represented by `r c(s) U_s(e) + w(e)`, for a scalar `r` and
`w ∈ L²(ν)`, has a cell-projection defect of at most `r² (K c(T) γ(T) ‖a‖)² T / N`. -/
theorem cellDefect_le_of_ae_eq_affine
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
    (hc : MonotoneOn c (Set.Icc 0 T)) {V : Ω → ℝ → Lp ℝ 2 ν} {r : ℝ} {w : Lp ℝ 2 ν}
    (hV : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
      V ω s =ᵐ[ν] fun e => r * (c s * U.toFun ω s e) + w e) (N : ℕ) :
    cellDefect ℱ P T N V
      ≤ ENNReal.ofReal (r ^ 2 * ((K * (c T * γ T) * ‖ha.toLp a‖) ^ 2 * (T / N))) := by
  have hVm := U.stronglyMeasurable_smul_fibre hT.le hc
  have hVq := U.lintegral_smul_fibre_sq_lt_top hc
  have hVe : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
      V ω s = r • (c s • U.fibre ω s) + w := by
    filter_upwards [hV, U.ae_fibre_eq] with ω h1 h2
    filter_upwards [h1, h2] with s h3 h4
    refine Lp.ext ?_
    filter_upwards [h3, h4, Lp.coeFn_add (r • (c s • U.fibre ω s)) w,
      Lp.coeFn_smul r (c s • U.fibre ω s), Lp.coeFn_smul (c s) (U.fibre ω s)]
      with e e1 e2 e3 e4 e5
    rw [e1, e3, Pi.add_apply, e4, Pi.smul_apply, e5, Pi.smul_apply, e2, smul_eq_mul, smul_eq_mul]
  rw [cellDefect_congr_ae hT.le hVe, cellDefect_smul_add_const hT hVm hVq,
    ENNReal.ofReal_mul (sq_nonneg r)]
  gcongr
  exact cellDefect_smul_fibre_le hcoord hℱN 𝒲 hT ha hJ hℓ hℓ2 hL hF hY₀ hY₀2 hrep hγ0 hγ hc0 hc N

end LevyStochCalc.BSDEJ.HilbertCell
