/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.BSDEJ.HilbertCellProjection

/-!
# The cell defect of the projection of a Lipschitz family

Let `Ψ` be a family of random variables with values in a real Hilbert space, not assumed adapted,
bounded by `B` and Lipschitz with constant `K` as a map from `[0, T]` to `L²(P)`. Let `V` be a
progressively measurable process of finite energy with

`𝔼[∫_p^q V_s ds | ℱ_p] = 𝔼[∫_p^q Ψ_s ds | ℱ_p]` for `0 ≤ p < q ≤ T`.

Then the cell defect of `V` on the uniform grid with `N` steps is at most
`(B² + 4 B K T) T / N`.

Write `e_t = 𝔼‖𝔼[Ψ_t | ℱ_t]‖²` and `τ = b − a`. On a cell `[a, b]` the process `V` is the
orthogonal projection of `Ψ`, so `𝔼 ∫_a^b ‖V‖² = 𝔼 ∫_a^b ⟪Ψ_b, V⟫ + 𝔼 ∫_a^b ⟪Ψ − Ψ_b, V⟫`. The
cell integral of `V` is `ℱ_b`-measurable, so `Ψ_b` may be replaced by `𝔼[Ψ_b | ℱ_b]` in the first
term, which gives `𝔼 ∫_a^b ‖V‖² ≤ τ e_b + 2 B K τ²`. The conditional cell average `V̌` is within
`K τ` of `𝔼[Ψ_a | ℱ_a]` in `L²(P)`, so `τ 𝔼‖V̌‖² ≥ τ e_a − 2 B K τ²`. By Pythagoras the cell
error is at most `τ (e_b − e_a) + 4 B K τ²`, and the sum over the cells telescopes.

## Main statements

* `lintegral_cell_sq_sub_le_of_projection` — the bound on one cell.
* `cellDefect_le_of_projection` — the rate.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LevyStochCalc.BSDEJ.HilbertCell

open LevyStochCalc.Probability (ProgressivelyMeasurable)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {ℱ : Filtration ℝ mΩ} {P : Measure Ω} {T : ℝ}
  {N : ℕ} {V Ψ F : Ω → ℝ → H} {a b B K : ℝ}

/-! ### `L²` bounds -/

section Bounds

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

omit [CompleteSpace H] in
/-- The Cauchy–Schwarz inequality for the pairing of two `L²` functions. -/
theorem abs_integral_inner_le_sqrt {f g : α → H} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, inner ℝ (f x) (g x) ∂μ| ≤ √(∫ x, ‖f x‖ ^ 2 ∂μ) * √(∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have hin : ∀ {u v : α → H} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ),
      inner ℝ (hu.toLp u) (hv.toLp v) = ∫ x, inner ℝ (u x) (v x) ∂μ := by
    intro u v hu hv
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  have hn : ∀ {u : α → H} (hu : MemLp u 2 μ), ‖hu.toLp u‖ = √(∫ x, ‖u x‖ ^ 2 ∂μ) := by
    intro u hu
    rw [← Real.sqrt_sq (norm_nonneg (hu.toLp u)), ← real_inner_self_eq_norm_sq, hin hu hu]
    simp_rw [real_inner_self_eq_norm_sq]
  rw [← hin hf hg, ← hn hf, ← hn hg]
  exact abs_real_inner_le_norm _ _

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- A bound on the lower integral of the squared norm is a bound on its integral. -/
theorem integral_norm_sq_le_of_lintegral {f : α → H} (hf : MemLp f 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal C) : ∫ x, ‖f x‖ ^ 2 ∂μ ≤ C := by
  rw [lintegral_enorm_sq_eq_ofReal hf] at h
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp h

/-- The conditional expectation is a contraction of `L²`. -/
theorem integral_norm_condExp_sq_le [IsFiniteMeasure μ] {m : MeasurableSpace α} (hm : m ≤ mα)
    {f : α → H} (hf : MemLp f 2 μ) :
    ∫ x, ‖(μ[f | m]) x‖ ^ 2 ∂μ ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := by
  refine integral_norm_sq_le_of_lintegral (hf.condExp one_le_two)
    (integral_nonneg fun x => by positivity) ?_
  have h := lintegral_enorm_sub_sq_condExp hm (c := fun _ => (0 : H))
    stronglyMeasurable_const.aestronglyMeasurable (memLp_const 0) hf
  simp only [zero_sub, enorm_neg] at h
  rw [← lintegral_enorm_sq_eq_ofReal hf, h]
  exact le_self_add

end Bounds

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- A mean-square bound uniform on the cell `[a, b]` bounds the energy on the cell. -/
theorem lintegral_cell_le_of_forall_le [SFinite P] (hF : StronglyMeasurable (Function.uncurry F))
    (hab : a ≤ b) {C : ℝ}
    (h : ∀ s ∈ Set.Icc a b, ∫⁻ ω, ‖F ω s‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal C) :
    ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖F ω s‖ₑ ^ 2 ∂volume ∂P ≤ ENNReal.ofReal ((b - a) * C) := by
  rw [lintegral_lintegral_swap (measurable_enorm_sq hF).aemeasurable]
  calc ∫⁻ s in Set.Icc a b, ∫⁻ ω, ‖F ω s‖ₑ ^ 2 ∂P
      ≤ ∫⁻ _ in Set.Icc a b, ENNReal.ofReal C := setLIntegral_mono measurable_const h
    _ = ENNReal.ofReal ((b - a) * C) := by
        rw [setLIntegral_const, Real.volume_Icc, mul_comm,
          ← ENNReal.ofReal_mul (sub_nonneg.mpr hab)]

omit [CompleteSpace H] in
/-- The cell integral of a progressively measurable process is measurable at the right end. -/
theorem stronglyMeasurable_setIntegral_Icc_right (hVp : ProgressivelyMeasurable ℱ V) :
    StronglyMeasurable[ℱ b] fun ω => ∫ s in Set.Icc a b, V ω s := by
  have heq : (fun ω => ∫ s in Set.Icc a b, V ω s)
      = fun ω => ∫ s in Set.Icc a b, (Set.Iic b).indicator (V ω) s := by
    funext ω
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    exact (Set.indicator_of_mem (Set.mem_Iic.mpr hs.2) _).symm
  rw [heq]
  letI : MeasurableSpace Ω := ℱ b
  exact (hVp b).integral_prod_right'

/-! ### One cell -/

section Cell

variable [IsFiniteMeasure P]

omit [IsFiniteMeasure P] [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- A mean-square bounded family is square integrable at each time. -/
theorem memLp_section_of_le (hΨ : StronglyMeasurable (Function.uncurry Ψ)) {t : ℝ}
    (hB : ∫⁻ ω, ‖Ψ ω t‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (B ^ 2)) : MemLp (fun ω => Ψ ω t) 2 P :=
  memLp_two_of_lintegral_enorm_sq_lt_top
    (hΨ.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (hB.trans_lt ENNReal.ofReal_lt_top)

/-- The integral over the product of a cell of a squared norm depending on the sample point
only. -/
theorem integral_cell_fst (hab : a ≤ b) (f : Ω → ℝ) :
    ∫ p, f p.1 ∂(P.prod (volume.restrict (Set.Icc a b))) = (b - a) * ∫ ω, f ω ∂P := by
  rw [integral_fun_fst, smul_eq_mul, measureReal_restrict_apply_univ, Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr hab)]

/-- **The energy on a cell of a weak projection**: `𝔼 ∫_a^b ‖V‖² ≤ τ e_b + 2 B K τ²`, with
`e_b = 𝔼‖𝔼[Ψ_b | ℱ_b]‖²` and `τ = b − a`. -/
theorem integral_cell_sq_le_of_projection (hT : 0 < T) (hB0 : 0 ≤ B) (hK0 : 0 ≤ K)
    (hV : StronglyMeasurable (Function.uncurry V)) (hVp : ProgressivelyMeasurable ℱ V)
    (hVq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤)
    (hΨ : StronglyMeasurable (Function.uncurry Ψ))
    (hB : ∀ t ∈ Set.Icc 0 T, ∫⁻ ω, ‖Ψ ω t‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (B ^ 2))
    (hK : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      ∫⁻ ω, ‖Ψ ω t - Ψ ω s‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal ((K * (t - s)) ^ 2))
    (hproj : ∀ p q, 0 ≤ p → p < q → q ≤ T →
      P[fun ω => ∫ s in Set.Icc p q, V ω s | ℱ p]
        =ᵐ[P] P[fun ω => ∫ s in Set.Icc p q, Ψ ω s | ℱ p])
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ∫ p, ‖V p.1 p.2‖ ^ 2 ∂(P.prod (volume.restrict (Set.Icc a b)))
      ≤ (b - a) * ∫ ω, ‖(P[fun ω => Ψ ω b | ℱ b]) ω‖ ^ 2 ∂P + 2 * B * K * (b - a) ^ 2 := by
  set τ := b - a with hτ
  have hτ0 : 0 ≤ τ := sub_nonneg.mpr hab
  set μ := P.prod (volume.restrict (Set.Icc a b)) with hμ
  set M := P[fun ω => Ψ ω b | ℱ b] with hM
  have hsub : Set.Icc a b ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ha hb
  have hbT : b ∈ Set.Icc 0 T := ⟨ha.trans hab, hb⟩
  have hVc : ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤ :=
    (lintegral_mono fun _ => lintegral_mono_set hsub).trans_lt hVq
  have hΨqT : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖Ψ ω s‖ₑ ^ 2 ∂volume ∂P < ⊤ :=
    (lintegral_cell_le_of_forall_le hΨ hT.le hB).trans_lt ENNReal.ofReal_lt_top
  have hΨc := lintegral_cell_le_of_forall_le hΨ hab fun s hs => hB s (hsub hs)
  have hΨb : MemLp (fun ω => Ψ ω b) 2 P := memLp_section_of_le hΨ (hB b hbT)
  have hM2 : MemLp M 2 P := hΨb.condExp one_le_two
  -- the four square-integrable functions on the cell
  have hVL : MemLp (fun p : Ω × ℝ => V p.1 p.2) 2 μ := memLp_prod_restrict hV hVc
  have hΨL : MemLp (fun p : Ω × ℝ => Ψ p.1 p.2) 2 μ :=
    memLp_prod_restrict hΨ (hΨc.trans_lt ENNReal.ofReal_lt_top)
  have hΨbL : MemLp (fun p : Ω × ℝ => Ψ p.1 b) 2 μ := hΨb.comp_fst _
  have hML : MemLp (fun p : Ω × ℝ => M p.1) 2 μ := hM2.comp_fst _
  have hRm : StronglyMeasurable (Function.uncurry fun ω s => Ψ ω s - Ψ ω b) :=
    hΨ.sub (hΨ.comp_measurable (measurable_fst.prodMk measurable_const))
  have hRc : ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖Ψ ω s - Ψ ω b‖ₑ ^ 2 ∂volume ∂P
      ≤ ENNReal.ofReal (τ * (K * τ) ^ 2) := by
    refine lintegral_cell_le_of_forall_le hRm hab fun s hs => ?_
    simp_rw [enorm_sub_rev (Ψ _ s)]
    refine (hK s b (ha.trans hs.1) hs.2 hb).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : 0 ≤ b - s := sub_nonneg.mpr hs.2
    have h2 : b - s ≤ τ := by linarith [hs.1]
    gcongr
  have hRL : MemLp (fun p : Ω × ℝ => Ψ p.1 p.2 - Ψ p.1 b) 2 μ := hΨL.sub hΨbL
  -- the squared norms
  set v := √(∫ p, ‖V p.1 p.2‖ ^ 2 ∂μ) with hv
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hv2 : v ^ 2 = ∫ p, ‖V p.1 p.2‖ ^ 2 ∂μ :=
    Real.sq_sqrt (integral_nonneg fun p => by positivity)
  have hc : √(∫ p, ‖Ψ p.1 p.2‖ ^ 2 ∂μ) ≤ √τ * B := by
    rw [← Real.sqrt_sq hB0, ← Real.sqrt_mul hτ0]
    refine Real.sqrt_le_sqrt (integral_norm_sq_le_of_lintegral hΨL (by positivity) ?_)
    rwa [lintegral_prod_restrict_enorm_sq hΨ]
  have hd : √(∫ p, ‖Ψ p.1 p.2 - Ψ p.1 b‖ ^ 2 ∂μ) ≤ √τ * (K * τ) := by
    rw [← Real.sqrt_sq (mul_nonneg hK0 hτ0), ← Real.sqrt_mul hτ0]
    refine Real.sqrt_le_sqrt (integral_norm_sq_le_of_lintegral hRL (by positivity) ?_)
    rwa [lintegral_prod_restrict_enorm_sq hRm]
  set m := √(∫ p, ‖M p.1‖ ^ 2 ∂μ) with hm
  have hm2 : m ^ 2 = τ * ∫ ω, ‖M ω‖ ^ 2 ∂P := by
    rw [hm, Real.sq_sqrt (integral_nonneg fun p => by positivity)]
    exact integral_cell_fst hab fun ω => ‖M ω‖ ^ 2
  -- the energy is the pairing with `Ψ`
  have hself : v ^ 2 = ∫ p, inner ℝ (Ψ p.1 p.2) (V p.1 p.2) ∂μ := by
    rw [hv2, ← integral_inner_eq_of_condExp_cell_eq hT hV hΨ hVq hΨqT hproj hV hVp hVq ha hb]
    simp_rw [real_inner_self_eq_norm_sq]
    rfl
  have hvc : v ≤ √τ * B := by
    have h := (le_abs_self _).trans (abs_integral_inner_le_sqrt hΨL hVL)
    rw [← hself, ← hv] at h
    rcases hv0.eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · have : v * v ≤ √τ * B * v := by
        rw [← sq]
        exact h.trans (mul_le_mul_of_nonneg_right hc hv0)
      exact le_of_mul_le_mul_right this hpos
  -- the terminal value of the family may be conditioned at the right end
  have hcond : ∫ p, inner ℝ (Ψ p.1 b) (V p.1 p.2) ∂μ = ∫ p, inner ℝ (M p.1) (V p.1 p.2) ∂μ := by
    simp_rw [real_inner_comm (V _ _)]
    rw [hμ, integral_inner_cell_fst hV hVc hΨb, integral_inner_cell_fst hV hVc hM2]
    simp_rw [real_inner_comm (∫ s in Set.Icc a b, V _ s)]
    exact integral_inner_condExp (ℱ.le b)
      (stronglyMeasurable_setIntegral_Icc_right hVp).aestronglyMeasurable
      (memLp_setIntegral_Icc hV hVc) hΨb
  have hsplit : v ^ 2 = ∫ p, inner ℝ (M p.1) (V p.1 p.2) ∂μ
      + ∫ p, inner ℝ (Ψ p.1 p.2 - Ψ p.1 b) (V p.1 p.2) ∂μ := by
    rw [hself, ← hcond, ← integral_add (integrable_inner_of_memLp hΨbL hVL)
      (integrable_inner_of_memLp hRL hVL)]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [inner_sub_left]
    ring
  have h1 : ∫ p, inner ℝ (M p.1) (V p.1 p.2) ∂μ ≤ m * v :=
    (le_abs_self _).trans (abs_integral_inner_le_sqrt hML hVL)
  have h2 : ∫ p, inner ℝ (Ψ p.1 p.2 - Ψ p.1 b) (V p.1 p.2) ∂μ ≤ B * K * τ ^ 2 := by
    calc ∫ p, inner ℝ (Ψ p.1 p.2 - Ψ p.1 b) (V p.1 p.2) ∂μ
        ≤ √(∫ p, ‖Ψ p.1 p.2 - Ψ p.1 b‖ ^ 2 ∂μ) * v :=
          (le_abs_self _).trans (abs_integral_inner_le_sqrt hRL hVL)
      _ ≤ (√τ * (K * τ)) * (√τ * B) := by gcongr
      _ = (√τ * √τ) * (B * K * τ) := by ring
      _ = B * K * τ ^ 2 := by rw [Real.mul_self_sqrt hτ0]; ring
  rw [← hv2, ← hm2]
  nlinarith [sq_nonneg (m - v)]

/-- **The conditional cell average of a weak projection**: `e_a − 2 B K τ ≤ 𝔼‖V̌‖²`, with
`e_a = 𝔼‖𝔼[Ψ_a | ℱ_a]‖²` and `τ = b − a`. -/
theorem le_integral_cellAvg_sq_of_projection (hB0 : 0 ≤ B) (hK0 : 0 ≤ K)
    (hV : StronglyMeasurable (Function.uncurry V))
    (hVq : ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤)
    (hΨ : StronglyMeasurable (Function.uncurry Ψ))
    (hB : ∀ t ∈ Set.Icc 0 T, ∫⁻ ω, ‖Ψ ω t‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (B ^ 2))
    (hK : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      ∫⁻ ω, ‖Ψ ω t - Ψ ω s‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal ((K * (t - s)) ^ 2))
    (hproj : P[fun ω => ∫ s in Set.Icc a b, V ω s | ℱ a]
        =ᵐ[P] P[fun ω => ∫ s in Set.Icc a b, Ψ ω s | ℱ a])
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T) :
    ∫ ω, ‖(P[fun ω => Ψ ω a | ℱ a]) ω‖ ^ 2 ∂P - 2 * B * K * (b - a)
      ≤ ∫ ω, ‖cellAvg ℱ P V a b ω‖ ^ 2 ∂P := by
  set τ := b - a with hτ
  have hτ0 : 0 < τ := sub_pos.mpr hab
  set M := P[fun ω => Ψ ω a | ℱ a] with hM
  have hsub : Set.Icc a b ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ha hb
  have haT : a ∈ Set.Icc 0 T := ⟨ha, hab.le.trans hb⟩
  have hΨc := (lintegral_cell_le_of_forall_le hΨ hab.le fun s hs => hB s (hsub hs)).trans_lt
    ENNReal.ofReal_lt_top
  have hΨa : MemLp (fun ω => Ψ ω a) 2 P := memLp_section_of_le hΨ (hB a haT)
  have hM2 : MemLp M 2 P := hΨa.condExp one_le_two
  set R : Ω → ℝ → H := fun ω s => Ψ ω s - Ψ ω a with hR
  have hRm : StronglyMeasurable (Function.uncurry R) :=
    hΨ.sub (hΨ.comp_measurable (measurable_fst.prodMk measurable_const))
  have hRc : ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖R ω s‖ₑ ^ 2 ∂volume ∂P
      ≤ ENNReal.ofReal (τ * (K * τ) ^ 2) := by
    refine lintegral_cell_le_of_forall_le hRm hab.le fun s hs => ?_
    refine (hK a s ha hs.1 (hs.2.trans hb)).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : 0 ≤ s - a := sub_nonneg.mpr hs.1
    have h2 : s - a ≤ τ := by linarith [hs.2]
    gcongr
  have hRq := hRc.trans_lt ENNReal.ofReal_lt_top
  have hA2 : MemLp (cellAvg ℱ P R a b) 2 P := memLp_cellAvg hRm hRq
  have hVa2 : MemLp (cellAvg ℱ P V a b) 2 P := memLp_cellAvg hV hVq
  -- the mean-square size of the remainder
  have hA : ∫ ω, ‖cellAvg ℱ P R a b ω‖ ^ 2 ∂P ≤ (K * τ) ^ 2 := by
    refine integral_norm_sq_le_of_lintegral hA2 (by positivity) ?_
    have h := lintegral_cell_sq_eq (ℱ := ℱ) hRm hRq (A := fun _ => (0 : H))
      stronglyMeasurable_const.aestronglyMeasurable (memLp_const 0)
    simp only [zero_sub, enorm_neg] at h
    have h' : ENNReal.ofReal τ * ∫⁻ ω, ‖cellAvg ℱ P R a b ω‖ₑ ^ 2 ∂P
        ≤ ENNReal.ofReal τ * ENNReal.ofReal ((K * τ) ^ 2) := by
      rw [← ENNReal.ofReal_mul hτ0.le]
      exact (le_self_add.trans h.ge).trans hRc
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hτ0).ne'
      ENNReal.ofReal_ne_top).mp h'
  -- the conditional cell average is `M` plus the remainder
  have hdec : cellAvg ℱ P V a b =ᵐ[P] fun ω => M ω + cellAvg ℱ P R a b ω := by
    have he : (fun ω => ∫ s in Set.Icc a b, R ω s)
        =ᵐ[P] (fun ω => ∫ s in Set.Icc a b, Ψ ω s) - τ • fun ω => Ψ ω a := by
      filter_upwards [ae_memLp_section hΨ hΨc] with ω h1
      simp only [hR, Pi.sub_apply, Pi.smul_apply]
      rw [integral_sub (h1.integrable one_le_two) (integrable_const _), setIntegral_const,
        Real.volume_real_Icc, max_eq_left hτ0.le]
    filter_upwards [condExp_congr_ae (m := ℱ a) he,
      condExp_sub ((memLp_setIntegral_Icc hΨ hΨc).integrable one_le_two)
        ((hΨa.integrable one_le_two).smul τ) (ℱ a),
      condExp_smul (𝕜 := ℝ) (μ := P) τ (fun ω => Ψ ω a) (ℱ a), hproj] with ω h1 h2 h3 h4
    simp only [cellAvg, Pi.smul_apply]
    rw [h1, h2, Pi.sub_apply, h3, Pi.smul_apply, h4, smul_sub, smul_smul,
      inv_mul_cancel₀ hτ0.ne', one_smul]
    abel
  have hMB : √(∫ ω, ‖M ω‖ ^ 2 ∂P) ≤ B := by
    rw [← Real.sqrt_sq hB0]
    exact Real.sqrt_le_sqrt ((integral_norm_condExp_sq_le (ℱ.le a) hΨa).trans
      (integral_norm_sq_le_of_lintegral hΨa (sq_nonneg B) (hB a haT)))
  have hAK : √(∫ ω, ‖cellAvg ℱ P R a b ω‖ ^ 2 ∂P) ≤ K * τ := by
    rw [← Real.sqrt_sq (mul_nonneg hK0 hτ0.le)]
    exact Real.sqrt_le_sqrt hA
  have hcross : -(B * (K * τ)) ≤ ∫ ω, inner ℝ (M ω) (cellAvg ℱ P R a b ω) ∂P := by
    refine neg_le_of_neg_le ((neg_le_abs _).trans
      ((abs_integral_inner_le_sqrt hM2 hA2).trans ?_))
    gcongr
  have hexp : ∫ ω, ‖cellAvg ℱ P V a b ω‖ ^ 2 ∂P
      = ∫ ω, ‖M ω‖ ^ 2 ∂P + 2 * ∫ ω, inner ℝ (M ω) (cellAvg ℱ P R a b ω) ∂P
        + ∫ ω, ‖cellAvg ℱ P R a b ω‖ ^ 2 ∂P := by
    have i1 : Integrable (fun ω => ‖M ω‖ ^ 2) P := hM2.integrable_norm_pow two_ne_zero
    have i2 : Integrable (fun ω => 2 * inner ℝ (M ω) (cellAvg ℱ P R a b ω)) P :=
      (integrable_inner_of_memLp hM2 hA2).const_mul 2
    have i3 : Integrable (fun ω => ‖cellAvg ℱ P R a b ω‖ ^ 2) P :=
      hA2.integrable_norm_pow two_ne_zero
    have i12 : Integrable
        (fun ω => ‖M ω‖ ^ 2 + 2 * inner ℝ (M ω) (cellAvg ℱ P R a b ω)) P := i1.add i2
    rw [← integral_const_mul, ← integral_add i1 i2, ← integral_add i12 i3]
    refine integral_congr_ae (hdec.mono fun ω hω => ?_)
    simp only [hω]
    exact norm_add_sq_real _ _
  have hnn : 0 ≤ ∫ ω, ‖cellAvg ℱ P R a b ω‖ ^ 2 ∂P := integral_nonneg fun ω => by positivity
  rw [hexp]
  linarith

/-- **The cell error of a weak projection.** On a cell `[a, b] ⊆ [0, T]` of length `τ` the error
`𝔼 ∫_a^b ‖V_s − V̌‖² ds` is at most `τ (e_b − e_a) + 4 B K τ²`, with
`e_t = 𝔼‖𝔼[Ψ_t | ℱ_t]‖²`, and this bound is nonnegative. -/
theorem lintegral_cell_sq_sub_le_of_projection (hT : 0 < T) (hB0 : 0 ≤ B) (hK0 : 0 ≤ K)
    (hV : StronglyMeasurable (Function.uncurry V)) (hVp : ProgressivelyMeasurable ℱ V)
    (hVq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤)
    (hΨ : StronglyMeasurable (Function.uncurry Ψ))
    (hB : ∀ t ∈ Set.Icc 0 T, ∫⁻ ω, ‖Ψ ω t‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (B ^ 2))
    (hK : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      ∫⁻ ω, ‖Ψ ω t - Ψ ω s‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal ((K * (t - s)) ^ 2))
    (hproj : ∀ p q, 0 ≤ p → p < q → q ≤ T →
      P[fun ω => ∫ s in Set.Icc p q, V ω s | ℱ p]
        =ᵐ[P] P[fun ω => ∫ s in Set.Icc p q, Ψ ω s | ℱ p])
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T) {r : ℝ}
    (hr : r = (b - a) * (∫ ω, ‖(P[fun ω => Ψ ω b | ℱ b]) ω‖ ^ 2 ∂P
      - ∫ ω, ‖(P[fun ω => Ψ ω a | ℱ a]) ω‖ ^ 2 ∂P) + 4 * B * K * (b - a) ^ 2) :
    0 ≤ r ∧ ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖V ω s - cellAvg ℱ P V a b ω‖ₑ ^ 2 ∂volume ∂P
      ≤ ENNReal.ofReal r := by
  have hτ0 : 0 < b - a := sub_pos.mpr hab
  have hVc : ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤ :=
    (lintegral_mono fun _ => lintegral_mono_set (Set.Icc_subset_Icc ha hb)).trans_lt hVq
  have hup := integral_cell_sq_le_of_projection hT hB0 hK0 hV hVp hVq hΨ hB hK hproj ha hab.le hb
  have hlo := mul_le_mul_of_nonneg_left (le_integral_cellAvg_sq_of_projection hB0 hK0 hV hVc hΨ
    hB hK (hproj a b ha hab hb) ha hab hb) hτ0.le
  set v2 := ∫ p, ‖V p.1 p.2‖ ^ 2 ∂(P.prod (volume.restrict (Set.Icc a b))) with hv2
  set y := ∫ ω, ‖cellAvg ℱ P V a b ω‖ ^ 2 ∂P with hy
  have hy0 : 0 ≤ (b - a) * y := mul_nonneg hτ0.le (integral_nonneg fun ω => by positivity)
  have hpyth := lintegral_cell_sq_eq (ℱ := ℱ) hV hVc (A := fun _ => (0 : H))
    stronglyMeasurable_const.aestronglyMeasurable (memLp_const 0)
  simp only [zero_sub, enorm_neg] at hpyth
  rw [← lintegral_prod_restrict_enorm_sq hV,
    lintegral_enorm_sq_eq_ofReal (memLp_prod_restrict hV hVc),
    lintegral_enorm_sq_eq_ofReal (memLp_cellAvg hV hVc), ← ENNReal.ofReal_mul hτ0.le, ← hv2,
    ← hy] at hpyth
  simp_rw [enorm_sub_rev (V _ _)]
  set δ := ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖cellAvg ℱ P V a b ω - V ω s‖ₑ ^ 2 ∂volume ∂P
  have hle : (b - a) * y ≤ v2 :=
    (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun p => by positivity)).mp
      (le_self_add.trans hpyth.ge)
  have hvr : v2 - (b - a) * y ≤ r := by rw [hr]; nlinarith
  have hδ : δ = ENNReal.ofReal (v2 - (b - a) * y) := by
    rw [ENNReal.ofReal_sub _ hy0, hpyth]
    exact (ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top).symm
  exact ⟨(sub_nonneg.mpr hle).trans hvr, hδ ▸ ENNReal.ofReal_le_ofReal hvr⟩

end Cell

/-! ### The rate -/

/-- **The cell-projection rate of the projection of a Lipschitz family.** Let `V` be a
progressively measurable process of finite energy on `[0, T]` with values in a real Hilbert
space, and `Ψ` a jointly measurable family with `𝔼‖Ψ_t‖² ≤ B²` and
`𝔼‖Ψ_t − Ψ_s‖² ≤ (K (t − s))²` for `0 ≤ s ≤ t ≤ T`. If the conditional cell integrals of `V`
and `Ψ` agree on every cell of `[0, T]`, then on the uniform grid with `N` steps

`∑_{i < N} 𝔼 ∫_{t_i}^{t_{i+1}} ‖V_s − V̌_i‖² ds ≤ (B² + 4 B K T) T / N`. -/
theorem cellDefect_le_of_projection [IsFiniteMeasure P] (hT : 0 < T) (hB0 : 0 ≤ B) (hK0 : 0 ≤ K)
    (hV : StronglyMeasurable (Function.uncurry V)) (hVp : ProgressivelyMeasurable ℱ V)
    (hVq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤)
    (hΨ : StronglyMeasurable (Function.uncurry Ψ))
    (hB : ∀ t ∈ Set.Icc 0 T, ∫⁻ ω, ‖Ψ ω t‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (B ^ 2))
    (hK : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      ∫⁻ ω, ‖Ψ ω t - Ψ ω s‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal ((K * (t - s)) ^ 2))
    (hproj : ∀ p q, 0 ≤ p → p < q → q ≤ T →
      P[fun ω => ∫ s in Set.Icc p q, V ω s | ℱ p]
        =ᵐ[P] P[fun ω => ∫ s in Set.Icc p q, Ψ ω s | ℱ p]) (N : ℕ) :
    cellDefect ℱ P T N V ≤ ENNReal.ofReal ((B ^ 2 + 4 * B * K * T) * (T / N)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [cellDefect]
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set τ := T / N with hτ
  have hτ0 : 0 < τ := div_pos hT hNr
  set e : ℝ → ℝ := fun t => ∫ ω, ‖(P[fun ω => Ψ ω t | ℱ t]) ω‖ ^ 2 ∂P with he
  set r : ℕ → ℝ := fun i =>
    τ * (e (gridPt T N (i + 1)) - e (gridPt T N i)) + 4 * B * K * τ ^ 2 with hr
  have hcell : ∀ i ∈ Finset.range N, 0 ≤ r i ∧
      ∫⁻ ω, ∫⁻ s in Set.Icc (gridPt T N i) (gridPt T N (i + 1)),
        ‖V ω s - cellAvg ℱ P V (gridPt T N i) (gridPt T N (i + 1)) ω‖ₑ ^ 2 ∂volume ∂P
          ≤ ENNReal.ofReal (r i) := by
    intro i hi
    have hlt : gridPt T N i < gridPt T N (i + 1) := by
      rw [gridPt_succ]
      linarith
    refine lintegral_cell_sq_sub_le_of_projection hT hB0 hK0 hV hVp hVq hΨ hB hK hproj
      (gridPt_nonneg hT.le N i) hlt (gridPt_le hT.le (Finset.mem_range.mp hi)) ?_
    rw [gridPt_succ_sub]
  have hTm : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  have hΨT : MemLp (fun ω => Ψ ω T) 2 P := memLp_section_of_le hΨ (hB T hTm)
  have heT : e T ≤ B ^ 2 := (integral_norm_condExp_sq_le (ℱ.le T) hΨT).trans
    (integral_norm_sq_le_of_lintegral hΨT (sq_nonneg B) (hB T hTm))
  have he0 : 0 ≤ e 0 := integral_nonneg fun ω => by positivity
  refine (Finset.sum_le_sum fun i hi => (hcell i hi).2).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i hi => (hcell i hi).1]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsum : ∑ i ∈ Finset.range N, r i = τ * (e T - e 0) + N * (4 * B * K * τ ^ 2) := by
    rw [hr, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_range_sub fun i => e (gridPt T N i), gridPt_self T hN.ne', gridPt_zero,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hNτ : (N : ℝ) * τ = T := by rw [hτ]; field_simp
  rw [hsum, show (N : ℝ) * (4 * B * K * τ ^ 2) = 4 * B * K * (N * τ) * τ by ring, hNτ]
  nlinarith

end LevyStochCalc.BSDEJ.HilbertCell
