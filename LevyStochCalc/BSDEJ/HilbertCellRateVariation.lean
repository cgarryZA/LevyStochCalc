/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.BSDEJ.HilbertCellResidual

/-!
# The cell defect of the projection of a family of bounded variation

Let `Ψ` be a family of random variables with values in a real Hilbert space, not assumed adapted,
of bounded variation as a map from `[0, T]` to `L²(P)`: `‖Ψ_0‖ ≤ B` and
`‖Ψ_t − Ψ_s‖ ≤ g(t) − g(s)` for `0 ≤ s ≤ t ≤ T`. Let `V` be a progressively measurable process of
finite energy whose conditional cell integrals agree with those of `Ψ`. Then the cell defect of
`V` on the uniform grid with `N` steps is at most `(B + g(T) − g(0))² T / N`.

Let `W` be the residual of the conditional cell averages of `V`, `R` its energy, which is the cell
defect, and `τ = T / N`. Since `W` is progressively measurable and orthogonal to the cell averages,
`R = 𝔼 ∫_0^T ⟪Ψ_s, W_s⟫ ds`. Summation by parts against the tail integrals `X_u = ∫_u^T W_s ds`,
for which `𝔼‖X_u‖² ≤ τ R`, bounds the right-hand side by `(B + g(T) − g(0)) √(τ R)`.

## Main statements

* `cellDefect_le_of_projection_variation` — the rate.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LevyStochCalc.BSDEJ.HilbertCell

open LevyStochCalc.Probability (ProgressivelyMeasurable)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {ℱ : Filtration ℝ mΩ} {P : Measure Ω} {T : ℝ}
  {N : ℕ} {V W Ψ : Ω → ℝ → H} {B R : ℝ} {g : ℝ → ℝ}

omit [CompleteSpace H] in
/-- The Cauchy–Schwarz inequality with bounds on the squared norms. -/
theorem abs_integral_inner_le_of_le {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {f h : α → H} (hf : MemLp f 2 μ) (hh : MemLp h 2 μ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hfx : ∫⁻ z, ‖f z‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (x ^ 2))
    (hhy : ∫⁻ z, ‖h z‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (y ^ 2)) :
    |∫ z, inner ℝ (f z) (h z) ∂μ| ≤ x * y := by
  refine (abs_integral_inner_le_sqrt hf hh).trans ?_
  have h1 := Real.sqrt_le_sqrt (integral_norm_sq_le_of_lintegral hf (sq_nonneg x) hfx)
  have h2 := Real.sqrt_le_sqrt (integral_norm_sq_le_of_lintegral hh (sq_nonneg y) hhy)
  rw [Real.sqrt_sq hx] at h1
  rw [Real.sqrt_sq hy] at h2
  gcongr

/-- **The pairing of a family of bounded variation with a process of small tail integrals.** If
`‖Ψ_0‖ ≤ B`, `‖Ψ_t − Ψ_s‖ ≤ g(t) − g(s)` and `𝔼‖∫_u^T W‖² ≤ C²` for `u ∈ [0, T]`, then
`𝔼 ∫_0^T ⟪Ψ_s, W_s⟫ ds ≤ (B + g(T) − g(0)) C`. -/
theorem integral_inner_le_of_variation [IsFiniteMeasure P] (hT : 0 < T) (hB0 : 0 ≤ B)
    (hΨ : StronglyMeasurable (Function.uncurry Ψ))
    (hB : ∫⁻ ω, ‖Ψ ω 0‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (B ^ 2)) (hg : MonotoneOn g (Set.Icc 0 T))
    (hvar : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      ∫⁻ ω, ‖Ψ ω t - Ψ ω s‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal ((g t - g s) ^ 2))
    (hΨt : ∀ t ∈ Set.Icc 0 T, MemLp (fun ω => Ψ ω t) 2 P)
    (hΨq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖Ψ ω s‖ₑ ^ 2 ∂volume ∂P < ⊤)
    (hW : StronglyMeasurable (Function.uncurry W)) (hR0 : 0 ≤ R)
    (hWq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖W ω s‖ₑ ^ 2 ∂volume ∂P ≤ ENNReal.ofReal (R ^ 2))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ u ∈ Set.Icc 0 T,
      ∫⁻ ω, ‖∫ s in Set.Icc u T, W ω s‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (C ^ 2)) :
    ∫ p, inner ℝ (Ψ p.1 p.2) (W p.1 p.2) ∂(P.prod (volume.restrict (Set.Icc 0 T)))
      ≤ (B + (g T - g 0)) * C := by
  have hWq' := hWq.trans_lt ENNReal.ofReal_lt_top
  have hΨL := memLp_prod_restrict hΨ hΨq
  have hWL := memLp_prod_restrict hW hWq'
  set X : ℝ → Ω → H := fun u ω => ∫ s in Set.Icc u T, W ω s with hX
  have hX2 : ∀ u ∈ Set.Icc 0 T, MemLp (X u) 2 P := fun u hu =>
    memLp_setIntegral_Icc hW ((lintegral_mono fun _ => lintegral_mono_set
      (Set.Icc_subset_Icc hu.1 le_rfl)).trans_lt hWq')
  -- the bound on a partition of `M` steps
  have key : ∀ M : ℕ, M ≠ 0 →
      ∫ p, inner ℝ (Ψ p.1 p.2) (W p.1 p.2) ∂(P.prod (volume.restrict (Set.Icc 0 T)))
        ≤ (B + (g T - g 0)) * C + √(T / M) * R * (g T - g 0) := by
    intro M hM
    have hh0 : 0 ≤ T / M := div_nonneg hT.le (Nat.cast_nonneg M)
    set u : ℕ → ℝ := gridPt T M with hu
    have hu0 : u 0 = 0 := gridPt_zero T M
    have huM : u M = T := gridPt_self T hM
    have hmem : ∀ j, j ≤ M → u j ∈ Set.Icc 0 T := fun j hj =>
      ⟨gridPt_nonneg hT.le M j, gridPt_le hT.le hj⟩
    have hustep : ∀ j, u j ≤ u (j + 1) := fun j => gridPt_mono hT.le M (Nat.le_succ j)
    set p : ℕ → ℕ → ℝ := fun j k => ∫ ω, inner ℝ (Ψ ω (u j)) (X (u k) ω) ∂P with hp
    -- one cell of the partition
    have hcell : ∀ j ∈ Finset.range M,
        ∫ q, inner ℝ (Ψ q.1 q.2) (W q.1 q.2)
            ∂(P.prod (volume.restrict (Set.Icc (u j) (u (j + 1)))))
          ≤ (p j j - p j (j + 1)) + √(T / M) * R * (g (u (j + 1)) - g (u j)) := by
      intro j hj
      have hjM := Finset.mem_range.mp hj
      have hj1 := hmem j hjM.le
      have hj2 := hmem (j + 1) hjM
      have hsub : Set.Icc (u j) (u (j + 1)) ⊆ Set.Icc 0 T := Set.Icc_subset_Icc hj1.1 hj2.2
      have hΔ : 0 ≤ g (u (j + 1)) - g (u j) := sub_nonneg.mpr (hg hj1 hj2 (hustep j))
      set μ := P.prod (volume.restrict (Set.Icc (u j) (u (j + 1)))) with hμ
      have hle : μ ≤ P.prod (volume.restrict (Set.Icc 0 T)) :=
        prod_restrict_mono measurableSet_Icc hsub
      have hWc : ∫⁻ ω, ∫⁻ s in Set.Icc (u j) (u (j + 1)), ‖W ω s‖ₑ ^ 2 ∂volume ∂P
          ≤ ENNReal.ofReal (R ^ 2) :=
        (lintegral_mono fun _ => lintegral_mono_set hsub).trans hWq
      have hWμ : MemLp (fun q : Ω × ℝ => W q.1 q.2) 2 μ := hWL.mono_measure hle
      have hΨμ : MemLp (fun q : Ω × ℝ => Ψ q.1 q.2) 2 μ := hΨL.mono_measure hle
      have hΨj : MemLp (fun q : Ω × ℝ => Ψ q.1 (u j)) 2 μ := (hΨt _ hj1).comp_fst _
      have hDm : StronglyMeasurable (Function.uncurry fun ω s => Ψ ω s - Ψ ω (u j)) :=
        hΨ.sub (hΨ.comp_measurable (measurable_fst.prodMk measurable_const))
      have hDμ : MemLp (fun q : Ω × ℝ => Ψ q.1 q.2 - Ψ q.1 (u j)) 2 μ := hΨμ.sub hΨj
      have hDc : ∫⁻ q, ‖Ψ q.1 q.2 - Ψ q.1 (u j)‖ₑ ^ 2 ∂μ
          ≤ ENNReal.ofReal ((√(T / M) * (g (u (j + 1)) - g (u j))) ^ 2) := by
        rw [hμ, lintegral_prod_restrict_enorm_sq hDm, mul_pow, Real.sq_sqrt hh0,
          ← gridPt_succ_sub T M j]
        refine lintegral_cell_le_of_forall_le hDm (hustep j) fun s hs => ?_
        refine (hvar (u j) s hj1.1 hs.1 (hs.2.trans hj2.2)).trans (ENNReal.ofReal_le_ofReal ?_)
        have h1 := hg hj1 (hsub hs) hs.1
        have h2 := hg (hsub hs) hj2 hs.2
        exact pow_le_pow_left₀ (sub_nonneg.mpr h1) (by linarith) 2
      have herr := (le_abs_self _).trans (abs_integral_inner_le_of_le hDμ hWμ
        (mul_nonneg (Real.sqrt_nonneg _) hΔ) hR0 hDc
        (by rwa [hμ, lintegral_prod_restrict_enorm_sq hW]))
      have hmain : ∫ q, inner ℝ (Ψ q.1 (u j)) (W q.1 q.2) ∂μ = p j j - p j (j + 1) := by
        simp_rw [real_inner_comm (W _ _)]
        rw [hμ, integral_inner_cell_fst hW (hWc.trans_lt ENNReal.ofReal_lt_top) (hΨt _ hj1), hp]
        simp only
        rw [← integral_sub (integrable_inner_of_memLp (hΨt _ hj1) (hX2 _ hj1))
          (integrable_inner_of_memLp (hΨt _ hj1) (hX2 _ hj2))]
        refine integral_congr_ae ?_
        filter_upwards [ae_setIntegral_Icc_add hW ((lintegral_mono fun _ => lintegral_mono_set
          (Set.Icc_subset_Icc hj1.1 le_rfl)).trans_lt hWq') (hustep j) hj2.2] with ω hω
        rw [← inner_sub_right]
        simp only [hX]
        rw [hω, add_sub_cancel_right]
      have hsplit : ∫ q, inner ℝ (Ψ q.1 q.2) (W q.1 q.2) ∂μ
          = ∫ q, inner ℝ (Ψ q.1 (u j)) (W q.1 q.2) ∂μ
            + ∫ q, inner ℝ (Ψ q.1 q.2 - Ψ q.1 (u j)) (W q.1 q.2) ∂μ := by
        rw [← integral_add (integrable_inner_of_memLp hΨj hWμ)
          (integrable_inner_of_memLp hDμ hWμ)]
        refine integral_congr_ae (ae_of_all _ fun q => ?_)
        simp only [inner_sub_left]
        ring
      rw [hsplit, hmain]
      linarith
    -- summation by parts
    have hparts : ∀ m, m ≤ M → ∑ j ∈ Finset.range m, (p j j - p j (j + 1))
        ≤ p 0 0 - p m m + (g (u m) - g (u 0)) * C := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ]
        have h1 := hmem m (Nat.le_of_succ_le hm)
        have h2 := hmem (m + 1) hm
        have hjump : p (m + 1) (m + 1) - p m (m + 1) ≤ (g (u (m + 1)) - g (u m)) * C := by
          rw [hp]
          simp only
          rw [← integral_sub (integrable_inner_of_memLp (hΨt _ h2) (hX2 _ h2))
            (integrable_inner_of_memLp (hΨt _ h1) (hX2 _ h2))]
          simp_rw [← inner_sub_left]
          exact (le_abs_self _).trans (abs_integral_inner_le_of_le
            ((hΨt _ h2).sub (hΨt _ h1)) (hX2 _ h2)
            (sub_nonneg.mpr (hg h1 h2 (hustep m))) hC0 (hvar _ _ h1.1 (hustep m) h2.2)
            (hC _ h2))
        have := ih (Nat.le_of_succ_le hm)
        linarith
    have hfirst : p 0 0 ≤ B * C := by
      have h1 := hmem 0 (Nat.zero_le M)
      exact (le_abs_self _).trans (abs_integral_inner_le_of_le (hΨt _ h1) (hX2 _ h1) hB0 hC0
        (by rw [hu0]; exact hB) (hC _ h1))
    have hlast : p M M = 0 := by
      simp only [hp, hX, huM, Set.Icc_self, Measure.restrict_singleton, Real.volume_singleton,
        zero_smul, integral_zero_measure, inner_zero_right, integral_zero]
    rw [prod_restrict_eq_sum hT.le hM, integral_finsetSum_measure fun j hj =>
      (integrable_inner_of_memLp hΨL hWL).mono_measure (prod_restrict_mono measurableSet_Icc
        (Icc_gridPt_subset hT.le (Finset.mem_range.mp hj)))]
    refine (Finset.sum_le_sum hcell).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub fun j => g (u j), hu0, huM]
    have h := hparts M le_rfl
    rw [hu0, huM, hlast] at h
    linarith
  -- pass to the limit in the partition
  have hlim : Tendsto (fun M : ℕ => (B + (g T - g 0)) * C + √(T / M) * R * (g T - g 0)) atTop
      (𝓝 ((B + (g T - g 0)) * C + √0 * R * (g T - g 0))) :=
    ((((Real.continuous_sqrt.tendsto 0).comp
      (tendsto_const_div_atTop_nhds_zero_nat T)).mul_const R).mul_const _).const_add _
  rw [Real.sqrt_zero, zero_mul, zero_mul, add_zero] at hlim
  exact ge_of_tendsto hlim ((eventually_ne_atTop 0).mono key)

/-- **The cell-projection rate of the projection of a family of bounded variation.** Let `V` be a
progressively measurable process of finite energy on `[0, T]` with values in a real Hilbert
space, and `Ψ` a jointly measurable family with `𝔼‖Ψ_0‖² ≤ B²` and
`𝔼‖Ψ_t − Ψ_s‖² ≤ (g(t) − g(s))²` for `0 ≤ s ≤ t ≤ T`, `g` nondecreasing. If the conditional cell
integrals of `V` and `Ψ` agree on every cell of `[0, T]`, then on the uniform grid with `N` steps

`∑_{i < N} 𝔼 ∫_{t_i}^{t_{i+1}} ‖V_s − V̌_i‖² ds ≤ (B + g(T) − g(0))² T / N`.

A family with `𝔼‖Ψ_t − Ψ_s‖² ≤ (K (t − s))²` is the case `g(t) = K t`. -/
theorem cellDefect_le_of_projection_variation [IsFiniteMeasure P] (hT : 0 < T) (hB0 : 0 ≤ B)
    (hV : StronglyMeasurable (Function.uncurry V)) (hVp : ProgressivelyMeasurable ℱ V)
    (hVq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤)
    (hΨ : StronglyMeasurable (Function.uncurry Ψ))
    (hB : ∫⁻ ω, ‖Ψ ω 0‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (B ^ 2)) (hg : MonotoneOn g (Set.Icc 0 T))
    (hvar : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      ∫⁻ ω, ‖Ψ ω t - Ψ ω s‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal ((g t - g s) ^ 2))
    (hproj : ∀ p q, 0 ≤ p → p < q → q ≤ T →
      P[fun ω => ∫ s in Set.Icc p q, V ω s | ℱ p]
        =ᵐ[P] P[fun ω => ∫ s in Set.Icc p q, Ψ ω s | ℱ p]) (N : ℕ) :
    cellDefect ℱ P T N V ≤ ENNReal.ofReal ((B + (g T - g 0)) ^ 2 * (T / N)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp [cellDefect]
  have hN : N ≠ 0 := hNpos.ne'
  have hτ0 : 0 < T / N := div_pos hT (Nat.cast_pos.mpr hNpos)
  have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hTT : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  have hG : 0 ≤ g T - g 0 := sub_nonneg.mpr (hg h0T hTT hT.le)
  -- the family is bounded in mean square
  have hbd : ∀ t ∈ Set.Icc 0 T, ∫⁻ ω, ‖Ψ ω t‖ₑ ^ 2 ∂P
      ≤ ENNReal.ofReal (√(2 * (g T - g 0) ^ 2 + 2 * B ^ 2) ^ 2) := by
    intro t ht
    have hm : ∀ s, StronglyMeasurable fun ω => Ψ ω s := fun s =>
      hΨ.comp_measurable (measurable_id.prodMk measurable_const)
    rw [Real.sq_sqrt (by positivity)]
    calc ∫⁻ ω, ‖Ψ ω t‖ₑ ^ 2 ∂P
        ≤ ∫⁻ ω, (2 * ‖Ψ ω t - Ψ ω 0‖ₑ ^ 2 + 2 * ‖Ψ ω 0‖ₑ ^ 2) ∂P := by
          refine lintegral_mono fun ω => ?_
          have h := enorm_add_sq_le (Ψ ω t - Ψ ω 0) (Ψ ω 0)
          rwa [sub_add_cancel] at h
      _ = 2 * ∫⁻ ω, ‖Ψ ω t - Ψ ω 0‖ₑ ^ 2 ∂P + 2 * ∫⁻ ω, ‖Ψ ω 0‖ₑ ^ 2 ∂P :=
          lintegral_two_mul_add (((hm t).sub (hm 0)).enorm.pow_const 2).aemeasurable
            ((hm 0).enorm.pow_const 2).aemeasurable
      _ ≤ 2 * ENNReal.ofReal ((g T - g 0) ^ 2) + 2 * ENNReal.ofReal (B ^ 2) := by
          gcongr
          refine (hvar 0 t le_rfl ht.1 ht.2).trans (ENNReal.ofReal_le_ofReal ?_)
          have h1 := hg h0T ht ht.1
          have h2 := hg ht hTT ht.2
          exact pow_le_pow_left₀ (sub_nonneg.mpr h1) (by linarith) 2
      _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
          norm_num
  have hΨt : ∀ t ∈ Set.Icc 0 T, MemLp (fun ω => Ψ ω t) 2 P := fun t ht =>
    memLp_section_of_le hΨ (hbd t ht)
  have hΨq := (lintegral_cell_le_of_forall_le hΨ hT.le hbd).trans_lt ENNReal.ofReal_lt_top
  -- the residual
  set W := cellResidual ℱ P T N V with hWdef
  have hW : StronglyMeasurable (Function.uncurry W) := stronglyMeasurable_cellResidual hV
  have hWp : ProgressivelyMeasurable ℱ W := progressivelyMeasurable_cellResidual hVp
  have hWe : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖W ω s‖ₑ ^ 2 ∂volume ∂P = cellDefect ℱ P T N V :=
    lintegral_cellResidual_sq hT hN hV
  have hfin : cellDefect ℱ P T N V < ⊤ := (cellDefect_le hT.le hV hVq).trans_lt hVq
  have hWq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖W ω s‖ₑ ^ 2 ∂volume ∂P < ⊤ := hWe ▸ hfin
  have h0 := fun i (hi : i < N) => condExp_cell_cellResidual (ℱ := ℱ) (P := P) hT hN hV hVq hi
  set D := (cellDefect ℱ P T N V).toReal with hD
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hDe : cellDefect ℱ P T N V = ENNReal.ofReal (√D ^ 2) := by
    rw [Real.sq_sqrt hD0, hD, ENNReal.ofReal_toReal hfin.ne]
  have hWL := memLp_prod_restrict hW hWq
  have hVL := memLp_prod_restrict hV hVq
  -- the energy of the residual is its pairing with the family
  have henergy : ∫ p, ‖W p.1 p.2‖ ^ 2 ∂(P.prod (volume.restrict (Set.Icc 0 T))) = D := by
    have h := lintegral_enorm_sq_eq_ofReal hWL
    rw [lintegral_prod_restrict_enorm_sq hW, hWe] at h
    rw [hD, h, ENNReal.toReal_ofReal (integral_nonneg fun p => by positivity)]
  have hself : D = ∫ p, inner ℝ (V p.1 p.2) (W p.1 p.2)
      ∂(P.prod (volume.restrict (Set.Icc 0 T))) := by
    have hVW : MemLp (fun p : Ω × ℝ => V p.1 p.2 - W p.1 p.2) 2
        (P.prod (volume.restrict (Set.Icc 0 T))) := hVL.sub hWL
    have hdiff : ∫ p, inner ℝ (V p.1 p.2 - W p.1 p.2) (W p.1 p.2)
        ∂(P.prod (volume.restrict (Set.Icc 0 T))) = 0 := by
      rw [prod_restrict_eq_sum hT.le hN, integral_finsetSum_measure fun i hi =>
        (integrable_inner_of_memLp hVW hWL).mono_measure
          (prod_restrict_mono measurableSet_Icc
            (Icc_gridPt_subset hT.le (Finset.mem_range.mp hi)))]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [← integral_inner_cell_eq_zero (ℱ := ℱ) hW
        ((lintegral_cell_le_horizon hT.le hi' W).trans_lt hWq) (h0 i hi')
        (stronglyMeasurable_cellAvg (V := V) (b := gridPt T N (i + 1))).aestronglyMeasurable
        (memLp_cellAvg hV ((lintegral_cell_le_horizon hT.le hi' V).trans_lt hVq)),
        Measure.restrict_congr_set (Ico_ae_eq_Icc (μ := volume)).symm]
      refine integral_congr_ae ?_
      have hae : ∀ᵐ p ∂(P.prod (volume.restrict (Set.Ico (gridPt T N i) (gridPt T N (i + 1))))),
          p.2 ∈ Set.Ico (gridPt T N i) (gridPt T N (i + 1)) :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ico)
      filter_upwards [hae] with p hp
      rw [real_inner_comm, hWdef, cellResidual_of_mem hT hN hi' hp, sub_sub_cancel]
    simp_rw [inner_sub_left] at hdiff
    rw [integral_sub (integrable_inner_of_memLp hVL hWL) (integrable_inner_of_memLp hWL hWL)]
      at hdiff
    simp_rw [real_inner_self_eq_norm_sq] at hdiff
    rw [henergy] at hdiff
    linarith
  rw [integral_inner_eq_of_condExp_cell_eq hT hV hΨ hVq hΨq hproj hW hWp hWq le_rfl le_rfl]
    at hself
  have hbound := integral_inner_le_of_variation (R := √D) (C := √(T / N) * √D) hT hB0 hΨ hB hg
    hvar hΨt hΨq hW (Real.sqrt_nonneg _) (by rw [hWe, ← hDe]) (by positivity) fun u hu => by
      refine (lintegral_tail_sq_le hT hN hW hWp hWq h0 hu).trans ?_
      rw [mul_pow, Real.sq_sqrt hτ0.le, ENNReal.ofReal_mul hτ0.le, ← hDe, ← hWe]
      gcongr
      exact hu.1
  rw [← hself] at hbound
  -- cancel one factor `√D`
  have hx : √D ≤ (B + (g T - g 0)) * √(T / N) := by
    rcases (Real.sqrt_nonneg D).eq_or_lt with hz | hpos
    · rw [← hz]; positivity
    · refine le_of_mul_le_mul_right ?_ hpos
      rw [Real.mul_self_sqrt hD0]
      linarith
  rw [hDe]
  refine ENNReal.ofReal_le_ofReal ?_
  calc √D ^ 2 ≤ ((B + (g T - g 0)) * √(T / N)) ^ 2 := by gcongr
    _ = (B + (g T - g 0)) ^ 2 * (T / N) := by rw [mul_pow, Real.sq_sqrt hτ0.le]

end LevyStochCalc.BSDEJ.HilbertCell
