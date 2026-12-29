/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.BSDEJ.HilbertCellDifference
import LevyStochCalc.BSDEJ.HilbertCellProjectionBound

/-!
# The projection on a cell of a variable constant in time

Let `V` be a progressively measurable Hilbert-valued process of finite energy, let `Φ` be a square
integrable variable, and suppose that on a cell `(p, q]`

`𝔼[∫_r^q V_s ds | ℱ_r] = (q − r) 𝔼[Φ | ℱ_r]` for `p ≤ r < q`,

so that `V` is on the cell the optional projection of `Φ`. For every square-integrable `c`
measurable at time `p`,

`𝔼 ∫_p^q ‖V_s − c‖² ds ≤ (q − p) 𝔼‖Φ − c‖²`.

## Main statements

* `progressivelyMeasurable_indicator_Ioc_const` — the process `1_{(p, q]}(s) c`.
* `lintegral_cell_sub_sq_le_of_condExp_tail` — the bound.
-/

open MeasureTheory Filter
open scoped ENNReal

namespace LevyStochCalc.BSDEJ.HilbertCell

open LevyStochCalc.Probability (ProgressivelyMeasurable)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {H : Type*} [NormedAddCommGroup H]
  {ℱ : Filtration ℝ mΩ} {P : Measure Ω} {T p q : ℝ}

/-- The process `1_{(p, q]}(s) c` is progressively measurable when `c` is measurable at `p`. -/
theorem progressivelyMeasurable_indicator_Ioc_const {c : Ω → H} (hc : StronglyMeasurable[ℱ p] c)
    (q : ℝ) : ProgressivelyMeasurable ℱ fun ω => (Set.Ioc p q).indicator fun _ => c ω := by
  intro t
  letI : MeasurableSpace Ω := ℱ t
  have heq : (fun z : Ω × ℝ => (Set.Iic t).indicator ((Set.Ioc p q).indicator fun _ => c z.1) z.2)
      = (Prod.snd ⁻¹' (Set.Iic t ∩ Set.Ioc p q)).indicator fun z : Ω × ℝ => c z.1 := by
    funext z
    by_cases h1 : z.2 ∈ Set.Iic t <;> by_cases h2 : z.2 ∈ Set.Ioc p q <;>
      simp [h1, h2]
  rw [heq]
  rcases le_or_gt t p with h | h
  · have he : Set.Iic t ∩ Set.Ioc p q = ∅ :=
      Set.eq_empty_of_forall_notMem fun s hs => absurd (hs.2.1.trans_le hs.1) (not_lt.mpr h)
    simp only [he, Set.preimage_empty, Set.indicator_empty]
    exact stronglyMeasurable_const
  · exact ((hc.mono (ℱ.mono h.le)).comp_measurable measurable_fst).indicator
      (measurable_snd (measurableSet_Iic.inter measurableSet_Ioc))

variable [InnerProductSpace ℝ H] [CompleteSpace H] [IsFiniteMeasure P]
  {V : Ω → ℝ → H} {Φ c : Ω → H}

/-- Vanishing conditional tail integrals on `[p, q]` give vanishing conditional integrals over
every cell of the process cut to `(p, q]`. -/
private theorem condExp_cell_indicator_eq_zero {D : Ω → ℝ → H}
    (hD : StronglyMeasurable (Function.uncurry D))
    (hDq : ∫⁻ ω, ∫⁻ s in Set.Icc p q, ‖D ω s‖ₑ ^ 2 ∂volume ∂P < ⊤)
    (h : ∀ r, p ≤ r → r < q → P[fun ω => ∫ s in Set.Icc r q, D ω s | ℱ r] =ᵐ[P] 0) (a b : ℝ) :
    P[fun ω => ∫ s in Set.Icc a b, (Set.Ioc p q).indicator (D ω) s | ℱ a] =ᵐ[P] 0 := by
  set r := max a p with hr
  set u := min b q with hu
  have hset : ∀ ω, ∫ s in Set.Icc a b, (Set.Ioc p q).indicator (D ω) s
      = ∫ s in Set.Ioc r u, D ω s := fun ω => by
    rw [integral_Icc_eq_integral_Ioc, setIntegral_indicator measurableSet_Ioc,
      Set.Ioc_inter_Ioc]
  simp only [hset]
  rcases le_or_gt u r with hur | hur
  · simp only [Set.Ioc_eq_empty (not_lt.mpr hur), Measure.restrict_empty, integral_zero_measure]
    exact (condExp_zero).eventuallyEq
  have hpr : p ≤ r := le_max_right _ _
  have huq : u ≤ q := min_le_right _ _
  have hint : ∀ x, p ≤ x → Integrable (fun ω => ∫ s in Set.Icc x q, D ω s) P := fun x hx =>
    (memLp_setIntegral_Icc hD ((lintegral_mono fun _ =>
      lintegral_mono_set (Set.Icc_subset_Icc_left hx)).trans_lt hDq)).integrable one_le_two
  have h' : ∀ x, p ≤ x → x ≤ q → P[fun ω => ∫ s in Set.Icc x q, D ω s | ℱ x] =ᵐ[P] 0 := by
    intro x hx hxq
    rcases hxq.eq_or_lt with rfl | hlt
    · have e : ∀ ω, ∫ s in Set.Icc x x, D ω s = 0 := fun ω => by
        rw [integral_Icc_eq_integral_Ioc, Set.Ioc_self, Measure.restrict_empty,
          integral_zero_measure]
      simp only [e]
      exact (condExp_zero).eventuallyEq
    · exact h x hx hlt
  have tower : ∀ x, a ≤ x → p ≤ x → x ≤ q →
      P[fun ω => ∫ s in Set.Icc x q, D ω s | ℱ a] =ᵐ[P] 0 := fun x hax hx hxq =>
    ((condExp_condExp_of_le (ℱ.mono hax) (ℱ.le x)).symm.trans
      (condExp_congr_ae (h' x hx hxq))).trans (condExp_zero).eventuallyEq
  have hdiff : (fun ω => ∫ s in Set.Ioc r u, D ω s) =ᵐ[P]
      (fun ω => ∫ s in Set.Icc r q, D ω s) - fun ω => ∫ s in Set.Icc u q, D ω s := by
    filter_upwards [ae_memLp_section hD hDq] with ω hω
    have hi : IntegrableOn (D ω) (Set.Ioc p q) :=
      (hω.integrable one_le_two).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
    rw [Pi.sub_apply, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← Set.Ioc_union_Ioc_eq_Ioc hur.le huq, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl)
        measurableSet_Ioc (hi.mono_set (Set.Ioc_subset_Ioc hpr huq))
        (hi.mono_set (Set.Ioc_subset_Ioc_left (hpr.trans hur.le))), add_sub_cancel_right]
  have har : a ≤ r := le_max_left _ _
  refine (condExp_congr_ae hdiff).trans ((condExp_sub (hint r hpr)
    (hint u (hpr.trans hur.le)) _).trans ?_)
  filter_upwards [tower r har hpr (hur.le.trans huq),
    tower u (har.trans hur.le) (hpr.trans hur.le) huq] with ω e1 e2
  rw [Pi.sub_apply, e1, e2, Pi.zero_apply, sub_zero]

/-- **The projection on a cell of a variable constant in time**: if
`𝔼[∫_r^q V_s ds | ℱ_r] = 𝔼[(q − r) Φ | ℱ_r]` for `p ≤ r < q`, then for every square-integrable `c`
measurable at time `p`, `𝔼 ∫_p^q ‖V_s − c‖² ds ≤ (q − p) 𝔼‖Φ − c‖²`. -/
theorem lintegral_cell_sub_sq_le_of_condExp_tail
    (hV : StronglyMeasurable (Function.uncurry V)) (hVp : ProgressivelyMeasurable ℱ V)
    (hVq : ∫⁻ ω, ∫⁻ s in Set.Icc 0 T, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤) (hp : 0 ≤ p) (hpq : p < q)
    (hq : q ≤ T) (hΦ : MemLp Φ 2 P) (hc : AEStronglyMeasurable[ℱ p] c P) (hc2 : MemLp c 2 P)
    (h : ∀ r, p ≤ r → r < q →
      P[fun ω => ∫ s in Set.Icc r q, V ω s | ℱ r] =ᵐ[P] P[fun ω => (q - r) • Φ ω | ℱ r]) :
    ∫⁻ ω, ∫⁻ s in Set.Icc p q, ‖V ω s - c ω‖ₑ ^ 2 ∂volume ∂P
      ≤ ENNReal.ofReal (q - p) * ∫⁻ ω, ‖Φ ω - c ω‖ₑ ^ 2 ∂P := by
  have hT : 0 < T := hp.trans_lt (hpq.trans_le hq)
  have hsub : Set.Icc p q ⊆ Set.Icc 0 T := Set.Icc_subset_Icc hp hq
  set c' := hc.mk c
  set Φ' := hΦ.1.mk Φ
  have hcm : StronglyMeasurable[ℱ p] c' := hc.stronglyMeasurable_mk
  have hcm' : StronglyMeasurable c' := hcm.mono (ℱ.le p)
  have hΦm : StronglyMeasurable Φ' := hΦ.1.stronglyMeasurable_mk
  have hcc : c =ᵐ[P] c' := hc.ae_eq_mk
  have hΦΦ : Φ =ᵐ[P] Φ' := hΦ.1.ae_eq_mk
  have hc2' : MemLp c' 2 P := hc2.ae_eq hcc
  have hΦ2' : MemLp Φ' 2 P := hΦ.ae_eq hΦΦ
  set I := ∫⁻ ω, ‖Φ' ω - c' ω‖ₑ ^ 2 ∂P with hI
  have hItop : I ≠ ⊤ := by
    rw [hI, ← eLpNorm_two_sq_eq_lintegral]
    exact (ENNReal.pow_lt_top (hΦ2'.sub hc2').2).ne
  set S : Set ℝ := Set.Ioc p q
  set V' : Ω → ℝ → H := fun ω => S.indicator fun s => V ω s - c' ω with hV'
  set Ψ : Ω → ℝ → H := fun ω => S.indicator fun _ => Φ' ω - c' ω with hΨ'
  have hcut : ∀ {f : Ω → ℝ → H}, StronglyMeasurable (Function.uncurry f) →
      StronglyMeasurable (Function.uncurry fun ω => S.indicator (f ω)) := fun {f} hf => by
    have e : (Function.uncurry fun ω => S.indicator (f ω))
        = (Prod.snd ⁻¹' S).indicator (Function.uncurry f) := by
      funext z
      by_cases hz : z.2 ∈ S <;> simp [Function.uncurry, hz]
    rw [e]
    exact hf.indicator (measurable_snd measurableSet_Ioc)
  have hcu : StronglyMeasurable (Function.uncurry fun ω (_ : ℝ) => c' ω) :=
    hcm'.comp_measurable measurable_fst
  have hΦu : StronglyMeasurable (Function.uncurry fun ω (_ : ℝ) => Φ' ω) :=
    hΦm.comp_measurable measurable_fst
  have hVcm : StronglyMeasurable (Function.uncurry fun ω s => V ω s - c' ω) := hV.sub hcu
  have hΦcm : StronglyMeasurable (Function.uncurry fun ω (_ : ℝ) => Φ' ω - c' ω) := hΦu.sub hcu
  have hconst : ∀ {f : Ω → H}, MemLp f 2 P →
      ∫⁻ ω, ∫⁻ _ in Set.Icc p q, ‖f ω‖ₑ ^ 2 ∂volume ∂P < ⊤ := fun {f} hf => by
    simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← eLpNorm_two_sq_eq_lintegral]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top hf.2) ENNReal.ofReal_lt_top
  have hVcell := (lintegral_mono fun ω =>
    lintegral_mono_set (f := fun s => ‖V ω s‖ₑ ^ 2) hsub).trans_lt hVq
  have hsubfin : ∀ {f g : Ω → ℝ → H}, StronglyMeasurable (Function.uncurry f) →
      ∫⁻ ω, ∫⁻ s in Set.Icc p q, ‖f ω s‖ₑ ^ 2 ∂volume ∂P < ⊤ →
      ∫⁻ ω, ∫⁻ s in Set.Icc p q, ‖g ω s‖ₑ ^ 2 ∂volume ∂P < ⊤ →
      ∫⁻ ω, ∫⁻ s in Set.Icc p q, ‖f ω s - g ω s‖ₑ ^ 2 ∂volume ∂P < ⊤ := by
    intro f g hf hf2 hg2
    refine (lintegral_mono (g := fun ω => 2 * (∫⁻ s in Set.Icc p q, ‖f ω s‖ₑ ^ 2)
      + 2 * ∫⁻ s in Set.Icc p q, ‖g ω s‖ₑ ^ 2) fun ω => ?_).trans_lt ?_
    · have hm : Measurable fun s => 2 * ‖f ω s‖ₑ ^ 2 :=
        ((stronglyMeasurable_section hf ω).enorm.pow_const 2).const_mul 2
      refine (lintegral_mono fun s => enorm_sub_sq_le _ _).trans ?_
      rw [lintegral_add_left hm, lintegral_const_mul' _ _ (by simp),
        lintegral_const_mul' _ _ (by simp)]
    · have hm : Measurable fun ω => 2 * ∫⁻ s in Set.Icc p q, ‖f ω s‖ₑ ^ 2 :=
        (Measurable.lintegral_prod_right' (f := fun z : Ω × ℝ => ‖f z.1 z.2‖ₑ ^ 2)
          (hf.enorm.pow_const 2)).const_mul 2
      rw [lintegral_add_left hm, lintegral_const_mul' _ _ (by simp),
        lintegral_const_mul' _ _ (by simp)]
      exact ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top (by simp) hf2, ENNReal.mul_lt_top (by simp) hg2⟩
  have hcutE : ∀ (f : Ω → ℝ → H) ω, ∫⁻ s in Set.Icc 0 T, ‖S.indicator (f ω) s‖ₑ ^ 2
      = ∫⁻ s in Set.Icc p q, ‖f ω s‖ₑ ^ 2 := fun f ω => by
    have e : ∀ s, ‖S.indicator (f ω) s‖ₑ ^ 2 = S.indicator (fun s => ‖f ω s‖ₑ ^ 2) s := fun s => by
      by_cases hs : s ∈ S <;> simp [hs]
    simp only [e]
    rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Icc_self.trans hsub),
      setLIntegral_congr Ioc_ae_eq_Icc]
  have hbound := lintegral_sq_le_of_projection (P := P) (ℱ := ℱ) (V := V') (Ψ := Ψ)
    (B := √I.toReal) hT (hcut hVcm) ?_ ?_ (hcut hΦcm) (fun t _ => ?_)
    (fun a b _ _ _ => ?_) hp hpq.le hq
  · have e1 : ∫⁻ ω, ∫⁻ s in Set.Icc p q, ‖V ω s - c ω‖ₑ ^ 2 ∂volume ∂P
        = ∫⁻ ω, ∫⁻ s in Set.Icc p q, ‖V' ω s‖ₑ ^ 2 ∂volume ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hcc] with ω hω
      rw [setLIntegral_congr Ioc_ae_eq_Icc.symm, setLIntegral_congr Ioc_ae_eq_Icc.symm]
      refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      simp only [hV', S, Set.indicator_of_mem hs, hω]
    have e2 : ∫⁻ ω, ‖Φ ω - c ω‖ₑ ^ 2 ∂P = I := by
      refine lintegral_congr_ae ?_
      filter_upwards [hcc, hΦΦ] with ω h1 h2
      rw [h1, h2]
    rw [e1, e2]
    refine hbound.trans (le_of_eq ?_)
    rw [Real.sq_sqrt ENNReal.toReal_nonneg, mul_comm, ENNReal.ofReal_mul (sub_nonneg.mpr hpq.le),
      ENNReal.ofReal_toReal hItop]
  · have h1 := (progressivelyMeasurable_indicator_time hVp
      (measurableSet_Ioc (a := p) (b := q))).sub
        (progressivelyMeasurable_indicator_Ioc_const (ℱ := ℱ) hcm q)
    refine (congrArg _ ?_).mp h1
    funext ω s
    by_cases hs : s ∈ S <;> simp [hV', hs, S] at hs ⊢
  · simp only [hV', hcutE fun ω s => V ω s - c' ω]
    exact hsubfin hV hVcell (hconst hc2')
  · rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hItop]
    refine lintegral_mono fun ω => ?_
    by_cases ht : t ∈ S <;> simp [hΨ', ht]
  · set D : Ω → ℝ → H := fun ω s => V ω s - Φ' ω with hD'
    have hD : StronglyMeasurable (Function.uncurry D) := hV.sub hΦu
    have hDq := hsubfin hV hVcell (hconst hΦ2')
    have h0 : ∀ r, p ≤ r → r < q → P[fun ω => ∫ s in Set.Icc r q, D ω s | ℱ r] =ᵐ[P] 0 := by
      intro r hr hrq
      have hrsub : Set.Icc r q ⊆ Set.Icc p q := Set.Icc_subset_Icc_left hr
      have hVr := (lintegral_mono fun ω =>
        lintegral_mono_set (f := fun s => ‖V ω s‖ₑ ^ 2) hrsub).trans_lt hVcell
      have hi : (fun ω => ∫ s in Set.Icc r q, D ω s) =ᵐ[P]
          (fun ω => ∫ s in Set.Icc r q, V ω s) - fun ω => (q - r) • Φ ω := by
        filter_upwards [ae_memLp_section hV hVr, hΦΦ] with ω h1 h2
        rw [Pi.sub_apply, h2]
        simp only [hD']
        rw [integral_sub (h1.integrable one_le_two) (integrable_const _), setIntegral_const,
          Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hrq.le)]
      refine (condExp_congr_ae hi).trans ((condExp_sub
        ((memLp_setIntegral_Icc hV hVr).integrable one_le_two)
        (show Integrable (fun ω => (q - r) • Φ ω) P from
          (hΦ.integrable one_le_two).smul _) _).trans ?_)
      filter_upwards [h r hr hrq] with ω hω
      rw [Pi.sub_apply, hω, sub_self, Pi.zero_apply]
    have key := condExp_cell_indicator_eq_zero hD hDq h0 a b
    have hfin : ∀ {f : Ω → ℝ → H}, StronglyMeasurable (Function.uncurry f) →
        ∫⁻ ω, ∫⁻ s in Set.Icc p q, ‖f ω s‖ₑ ^ 2 ∂volume ∂P < ⊤ →
        ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖S.indicator (f ω) s‖ₑ ^ 2 ∂volume ∂P < ⊤ :=
      fun {f} _ h2 => by
        refine (lintegral_mono fun ω => ?_).trans_lt h2
        have e : ∀ s, ‖S.indicator (f ω) s‖ₑ ^ 2
            = S.indicator (fun s => ‖f ω s‖ₑ ^ 2) s := fun s => by
          by_cases hs : s ∈ S <;> simp [hs]
        simp only [e]
        refine (setLIntegral_le_lintegral _ _).trans ?_
        rw [lintegral_indicator measurableSet_Ioc]
        exact lintegral_mono_set Set.Ioc_subset_Icc_self
    have hV1 := hfin hVcm (hsubfin hV hVcell (hconst hc2'))
    have hΨ1 := hfin hΦcm (hsubfin hΦu (hconst hΦ2') (hconst hc2'))
    have hi : (fun ω => ∫ s in Set.Icc a b, V' ω s) - (fun ω => ∫ s in Set.Icc a b, Ψ ω s)
        =ᵐ[P] fun ω => ∫ s in Set.Icc a b, S.indicator (D ω) s := by
      filter_upwards [ae_memLp_section (hcut hVcm) hV1,
        ae_memLp_section (hcut hΦcm) hΨ1] with ω h1 h2
      rw [Pi.sub_apply, ← integral_sub (h1.integrable one_le_two) (h2.integrable one_le_two)]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      by_cases hs : s ∈ S <;> simp [hD', hs]
    have h3 := (condExp_sub (m := ℱ a)
      ((memLp_setIntegral_Icc (hcut hVcm) hV1).integrable one_le_two)
      ((memLp_setIntegral_Icc (hcut hΦcm) hΨ1).integrable one_le_two)).symm.trans
      ((condExp_congr_ae hi).trans key)
    filter_upwards [h3] with ω hω
    exact sub_eq_zero.mp hω

end LevyStochCalc.BSDEJ.HilbertCell
