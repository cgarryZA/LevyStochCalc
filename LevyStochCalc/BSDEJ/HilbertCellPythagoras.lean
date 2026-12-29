/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import LevyStochCalc.BSDEJ.HilbertCellAverage

/-!
# Pythagoras for the conditional cell average

Let `V` be a jointly strongly measurable process with values in a real Hilbert space, of finite
energy on the cell `[a, b]`, and let `V̌ = (b − a)⁻¹ 𝔼[∫_a^b V_s ds | ℱ_a]` be its conditional
cell average. For every strongly `ℱ_a`-measurable square-integrable `A`,

`𝔼 ∫_a^b ‖A − V_t‖² dt = (b − a) 𝔼‖A − V̌‖² + 𝔼 ∫_a^b ‖V̌ − V_t‖² dt`,

so `V̌` minimises `𝔼 ∫_a^b ‖A − V_t‖² dt` over such `A`. The identity combines two instances of
the Pythagoras theorem for a conditional expectation in `L²`: along each path, for the average
over `[a, b]`, which is the conditional expectation given the trivial σ-algebra; and on the sample
space, for the conditional expectation given `ℱ_a`.

## Main statements

* `lintegral_enorm_sub_sq_condExp` — Pythagoras for a conditional expectation in `L²`.
* `setLIntegral_enorm_sub_sq_average` — Pythagoras for the average over an interval.
* `lintegral_cell_sq_eq` — Pythagoras for the conditional cell average.
* `lintegral_cell_sq_le` — the conditional cell average minimises the cell energy.
-/

open MeasureTheory Filter
open scoped ENNReal

namespace LevyStochCalc.BSDEJ.HilbertCell

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

section Abstract

variable {α : Type*} {m mα : MeasurableSpace α} {μ : Measure α}

/-- The lower integral of the squared norm of an `L²` function is the extended real of the
integral of its squared norm. -/
theorem lintegral_enorm_sq_eq_ofReal {F : Type*} [NormedAddCommGroup F] {f : α → F}
    (hf : MemLp f 2 μ) : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_pow two_ne_zero)
    (ae_of_all _ fun x => by positivity)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

omit [CompleteSpace H] in
/-- The inner product of two `L²` functions is integrable. -/
theorem integrable_inner_of_memLp {f g : α → H} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => inner ℝ (f x) (g x)) μ := by
  refine ((hf.integrable_norm_pow two_ne_zero).add (hg.integrable_norm_pow two_ne_zero)).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  calc |inner ℝ (f x) (g x)| ≤ ‖f x‖ * ‖g x‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖f x‖ ^ 2 + ‖g x‖ ^ 2 := by nlinarith [norm_nonneg (f x), norm_nonneg (g x)]

variable [IsFiniteMeasure μ]

/-- **Orthogonality of the conditional expectation**: for `D` strongly `m`-measurable up to a null
set and square integrable, `∫ ⟨D, f⟩ = ∫ ⟨D, 𝔼[f | m]⟩`. -/
theorem integral_inner_condExp (hm : m ≤ mα) {D f : α → H} (hD : AEStronglyMeasurable[m] D μ)
    (hD2 : MemLp D 2 μ) (hf : MemLp f 2 μ) :
    ∫ x, inner ℝ (D x) (f x) ∂μ = ∫ x, inner ℝ (D x) (μ[f | m] x) ∂μ := by
  set B : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ with hB_def
  have hBapp : ∀ x y : H, B x y = inner ℝ x y := fun x y => rfl
  have hDf : Integrable (fun x => B (D x) (f x)) μ := by
    simp only [hBapp]
    exact integrable_inner_of_memLp hD2 hf
  have hB := condExp_bilin_of_aestronglyMeasurable_left (m := m) B hD hDf
    (hf.integrable one_le_two)
  simp only [hBapp] at hB
  rw [← integral_condExp hm (f := fun x => inner ℝ (D x) (f x))]
  exact integral_congr_ae hB

/-- **Pythagoras for a conditional expectation in `L²`**: for `f` square integrable and `c`
square integrable and strongly `m`-measurable up to a null set,
`∫ ‖c − f‖² = ∫ ‖c − 𝔼[f | m]‖² + ∫ ‖𝔼[f | m] − f‖²`. -/
theorem lintegral_enorm_sub_sq_condExp (hm : m ≤ mα) {c f : α → H}
    (hc : AEStronglyMeasurable[m] c μ) (hc2 : MemLp c 2 μ) (hf : MemLp f 2 μ) :
    ∫⁻ x, ‖c x - f x‖ₑ ^ 2 ∂μ
      = ∫⁻ x, ‖c x - μ[f | m] x‖ₑ ^ 2 ∂μ + ∫⁻ x, ‖μ[f | m] x - f x‖ₑ ^ 2 ∂μ := by
  set g := μ[f | m] with hg_def
  have hg2 : MemLp g 2 μ := hf.condExp one_le_two
  have hD2 : MemLp (fun x => c x - g x) 2 μ := hc2.sub hg2
  have hR2 : MemLp (fun x => g x - f x) 2 μ := hg2.sub hf
  have hD : AEStronglyMeasurable[m] (fun x => c x - g x) μ :=
    hc.sub stronglyMeasurable_condExp.aestronglyMeasurable
  have horth : ∫ x, inner ℝ (c x - g x) (g x - f x) ∂μ = 0 := by
    have h1 := integral_inner_condExp hm hD hD2 hf
    simp_rw [inner_sub_right]
    rw [integral_sub (integrable_inner_of_memLp hD2 hg2) (integrable_inner_of_memLp hD2 hf), h1,
      sub_self]
  have hpt : ∀ x, ‖c x - f x‖ ^ 2
      = ‖c x - g x‖ ^ 2 + 2 * inner ℝ (c x - g x) (g x - f x) + ‖g x - f x‖ ^ 2 := fun x => by
    rw [← norm_add_sq_real, sub_add_sub_cancel]
  have i1 : Integrable (fun x => ‖c x - g x‖ ^ 2) μ := hD2.integrable_norm_pow two_ne_zero
  have i2 : Integrable (fun x => 2 * inner ℝ (c x - g x) (g x - f x)) μ :=
    (integrable_inner_of_memLp hD2 hR2).const_mul 2
  have i3 : Integrable (fun x => ‖g x - f x‖ ^ 2) μ := hR2.integrable_norm_pow two_ne_zero
  have i12 : Integrable (fun x => ‖c x - g x‖ ^ 2 + 2 * inner ℝ (c x - g x) (g x - f x)) μ :=
    i1.add i2
  have hreal : ∫ x, ‖c x - f x‖ ^ 2 ∂μ = ∫ x, ‖c x - g x‖ ^ 2 ∂μ + ∫ x, ‖g x - f x‖ ^ 2 ∂μ := by
    simp_rw [hpt]
    rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, horth, mul_zero, add_zero]
  have hcf : MemLp (fun x => c x - f x) 2 μ := hc2.sub hf
  rw [lintegral_enorm_sq_eq_ofReal hcf, lintegral_enorm_sq_eq_ofReal hD2,
    lintegral_enorm_sq_eq_ofReal hR2, hreal,
    ENNReal.ofReal_add (integral_nonneg fun x => by positivity)
      (integral_nonneg fun x => by positivity)]

end Abstract

section Path

/-- **Pythagoras for the average over an interval**: for `a < b`, `g` square integrable on
`[a, b]` and a constant `c`, with `ḡ = (b − a)⁻¹ ∫_a^b g`,
`∫_a^b ‖c − g_s‖² ds = (b − a) ‖c − ḡ‖² + ∫_a^b ‖ḡ − g_s‖² ds`. -/
theorem setLIntegral_enorm_sub_sq_average {a b : ℝ} (hab : a < b) {g : ℝ → H}
    (hg : MemLp g 2 (volume.restrict (Set.Icc a b))) (c : H) :
    ∫⁻ s in Set.Icc a b, ‖c - g s‖ₑ ^ 2
      = ENNReal.ofReal (b - a) * ‖c - (b - a)⁻¹ • ∫ s in Set.Icc a b, g s‖ₑ ^ 2
        + ∫⁻ s in Set.Icc a b, ‖(b - a)⁻¹ • (∫ s in Set.Icc a b, g s) - g s‖ₑ ^ 2 := by
  set μ := volume.restrict (Set.Icc a b) with hμ
  have hμuniv : μ Set.univ = ENNReal.ofReal (b - a) := by
    rw [hμ, Measure.restrict_apply_univ, Real.volume_Icc]
  haveI : IsFiniteMeasure μ := ⟨by rw [hμuniv]; exact ENNReal.ofReal_lt_top⟩
  haveI : NeZero μ := ⟨fun h => by
    have := congrArg (fun ν : Measure ℝ => ν Set.univ) h
    simp only [hμuniv, Measure.coe_zero, Pi.zero_apply, ENNReal.ofReal_eq_zero] at this
    linarith⟩
  have hreal : μ.real Set.univ = b - a := by
    rw [measureReal_def, hμuniv, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  have hbot : μ[g | ⊥] = fun _ => (b - a)⁻¹ • ∫ s in Set.Icc a b, g s := by
    rw [condExp_bot', hreal]
  have h := lintegral_enorm_sub_sq_condExp (m := ⊥) bot_le (c := fun _ => c)
    stronglyMeasurable_const.aestronglyMeasurable (memLp_const c) hg
  rw [hbot, lintegral_const, hμuniv, mul_comm] at h
  exact h

end Path

section Cell

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ mΩ} {P : Measure Ω}
  [IsFiniteMeasure P] {V : Ω → ℝ → H} {a b : ℝ}

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- For a jointly strongly measurable process the squared norm is jointly measurable. -/
theorem measurable_enorm_sq (hV : StronglyMeasurable (Function.uncurry V)) :
    Measurable fun p : Ω × ℝ => ‖V p.1 p.2‖ₑ ^ 2 :=
  hV.enorm.pow_const 2

omit [IsFiniteMeasure P] [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- A process of finite energy on `[a, b]` is square integrable on `[a, b]` along almost every
path. -/
theorem ae_memLp_section (hV : StronglyMeasurable (Function.uncurry V))
    (hq : ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤) :
    ∀ᵐ ω ∂P, MemLp (V ω) 2 (volume.restrict (Set.Icc a b)) := by
  have hmeas : Measurable fun ω => ∫⁻ s in Set.Icc a b, ‖V ω s‖ₑ ^ 2 :=
    (measurable_enorm_sq hV).lintegral_prod_right'
  filter_upwards [ae_lt_top hmeas hq.ne] with ω hω
  exact memLp_two_of_lintegral_enorm_sq_lt_top
    (stronglyMeasurable_section hV ω).aestronglyMeasurable hω

omit [IsFiniteMeasure P] [CompleteSpace H] in
/-- The path average `v̄ = (b − a)⁻¹ ∫_a^b V_s ds` of a process of finite energy on the cell is
square integrable. -/
theorem memLp_pathAvg (hV : StronglyMeasurable (Function.uncurry V))
    (hq : ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤) :
    MemLp (fun ω => (b - a)⁻¹ • ∫ s in Set.Icc a b, V ω s) 2 P :=
  (memLp_setIntegral_Icc hV hq).const_smul _

omit [IsFiniteMeasure P] in
/-- The conditional expectation of the path average given `ℱ_a` is the conditional cell
average. -/
theorem condExp_pathAvg_ae_eq :
    P[fun ω => (b - a)⁻¹ • ∫ s in Set.Icc a b, V ω s | ℱ a] =ᵐ[P] cellAvg ℱ P V a b :=
  condExp_smul (𝕜 := ℝ) (b - a)⁻¹ (fun ω => ∫ s in Set.Icc a b, V ω s) (ℱ a)

/-- **Pythagoras for the conditional cell average.** For `V` jointly strongly measurable with
finite energy on `[a, b]` and `A` square integrable and strongly `ℱ_a`-measurable up to a null
set, `𝔼 ∫_a^b ‖A − V_t‖² dt = (b − a) 𝔼‖A − V̌‖² + 𝔼 ∫_a^b ‖V̌ − V_t‖² dt`. -/
theorem lintegral_cell_sq_eq (hV : StronglyMeasurable (Function.uncurry V))
    (hq : ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤) {A : Ω → H}
    (hA : AEStronglyMeasurable[ℱ a] A P) (hA2 : MemLp A 2 P) :
    ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖A ω - V ω s‖ₑ ^ 2 ∂volume ∂P
      = ENNReal.ofReal (b - a) * ∫⁻ ω, ‖A ω - cellAvg ℱ P V a b ω‖ₑ ^ 2 ∂P
        + ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖cellAvg ℱ P V a b ω - V ω s‖ₑ ^ 2 ∂volume ∂P := by
  rcases le_or_gt b a with hba | hab
  · have h0 : volume.restrict (Set.Icc a b) = 0 := by
      rw [Measure.restrict_eq_zero, Real.volume_Icc, ENNReal.ofReal_eq_zero]
      linarith
    simp [h0, ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hba)]
  set v : Ω → H := fun ω => (b - a)⁻¹ • ∫ s in Set.Icc a b, V ω s with hv
  set Vc := cellAvg ℱ P V a b with hVc
  have hpath : ∀ c : Ω → H, ∀ᵐ ω ∂P, ∫⁻ s in Set.Icc a b, ‖c ω - V ω s‖ₑ ^ 2
      = ENNReal.ofReal (b - a) * ‖c ω - v ω‖ₑ ^ 2
        + ∫⁻ s in Set.Icc a b, ‖v ω - V ω s‖ₑ ^ 2 := fun c => by
    filter_upwards [ae_memLp_section hV hq] with ω hω
    exact setLIntegral_enorm_sub_sq_average hab hω (c ω)
  have hsplit : ∀ c : Ω → H, AEStronglyMeasurable c P →
      ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖c ω - V ω s‖ₑ ^ 2 ∂volume ∂P
        = ENNReal.ofReal (b - a) * ∫⁻ ω, ‖c ω - v ω‖ₑ ^ 2 ∂P
          + ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖v ω - V ω s‖ₑ ^ 2 ∂volume ∂P := fun c hc => by
    have hcv : AEStronglyMeasurable (fun ω => c ω - v ω) P :=
      hc.sub (memLp_pathAvg hV hq).aestronglyMeasurable
    have hm1 : AEMeasurable (fun ω => ENNReal.ofReal (b - a) * ‖c ω - v ω‖ₑ ^ 2) P :=
      (hcv.enorm.pow_const 2).const_mul _
    rw [lintegral_congr_ae (hpath c), lintegral_add_left' hm1,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hVcm : AEStronglyMeasurable Vc P :=
    (stronglyMeasurable_cellAvg.mono (ℱ.le a)).aestronglyMeasurable
  have hcond : ∫⁻ ω, ‖A ω - v ω‖ₑ ^ 2 ∂P
      = ∫⁻ ω, ‖A ω - P[v | ℱ a] ω‖ₑ ^ 2 ∂P + ∫⁻ ω, ‖P[v | ℱ a] ω - v ω‖ₑ ^ 2 ∂P :=
    lintegral_enorm_sub_sq_condExp (ℱ.le a) hA hA2 (memLp_pathAvg hV hq)
  have hce : P[v | ℱ a] =ᵐ[P] Vc := condExp_pathAvg_ae_eq
  have h1 : ∫⁻ ω, ‖A ω - P[v | ℱ a] ω‖ₑ ^ 2 ∂P = ∫⁻ ω, ‖A ω - Vc ω‖ₑ ^ 2 ∂P :=
    lintegral_congr_ae (hce.mono fun ω hω => by simp only [hω])
  have h2 : ∫⁻ ω, ‖P[v | ℱ a] ω - v ω‖ₑ ^ 2 ∂P = ∫⁻ ω, ‖Vc ω - v ω‖ₑ ^ 2 ∂P :=
    lintegral_congr_ae (hce.mono fun ω hω => by simp only [hω])
  rw [h1, h2] at hcond
  rw [hsplit A (hA.mono (ℱ.le a)), hsplit Vc hVcm, hcond, mul_add, add_assoc]

/-- **The conditional cell average minimises the cell energy**: for every square-integrable
strongly `ℱ_a`-measurable `A`, `𝔼 ∫_a^b ‖V_t − V̌‖² dt ≤ 𝔼 ∫_a^b ‖V_t − A‖² dt`. -/
theorem lintegral_cell_sq_le (hV : StronglyMeasurable (Function.uncurry V))
    (hq : ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖V ω s‖ₑ ^ 2 ∂volume ∂P < ⊤) {A : Ω → H}
    (hA : AEStronglyMeasurable[ℱ a] A P) (hA2 : MemLp A 2 P) :
    ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖V ω s - cellAvg ℱ P V a b ω‖ₑ ^ 2 ∂volume ∂P
      ≤ ∫⁻ ω, ∫⁻ s in Set.Icc a b, ‖V ω s - A ω‖ₑ ^ 2 ∂volume ∂P := by
  simp_rw [enorm_sub_rev (V _ _)]
  rw [lintegral_cell_sq_eq hV hq hA hA2]
  exact le_add_self

end Cell

end LevyStochCalc.BSDEJ.HilbertCell
