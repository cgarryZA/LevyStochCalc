/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.BSDEJ.CellOrthogonalMartingale
import LevyStochCalc.Driver.Existence
import LevyStochCalc.Driver.PredictableRepresentation

/-!
# The orthogonal part of the sine on a cell with Brownian and jump noise

Over a Lévy driver with one Brownian coordinate and a single mark of intensity one, let

`L = (W_{1/2} − W_{1/4}) + Ñ((1/4, 1/2] × E)`.

The function `sin` is `1`-Lipschitz, smooth and not affine, and the representation of `sin L`
satisfies the hypotheses of the one-cell bound, here at the base point `0` with `z = 1`.

## Main statements

* `exists_cellOrthogonal` — some probability space carries such a driver, together with the
  representation and the one-cell bound.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace LevyStochCalc.Examples.Nonvacuity

open LevyStochCalc.BSDEJ.HilbertCell
open LevyStochCalc.Brownian.Ito LevyStochCalc.Poisson LevyStochCalc.Poisson.Compensated
open LevyStochCalc.Driver LevyStochCalc.Driver.LevyDriver

/-- The function `x ↦ sin x_0`. -/
noncomputable def sinCoord (x : EuclideanSpace ℝ (Fin 1)) : ℝ := Real.sin (x 0)

theorem lipschitzWith_sinCoord : LipschitzWith 1 sinCoord :=
  LipschitzWith.of_dist_le_mul fun x y => by
    have h := PiLp.norm_apply_le (x - y) 0
    rw [PiLp.sub_apply, Real.norm_eq_abs] at h
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
    exact (Real.abs_sin_sub_sin_le _ _).trans h

theorem hasFDerivAt_sinCoord (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt sinCoord (Real.cos (x 0) • (EuclideanSpace.proj 0 :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) x :=
  (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt

/-- **The one-cell bound for the sine.** Some probability space carries a Lévy driver with one
Brownian coordinate and mark intensity `δ_1`, and the variable
`S = (W_{1/2} − W_{1/4}) + ∫_{1/4}^{1/2} ∫ 1 dÑ`, for which
`𝔼 (sin S − 𝔼[sin S | ℱ_{1/4}] − (W_{1/2} − W_{1/4}) − ∫_{1/4}^{1/2} ∫ sin 1 dÑ)²
  ≤ (1/4) 𝔼 (cos S − 1)² + (1/4) · 4 𝔼 S²`. -/
theorem exists_cellOrthogonal :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (D : LevyDriver P 1 (Measure.dirac (1 : ℝ)))
      (J H : MarkedHorizonIntegrand P (Measure.dirac (1 : ℝ))
        (Brownian.augFiltration D.filtration P) 1) (S : Ω → ℝ),
      (∀ ω s e, J.toFun ω s e = (Set.Ioc (1 / 4 : ℝ) (1 / 2)).indicator (fun _ => 1) s) ∧
      (∀ ω s e, H.toFun ω s e
        = (Set.Ioc (1 / 4 : ℝ) (1 / 2)).indicator (fun _ => Real.sin 1) s) ∧
      (∀ ω, S ω = ((D.W.W 0).W (1 / 2) ω - (D.W.W 0).W (1 / 4) ω)
        + J.integral D.N D.isPoissonFiltration_aug ω) ∧
      ∫ ω, (Real.sin (S ω)
          - (P[fun ω => Real.sin (S ω) | Brownian.augFiltration D.filtration P (1 / 4)]) ω
          - ((D.W.W 0).W (1 / 2) ω - (D.W.W 0).W (1 / 4) ω)
          - H.integral D.N D.isPoissonFiltration_aug ω) ^ 2 ∂P
        ≤ (1 / 4) * ∫ ω, (Real.cos (S ω) - 1) ^ 2 ∂P + (1 / 4) * (4 * ∫ ω, S ω ^ 2 ∂P) := by
  obtain ⟨Ω, _, P, _, ⟨D⟩⟩ := LevyDriver.exists 1 ℝ (Measure.dirac (1 : ℝ))
  set b : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1 with hb
  have hb0 : b 0 = 1 := by simp [hb]
  obtain ⟨J, hJ⟩ := exists_windowKernel (T := 1) P (Brownian.augFiltration D.filtration P)
    (ν := Measure.dirac (1 : ℝ)) (p := 1 / 4) (q := 1 / 2) (by norm_num) (by norm_num)
    (a := fun _ => b) measurable_const (memLp_const b)
  obtain ⟨H, hH⟩ := exists_windowKernel_real (T := 1) P (Brownian.augFiltration D.filtration P)
    (ν := Measure.dirac (1 : ℝ)) (p := 1 / 4) (q := 1 / 2) (by norm_num) (by norm_num)
    (u := fun _ => Real.sin 1) measurable_const (memLp_const _)
  set S : Ω → ℝ := fun ω => ((D.W.W 0).W (1 / 2) ω - (D.W.W 0).W (1 / 4) ω)
    + (J 0).integral D.N D.isPoissonFiltration_aug ω with hS
  set L : Ω → EuclideanSpace ℝ (Fin 1) := fun ω => WithLp.toLp 2 fun _ => S ω with hLdef
  have hSm : AEStronglyMeasurable[Brownian.augFiltration D.filtration P 1] S P := by
    have hW : ∀ t : ℝ, t ≤ 1 →
        StronglyMeasurable[Brownian.augFiltration D.filtration P 1] ((D.W.W 0).W t) := fun t ht =>
      (((D.isBrownianFiltration_aug 0).measurable t).mono
        ((Brownian.augFiltration D.filtration P).mono ht) le_rfl).stronglyMeasurable
    exact ((hW _ (by norm_num)).sub (hW _ (by norm_num))).aestronglyMeasurable.add
      (MarkedHorizonIntegrand.aestronglyMeasurable D.N _ (J 0))
  have hXm : AEStronglyMeasurable[Brownian.augFiltration D.filtration P 1]
      (fun ω => sinCoord (L ω)) P := Real.continuous_sin.comp_aestronglyMeasurable hSm
  have hX2 : MemLp (fun ω => sinCoord (L ω)) 2 P :=
    MemLp.of_bound (hXm.mono ((Brownian.augFiltration D.filtration P).le 1)) 1
      (ae_of_all _ fun ω => Real.abs_sin_le_one _)
  set y : ℝ := ∫ ω, sinCoord (L ω) ∂P
  obtain ⟨Z, U, -, -, hZU⟩ := D.exists_predictable_jointIntegral one_pos
    (Z := fun ω => sinCoord (L ω) - y) (hX2.sub (memLp_const y))
    (hXm.sub aestronglyMeasurable_const)
    (by rw [integral_sub (hX2.integrable (by norm_num)) (integrable_const y)]; simp [y])
  have hrep : (fun ω => sinCoord (L ω))
      =ᵐ[P] fun ω => y + jointIntegral (fun k => D.isBrownianFiltration_aug k)
        D.isPoissonFiltration_aug Z U ω := by
    filter_upwards [hZU] with ω hω
    rw [← hω]
    ring
  have hL : ∀ i, (fun ω => L ω i) =ᵐ[P] fun ω =>
      ((0 : EuclideanSpace ℝ (Fin 1)) + ∑ k : Fin 1,
        ((D.W.W k).W (1 / 2) ω - (D.W.W k).W (1 / 4) ω) • (fun _ : Fin 1 => b) k) i
        + (J i).integral D.N D.isPoissonFiltration_aug ω := fun i => ae_of_all _ fun ω => by
    obtain rfl := Subsingleton.elim i 0
    simp [L, hS, hb0]
  have key := integral_cell_orthogonal_sq_le (fun k => D.isBrownianFiltration_aug k)
    D.isPoissonFiltration_aug D.crossWitness.aug (H := H) (p := 1 / 4) (q := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (a := fun _ => b) measurable_const (memLp_const b)
    hJ (σ := fun _ => b) (ℓ := fun _ => 0) aestronglyMeasurable_const (memLp_const 0) hL
    lipschitzWith_sinCoord (ae_of_all _ fun ω => (hasFDerivAt_sinCoord (L ω)).differentiableAt)
    aestronglyMeasurable_const (memLp_const y) hrep (fun _ => 1) 0
    (fun ω s e => by rw [hH]; simp [sinCoord, hb0])
  refine ⟨Ω, inferInstance, P, inferInstance, D, J 0, H, S, fun ω s e => ?_, hH, fun _ => rfl, ?_⟩
  · rw [hJ]
    simp only [hb0]
  have hn : ∀ ω, ‖L ω - 0‖ ^ 2 = S ω ^ 2 := fun ω => by
    simp [EuclideanSpace.real_norm_sq_eq, hLdef]
  have hd : ∀ ω, fderiv ℝ sinCoord (L ω) b = Real.cos (S ω) := fun ω => by
    rw [(hasFDerivAt_sinCoord (L ω)).fderiv]
    simp [hb0, hLdef]
  simp only [hn, hd, Finset.univ_unique, Finset.sum_singleton, one_mul, probReal_univ, mul_one,
    NNReal.coe_one, Fin.default_eq_zero] at key
  norm_num at key ⊢
  exact key

end LevyStochCalc.Examples.Nonvacuity
