/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Poisson.CompensatedDensityLimit
import LevyStochCalc.Poisson.Filtered
import LevyStochCalc.Poisson.IndependentScattering
import LevyStochCalc.Probability.PoissonMoments

/-!
# Integration by parts for one count of a Poisson random measure

For `n` with a Poisson law of rate `r`, `𝔼[(n - r) g(n)] = r 𝔼[g(n + 1) - g(n)]`. Integrated
against an independent pair, this gives, for a region `A` of finite intensity `λ`, a bounded `G`
and a square-integrable `X`, both independent of the count on `A`, and a Lipschitz `F`,

`𝔼[G F(X + c Ñ(A)) Ñ(A)] = λ 𝔼[G (F(X + c Ñ(A) + c) - F(X + c Ñ(A)))]`.

The count on a region `A` after the time `p` is independent of the past `ℱ p` joined with all the
counts, after `p`, on the regions disjoint from `A`; every count on a region disjoint from `A` is
measurable for that σ-algebra.

## Main statements

* `integral_sub_mul_poissonMeasure` — integration by parts for the Poisson law.
* `PoissonRandomMeasure.integral_mul_comp_mul_compensated` — integration by parts for one count.
* `IsPoissonFiltration.indep_pastOutside` — independence of the past and the outside of a region.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Nat

namespace LevyStochCalc.Poisson

universe u v w

/-! ### The Poisson law -/

/-- Integration by parts for the Poisson law: `𝔼[n g(n)] = r 𝔼[g(n + 1)]`. -/
theorem integral_natCast_mul_comp_poissonMeasure (r : ℝ≥0) {g : ℕ → ℝ}
    (hg : Integrable (fun n : ℕ => (n : ℝ) * g n) (poissonMeasure r)) :
    ∫ n : ℕ, (n : ℝ) * g n ∂poissonMeasure r = r * ∫ n : ℕ, g (n + 1) ∂poissonMeasure r := by
  have hsum := (hasSum_integral_poissonMeasure hg).summable
  rw [integral_poissonMeasure, integral_poissonMeasure, hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, smul_zero, zero_add]
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [smul_eq_mul, smul_eq_mul]
  have hfac : ((m + 1)! : ℝ) = ((m : ℝ) + 1) * m ! := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h0 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have h1 : ((m ! : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast [hfac, pow_succ]
  field_simp

/-- Integration by parts for the centred Poisson law:
`𝔼[(n - r) g(n)] = r 𝔼[g(n + 1) - g(n)]`. -/
theorem integral_sub_mul_poissonMeasure (r : ℝ≥0) {g : ℕ → ℝ}
    (hg : Integrable (fun n : ℕ => (n : ℝ) * g n) (poissonMeasure r))
    (hg0 : Integrable g (poissonMeasure r))
    (hg1 : Integrable (fun n : ℕ => g (n + 1)) (poissonMeasure r)) :
    ∫ n : ℕ, ((n : ℝ) - r) * g n ∂poissonMeasure r
      = r * ∫ n : ℕ, (g (n + 1) - g n) ∂poissonMeasure r := by
  simp_rw [sub_mul]
  rw [integral_sub hg (hg0.const_mul _), integral_const_mul, integral_sub hg1 hg0,
    integral_natCast_mul_comp_poissonMeasure r hg]
  ring

/-- A real function of a Poisson count of at most affine growth is integrable. -/
private theorem integrable_of_le_affine (r : ℝ≥0) {g : ℕ → ℝ} (a b : ℝ)
    (hg : ∀ n : ℕ, |g n| ≤ a + b * n) : Integrable g (poissonMeasure r) :=
  Integrable.mono' ((integrable_const a).add
    ((Probability.integrable_id_poissonMeasure r).const_mul b)) (by fun_prop)
    (Eventually.of_forall hg)

/-- Integration by parts for a Lipschitz function of a centred Poisson count. -/
theorem integral_sub_mul_lipschitz_poissonMeasure (r : ℝ≥0) {F : ℝ → ℝ} {K : ℝ≥0}
    (hF : LipschitzWith K F) (x c : ℝ) :
    ∫ n : ℕ, F (x + c * ((n : ℝ) - r)) * ((n : ℝ) - r) ∂poissonMeasure r
      = r * ∫ n : ℕ, (F (x + c * ((n : ℝ) - r) + c) - F (x + c * ((n : ℝ) - r)))
          ∂poissonMeasure r := by
  set g : ℕ → ℝ := fun n => F (x + c * ((n : ℝ) - r)) with hgdef
  have hgrow : ∀ y : ℝ, |F y| ≤ |F 0| + K * |y| := by
    intro y
    have h := hF.dist_le_mul y 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at h
    calc |F y| = |F 0 + (F y - F 0)| := by ring_nf
      _ ≤ |F 0| + |F y - F 0| := abs_add_le _ _
      _ ≤ _ := by gcongr
  set a : ℝ := |F 0| + K * (|x| + |c| * r) with ha
  set b : ℝ := K * |c| with hb
  have hr : (0 : ℝ) ≤ r := r.2
  have hK : (0 : ℝ) ≤ K := K.2
  have hbd : ∀ n : ℕ, |g n| ≤ a + b * n := by
    intro n
    refine (hgrow _).trans ?_
    have h1 : |x + c * ((n : ℝ) - r)| ≤ |x| + |c| * r + |c| * n := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have h2 : |(n : ℝ) - r| ≤ n + r := by
        rw [abs_le]
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith [abs_nonneg c, mul_le_mul_of_nonneg_left h2 (abs_nonneg c)]
    have h3 := mul_le_mul_of_nonneg_left h1 hK
    rw [ha, hb]
    linarith
  have hg1 : ∀ n : ℕ, g (n + 1) = F (x + c * ((n : ℝ) - r) + c) := by
    intro n
    simp only [hgdef]
    congr 1
    push_cast
    ring
  have hi0 : Integrable g (poissonMeasure r) := integrable_of_le_affine r a b hbd
  have hi1 : Integrable (fun n : ℕ => g (n + 1)) (poissonMeasure r) :=
    integrable_of_le_affine r (a + b) b fun n => (hbd (n + 1)).trans (by push_cast; linarith)
  have hin : Integrable (fun n : ℕ => (n : ℝ) * g n) (poissonMeasure r) := by
    refine Integrable.mono' (((Probability.integrable_id_poissonMeasure r).const_mul a).add
      ((Probability.integrable_pow_poissonMeasure r 2).const_mul b)) (by fun_prop)
      (Eventually.of_forall fun n => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    have h := mul_le_mul_of_nonneg_left (hbd n) (Nat.cast_nonneg (α := ℝ) n)
    refine h.trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    ring
  have h := integral_sub_mul_poissonMeasure r hin hi0 hi1
  simp only [hg1] at h
  rw [← h]
  exact integral_congr_ae (Eventually.of_forall fun n => mul_comm _ _)

variable {Ω : Type u} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]

/-! ### One count of a Poisson random measure -/

/-- A Lipschitz function of a square-integrable variable is square integrable. -/
theorem memLp_two_comp_lipschitz {F : ℝ → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F) {X : Ω → ℝ}
    (hX : MemLp X 2 P) : MemLp (fun ω => F (X ω)) 2 P := by
  have h1 : MemLp (fun ω => |F 0| + K * |X ω|) 2 P :=
    (memLp_const |F 0|).add (hX.abs.const_mul (K : ℝ))
  have hm : AEStronglyMeasurable (fun ω => F (X ω)) P :=
    hF.continuous.comp_aestronglyMeasurable hX.1
  refine h1.mono' hm (Eventually.of_forall fun ω => ?_)
  have h := hF.dist_le_mul (X ω) 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero] at h
  calc |F (X ω)| = |F 0 + (F (X ω) - F 0)| := by ring_nf
    _ ≤ |F 0| + |F (X ω) - F 0| := abs_add_le _ _
    _ ≤ _ := by gcongr

/-- **Integration by parts for one count.** For a region `A` of finite intensity, a bounded `G`
and a square-integrable `X` measurable for a σ-algebra independent of the count on `A`, and a
Lipschitz `F`, `𝔼[G F(X + c Ñ(A)) Ñ(A)] = λ 𝔼[G (F(X + c Ñ(A) + c) - F(X + c Ñ(A)))]` with `λ`
the intensity of `A`. -/
theorem PoissonRandomMeasure.integral_mul_comp_mul_compensated
    (N : PoissonRandomMeasure.{u, v, w} P ν) {A : Set (ℝ × E)} (hA : MeasurableSet A)
    (hfin : referenceIntensity ν A ≠ ⊤) (hm : m ≤ mΩ)
    (hind : Indep m (MeasurableSpace.comap (fun ω => N.N ω A) inferInstance) P)
    {G X : Ω → ℝ} (hG : Measurable[m] G) {M : ℝ} (hGb : ∀ ω, |G ω| ≤ M)
    (hX : Measurable[m] X) (hX2 : MemLp X 2 P) {F : ℝ → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F)
    (c : ℝ) :
    ∫ ω, G ω * F (X ω + c * N.compensated A ω) * N.compensated A ω ∂P
      = (referenceIntensity ν A).toReal * ∫ ω, G ω * (F (X ω + c * N.compensated A ω + c)
          - F (X ω + c * N.compensated A ω)) ∂P := by
  set r : ℝ≥0 := (referenceIntensity ν A).toNNReal with hr
  have hrr : (referenceIntensity ν A).toReal = r := rfl
  have hGm : Measurable G := hG.mono hm le_rfl
  have hXm : Measurable X := hX.mono hm le_rfl
  have hNm : Measurable fun ω => N.N ω A := N.measurable_eval hA
  have hFm : Measurable F := hF.continuous.measurable
  set Y : Ω → ℝ × ℝ := fun ω => (G ω, X ω) with hY
  have hYm : Measurable Y := hGm.prodMk hXm
  have hYi : IndepFun Y (fun ω => N.N ω A) P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hind (hG.prodMk hX).comap_le
  have hlaw : P.map (fun ω => (Y ω, N.N ω A))
      = (P.map Y).prod (poissonMeasureENN r) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hYm.aemeasurable hNm.aemeasurable).mp hYi,
      N.poisson_law hA hfin]
  haveI : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hYm.aemeasurable
  have hNat : Measurable fun n : ℕ => (n : ℝ≥0∞) := by fun_prop
  haveI : IsProbabilityMeasure (poissonMeasureENN r) :=
    Measure.isProbabilityMeasure_map hNat.aemeasurable
  -- the passage from `Ω` to the product law
  have htrans : ∀ Φ : (ℝ × ℝ) × ℝ≥0∞ → ℝ, Measurable Φ →
      Integrable (fun ω => Φ (Y ω, N.N ω A)) P →
      ∫ ω, Φ (Y ω, N.N ω A) ∂P = ∫ y, ∫ n : ℕ, Φ (y, (n : ℝ≥0∞)) ∂poissonMeasure r ∂P.map Y := by
    intro Φ hΦ hint
    have hpair : Measurable fun ω => (Y ω, N.N ω A) := hYm.prodMk hNm
    have h1 : Integrable Φ ((P.map Y).prod (poissonMeasureENN r)) := by
      rw [← hlaw]
      exact (integrable_map_measure hΦ.aestronglyMeasurable hpair.aemeasurable).mpr hint
    rw [← integral_map hpair.aemeasurable hΦ.aestronglyMeasurable, hlaw, integral_prod _ h1]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    exact integral_map hNat.aemeasurable
      (hΦ.comp measurable_prodMk_left).aestronglyMeasurable
  have hC2 : MemLp (fun ω => N.compensated A ω) 2 P := Compensated.compensated_memLp N hA hfin
  have hL2 : MemLp (fun ω => X ω + c * N.compensated A ω) 2 P := hX2.add (hC2.const_mul c)
  have hGnorm : ∀ᵐ ω ∂P, ‖G ω‖ ≤ M := Eventually.of_forall hGb
  set Φ₁ : (ℝ × ℝ) × ℝ≥0∞ → ℝ := fun q =>
    q.1.1 * F (q.1.2 + c * (q.2.toReal - r)) * (q.2.toReal - r) with hΦ₁
  set Φ₂ : (ℝ × ℝ) × ℝ≥0∞ → ℝ := fun q =>
    q.1.1 * (F (q.1.2 + c * (q.2.toReal - r) + c) - F (q.1.2 + c * (q.2.toReal - r))) with hΦ₂
  have hΦ₁m : Measurable Φ₁ := by fun_prop
  have hΦ₂m : Measurable Φ₂ := by fun_prop
  have hi1 : Integrable (fun ω => Φ₁ (Y ω, N.N ω A)) P := by
    have h := (hC2.integrable_mul (memLp_two_comp_lipschitz hF hL2)).bdd_mul
      hGm.aestronglyMeasurable hGnorm
    refine h.congr (Eventually.of_forall fun ω => ?_)
    simp only [hΦ₁, hY, PoissonRandomMeasure.compensated, hrr, Pi.mul_apply]
    ring
  have hi2 : Integrable (fun ω => Φ₂ (Y ω, N.N ω A)) P := by
    have h := ((memLp_two_comp_lipschitz hF (hL2.add (memLp_const c))).sub
      (memLp_two_comp_lipschitz hF hL2)).integrable (by norm_num) |>.bdd_mul
      hGm.aestronglyMeasurable hGnorm
    exact h
  have e1 := htrans Φ₁ hΦ₁m hi1
  have e2 := htrans Φ₂ hΦ₂m hi2
  change ∫ ω, Φ₁ (Y ω, N.N ω A) ∂P = r * ∫ ω, Φ₂ (Y ω, N.N ω A) ∂P
  rw [e1, e2, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [hΦ₁, hΦ₂, ENNReal.toReal_natCast, mul_assoc]
  rw [integral_const_mul, integral_const_mul,
    integral_sub_mul_lipschitz_poissonMeasure r hF y.2 c]
  ring

/-! ### The past joined with the outside of a region -/

/-- The σ-algebra generated by the counts on the measurable regions after `p` disjoint from
`A`. -/
@[implicit_reducible]
def futureOutside (N : PoissonRandomMeasure P ν) (p : ℝ) (A : Set (ℝ × E)) :
    MeasurableSpace Ω :=
  ⨆ D ∈ {D : Set (ℝ × E) | (D ⊆ Set.Ioi p ×ˢ Set.univ ∧ Disjoint D A) ∧ MeasurableSet D},
    MeasurableSpace.comap (fun ω => N.N ω D) inferInstance

theorem futureOutside_le (N : PoissonRandomMeasure P ν) (p : ℝ) (A : Set (ℝ × E)) :
    futureOutside N p A ≤ mΩ :=
  iSup₂_le fun _ hD => (N.measurable_eval hD.2).comap_le

variable {ℱ : Filtration ℝ mΩ}

/-- The past `ℱ p` joined with the counts after `p` on the regions disjoint from `A` is
independent of the count on the region `A` after `p`. -/
theorem IsPoissonFiltration.indep_pastOutside {N : PoissonRandomMeasure.{u, v, w} P ν}
    (hℱ : IsPoissonFiltration N ℱ) {p : ℝ} (hp : 0 ≤ p) {A : Set (ℝ × E)} (hA : MeasurableSet A)
    (hAp : A ⊆ Set.Ioi p ×ˢ Set.univ) :
    Indep (futureOutside N p A ⊔ ℱ p)
      (MeasurableSpace.comap (fun ω => N.N ω A) inferInstance) P := by
  have hAle := (N.measurable_eval hA).comap_le
  refine Probability.indep_sup_left_of_indep (futureOutside_le N p A) (ℱ.le p) hAle ?_ ?_
  · refine indep_of_indep_of_le_left (N.indep_of_disjoint_region hA) ?_
    exact iSup₂_le fun D hD => le_iSup₂_of_le D ⟨hD.1.2, hD.2⟩ le_rfl
  · refine indep_of_indep_of_le_right (hℱ.indep_future hp) (sup_le ?_ ?_)
    · exact iSup₂_le fun D hD => le_iSup₂_of_le D ⟨hD.1.1, hD.2⟩ le_rfl
    · exact le_iSup₂_of_le A ⟨hAp, hA⟩ le_rfl

/-- The count on a region disjoint from `A` is measurable for the past joined with the
outside of `A`. -/
theorem IsPoissonFiltration.measurable_pastOutside {N : PoissonRandomMeasure.{u, v, w} P ν}
    (hℱ : IsPoissonFiltration N ℱ) (p : ℝ) {A R : Set (ℝ × E)} (hR : MeasurableSet R)
    (hRA : Disjoint R A) :
    Measurable[futureOutside N p A ⊔ ℱ p] fun ω => N.N ω R := by
  set S : Set (ℝ × E) := Set.Iic p ×ˢ Set.univ with hS
  have hSm : MeasurableSet S := measurableSet_Iic.prod MeasurableSet.univ
  have hsplit : (fun ω => N.N ω R) = fun ω => N.N ω (R ∩ S) + N.N ω (R \ S) := by
    funext ω
    exact (measure_inter_add_sdiff R hSm).symm
  have h1 : Measurable[futureOutside N p A ⊔ ℱ p] fun ω => N.N ω (R ∩ S) :=
    (hℱ.measurable Set.inter_subset_right (hR.inter hSm)).mono le_sup_right le_rfl
  have h2 : Measurable[futureOutside N p A ⊔ ℱ p] fun ω => N.N ω (R \ S) := by
    have hle : MeasurableSpace.comap (fun ω => N.N ω (R \ S)) inferInstance
        ≤ futureOutside N p A :=
      le_iSup₂_of_le (R \ S) ⟨⟨fun z hz => ⟨Set.mem_Ioi.mpr
        (lt_of_not_ge fun h => hz.2 ⟨Set.mem_Iic.mpr h, Set.mem_univ _⟩), Set.mem_univ _⟩,
        hRA.mono_left Set.sdiff_subset⟩, hR.diff hSm⟩ le_rfl
    exact (comap_measurable _).mono (hle.trans le_sup_left) le_rfl
  rw [hsplit]
  exact Measurable.add h1 h2

end LevyStochCalc.Poisson
