import LevyStochCalc

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v} [MeasurableSpace E]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {ν : Measure E} [SigmaFinite ν]

example
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure P ν)
    (φ : Ω → ℝ → E → ℝ)
    (h_meas : Measurable (fun (p : Ω × ℝ × E) => φ p.1 p.2.1 p.2.2))
    (h_progMeas : LevyStochCalc.Probability.MarkedProgressivelyMeasurable
      (LevyStochCalc.Poisson.naturalFiltration N) φ)
    (h_sq_int_global : ∀ T : ℝ, 0 < T →
      ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ e,
        (‖φ ω s e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤)
    (T : ℝ) (hT : 0 < T) :
    ∫⁻ ω, (‖LevyStochCalc.Poisson.Compensated.stochasticIntegral N
            (LevyStochCalc.Poisson.naturalFiltration N)
            (LevyStochCalc.Poisson.isPoissonFiltration_natural N) φ
            h_meas h_progMeas h_sq_int_global T ω‖₊
        : ℝ≥0∞) ^ 2 ∂P =
      ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ e,
        ((‖φ ω s e‖₊ : ℝ≥0∞)) ^ 2 ∂ν ∂volume ∂P :=
  LevyStochCalc.Poisson.L2Isometry.itoLevyIsometry N
    (LevyStochCalc.Poisson.naturalFiltration N)
    (LevyStochCalc.Poisson.isPoissonFiltration_natural N) φ
    h_meas h_progMeas h_sq_int_global T hT
