# Changelog

Changes a downstream project can notice: public modules and declarations added, removed or
renamed, changes to a statement, and changes to the toolchain or dependency pins. Internal
refactors and documentation are not listed; git has those.

## Unreleased

### Removed

- The module `LevyStochCalc.Poisson.MathFinBridge` and its three declarations,
  `PoissonRandomMeasure.toMathFin`, `PoissonRandomMeasure.toMathFin_N` and
  `PoissonRandomMeasure.itoLevyIntegralL2_norm`. Nothing in the library used them. A project
  that needs the bridge to formal-mathfin's `PoissonRandomMeasure` can copy the file from
  `v0.1.1`.
- `LevyStochCalc.Probability.comap_prod_eq_sup`. Use Mathlib's `MeasurableSpace.comap_prodMk`,
  which states the same identity. Under `rw` the Mathlib form may not match syntactically;
  `(MeasurableSpace.comap_prodMk _ _).trans` does.

## 0.1.1 — 2026-12-07

First tagged release, and the version indexed on Reservoir.

- Lean `v4.32.0`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`, BrownianMotion
  `4d52fa776130a29d4ad7d6eda2035a919c0b4696`, MathFin `784a8311f75a1519a23717856df9982bd6a9a370`.
- No `sorry` and no `axiom` declaration; every audited declaration reduces to `propext`,
  `Classical.choice` and `Quot.sound`.
