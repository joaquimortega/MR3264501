# M02 — `PlancherelPolya.lean`: Lemma 2.1
Depends on: M01; AnalysisToolkit `Sequences.Separated`: `IsSeparatedFor.exists_tsum_one_add_dist_rpow_le`, `IsSeparatedFor.countable`.
1. `isSeparatedFor_lattice`, `δ = 1`: different points have a coordinate that differs by at least one, and `|x_i - y_i| ≤ dist x y`.
2. `exists_tsum_schwartz_le`: `‖θ(z)‖ ≤ M(1+‖z‖)^{-(n+1)}` (`SchwartzMap.one_add_le_sup_seminorm_apply`) and the library.
3. `exists_sampleNorm_le`. `p = ∞`: `|f(λ)| ≤ ‖f‖_∞` by continuity. `p < ∞`: `θ` of `exists_reproducing` with `U = univ`; `f = conv f θ`, so by Hölder for the measure `|θ(λ-y)|dy`: `|f(λ)|^p ≤ ‖θ‖₁^{p-1} ∫ |f(y)|^p |θ(λ-y)| dy`. Sum in `λ` (Tonelli, `Λ` countable) and use 2.
   `sampleNorm` with the counting measure: `eLpNorm_eq_lintegral_rpow_eNorm_toReal`, `lintegral_count`.
4. Interface lattice/`ℤⁿ`: `latticePt` is additive and injective (coordinates), `lattice n = range latticePt`; reindex the counting measure with `Equiv.ofInjective` (`sampleNorm_lattice`, `isInterpolating_lattice_iff`).

## Implementation notes

* The Hölder step of item 3 is `rpow_lintegral_mul_le`; `Synthesis` uses it again, for the counting measure.
* The elementary facts on `latticePt` (additivity, injectivity, `latticePt_apply`, `finite_setOf_norm_latticePt_le`, `one_le_norm_latticePt`) are in this module.
