# M12 — `VectorValued.lean`: Marcinkiewicz–Zygmund
Depends on: Mathlib only. `ι` empty: trivial. `W = EuclideanSpace ℂ ι`, `μ_W` its volume (as a real space), `B` the unit ball, `r = p.toReal ∈ (0,∞)`.
1. `Φ(a) = ∫⁻_B ‖∑_iw_ia_i‖ₑ^r dμ_W(w)`, `a ∈ W`. `Φ(a) = κ‖a‖ₑ^r`, `0 < κ < ∞`: for `‖a‖ = ‖b‖` there is a unitary `U` with `Ua = b` (reflections: `LinearIsometryEquiv` of the complex space, extend an orthonormal vector to a basis: `exists_orthonormalBasis_extension`), `U` preserves `B` and `μ_W`; homogeneity. `κ < ∞`: `B` bounded; `κ > 0`: the integrand is positive outside a hyperplane.
2. For a.e. `x`: `(∑|h_i(x)|²)^{r/2} = κ^{-1}Φ((h_i(x))_i)`. Tonelli and the hypothesis for each `w`: `∫⁻(∑|h_i|²)^{r/2} = κ^{-1}∫_B‖∑w_ih_i‖_r^r dw ≤ C^rκ^{-1}∫_B‖∑w_ig_i‖_r^r dw = C^r∫⁻(∑|g_i|²)^{r/2}`.
No Khintchine inequality is needed and the constant is the same.
