# M12 — `VectorValued.lean`: Marcinkiewicz–Zygmund
Depends on: Mathlib only. `ι` empty: trivial. `W = EuclideanSpace ℂ ι`, `μ_W` its volume (as a real space), `B` the unit ball, `r = p.toReal ∈ (0,∞)`.
1. `Φ(a) = ∫⁻_B ‖∑_iw_ia_i‖ₑ^r dμ_W(w)`, `a ∈ W`. `Φ(a) = κ‖a‖ₑ^r`, `0 < κ < ∞`: `∑w_ia_i = ⟪star a, w⟫` (`star` in each coordinate). For `‖a‖ = ‖b‖` there is a unitary `U` with `U(star a) = star b` (extend a unit vector to an orthonormal basis: `Orthonormal.exists_orthonormalBasis_extension_of_card_eq`), and `⟪star b, w⟫ = ⟪star a, U⁻¹w⟫`; `U` preserves `B` and `μ_W` (`LinearIsometryEquiv.measurePreserving` for `U.restrictScalars ℝ`; check that the instances agree); homogeneity. `κ < ∞`: `B` bounded; `κ > 0`: the integrand is positive outside a hyperplane.
2. Tonelli needs joint measurability in `(w, x)`: first replace `g_i`, `h_i` by `AEStronglyMeasurable.mk` (the hypothesis passes to the representatives). For a.e. `x`: `(∑|h_i(x)|²)^{r/2} = κ^{-1}Φ((h_i(x))_i)`. Tonelli and the hypothesis for each `w`: `∫⁻(∑|h_i|²)^{r/2} = κ^{-1}∫_B‖∑w_ih_i‖_r^r dw ≤ C^rκ^{-1}∫_B‖∑w_ig_i‖_r^r dw = C^r∫⁻(∑|g_i|²)^{r/2}`.
No Khintchine inequality is needed and the constant is the same.

## Implementation notes
* No Khintchine inequality is used: the `p`-th powers of `‖∑ wᵢ hᵢ x‖` are averaged over the unit ball of `EuclideanSpace ℂ ι`, which gives the square function by unitary invariance.
* The inner product is taken with `v = star a`; the steps are `exists_ballMoment_eq`, `exists_lintegral_ball_eq` (step 1) and `lintegral_sqrt_sum_sq_le` (step 2).
