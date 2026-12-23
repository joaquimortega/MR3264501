# M10 — `Cube.lean`: Introduction, and the disc after Lemma 2.5
Depends on: M09; Tau Ceti `RieszTransform.Hilbert.Rectangle` (`FourierMultiplierBound.rectangleProjection_of_hilbert`), `RieszTransform.RieszProjection`/`Basic` (bound of the Hilbert transform on `L²` functions in the `L^p` norm).
1. `isMultiplier_cube`. The bound for `ξ ↦ rieszSymbol 1 ξ • id` on `ℝ`: for `a` integrable with `𝓕⁻a ∈ L^p` first take `a ∈ 𝓢` (`exists_eLpNorm_rieszTransform_le` for the class of `𝓕⁻a` in `L²`, and `L²` multiplier = inverse integral), then `Density`. The open cube and the closed cube differ in a null set (`FourierMultiplierBound.congr`).
2. `isRegularCompact_cube`. Compact, convex, nonempty. At `x₀ ∈ ∂K` let `I = {i : |x₀ i| = 1/2} ≠ ∅`, `σ_i = sign(x₀ i)`, `ν = -|I|^{-1/2}∑_Iσ_ie_i`. For `x = y + tν`, `y ⊥ ν`: `σ_ix_i = σ_iy_i - t|I|^{-1/2}`. `A(y) = max_I |I|^{1/2}(σ_iy_i - 1/2)`, continuous. In a ball of small radius around `x₀` the constraints `|x_i| ≤ 1/2`, `i ∉ I`, and `-σ_ix_i ≤ 1/2`, `i ∈ I`, are strict: `x ∈ K ⇔ t ≥ A(y)`; `x ∈ ∂K ⇔ t = A(y)`.
3. `isFundDomain_cube`: `k_i = round(x_i)`; overlaps in hyperplanes `x_i = ±1/2`.
4. `isRestrictionIso_cube`: M09. `isSampling_closedBall`: `closedBall 0 (1/2) ⊆ cube`, `PW_mono_set`.
5. `not_isSampling_top`: `f(x) = sin(πx₀)`, spectrum `{±1/2}` (`∫ e(±x/2)𝓕φ = φ(±1/2)`), zero on `ℤ`.
6. `not_isInterpolating_one`: `f ∈ PW 1` with `f(k) = δ_{k0}`. `f ∈ PW 2` and `f - 𝓕⁻1_K` has zero samples, so `f = 𝓕⁻1_K` (`sampleNorm_two_eq`). `f ∈ L¹`, so `𝓕f` is continuous and equal a.e. to `1_{[-1/2,1/2]}`: contradiction.
