# M03 — `Poisson.lean`: Lemma 2.2
Depends on: M01; Tau Ceti `Analysis.Fourier.Poisson.Lattice`: `tsum_eq_tsum_fourier_span_orthonormalBasis` for an orthonormal basis `o`.
1. `tsum_latticePt_eq`: take `o = EuclideanSpace.basisFun`. The span over `ℤ` is the lattice; `k ↦ latticePt k` is a bijection from `Fin n → ℤ` to it (reindex both sums with an `Equiv`). `summable_norm_latticePt`: decay as in M02.
2. `integral_mul_fourier_eq_tsum`: by `exists_schwartz_eq_mul`, `h = f 𝓕φ ∈ 𝓢`. Apply 1 with `v = 0`: `𝓕h(j) = ∫ f 𝓕φ e(-⟪x,j⟫)`.
3. `poisson_distribution`. For every `ξ`: `∑_k φ(ξ+k) = ∑_k 𝓕φ(k) e(⟪k,ξ⟫) = ∑_k 𝓕φ(-k) e(-⟪k,ξ⟫)`, `𝓕φ(-k) = ∫ e(⟪k,ξ⟫)φ(ξ)dξ`.
   Let `χ ∈ C_c^∞`, `χ = 1` near `K`. `T ψ = T(χψ)` for `ψ ∈ 𝓢` as `(1-χ)ψ` vanishes near `K`. (i) `∑_k χτ_k` converges in `𝓢`: the seminorms of `χτ_k` are `O((1+|k|)^{-N})`, as all derivatives of `φ(·+k)` are small on `supp χ`. (ii) `∑_k 𝓕φ(-k) χ e(-⟪k,·⟫)` converges in `𝓢`: the seminorm of order `N` of `χe(-⟪k,·⟫)` is `O((1+|k|)^N)` and `𝓕φ` is rapidly decreasing. (iii) both sums have the same value at each point, so they are the same Schwartz function. Apply `T`: `T(τ_k) = T(χτ_k)`, `T(e_k) = T(χe(-⟪k,·⟫))` by `he`.
   Summability in `𝓢`: `T` is continuous, so `|Tψ| ≤ C ∑ seminorms`; it is enough to prove `T(∑) = ∑ T` with partial sums converging in the finitely many seminorms (`SchwartzMap` is not known to be complete in Mathlib: show convergence of partial sums to the explicit limit `χ·per φ`).

## Implementation notes
* The two series of `poisson_distribution` are summed in the Schwartz space with `exists_hasSum_of_summable_seminorm`: summability of all the seminorms is enough. The cut-off translates and characters are `exists_hasSum_cutoff_translates` and `exists_hasSum_cutoff_characters`.
* `latticeSpanEquiv n : (Fin n → ℤ) ≃ span ℤ (basisFun)` is public, as `Synthesis.lean` uses it too.
* Temperate growth of the characters is Tau Ceti's `Real.hasTemperateGrowth_fourierChar_inner`. The bound `(2π|v|)^j` for their derivatives is proved here: Tau Ceti has it in `Analysis.PositiveDefinite.FourierAtom`, which is not compiled in the store.
