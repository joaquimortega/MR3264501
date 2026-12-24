# M05 — `Density.lean`: Lemma 2.4 (p. 343)
Depends on: M01. The proof of the paper.
1. *Covering.* For `x₀ ∈ interior K`: a ball `V'` with closure in `interior K`, shift `ν = 0`. For `x₀ ∈ ∂K`: `V, ν, A` of `IsLocalEpigraph`; a ball `V' = B(x₀, r)` with `B(x₀, 3r) ⊆ V`. Finite subcover `V'_1, …, V'_m` of `K`, and `χ_i ∈ C_c^∞(V'_i)` with `∑χ_i = 1` near `K` (`SmoothPartitionOfUnity`, or `χ_i` by the usual product formula from `exists_contDiff…`).
2. *Pieces.* `f_i = conv f (𝓕⁻χ_i) ∈ PW p L_i`, `L_i = K ∩ supp χ_i` (`conv_mem_PW`), and `∑f_i = f` (`eq_integral_of_mem_PW` with `θ = 𝓕⁻∑χ_i`).
3. *Shift.* `g_i = e(t⟪ν_i,x⟫) f_i`, spectrum `tν_i + L_i`. For `0 < t < r_i` it is a compact subset of `interior K`: `x ∈ L_i`, `y = x + tν ∈ V`, the projection on `νᗮ` does not change and `⟪ν,y⟫ = ⟪ν,x⟫ + t > A(…)`, so `y ∈ K` and `y ∉ ∂K`. `‖g_i - f_i‖_p → 0` as `t → 0` by dominated convergence (`p < ∞`).
4. *Regularization.* `h = ∑g_i` has spectrum in a compact `L ⊆ interior K`; `L + B̄(0,η₀) ⊆ interior K`. Let `b ∈ C_c^∞(B(0,1))`, `∫b = 1`, `w = 𝓕⁻b`, `w(0) = 1`. `h_η(x) = h(x) w(ηx)`: Schwartz (`exists_schwartz_eq_mul`), spectrum in `L + B̄(0,η)` (`mul_schwartz`; `𝓕(w(η·)) = η^{-n} b(·/η)`), and `h_η → h` in `L^p` (dominated convergence, `|w| ≤ ‖b‖₁`). This is the convolution `F_ε ⋆ θ` of the paper.
5. `F = 𝓕h_η`: `tsupport F ⊆ L + B̄(0,η) ⊆ interior K` (`tsupport_fourier_subset`), `𝓕⁻F = h_η`.

## Implementation notes

* The proof is that of the paper. A shift direction is chosen at every point of `K` (zero in the interior), and the partition of unity is equal to one on a neighbourhood of `K`, as the reproducing formula needs.
* The last regularization is the product with `w(η ·)`, where `𝓕 w` is a normalized bump function; it replaces the convolution of the paper.
* The main theorem is `exists_schwartz_near`, with test functions supported in the interior of `K`. Connectedness of `K` is not needed.
