# M09 — `MainTheorem.lean`: Theorem 3.1 (p. 347)
Depends on: M05, M07, M08. `χ = chi K`, bounded, compact support, measurable.
For finite `c` put `f_c = 𝓕⁻(χ·trigPoly c)`: continuous, in `L² ∩ L^∞`, `HasSpectrumIn f_c K` (`hasSpectrumIn_fourierInv`), and `f_c(k) = ∑_lc_l∫_Ke(⟪k-l,ξ⟫)dξ = c_k` (`setIntegral_fourierChar_of_isFundDomain`).
1. (a) ⇒ (b). By `exists_schwartz_near` it is enough to prove `‖f‖_p ≤ C‖f|ℤⁿ‖_p` for `f = 𝓕⁻F`, `F ∈ C_c^∞(interior K)`: if `f_j → f` in `L^p`, the samples converge in `ℓ^p` (Lemma 2.1 for `f_j - f ∈ PW p K`). Poisson: `G(ξ) = ∑f(k)e(-⟪k,ξ⟫) = ∑_lF(ξ+l)`. `χG = F` a.e.: if `ξ ∈ K`, `l ≠ 0` and `F(ξ+l) ≠ 0` then `ξ ∈ K ∩ (K-l)`, a null set. By Lemma 3.1 and `exists_le_of_summable`, `‖f‖_p = ‖𝓕⁻(χG)‖_p ≤ C‖(f(k))‖_p`.
2. (a) ⇒ (c). `a ∈ ℓ^p`, `a_N` finite truncations. By Lemma 3.1 `‖f_{a_N} - f_{a_M}‖_p ≤ C‖a_N - a_M‖_p`; for `p ≥ 2` `f_c ∈ L^p` at once, for `p < 2` by the same inequality. Limit `g ∈ L^p`, representative in `PW p K` (`exists_mem_PW_of_tendsto`), and the values at `k` converge (`exists_norm_le_of_mem_PW`): `g(k) = a_k`.
3. (b) ⇒ (a), `p ≥ 2`. `f_c ∈ L² ∩ L^∞ ⊆ L^p`, so `f_c ∈ PW p K`; (b): `‖f_c‖_p ≤ C‖c‖_p`: `IsPeriodicMultiplier`, Lemma 3.1.
   **For `p < 2` this fails**: `f_c ∈ L^p` is not known (it is what we want).
4. (c) ⇒ (a), `p ≤ 2`. `PW p K` is a closed subspace of `Lp` (M01.13) and `f ↦ (f(k))` is a bounded map onto `ℓ^p`; open mapping theorem (`ContinuousLinearMap.exists_preimage_norm_le`): for finite `c` there is `f ∈ PW p K`, `f(k) = c_k`, `‖f‖_p ≤ C‖c‖_p`. As `p ≤ 2`, `f - f_c ∈ PW 2 K` is zero on `ℤⁿ`, so `f = f_c` (`sampleNorm_two_eq`). Then Lemma 3.1.
   **For `p > 2` uniqueness can fail**: `PW p K` can contain functions with spectrum in `∂K` whose periodization is zero.
5. (a) ⇔ (d): (a) ⇒ (b), (c) and Lemma 2.1. (d) ⇒ (a): by 3 if `p ≥ 2`, by 4 if `p ≤ 2`.

## Implementation notes
* (a) ⇒ (b) (`IsMultiplier.isSampling`) uses the Poisson formula for Schwartz functions (`exists_le_fourierInv`) and the density of Lemma 2.4 (`exists_schwartz_near`).
* (a) ⇒ (c): the inequality of a periodic multiplier shows at once that the functions `𝓕⁻(χ_K · trigPoly c)` are in `L^p`, for every `p`; no case distinction at `p = 2`.
* (b) ⇒ (a) is stated for `p ≥ 2` and (c) ⇒ (a) for `p ≤ 2` (`IsSampling.isMultiplier`, `IsInterpolating.isMultiplier`), as in 3 and 4 above; (a) ⇔ (d) is for all `1 < p < ∞`.
* (c) ⇒ (a) uses `exists_lift`: the open mapping theorem applied to `f ↦ f|ℤⁿ` on `E_K^p` seen as a closed subspace of `Lp`.
