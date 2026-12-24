# M13 — `Fefferman.lean`
Depends on: M01, M11, M12. C. Fefferman, Ann. of Math. 94 (1971), with Meyer's lemma. `v_s = e_i + s e_j`, `H_v = {ξ : ⟪ξ,v⟫ > 0}`.
1. `hasHalfSpaceBlowup_of_defining`: `ρ(x+ξ/r) = -c⟪ξ,v⟫/r + o(1/r)` uniformly for `ξ` in the bounded set `C`; `|⟪ξ,v⟫| ≥ δ` on `C`. So `ρ(x+ξ/r) < 0` (resp. `> 0`) for `r ≥ r₀`; since `K = {ρ ≤ 0}` near `x` and `ρ` is continuous at these points, they are in `interior K` (resp. not in `closure K`). `C = ∅` trivial.
2. `exists_hasHalfSpaceBlowup`: `x` a minimum of `⟪·,v⟫` on `K`; `x ∈ ∂K` (`v ≠ 0`). `ρ` of `exists_defining`: `ρ(x) = 0` (`x ∈ K` gives `≤ 0`; if `< 0` then `x ∈ interior K`). If `dρ(ξ) < 0` then `x+tξ ∈ K` for small `t > 0`, so `⟪ξ,v⟫ ≥ 0`. So `{dρ < 0} ⊆ {⟪·,v⟫ ≥ 0}`, and `dρ = -c⟪·,v⟫` with `c > 0` (two linear forms, one nonzero, with this inclusion are opposite multiples). Then 1. **No curvature is needed.**
3. `isC1Domain_closedBall`: `ρ(y) = ‖y-x‖² - r²`.
4. `IsMultiplier.isRestrictedMultiplier`: `f = 𝓕⁻F`, `chi K · F = K.indicator F`.
5. **Meyer's lemma** `eLpNorm_halfSpace_le`. `C_i = supp G_i` splits into the compact parts `⟪ξ,v_i⟫ > 0` and `< 0`; let `r` be large, so that for all `i`: `x_i + r^{-1}C_i ⊆ U`, the first part goes to `interior K`, the second one out of `closure K`. For `w ∈ ℂ^ι`: `F_w(ξ) = ∑_iw_iG_i(r(ξ-x_i)) ∈ C_c^∞(U∖∂K)`, and `K.indicator F_w = ∑w_i(H_{v_i}.indicator G_i)(r(ξ-x_i))` **exactly**. `𝓕⁻(G(r(·-x_i)))(y) = r^{-n}e(⟪x_i,y⟫)(𝓕⁻G)(y/r)`. `hC` for `F_w` and M12 with `g_i(y) = r^{-n}e(⟪x_i,y⟫)𝓕⁻G_i(y/r)`, `h_i` the same with the indicator; the modulations have modulus one, and the dilation multiplies both sides by the same factor. `H.indicator G_i ∈ C_c^∞`.
6. `exists_approx_away_hyperplane`. Normalize `v`. `ρ ∈ 𝓢(ℝ)` with `𝓕ρ = 1` near `0`, compact support; `M_λf(x) = ∫f(x-tv)λρ(λt)dt`; `𝓕(M_λf)(ξ) = 𝓕f(ξ)𝓕ρ(⟪ξ,v⟫/λ)`. First replace `f` by `f·1_{|f| ≤ M}`, `M = ‖f‖_∞` (the integral is over lines and `f` is bounded only a.e.); this changes neither `𝓕f` nor the norms. If `supp f ⊆ B(0,R)` the integral is over an interval of length `≤ 2R/|v|`: `‖M_λf‖_∞ ≤ CRλ‖ρ‖_∞‖f‖_∞ → 0` as `λ → 0`, and `‖M_λf‖₁ ≤ ‖ρ‖₁‖f‖₁`; so `‖M_λf‖_p^p ≤ ‖M_λf‖_∞^{p-1}‖M_λf‖₁ → 0`, **because `p > 1`**.
   `ψ ∈ 𝓢`, `𝓕ψ ∈ C_c^∞`, `𝓕ψ(0) = 1`, `ψ_ε = ε^{-n}ψ(·/ε)`. `G_{ε,λ} = 𝓕f(ξ)(1-𝓕ρ(⟪ξ,v⟫/λ))𝓕ψ(εξ)`: smooth (`𝓕f` is, as `f` has compact support), compact support, zero near `v^⊥`. `𝓕⁻G = (f-M_λf)⋆ψ_ε`, `‖f-𝓕⁻G‖_p ≤ ‖f-f⋆ψ_ε‖_p + ‖ψ‖₁‖M_λf‖_p → 0`. `|G| ≤ B|𝓕f|`, `B = (1+‖𝓕ρ‖_∞)‖𝓕ψ‖_∞`; pointwise convergence off `v^⊥` for `λ,ε → 0`.
   **`volume_planar_prod_cube`** (interface with M11): `PiLp.volume_preserving_ofLp` and `measurePreserving_piEquivPiSubtypeProd` split the coordinates into `{i, j}` and the others; the cube has volume one. It gives `|P_k| = |E_k| = δ`, `|⋃P_k| = 1`, `|⋃E_k| ≤ ε` in 8. The same splitting gives the factorization of `𝓕1_P` in 7.
7. `exists_pairing_strip`. `P_a` = strip over `[a,a+1]`. Change of variables `x_j = z + s x_i + b` (determinant one): `𝓕(1_{P_a})(ξ) = e(-bξ_j) 𝓕1_{[a,a+1]}(ζ) 𝓕1_{[0,δ)}(ξ_j) ∏_l𝓕1_{[0,1]}(ξ_l)`, `ζ = ξ_i + sξ_j = ⟪ξ,v_s⟫`. In the product the phases cancel and by Fubini (variables `ζ, ξ_j, ξ_l`)
   `∫_{H_v} = I · δ · 1`, `I = ∫_0^∞ 𝓕1_{[2,3]}(ζ) conj 𝓕1_{[0,1]}(ζ) dζ` (Plancherel: `∫|𝓕1_{[0,δ)}|² = δ`). `I = lim_{η→0}∫_0^∞e^{-2πηζ}∫_2^3∫_0^1e(-(t-x)ζ)dxdtdζ = lim ∫∫ dxdt/(2π(η+i(t-x))) = (1/2πi)∫∫dxdt/(t-x) ≠ 0` (`1 ≤ t-x ≤ 3`). `c = I`.
8. **`not_isRestrictedMultiplier`**. Suppose the constant `C`. Given `ε`, M11: `N, s_k, b_k`, `δ = 1/N`; `P_k` strips over `[2,3]`, `E_k` over `[0,1]` (`i` the variable). `P_k` disjoint, `|⋃P_k| ≤ 1`, `|P_k| = |E_k| = δ`; `|⋃E_k| ≤ ε`. `x_k ∈ U` for `s_k`. With `S(g) = (∑|g_k|²)^{1/2}`:
   *Case `p < 2`.* `f_k = 1_{E_k}`, `g_k = 1_{P_k}`, `1/p+1/q = 1`. `G_k^{(m)}` of 6 for `f_k`. By 7 (conjugated) and dominated convergence `∑_k∫𝓕⁻(1_{H_k}G_k^{(m)}) g_k = ∑_k∫_{H_k}G_k^{(m)} conj 𝓕g_k → ∑_kc̄δ = c̄` (`|G^{(m)}| ≤ B|𝓕f_k|`, `𝓕f_k𝓕g_k ∈ L¹`). On the other side, by Cauchy–Schwarz, Hölder and 5, `|…| ≤ ‖S(𝓕⁻1_{H_k}G_k^{(m)})‖_p‖S(1_{P_k})‖_q ≤ C‖S(𝓕⁻G_k^{(m)})‖_p·1 → C‖S(1_{E_k})‖_p`. Hölder on `⋃E_k`: `‖S(1_{E_k})‖_p ≤ |⋃E_k|^{1/p-1/2}(∑|E_k|)^{1/2} ≤ ε^{1/p-1/2}`. So `|c| ≤ Cε^{1/p-1/2}` for all `ε`: contradiction.
   *Case `p > 2`.* `f_k = 1_{P_k}`, `g_k = 1_{E_k}`: `|c| ≤ C‖S(1_{P_k})‖_p‖S(1_{E_k})‖_q ≤ C·1·ε^{1/q-1/2}`, `q < 2`.
9. `IsC1Domain.not_isMultiplier`: 2 for `v_s ≠ 0`, `U = univ`, 4, 8 with the first two coordinates.

## Implementation notes

**Files.** `Fefferman/Meyer.lean` (half-spaces, dilations, Meyer's lemma), `Fefferman/Approx.lean` (item 6),
`Fefferman/Strips.lean` (strips and item 7), `Fefferman.lean` (items 8, 9, 1–4). `StableSampling.Fefferman`
imports them all.

**From `Basic`** only `eLpNorm_conv_le` is used (and the definition `conv`).

**Item 6.** `v` is not normalized (the length of the parameter interval is `2R/‖v‖`). The cut-offs are
smooth bumps between the balls of radii one and two (`exists_schwartz_cutoff`, on `ℝ` and on `ℝⁿ`),
with values in `[0,1]`, so `B = 1`. `‖f - f⋆ψ_ε‖_p → 0` is Tau Ceti's `L^p` approximate identity
`tendsto_eLpNorm_convolution_comp_inv_smul_sub` (`exists_approx_identity`), and the convolution
theorem is `Real.convolution_fourierInv_eq` (`conv_fourierInv_schwartz`). `‖M_λf‖_p → 0` is
`tendsto_eLpNorm_lineAvg` (weights `wideWeight`), from the logarithmic convexity of the norms
`eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow` between `L^1` and `L^∞`. The other steps of
`exists_approx_away_hyperplane` are `exists_bounded_representative`, `exists_small_lineAvg` and
`exists_testFunction_sub_lineAvg`.

**Meyer's lemma** (item 5) is split into `indicator_dilate_eq` (the dilate cut to `K` is the dilate
of the cut to `H_v`), `testFunction_sum_dilate`, `eLpNorm_sqrt_sum_indicator_le` (M12 and `hC`) and
`eLpNorm_sqrt_sum_dilate` (the dilation factor).

**`volume_planar_prod_cube`** is as in the document. **Item 7** does not split the coordinates: the map
`y ↦ y + (s y_i + b) e_j` (a shear and a translation) sends a box onto the strip, so `𝓕 1_P` is a product
of one-dimensional transforms (`fourier_chi_strip`); a second shear turns `H_v` into `{ζ_i > 0}`.
`c ≠ 0`: only `Im I_η ≤ -1/(20π)` is computed (`τ/(η²+τ²) ≥ 1/10`), not the limit of `I_η`; the
steps are `lineF_Icc_mul_star`, `tendsto_integral_Ioi_exp_mul` (Abel),
`integral_Ioi_exp_mul_integral_fourierChar` and `im_inv_two_pi_mul_le`. The volume and the
boundedness of a strip are `volume_strip` and `isBounded_strip`.

**Item 8.** Meyer's lemma and the duality are one lemma, `enorm_sum_pairing_le`:
`‖∑_k ∫_{H_k} 𝓕1_{A_k} conj 𝓕1_{B_k}‖ ≤ C ‖S(1_A)‖_p ‖S(1_B)‖_q`; the two cases `p < 2`, `p > 2` only
choose which of `E_k`, `P_k` is `A_k` (`enorm_le_mul_rpow`, with the strips of
`exists_kakeya_strips`). The square functions of general families are `sqsum`, with Cauchy–Schwarz
and Hölder in `enorm_sum_integral_mul_le`; the limit in the `k`-th pairing is
`tendsto_integral_halfSpace`.

**Item 2.** The linear algebra (`dρ` and `⟪·,v⟫` are opposite multiples) is
`exists_neg_smul_of_inner_neg`.
