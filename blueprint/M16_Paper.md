# M16 — `Paper.lean`: the normalization of the paper
Depends on: all. `κ = 2π`, `K' = κ^{-1}K` (`(2π)⁻¹ • K`), `p' = ENNReal.ofReal p`.
Dictionary (private lemmas, first step): `ft f ξ = 𝓕f(ξ/κ)`; `invFt F x = 𝓕⁻(F(κ·))(x)` (change of variables, `κⁿ`); `ft φ = κⁿ𝓕(φ(κ·))` for the test function `φ`; `f ∈ EK p K ⇔ f ∈ PW p K'` (`φ ↦ κ^{-n}φ(κ^{-1}·)`); `∫⁻‖f‖ₑ^p = eLpNorm^p`, `∑'‖f γ‖ₑ^p = sampleNorm^p`; `Summable ‖a‖^p ⇔ MemLp a p' count`; so `IsStableSampling p K Γ ⇔ IsSampling p' K' Γ`, etc.; `IsFundamentalDomain K ⇔ IsFundDomain K'`; `IsMultiplierFL p m ⇔ IsMultiplier p' (m(κ·))`, `m = K.indicator 1`: `chi K'`; `IsRegularCompact`, `IsC1Domain`, `volume (∂K) = 0`, `IsCompact` pass to `K'` (scaling; for `IsLocalEpigraph` `A' = κ^{-1}A(κ·)`, same `ν`).
* `shannon`: `K = [-ω,ω]ⁿ`. `f ∈ EK p K ⇔ x ↦ f((π/ω)x) ∈ PW p (cube n)`; samples at `(π/ω)k`. `shannon_unique`: `h ≤ π/ω`: `f-g ∈ EK` for the cube of half-side `π/h ≥ ω`, zero on `hℤⁿ`.
* `shannon_two`: `sampleNorm_two_eq`, `h = π/ω`, `n = 1`. `shannon_top`, `shannon_one`: M10.
* `lemma_2_4`: `g = 𝓕⁻F`. `lemma_2_4_circle`: radius `(2π)^{-1}`: scale `circleWave`.
* `section_4`: `feffermanSet = 2π • exampleSet`. `corollary_5_1_dim_one`: `IsRestrictionIso` of the cube, uniqueness from sampling; `IsC1Domain`: `ρ(y) = ±y₀ - π` near `±π`.
* `lemma_2_1_top`: a continuous function is bounded by its essential supremum.
* Not covered: the remark of p. 347 on `φχ_B` (N-12).

## Implementation notes
* The dictionary is split. `StableSampling/Normalization.lean` holds what does not mention the definitions of `Paper.lean`: dilations (`HasSpectrumIn.comp_smul`, `comp_smul_mem_PW`, `exists_eLpNorm_comp_smul_le`), `p`-th powers and `ℓ^p` (`exists_le_mul_iff_rpow`, `lintegral_rpow_eq`, `tsum_rpow_eq_sampleNorm`, `memLp_count_iff_summable`) and dilations of sets. The lemmas about `ft`, `invFt`, `EK` are private in `Paper.lean`. No definition was moved.
* `f ∈ EK p K ⇔ f ∈ PW p ((2π)⁻¹ • K)` holds for every `p : ℝ≥0∞`; the function is not dilated.
* `IsMultiplierFL p m ⇔ IsMultiplier p' (m(2π·))` is an identity of the two functions, with the same constant.
* `memLp_count_iff_summable` needs no countability of the index set: summability forces countable support, hence measurability. So the edge cases of `MemLp` for uncountable `Γ` do not occur, and `p = 0` never occurs (every statement has `p > 0` or `p = ∞`).
* `shannon`, `shannon_unique`, `shannon_two`, `shannon_one`: one dilation lemma for `IsRestrictionIso` and `IsInterpolating` (`a⁻¹ • K`, `a • Λ`).
* `shannon_top` does not use `not_isSampling_top` (it only denies an inequality): the function is the difference of two characters, `2i sin(ω x)`, built from `HasSpectrumIn.modulate`.
* `corollary_5_1_dim_one`: `{ξ | |ξ₀| ≤ π}` is the closed ball of `ℝ¹`, so `isC1Domain_closedBall` gives the first half.
* `lemma_2_4_circle`: the function is `circleWave ((2π)⁻¹ • x)`.
* `fourier_comp_inv_smul` holds for every `a` (it is Tau Ceti's `fourier_comp_smul`), the frontier of
  a dilated set is `TauCeti.frontier_smul₀`, and `memLp_count_iff_summable` is a wrapper of Tau
  Ceti's `memLp_count_iff_memℓp`.
