# M16 — `Paper.lean`: the normalization of the paper
Depends on: all. `κ = 2π`, `K' = κ^{-1}K` (`(2π)⁻¹ • K`), `p' = ENNReal.ofReal p`.
Dictionary (private lemmas, first step): `ft f ξ = 𝓕f(ξ/κ)`; `invFt F x = 𝓕⁻(F(κ·))(x)` (change of variables, `κⁿ`); `ft φ = κⁿ𝓕(φ(κ·))` for the test function `φ`; `f ∈ EK p K ⇔ f ∈ PW p K'` (`φ ↦ κ^{-n}φ(κ^{-1}·)`); `∫⁻‖f‖ₑ^p = eLpNorm^p`, `∑'‖f γ‖ₑ^p = sampleNorm^p`; `Summable ‖a‖^p ⇔ MemLp a p' count`; so `IsStableSampling p K Γ ⇔ IsSampling p' K' Γ`, etc.; `IsFundamentalDomain K ⇔ IsFundDomain K'`; `IsMultiplierFL p m ⇔ IsMultiplier p' (m(κ·))`, `m = K.indicator 1`: `chi K'`; `IsRegularCompact`, `IsC1Domain`, `volume (∂K) = 0`, `IsCompact` pass to `K'` (scaling; for `IsLocalEpigraph` `A' = κ^{-1}A(κ·)`, same `ν`).
* `shannon`: `K = [-ω,ω]ⁿ`. `f ∈ EK p K ⇔ x ↦ f((π/ω)x) ∈ PW p (cube n)`; samples at `(π/ω)k`. `shannon_unique`: `h ≤ π/ω`: `f-g ∈ EK` for the cube of half-side `π/h ≥ ω`, zero on `hℤⁿ`.
* `shannon_two`: `sampleNorm_two_eq`, `h = π/ω`, `n = 1`. `shannon_top`, `shannon_one`: M10.
* `lemma_2_4`: `g = 𝓕⁻F`. `lemma_2_4_circle`: radius `(2π)^{-1}`: scale `circleWave`.
* `section_4`: `feffermanSet = 2π • exampleSet`. `corollary_5_1_dim_one`: `IsRestrictionIso` of the cube, uniqueness from sampling; `IsC1Domain`: `ρ(y) = ±y₀ - π` near `±π`.
* `lemma_2_1_top`: a continuous function is bounded by its essential supremum.
* Not covered: the remark of p. 347 on `φχ_B` (N-12).
