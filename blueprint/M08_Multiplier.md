# M08 — `Multiplier.lean`: Lemma 3.1 (p. 346)
Depends on: M04; Tau Ceti `Analysis.Fourier.Multiplier.{Basic,Density,Duality,AffineChangeOfVariables}`.
1. `exists_fourierMultiplierBound`: `eLpNorm_fourierInv_clm_apply_le_of_forall_schwartzMap` (every `s ∈ 𝓢` is `𝓕f`, `f = 𝓕⁻s`); the symbol `m • id` is bounded and measurable. `isMultiplier_of_…`: apply the bound to `a = 𝓕f`.
2. `conjExponent`: `eLpNorm_fourierInv_precomp_fourier_le` with `X = Y = ℂ` gives the bound for `m(-ξ)` and exponent `q` on functions with values in `StrongDual ℂ ℂ ≅ ℂ`; then `comp_neg` (or reflect `f`). Reflection: with `g~ = g(-·)`, `𝓕⁻(m(-·)𝓕g~)(x) = 𝓕⁻(m𝓕g)(-x)`. Do not try a direct proof by the converse of Hölder: for `q < 2` it needs `𝓕⁻(m𝓕g) ∈ L^q`, which is the conclusion.
3. (a) ⇒ (b). `ψ ∈ C_c^∞`, `ψ = 1` near `supp m`, `θ = 𝓕⁻ψ`. For finite `c`: `synth θ c ∈ 𝓢`, `𝓕(synth θ c) = ψ trigPoly c`. `m trigPoly c = m 𝓕(synth θ c)`, so `‖𝓕⁻(m trigPoly c)‖_p ≤ C‖synth θ c‖_p ≤ C'‖c‖_p`.
4. `exists_le_of_summable`: truncate `c` to finite sets `s_N`: `trigPoly c_N → ∑c_ke(-⟪k,·⟫)` uniformly, `m` is integrable (bounded, compact support), so `𝓕⁻(m trigPoly c_N) → 𝓕⁻(m…)` at every point; Fatou (`Lp.eLpNorm_lim_le_liminf_eLpNorm`) and `‖c_N‖_p ≤ ‖c‖_p`.
5. (b) ⇒ (a). `χ_1,…,χ_M ∈ C_c^∞`, each with support in a ball of radius `1/8`, `∑χ_i = 1` near `supp m`. `f ∈ 𝓢`, `f_i = 𝓕⁻(χ_i𝓕f) ∈ 𝓢`, `F_i = χ_i𝓕f`. `m𝓕f = ∑mF_i`. `c_k = f_i(k)`: absolutely summable, `‖c‖_p ≤ C‖f_i‖_p ≤ C'‖f‖_p` (Lemma 2.1 for `K = supp χ_i`; `eLpNorm_conv_le`). Poisson: `G_i(ξ) = ∑_kf_i(k)e(-⟪k,ξ⟫) = ∑_lF_i(ξ+l)` [`h(x) = f_i(x)e(-⟪x,ξ⟫)`, `𝓕h(l) = F_i(l+ξ)`]. `χ̃_i ∈ C_c^∞` equal to one on the ball of radius `1/8` and with support in that of radius `1/4`: `mF_i = χ̃_i m G_i`. By 4 `‖𝓕⁻(mG_i)‖_p ≤ C‖c‖_p`, and `𝓕⁻(χ̃_i·mG_i) = 𝓕⁻(mG_i) ⋆ 𝓕⁻χ̃_i` (`eLpNorm_conv_le`).
   The paper takes cubes of side one, in the normalization with period `2π`.

## Implementation notes

* (b) ⇒ (a) of Lemma 3.1 uses a smooth partition of unity subordinate to balls of radius `1/8` (the paper takes cubes of side one, in the normalization with period `2π`), and the Poisson formula is applied to `χ 𝓕f` itself.
* The local step is `IsPeriodicMultiplier.exists_le_of_local`, with `exists_eLpNorm_samples_le` (the coefficients) and `contDiffBump_mul_tsum_eq` (the Poisson formula, `tsum_fourierInv_latticePt_mul_fourierChar` in `Poisson`).
* The duality `p ↔ q` goes through `TauCeti.eLpNorm_fourierInv_precomp_fourier_le`.
* For `p > 2` the product of `m` with an element of `𝓕ℓ^p` has no meaning in general, so `IsPeriodicMultiplier` asks for the inequality on trigonometric polynomials.
