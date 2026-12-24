# M01 — `Basic.lean`: functions with compact spectrum
Depends on: `Defs`; Mathlib (`SchwartzMap`, `HasTemperateGrowth`, convolution); Tau Ceti (`TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff`).
Write `e(t) = e^{2πit}`. `∫ u 𝓕φ = ∫ 𝓕u φ` for `u` integrable and `φ ∈ 𝓢` (Mathlib: `VectorFourier.integral_fourierIntegral_smul_eq_flip`, `SchwartzMap.integral_fourier_mul_eq`).

1. `HasSpectrumIn.integral_eq_zero`. Let `b_R(ξ) = b(ξ/R)` be a cut-off (`b = 1` on the unit ball, compact support). `b_R φ → φ` in `𝓢` as `R → ∞`, so `𝓕(b_Rφ) → 𝓕φ` in `𝓢`, hence in `L^q` (`1/p + 1/q = 1`), and `∫ f 𝓕(b_Rφ) = 0` passes to the limit by Hölder. `tsupport (b_Rφ) ⊆ tsupport φ`.
   To avoid convergence in `𝓢`: `𝓕(b_Rφ) = 𝓕b_R ⋆ 𝓕φ`, an approximate identity; or bound `‖(1+|x|²)^N (𝓕(b_Rφ) - 𝓕φ)‖_∞` by the `L¹` norms of finitely many derivatives of `(1-b_R)φ`.
2. `exists_reproducing`. Smooth Urysohn (`exists_contDiff_tsupport_subset`, or `exists_contMDiff_...`): `χ ∈ C_c^∞(U)`, `χ = 1` near `K`. `θ = 𝓕⁻χ`.
3. `eq_integral_of_mem_PW`. `g = conv f θ` is continuous. For `φ ∈ C_c^∞`: `∫ (f - g) 𝓕φ = ∫ f(y) [𝓕φ(y) - ∫ θ(x-y) 𝓕φ(x) dx] dy`, and `∫ θ(x-y)𝓕φ(x)dx = 𝓕(χφ)(y)` since `𝓕(θ(·-y))(ξ) = e(-⟪y,ξ⟫)χ(ξ)`. So the bracket is `𝓕((1-χ)φ)`, `(1-χ)φ ∈ C_c^∞` vanishes near `K`: the integral is zero. Then `∫ (f-g) ψ = 0` for `ψ ∈ 𝓕(C_c^∞)`, dense in `𝓢` (item 1 with `K = ∅` gives it for all `ψ ∈ 𝓢`), so `f = g` a.e. (`ae_eq_zero_of_integral_contDiff_smul_eq_zero`), and everywhere by continuity.
   Fubini: `∫∫ |f(y)||θ(x-y)||𝓕φ(x)| ≤ ‖f‖_p ‖|θ~| ⋆ |𝓕φ|‖_q < ∞`.
4. `exists_mem_PW_ae_eq`: the same computation gives `f = conv f θ` a.e.; take `g = conv f θ`, continuous.
5. `exists_norm_le_of_mem_PW`, `exists_norm_sub_le_of_mem_PW`: Hölder in 3: `|f(x)| ≤ ‖f‖_p ‖θ‖_q`; `|f(x)-f(y)| ≤ ‖f‖_p ‖θ(x-·)-θ(y-·)‖_q ≤ ‖f‖_p |x-y| sup_{|h|≤1}‖…‖` : for `|x-y| ≤ 1`, `|θ(x-z)-θ(y-z)| ≤ |x-y| M (1+|x-z|)^{-N}` by the mean value theorem; for `|x-y| > 1` use the bound of `f`.
6. `PW_mono_exponent`: `|f|^q ≤ ‖f‖_∞^{q-p}|f|^p`; `q = ∞` from 5. `PW_mono_set`: clear.
7. `tsupport_fourier_subset`: `∫ 𝓕f φ = ∫ f 𝓕φ = 0` for `φ ∈ C_c^∞(Kᶜ)`; `Kᶜ` is open, so `𝓕f = 0` there, and `K` is closed.
8. `eLpNorm_conv_le`: Young (`convolution` in Mathlib/Tau Ceti: search `eLpNorm_convolution_le`; else Hölder with the measure `|θ(x-y)|dy` and Fubini).
9. `conv_mem_PW`: continuity and `L^p` from 8. For `φ` with support off `L ∩ tsupport 𝓕θ`: `∫ conv f θ 𝓕φ = ∫ f 𝓕(𝓕θ·φ)` as in 3, and `𝓕θ φ ∈ C_c^∞` has support off `L`.
10. `hasSpectrumIn_univ`: `Disjoint (tsupport φ) univ` forces `φ = 0`. `modulate`: `∫ e(⟪v,x⟫)f 𝓕φ = ∫ f 𝓕(φ(·+v))` [`𝓕(φ(·+v))(x) = e(⟪v,x⟫)𝓕φ(x)`]; `supp φ(·+v) = supp φ - v` is off `K` iff `supp φ` is off `v + K`. `translate`: `∫ f(x-y)𝓕φ(x)dx = ∫ f 𝓕(e(-⟪y,·⟫)φ)`.
11. `mul_schwartz`: `g 𝓕φ = 𝓕Φ` with `Φ(ξ) = ∫ 𝓕g(η) φ(ξ+η) dη` [check: `𝓕Φ(x) = ∫ 𝓕g(η) e(⟪x,η⟫) dη 𝓕φ(x) = g(x)𝓕φ(x)`]. `Φ ≠ 0` at `ξ` needs `ξ + η ∈ supp φ`, `η ∈ supp 𝓕g`, so `supp Φ ⊆ supp φ - supp 𝓕g` (compact), off `K` if `supp φ` is off `K + supp 𝓕g`. `Φ ∈ C_c^∞` (convolution of `φ` with the reflection of `𝓕g`).
12. `exists_schwartz_eq_mul`: by 3 `f` is smooth and `∂^αf = conv f (∂^αθ)` is bounded: `f` has temperate growth, `SchwartzMap.smulLeftCLM` (or `bilinLeftCLM`).
13. `exists_mem_PW_of_tendsto`: `∫ g 𝓕φ = lim ∫ f_j 𝓕φ = 0`; item 4.
14. `fourierInv_mem_PW` (`p ≠ 0`: in Mathlib `MemLp f 0` asks for a support of finite measure): `𝓕⁻F ∈ 𝓢`; `∫ 𝓕⁻F 𝓕φ = ∫ F φ = 0`. `hasSpectrumIn_fourierInv`: the same with `F` integrable; `Fφ = 0` a.e.
15. `exists_eq_fourierInv_of_mem_PW`: by 6 `f ∈ L²`; `F₀ = 𝓕f` in `L²` (`Lp.fourierTransformₗᵢ`). `∫ F₀ φ = ∫ f 𝓕φ = 0` for `φ` off `K`: `F₀ = 0` a.e. off `K`; put `F = 1_K F₀`, integrable since `K` is bounded. `f = 𝓕⁻F` a.e., both continuous.
16. `zero_mem_PW`, `PW_add`, `PW_sub`, `PW_smul`: `f 𝓕φ` is integrable by Hölder (`𝓕φ ∈ L^q`), so the integral is additive. `HasSpectrumIn` alone is not additive.
17. `conv_fourierInv`: Fubini, `∫ 𝓕⁻H(y) θ(x-y) dy = ∫ H(ξ) e(⟪x,ξ⟫) 𝓕θ(ξ) dξ`.

Items 1, 3, 9, 11 and `hasSpectrumIn_fourierInv` hold for any set `K` (no hypothesis): the cut-offs make the test functions compactly supported.
Library results that may shorten the proofs (check names and conventions): `TemperedDistribution.ae_eq_fourierInv_convolution_of_isVanishingOn`, `TemperedDistribution.hasTemperateGrowth_schwartzConvolution`, `Integrable.integral_bilin_fourierInv_eq` (Tau Ceti).

## Implementation notes

* `fourierInv_mem_PW` excludes `p = 0`, since `MemLp f 0` asks for a support of finite measure.
* The compactness of `K` is not needed for the reproducing formula once it holds near `K`.
* `HasSpectrumIn.integral_eq_zero` uses the cut-offs of Tau Ceti (`SchwartzMap.tendsto_smulLeftCLM_contDiffBump`), so the convergence is in `𝓢`.
* Item 3: `ae_eq_conv` compares the integrals of `f` and `conv f θ` against `𝓕φ` for every `φ ∈ 𝓢`, then against real test functions (writing them as `𝓕 (𝓕⁻ G)`).
* Smoothness and the derivatives of `conv f θ` come from `TemperedDistribution.schwartzConvolution`; Young's inequality is `MeasureTheory.eLpNorm_convolution_le`.
* `fourier_coe_fourierInv` and `fourierInv_fourier_coe` (Fourier inversion for the underlying functions of Schwartz functions) are public, for the later modules.
