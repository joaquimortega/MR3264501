# M15 — `CompleteInterpolating.lean`: Section 5 (pp. 348–350)
Depends on: M02, M08, M13. `Lp`-spaces: `X = {f ∈ Lp : HasSpectrumIn f K}`, closed subspace; every class has a unique representative in `PW p K` (M01.4), with evaluations bounded by `C‖f‖_p`.
1. *`T₂` bounded.* `a ∈ ℓ^p(Λ) ↦` the unique `f ∈ PW p K` with `f = a` on `Λ`: linear by uniqueness; closed graph (`LinearMap.continuous_of_isClosed_graph`): `a_j → a`, `f_j → f` give `f(λ) = a(λ)`. So `‖f‖_p ≤ C‖a‖_p`: `isSampling` (if `(f(λ)) ∉ ℓ^p` the right side is `∞`; `C > 0`). `Λ` is countable or not: `ℓ^p(Λ)` is `lp (fun _ : Λ ↦ ℂ) p` or `Lp` of the counting measure.
2. *Separated.* `f_λ = T₂(δ_λ)`, `‖f_λ‖_p ≤ C`, `f_λ(λ)-f_λ(λ') = 1 ≤ C'C|λ-λ'|` (`exists_norm_sub_le_of_mem_PW`). The paper assumes it in the definition.
3. *`T₁`, `T`.* `θ` of `exists_reproducing` (`U = univ`). `T₁f = (conv f θ(λ))_λ`, bounded on `L^p` by Lemma 2.1 for the compact `tsupport 𝓕θ` (`conv_mem_PW`, `eLpNorm_conv_le`). `T = T₂T₁ : Lp → Lp`, range in `X`; `Tf = f` for `f ∈ X`.
4. *`exists_invariant_form`.* `τ_xf = f(·-x)`; `b_x(f,g) = ∫T(τ_xf)·τ_xg`. `|b_x| ≤ ‖T‖‖f‖_p‖g‖_q`; continuous in `x` (translations are strongly continuous on `L^p`, `L^q`, `p,q < ∞`: `Lp` `DomAddAct` continuity). `B_R(f,g) = ⨍_{B(0,R)}b_x(f,g)dx`, `B = ` limit along an ultrafilter `≤ atTop` (`Ultrafilter.of atTop`, `IsCompact.ultrafilter_le_nhds`; this replaces the sequence of the paper given by Banach–Alaoglu). Bilinear and bounded.
   Invariance: `b_x(τ_yf,τ_yg) = b_{x+y}(f,g)`; the averages on `B(0,R)` and `B(y,R)` differ by `≤ M|B(0,R)△B(y,R)|/|B(0,R)| ≤ M'|y|/R → 0` ((5.5)). [`(R+|y|)^n-(R-|y|)^n` over `R^n`.]
   `f ∈ X`: `τ_xf ∈ X`, `b_x = ∫fg`. `𝓕⁻g` off `K`: `g = 𝓕φ`, `τ_xg = 𝓕(e(…)φ)`, `T(…) ∈ X`, so `b_x = 0` (`HasSpectrumIn.integral_eq_zero`).
5. *Commutation with convolutions* (replaces "a bounded operator that commutes with translations is a multiplier"). `θ̌(x) = θ(-x)`: `B(conv f θ, g) = B(f, conv g θ̌)`: for fixed `g`, `B(·,g)` is `f ↦ ∫f h_g` with `h_g ∈ L^q` (duality, `p < ∞`), so `B(conv f θ,g) = ∫θ(y)B(τ_yf,g)dy` by Fubini; `B(τ_yf,g) = B(f,τ_{-y}g)`; and the same in the second variable (`q < ∞`).
   (i) `f ∈ L^p` with spectrum in a compact `L`, `L ∩ K = ∅`: `B(f,g) = 0` for `g ∈ 𝓢`: `f = conv f θ` with `𝓕θ = 1` near `L`, support off `K`; `𝓕⁻(conv g θ̌) = 𝓕⁻g·𝓕θ` is off `K`; property 4.
   (ii) `g ∈ 𝓢` with `𝓕⁻g ∈ C_c^∞(interior K)`: `B(f,g) = ∫fg`: `g = conv g θ̌`, `𝓕θ = 1` near `supp 𝓕⁻g`, support in `interior K`; `B(f,g) = B(conv f θ,g) = ∫ conv f θ g = ∫fg`.
6. `isRestrictedMultiplier`: `F ∈ C_c^∞` off `∂K`, `F₁ = K.indicator F`, `F₂ = F-F₁`, compact supports in `interior K` and `Kᶜ`. For `g ∈ 𝓢`: `∫𝓕⁻F₁g = B(𝓕⁻F₁,g) = B(𝓕⁻F,g)` by (i), `≤ C‖𝓕⁻F‖_p‖g‖_q`; converse of Hölder with `g ∈ 𝓢` (dense in `L^q`).
7. `isMultiplier`. Claim: `B(f,g) = ∫1_K𝓕f𝓕⁻g` for `f, g` with `𝓕f, 𝓕⁻g ∈ C_c^∞`; then `|∫𝓕⁻(1_K𝓕f)g| ≤ C‖f‖_p‖g‖_q`, and as such `f`, `g` are dense (`TauCeti` `Density`, or cut-off as in M01.1 and Fatou), the multiplier inequality. For `p < 2`, `h = 𝓕⁻(1_K𝓕f)` is not known to be in `L^p`: use the converse of Hölder without membership, `AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_inner_simpleFunc_le` (Tau Ceti, `MeasureTheory/Function/Lp/Duality`). It tests with simple functions `g`: approximate them by `g_j` with `𝓕⁻g_j ∈ C_c^∞`, in `L^q` and in `L²` at the same time (`h ∈ L²`).
   Elementary bound: `r ≥ 2`, `v` bounded with compact support: `‖𝓕^{±1}v‖_r ≤ ‖v‖₂^{2/r}‖v‖₁^{1-2/r}`.
   *`p ≥ 2`, any `K`.* `u = 𝓕f`. `f¹ = 𝓕⁻(1_Ku) ∈ L² ∩ L^∞ ⊆ L^p`, spectrum in `K`: `B(f¹,g) = ∫f¹g`. `f² = 𝓕⁻(1_{Kᶜ}u)`: `u_j ∈ C_c^∞(Kᶜ)`, `u_j → 1_{Kᶜ}u` in `L¹` and `L²`; by the elementary bound `𝓕⁻u_j → f²` in `L^p`, and `B(𝓕⁻u_j,g) = 0` by (i). So `B(f,g) = ∫f¹g`.
   *`p ≤ 2`, `|∂K| = 0`.* `w = 𝓕⁻g`; `w_j ∈ C_c^∞(ℝⁿ∖∂K)`, `w_j = 1_Kw_j + 1_{Kᶜ}w_j → w` in `L¹` and `L²` since `∂K` is a null set; `𝓕w_j → g` in `L^q`, `q ≥ 2`. By (ii) and property 4: `B(f,𝓕w_j) = ∫f𝓕(1_Kw_j) = ∫1_K𝓕f w_j → ∫1_K𝓕f w`.
   **For `p < 2` the condition cannot be dropped**: there are compact sets `K`, `|K| > 0`, with `E_K^p = {0}` (Katznelson, Hirschman); then `Λ = ∅` is complete interpolating and `χ_K` is not a multiplier.
8. `not_isCompleteInterpolating`: 6, `IsC1Domain.exists_hasHalfSpaceBlowup`, `not_isRestrictedMultiplier` (`U = univ`).

## Implementation notes

* The module is split: `CompleteInterpolating/Operator.lean` (steps 1-3), `Form.lean` (step 4),
  `Approximation.lean` (cut-offs, `L^r` bounds, density) and `CompleteInterpolating.lean`
  (steps 5-8). No statement of the paper's results was changed.
  `IsCompleteInterpolating.isSeparatedFor` is in `Operator.lean`.
* Step 1: the closed graph theorem gives the interpolation operator `ℓ^p(Λ) → L^p` for any `Λ`
  (`Lp` of the counting measure of the subtype); countability of `Λ` is not used.
* Step 3: `T₂` and `T₁` are only used to build one bounded projection `T` of `L^p` onto the
  functions with spectrum in `K` (`exists_projection`).
* Step 4: the averaging is stated for an arbitrary bounded `T` (`exists_average_form`), with the
  property "if `b_x(f,g) = c` for all `x` then `B f g = c`".
* Step 5: the duality representation of `B(·,g)` is not needed. The class of `conv f θ` is the
  Bochner integral `∫ θ(y) τ_y f dy` (Tau Ceti, `integral_smul_translateLp_ae_eq_convolution`), and
  the continuous linear map `B(·,g)` passes through it. The same lemma applied to the pairing
  `∫ f g` replaces the Fubini computation `∫ (conv f θ) g = ∫ f g` of (ii).
* Step 7: the claim `B(f,g) = ∫ 𝓕⁻(1_K 𝓕f) g` holds for every Schwartz `f`, so `𝓕f` need not have
  compact support and no density in `f` is used. In the case `p ≤ 2` the test functions `g` are
  passed to the integrable functions of `L^q ∩ L²` (mollification and truncation,
  `of_forall_schwartz_of_tendsto`), which contain the simple functions of the norming lemma. In the
  case `p ≥ 2` the norming lemma for `h ∈ L^p` suffices, with density of `𝓢` in `L^q` only.
* The elementary bound of step 7 is used in the form `∫ |v|^r ≤ (sup |v|)^{r-2} ‖v‖₂²`.
* Lean: statements with `SchwartzMap.toLp` in large proofs make `isDefEq` very slow when the
  measure is left to `volume_tac` or `set` introduces the functions; the long proofs are split.
* Dominated convergence in `L^r` is `tendsto_eLpNorm_zero_of_dominated` of `Density.lean`; the
  reflection `θ(-·)` is Tau Ceti's `SchwartzMap.reflectTranslateCLM` at `0`.
* `IsCompleteInterpolating.isSampling` does not need `p ≠ ∞` mathematically. The hypothesis is used
  only through the private `eNorm_apply_le_eLpNorm_count` (`Operator.lean`), for which Mathlib has
  `eNorm_le_eLpNorm_count` without it; the frozen statement keeps the helper in place.
