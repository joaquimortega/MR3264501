# M04 — `Synthesis.lean`: Lemma 2.3
Depends on: M02, M03.
`u = synth θ c = ∑ c(k) θ(x-k)`; `A = sup_x ∑_k |θ(x-k)| < ∞` (M02.2 and symmetry).
1. `summable_synth`: `c` is bounded (`ℓ^p ⊆ ℓ^∞`). `continuous_synth`: locally uniform convergence (`|θ(x-k)| ≤ C_R (1+|k|)^{-n-1}` for `|x| ≤ R`).
2. `exists_eLpNorm_synth_le`: Hölder `|u(x)|^p ≤ A^{p-1} ∑ |c_k|^p |θ(x-k)|`, integrate: `‖u‖_p^p ≤ A^{p-1}‖θ‖₁‖c‖_p^p`. `p = ∞`: `|u| ≤ A‖c‖_∞`. (The paper writes `θ(x-k)` in the TeX, `|θ(x-k)|` in the journal.)
3. `integral_synth_mul_fourier`: Fubini (`∑_k|c_k|∫|θ(x-k)||𝓕φ| ≤ ‖c‖_∞ A ‖𝓕φ‖₁`) and `∫ θ(x-k)𝓕φ(x)dx = ∫ e(-⟪k,ξ⟫)𝓕θ φ`.
4. `synth_mem_PW`: 1, 2, 3; if `supp φ` is off `K ⊇ supp 𝓕θ` all the terms are zero.

## Implementation notes
* The uniform bound for `∑_k |θ(x-k)|` (`exists_tsum_enorm_translate_le`) is `exists_tsum_schwartz_le` applied to `θ(-·)`.
* The dominating family on a ball is Tau Ceti's `ZLattice.exists_summable_forall_norm_poisson_left_le`, reindexed by `latticeSpanEquiv` (`Poisson.lean`).
* The translation rule for `𝓕` is Tau Ceti's `SchwartzMap.fourier_compSubConstCLM_apply`.
