# Notebook: mistakes, clarifications and simplifications

B. Matei, Y. Meyer, J. Ortega-Cerdà, *Stable sampling and Fourier multipliers*, Publ. Mat. 58 (2014), 341–351. Pages of the journal.

## Mistakes and gaps
- **N-01, Theorem 3.1, (b) ⇒ (a) for `p < 2` and (c) ⇒ (a) for `p > 2` (p. 347): gap.** The proof takes `G ∈ 𝓕ℓ^p`, `F = χ_K G` and applies (b) to the function `f` with `f̂ = F`. But (b) is about functions of `E_K^p`, and `f ∈ L^p` is what has to be proved. It is clear for `p ≥ 2` (`f ∈ L² ∩ L^∞` if `G` is a trigonometric polynomial). For (c), the function of `E_K^p` with the given samples has to be the one with Fourier transform `χ_K G`; this needs uniqueness, which holds for `p ≤ 2` and can fail for large `p`: `E_K^p` can contain functions with spectrum in `∂K` whose periodization is zero. What is proved here: (a) ⇔ (d) and (a) ⇒ (b), (c) for all `p`; (b) ⇒ (a) for `p ≥ 2`; (c) ⇒ (a) for `p ≤ 2`. We do not know if the other two implications are true for all regular `K`.
- **N-02, Section 4 (p. 348): the set `K` is not regular.** It has cusps at `(0, 2π)` and `(2π, 2π)`, where it is not the epigraph of a function in any coordinate system. So the sentence after Definition 2.1 ("required since the counter example is not a Lipschitz domain") is not right, and Theorem 3.1 cannot be quoted for `K` as it is stated. For `p > 2` this is harmless ((b) ⇒ (a) does not use regularity). For `p < 2` there is also N-01, and a direct argument is needed: blueprint M14.5.
- **N-03, Section 4: `D₂` must be the open disc**; with the closed one `K` is not closed.
- **N-04, Theorem 5.1 (p. 348): false for some compact sets if `p < 2`.** "The fact that it is a projection onto the functions with spectra lying in `K` implies that `T̃` is the multiplier given by `χ_K`" needs enough functions in `E_K^p`. There are compact sets with `|K| > 0` and `E_K^p = {0}` for `p < 2` (sets of uniqueness: Y. Katznelson, Bull. Amer. Math. Soc. 70 (1964); I. I. Hirschman and Y. Katznelson, Israel J. Math. 3 (1965)); then the empty sequence is complete interpolating and `χ_K` is not a multiplier. True for `p ≥ 2` and every `K`, and for all `p` if `|∂K| = 0` (Riemann integrable, as in Lemma 2.5). The counterexample is quoted, not formalized.
- **N-05, Corollary 5.1 (p. 350): `n ≥ 2` and `K ≠ ∅`.** For `n = 1`, `K = [-π, π]` and `Λ = ℤ` is a counterexample (formalized).

## Clarifications
- **N-06, Definition 2.2 and Section 5**: a complete interpolating sequence is separated: this is proved, not assumed.
- **N-07, Lemma 3.1 (b)**: for `p > 2` the product of `m` and a distribution of `𝓕ℓ^p` has no meaning; (b) is the inequality for trigonometric polynomials.
- **N-08, (3.3)**: a constant `C` is missing: `‖χ_K G‖ ≤ C‖G‖`.
- **N-09, Lemma 2.6 (a)** holds for every compact set.
- **N-10, p. 345**: for `p = 2` the equivalence with (2.6) holds for every compact set.
- **N-11, Theorem 5.1, (5.4)**: `T_R` is a projection because `T_x` is the identity on `E_K^p` and its range is in `E_K^p`; an average of projections is not a projection in general.
- **N-12, Section 4**: "if `φ` does not vanish identically on `∂B`" needs `φ` smooth.
- **N-13, Definition 2.1 (a)**: connectedness is not used.

## Simplifications
- **N-14, Corollary 5.1**: no curvature is needed. Every direction is a normal of `∂K` (at a point where the linear form is minimal), so class `C¹` is enough.
- **N-15, Theorem 5.1**: the theorem on operators that commute with translations is not needed; on the functions whose spectrum does not meet `∂K` the operator is computed directly. This is enough for Corollary 5.1.
- **N-16, Fefferman's theorem**: Meyer's lemma is an exact identity on test functions that vanish near the boundary, without passing to the limit; the inequality of Marcinkiewicz–Zygmund follows from an average on the unit ball of `ℂ^N`, without Khintchine's inequality; the Kakeya set is explicit, `y = ∑ ε_i 2^{-i}(t - (i-1)/m)`.
