# Notebook: mistakes, clarifications and simplifications

B. Matei, Y. Meyer, J. Ortega-Cerdà, *Stable sampling and Fourier multipliers*, Publ. Mat. 58 (2014), 341–351. Pages of the journal.

## Mistakes and gaps
- **N-01, Theorem 3.1, (b) ⇒ (a) for `p < 2` and (c) ⇒ (a) for `p > 2` (p. 347): gap.** The proof takes `G ∈ 𝓕ℓ^p`, `F = χ_K G` and applies (b) to the function `f` with `f̂ = F`. But (b) is about functions of `E_K^p`, and `f ∈ L^p` is what has to be proved. It is clear for `p ≥ 2` (`f ∈ L² ∩ L^∞` if `G` is a trigonometric polynomial). For (c), the function of `E_K^p` with the given samples has to be the one with Fourier transform `χ_K G`; this needs uniqueness, which holds for `p ≤ 2` and fails for some regular `K` if `p > 4`: `E_K^p` can contain functions with spectrum in `∂K` whose periodization is zero. Example: `K = {0 ≤ x₁ ≤ 2π, h(x₁) ≤ x₂ ≤ h(x₁) + 2π}` with `h` smooth, `2π`-periodic and not constant, and `f(x) = (e^{2πi x₂} - 1) g(x)`, where `g` is the inverse Fourier transform of a smooth density on an arc of the lower graph with nonzero curvature; `f = 0` on `ℤ²` (not formalized). What is proved here: (a) ⇔ (d) and (a) ⇒ (b), (c) for all `p`; (b) ⇒ (a) for `p ≥ 2`; (c) ⇒ (a) for `p ≤ 2`. We do not know if the other two implications are true for all regular `K`.
- **N-02, Section 4 (p. 348): `K` is not regular if the coordinate systems of Definition 2.1 are rectangular**, as the proof of Lemma 2.4 needs (it uses that translations are isometries of `𝓕L^p`). `K` has cusps at `(0, 2π)` and `(2π, 2π)`. In smooth curvilinear coordinates `K` is an epigraph there, so with that reading the sentence after Definition 2.1 is right, but then the proof of Lemma 2.4 has to be changed. Lemma 2.4 is true for this `K`: near a cusp use the translations by `(±G(ε)/2, -ε)`, `G(ε) = π - √(π² - ε²)`. For `p > 2` nothing of this is needed ((b) ⇒ (a) does not use regularity). For `p < 2` there is also N-01, and we give a direct argument: blueprint M14.5.
- **N-03, Section 4: `D₂` must be the open disc**; with the closed one `K` is not closed.
- **N-04, Theorem 5.1 (p. 348): false for some compact sets if `p < 2`.** "The fact that it is a projection onto the functions with spectra lying in `K` implies that `T̃` is the multiplier given by `χ_K`" needs enough functions in `E_K^p`. There are compact sets with `|K| > 0` and `E_K^p = {0}` for `p < 2` (Y. Katznelson, Bull. Amer. Math. Soc. 70 (1964), 722–723, for the circle; A. M. Mantero, *Sets of uniqueness and multiplicity for L^p*, Pacific J. Math. 63 (1976), 467–480, Theorem 1, for all nondiscrete locally compact abelian groups); then the empty sequence is complete interpolating and `χ_K` is not a multiplier. The empty sequence is not essential: if `I` is a cube disjoint from `K`, then `E_{K∪I}^p = E_I^p` has a lattice as complete interpolating sequence, and `χ_{K∪I}` is not a multiplier. True for `p ≥ 2` and every `K`, and for all `p` if `|∂K| = 0` (Riemann integrable, as in Lemma 2.5). The counterexample is quoted, not formalized.
- **N-08, (3.3) (p. 347)**: a constant `C` is missing: `‖χ_K G‖ ≤ C‖G‖`. With `C = 1` it is false for `n = 1`, `K = [-π, π]`, `G = 1`, `p < 2`.

## Clarifications
- **N-05, Corollary 5.1 (p. 350)**: `n ≥ 2` (the standing assumption of the introduction) and `K ≠ ∅` have to be written. For `n = 1`, `K = [-π, π]` and `Λ = ℤ` is a counterexample (formalized).
- **N-06, Definition 2.2 and Section 5**: a complete interpolating sequence is separated: this is proved, not assumed.
- **N-07, Lemma 3.1 (b)**: for `p > 2` the product of `m` and a distribution of `𝓕ℓ^p` has no meaning; (b) is the inequality for trigonometric polynomials. In Lean the duality `isMultiplierFL_conjExponent` (p. 346) is for bounded `m`.
- **N-09, Lemmas 2.5 and 2.6**: only Lemma 2.5 (a) needs `|∂K| = 0`, and only for `p < 2`. Lemma 2.5 (b) and Lemma 2.6 (a) hold for every compact set, and Lemma 2.6 (b) for every set.
- **N-10, p. 345**: for `p = 2` the equivalence with (2.6) holds for every compact set.
- **N-11, Theorem 5.1, (5.4)**: `T_R` is a projection because `T_x` is the identity on `E_K^p` and its range is in `E_K^p`; an average of projections is not a projection in general.
- **N-12, Section 4 (p. 347)**: "if `φ` does not vanish identically on `∂B`" needs a hypothesis on `φ`; continuity is enough. This remark on `φ χ_B` is not formalized; only the case `φ = 1` is.
- **N-13, Definition 2.1 (a)**: connectedness is not used.
- **N-17, (5.5) (p. 349)**: misprint: with `x = u + y` the second ball is `B(-y, R)`, not `B(y, R)`. No consequence.
- **N-18, Lemma 2.5 (b) (p. 345)**: `φ = 1` on `K` is not enough for `F = φG` when `F` is a distribution; `φ = 1` in a neighbourhood of `K` is needed (and possible).
- **N-19, Definition 2.2**: the Lean definition does not ask that `Γ` is uniformly separated; it makes no difference for the results (lattices, and N-06).
- **N-20, misprints (pp. 346–347)**: `ℤⁿ` for `2πℤⁿ` (three times, in "fundamental domain for"), "the next section" for Section 4, `F = ∑ F_j` for `φF = ∑ F_j`, `E_k^p` for `E_K^p`.

## Simplifications
- **N-14, Corollary 5.1**: no curvature is needed. Every direction is a normal of `∂K` (at a point where the linear form is minimal), so class `C¹` is enough.
- **N-15, Theorem 5.1**: the theorem on operators that commute with translations is not needed; on the functions whose spectrum does not meet `∂K` the operator is computed directly. This is enough for Corollary 5.1.
- **N-16, Fefferman's theorem**: Meyer's lemma is an exact identity on test functions that vanish near the boundary, without passing to the limit; the inequality of Marcinkiewicz–Zygmund follows from an average on the unit ball of `ℂ^N`, without Khintchine's inequality; the Kakeya set is explicit, `y = ∑ ε_i 2^{-i}(t - (i-1)/m)`.
