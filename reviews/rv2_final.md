# Final review rv2 of MR3264501

Reviewed: `StableSampling/Defs.lean`, `StableSampling/Paper.lean`, `StableSamplingChallenge.lean`, `NOTEBOOK.md`, `README.md`, `formalization.yaml`, `blueprint/README.md`, `fixed/` (both PDFs, `corrections.py`, `CHANGES.md`), against the PDF of the journal. The other files of `reviews/` were not read. No Lean run was made: this review is by reading. The proofs were not reviewed (comparator does that).

## Verdict

**Accept after small corrections.** The 28 statements say what the paper says, or the declared correction of it. None is vacuous. The five entries N-01, N-02, N-03, N-04, N-08 are right: I tried to refute each one and could not. No blocker. Two major findings, both in documents: one step of the new argument of Section 4 in the corrected paper is not justified, and the description in `formalization.yaml` claims Corollary 5.1 without `p ≠ 2`.

## Major

**1. `fixed/`, correction 14 (Section 4, p. 8 of the corrected paper): the last step is not justified.**
The inequality `‖χ_K F‖ ≤ C'‖F‖` is obtained only for test functions `F` that vanish in a neighbourhood of `∂K`. The text concludes "this inequality is not true, since Fefferman's theorem is local". The locality stated in 4.1 is about `φχ_B` as a multiplier, that is, the inequality for all `F`. The restricted inequality is weaker, and it does not give the other one by density: for `p < 4/3` the functions `F` that vanish near an arc of a circle are not dense (`f ↦ ∫ f̂ ψ dσ`, `ψ` smooth on the arc, is a nonzero functional on `L^p`, because the Fourier transform of `ψ dσ` is in `L^q` for `q > 4`, and it is zero on them). The case `p < 2` is the reason for this argument. The conclusion is true, and the Lean proof does treat it (`IsRestrictedMultiplier`, `not_isRestrictedMultiplier`, N-16).
*Fix:* replace the last sentence of the correction by:
"But `∂K∩U` contains an arc of the circle `∂D_1`, and this inequality is not true. Indeed, in the proof of Fefferman's theorem the inequality is applied to sums of functions `\hat f_j(r(x-x_j))`, where `x_j` are points of the arc and `r→∞`. The functions `f_j` whose Fourier transform is a test function that vanishes near the line through 0 orthogonal to the normal at `x_j` are dense in `L^p`, `1<p<∞`, and for them `\hat f_j(r(x-x_j))` vanishes in a neighborhood of `∂K` if `r` is large."
Run `build.sh` again, so that `CHANGES.md` also changes.

**2. `formalization.yaml`, `project.description`: Corollary 5.1 is overstated.**
"there are no such sequences for smooth compact sets in dimension at least 2" has no condition on `p`. The theorem has `p ≠ 2`, and nothing is proved for `p = 2`.
*Fix:* "for p different from 2 there are no such sequences for nonempty smooth compact sets in dimension at least 2."

## Minor: Lean statements

**3. `lemma_2_2`, `lemma_2_3`: the convergence of the series is not in the statement.** Both sides are `∑'`, which is 0 for a series that is not summable. The series do converge (`T (τ k)` and `T (e k) * …` are images of the `HasSum` in the proof of `poisson_distribution`; in 2.3 a bounded sequence times a rapidly decreasing one), so the statements are true in the intended sense, but they do not say that `G = ∑ F(· - 2πk)` is well defined, and this is part of Lemma 2.2.
*Fix, better:* conclusion `Summable (fun k ↦ F (τ k)) ∧ Summable (fun k ↦ …) ∧ ∑' … = ∑' …` in `lemma_2_2`, and the same for the series of `lemma_2_3`; then the challenge file and comparator again. *Fix, enough:* one sentence in the two docstrings, "both series converge absolutely; this is in the proof, not in the statement".

**4. `isMultiplierFL_conjExponent` has the hypothesis that `m` is bounded, and the paper (p. 346) does not.** It is harmless (multipliers are bounded, and here `m` is `χ_K`) but not declared.
*Fix:* docstring "for a bounded Borel function `m`", and the same words in N-07 or in `fidelity.divergences`.

**5. `IsMultiplierFL` has no measurability or integrability condition on `m`.** If `m · f̂` is not integrable, `invFt` is 0, so the definition says nothing for such `m`. All the theorems have a measurable bounded `m` or `χ_K` with `K` compact, so there is no effect.
*Fix:* add to the docstring "(3.2); meant for `m` measurable and locally bounded, as in all the statements below".

## Minor: README, yaml, blueprint

**6. "Not formalized" is incomplete** (README and yaml). These statements of the paper are precise, and they are neither formalized nor declared: a general lattice `Γ` by a linear change of variables (p. 341; only `(π/ω)ℤⁿ` for the cube is done); "a Lipschitz domain is regular" (p. 343); for the disc of radius `r`, (b) of Lemma 2.5 holds if `r < π` and (a) fails if `r > π` (p. 345; only `r = π` is done); the descriptions of Pavlov and of Lyubarskii–Seip (p. 348, quoted and not used).
*Fix:* add this list to the paragraph. All of them are easy or not used.

**7. README, "`IsStableSampling`, … are the definitions of the paper"**: Definition 2.2 also asks that `Γ` is uniformly separated (N-19).
*Fix:* add "(without the condition that `Γ` is separated in Definition 2.2, see N-19)", and one sentence in `fidelity.divergences`.

**8. README, table**: `isFundamentalDomain_of_isIsomorphism` (p. 346) is the only one of the 28 theorems that is not in the table. *Fix:* add it to the row of Lemmas 2.5 and 2.6. Also `shannon_unique`, `shannon_two` and `shannon_top` are proved in `Paper.lean`, with `Cube.lean`: write `Cube.lean`, `Paper.lean`.

**9. `blueprint/README.md`**: "the statements (they are in the Lean file, elaborated with `sorry`)" is no longer true. *Fix:* "the statements (they are in the Lean file)".

**10. `comparator/last_run.log`** is not in git yet, and the README links to it. Commit it, from a run on the final commit.

## Minor: notebook

**11. N-01 can be more definite.** "can fail for large `p`" has an easy example with `K` regular: `K = {0 ≤ x₁ ≤ 2π, h(x₁) ≤ x₂ ≤ h(x₁) + 2π}`, with `h` smooth, `2π`-periodic and curved, and `f(x) = (e^{2πi x₂} - 1)·(inverse Fourier transform of ψ dσ)`, `ψ dσ` a smooth density on the lower graph where it is curved. Then `f ∈ E_K^p` for `p > 4`, `f ≠ 0`, `f = 0` on `ℤ²`. *Fix (optional):* add it.

**12. N-09**: for `p ≥ 2` Lemma 2.5 (a) does not need `|∂K| = 0` either (take `F = χ_A(x) - χ_A(x - 2πk₀)`, the inverse transform is in `L² ∩ L^∞`). *Fix (optional):* "only Lemma 2.5 (a), for `p < 2`, needs `|∂K| = 0`".

## Minor: corrected paper

**13. Lemma 3.1: the proof was not adapted to correction 5.** Now (b) is the inequality for trigonometric polynomials, but the proof of (b)⇒(a) applies it to `G_j`, which is not a polynomial (and is a distribution if `F` is general and `p > 2`); (3.3) also uses it for the periodization of a function of `𝒮`.
*Fix:* in the proof, after "We now prove (b)⇒(a).", insert "By density and Fatou's lemma the inequality in (b) holds for all smooth periodic `G`, and it is enough to prove (3.2) for `F∈𝒮`."

**14. Misprints of the journal that are still there.**
- p. 6, proof of Theorem 3.1: `f∈E_k^p` and `f∈𝒮∩E_k` should be `E_K^p` and `𝒮∩E_K^p`.
- p. 6, proof of Lemma 3.1: "decompose `φF` into a finite sum `F=∑F_j`" should be `φF=∑F_j`.
- p. 5: "This will be proved in the next section" should be "in Section 4".
- pp. 5 and 6: "fundamental domain for `ℤⁿ`" should be "for `2πℤⁿ`", as in the theorem (three times).
- p. 2: "This the well-known" should be "This is the well-known".
- p. 9: "Banach-Alouglou" should be "Banach–Alaoglu".
- p. 10: "Fefferman theorem" should be "Fefferman's theorem".

**15. The base text is not the text of the journal in some places**, although `make_fixed.py` says so and `CHANGES.md` says that only layout and misspellings are not marked: "Holder" (journal: "Hölder"); the 2010 MSC and the key words are missing; reference [4] has another title and no pages (journal: "The basis property of a system of exponentials and the condition of Muckenhoupt, (Russian), Dokl. Akad. Nauk SSSR 247(1) (1979), 37–40; English translation in: Soviet Math. Dokl. 20(4) (1979), 655–659"); the DOIs are missing; some final stops are missing (Lemma 2.3, Theorem 5.1), and "We then have." should have a colon.
*Fix:* correct `base.tex` (or `LANGUAGE`, which is empty now).

**16. `CHANGES.md`: "the e-mail addresses … (omitted)" is false**: they are on p. 10 of both PDFs. *Fix:* remove "the e-mail addresses and", or remove the addresses.

**17. Layout**: on p. 10 of both PDFs the line of e-mail addresses goes 24 pt into the right margin (the only overfull box): use one `\email` for each author. On p. 3 there is no vertical space before Lemma 2.4. In the red version, p. 3, there is no space between the deleted "domain." and "The compact set".

## Checked without findings

**Definitions.** `ft`, `invFt`: constants and signs of (2.2), and `(2π)^{-n}` in the inverse. `EK`: continuous representative, support in the sense of distributions, right for all `1 ≤ p ≤ ∞`, for `K = ∅` (only `f = 0`) and `n = 0`. `IsStableSampling`: `p`-th powers as in (2.5), sums in `[0,∞]`, so there are no junk values. `IsStableInterpolation`, `IsCompleteInterpolatingSeq`: `Summable ‖a‖^p` is `a ∈ ℓ^p`. `translate`, `IsFundamentalDomain`: `K + 2πk`, partition up to null sets. `IsIsomorphism`: bounded, bounded below, onto. `IsRegularCompact`: `IsConnected` includes nonempty; for `n = 1` the hyperplane is a point, correct. `IsC1Domain`: correct also for `n = 1`. `eLpNorm` is applied only to continuous functions in the theorems.

**Theorems.** The names and statements of the challenge file and of `Paper.lean` coincide for the 28 theorems (compared by script), and the yaml has the same 28. Exponents and quantifiers: 2.1 (`1 ≤ p < ∞`, separated `Γ`, and `p = ∞`), 2.2 (constant and sign), 2.3 (`C` does not depend on `c`), 2.4, circle (`p > 4`; a nonzero space without nonzero Schwartz functions, so no density), 2.5, 2.6, ball of radius `π`, `p = 2`, 3.1, Theorem 3.1 (for each `p` the five parts give (a)⇔(d) and (a)⇔(b) if `p ≥ 2`, (a)⇔(c) if `p ≤ 2`), the five Shannon statements, Fefferman, Section 4 (centres, radii, open `D₂`), Theorem 5.1, Corollary 5.1 and the example for `n = 1`. All the numbered statements of the paper are there.

**Notebook.**
- N-01: the gap is real. For `p < 2`, `f ∈ L^p` is the statement to prove. For (c) and `p > 2` the uniqueness fails (finding 11). I did not find a proof of the two missing implications for all regular `K`, so "we do not know" is fair.
- N-02: near `(0, 2π)`, with `s = 2π - x₂`, `K` is `0 ≤ x₁ ≤ G(s)`, `G(s) ~ s²/(2π)`: a cusp, not a rectangular epigraph; it is one after `x₁ ↦ x₁ - G(s)/2`. The translations by `(±G(ε)/2, -ε)` work because `G(s) + G(ε) ≤ G(s+ε)`.
- N-03: right.
- N-04: right. I read Mantero's paper: Theorem 1, pp. 467–480, is as quoted, and it attributes the case of the circle to Katznelson. A compact subset of positive measure is enough. The remark with the cube `I` is right.
- N-08: right: `‖sin(πx)/(πx)‖_p > 1` for `p < 2`, since the function is `≤ 1` in modulus and has `L²` norm 1.
- N-05, N-06, N-07, N-10 to N-19: right.

**Corrections.** 1 to 13 and 15 to 19 are right and agree with Lean and the notebook. The proof of Theorem 3.1 (c) is complete: `f_c(k) = c(k)` with the sign used, density and closedness of `E_K^p`, open mapping, `E_K^p ⊂ E_K^2` for `p ≤ 2`, injectivity of `S²`. In correction 14 everything before the last sentence is right: `x + e ∈ K` with second coordinate `> 3π/4`, same periodization, Lemma 2.1 on a ball, the cut-off. The end of Theorem 5.1 is complete: `m = 0` off `K`; `m = 1` on `K` for `p ≥ 2`, and on the interior for `p < 2`. (5.5) with `B(-y,R)` is right.

**README and yaml.** The files and declarations named exist; the versions of Lean, Mathlib, Tau Ceti and AnalysisToolkit agree with the manifest; no `sorry`, `axiom` or `native_decide` in `StableSampling/`; the log of comparator ends with "Your solution is okay!" for the 28 theorems. I did not check the claim "no warnings" by a build.
