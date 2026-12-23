# Referee B: modules M11–M16 (Kakeya, VectorValued, Fefferman, Example, CompleteInterpolating, Paper)

Read: `Defs`, `Basic`, all of M11–M16 (Lean and proofs), the PDF (11 page images), and the statements of M02, M04, M05, M08–M10 as far as they are used.
Numerics: `scratch/rvB_check.py` (local). Lean: `scratch/rvB_1.lean` (names, instances), `scratch/rvB_2.lean` (parsing of `lemma_2_2`, `lemma_2_3`; two edge cases). No declaration of M11–M16 was proved; "true" below means that I checked the written proof by hand.

## Verdicts

| Module | Statements | Proof document |
|---|---|---|
| M11 Kakeya | true, accept | correct and complete |
| M12 VectorValued | true, accept | correct; two details (B-04, B-05) |
| M13 Fefferman | true, accept | correct; one missing interface lemma (B-06), details B-07, B-08 |
| M14 Example | true, accept | correct; docstring and text to fix (B-01, B-09) |
| M15 CompleteInterpolating | true, accept | correct; details B-10, B-11 |
| M16 Paper | true and faithful, accept | dictionary correct; B-01 (docstring), B-12, B-13 |
| NOTEBOOK (N-02…N-05, N-11, N-12, N-14…N-16) | | **N-02 is false as worded (B-01, major)**; N-04 right, references to improve; N-05, N-12 to reword |

**No blocker. One major (B-01).** The Lean statements can be frozen; B-01 changes only text.

## Major

**B-01. NOTEBOOK N-02 (also the docstrings of `IsLocalEpigraph`, `not_isLocalEpigraph_exampleSet`, `Paper.not_isRegularCompact_feffermanSet`): "it is not the epigraph of a function in any coordinate system" is false for curvilinear coordinates.**
Definition 2.1 says "a suitable coordinate system"; it does not say rectangular. In the normalization of `Defs`, near the cusp `(0,1)` put `t = 1 - x₁`, `G(t) = 1/2 - √(1/4 - t²)`. Then `K = {0 ≤ x₀ ≤ G(t), t ≥ 0}`. With the *smooth* coordinates `(u, t)`, `u = x₀ - G(t)/2`,
`K = {|u| ≤ G(t)/2, t ≥ 0} = {t ≥ A(u)}`, `A(u) = G⁻¹(2|u|) = √(1/4 - (1/2 - 2|u|)²)`, continuous, and `∂K` is its graph (10⁶ random points, no mismatch). So with this reading the sentence of the authors after Definition 2.1 is right.
In rectangular (or any linear) coordinates the Lean theorem is true and M14.4 is correct: `ν` must be `(0,-1)`, and `K` has no points with `x₀ < 0`. The linear reading is the natural one, because the proof of Lemma 2.4 uses the translation `x_n ↦ x_n - ε`, which is an isometry of `𝓕L^p`; a curvilinear shift is not. So one of the two has a gap: the definition (linear reading, `K` is not regular) or the proof of Lemma 2.4 (curvilinear reading).
The slip is harmless for Lemma 2.4 too: near the cusp the translations by `(G(ε)/2, -ε)` carry `K` into its interior (`G` is convex and `G(0) = 0`, so `G(t+ε) ≥ G(t) + G(ε)`), and the proof in M05 works with them.
*Proposed text of N-02:* "**Section 4: `K` is not regular if the coordinate systems of Definition 2.1 are rectangular**, as the proof of Lemma 2.4 needs (it uses that translations are isometries of `𝓕L^p`). `K` has cusps at `(0,2π)` and `(2π,2π)`. In curvilinear coordinates `K` is an epigraph there, but then the proof of Lemma 2.4 has to be changed. Lemma 2.4 is true for this `K`: near a cusp use the translations by `(±G(ε)/2, -ε)`, `G(ε) = π - √(π²-ε²)`. For `p > 2` nothing of this is needed …" (rest as it is).
*Docstrings:* `IsLocalEpigraph`: add "The coordinate systems are rectangular, as the proof of Lemma 2.4 needs". The two others: "… does not satisfy Definition 2.1 with rectangular coordinates".
*Optional:* prove `exists_schwartz_near` from the weaker condition "every `x₀ ∈ ∂K` has a neighbourhood `V` such that for every `ε > 0` there is `v`, `‖v‖ < ε`, with `x + v ∈ interior K` for all `x ∈ K ∩ V`". It follows from `IsLocalEpigraph` and holds for `exampleSet`.

## Minor

**B-02. N-05 (Corollary 5.1).** The counterexamples are right (`K = ∅`, `Λ = ∅` checked in Lean from `E_∅^p = {0}`; `[-π,π]`, `ℤ`). But the introduction says "functions `f ∈ L^p(ℝⁿ)`, `n > 1`", and the text before Theorem 5.1 speaks of complete interpolating sequences for intervals. So this is a hypothesis left implicit, not a mistake. *Fix:* move N-05 to "Clarifications": "`n ≥ 2` (the standing assumption of the introduction) and `K ≠ ∅` have to be written".

**B-03. N-04 (Theorem 5.1 for `p < 2`): right; I could not refute it.** `E_K^p = {0}` with `|K| > 0` makes `Λ = ∅` complete interpolating, and if `χ_K` were a multiplier, `𝓕⁻χ_K` would be a nonzero element of `E_K^p`. Two improvements.
(a) An objection is that `Λ` is empty. Add: with `K' = K ∪ I`, `I` a cube disjoint from `K`, `E_{K'}^p = E_I^p` has an infinite complete interpolating sequence (a scaled lattice), and `χ_{K'}` is not a multiplier (multiply by a cut-off).
(b) References. A. M. Mantero, *Sets of uniqueness and multiplicity for L^p*, Pacific J. Math. 63 (1976), 467–481, Theorem 1, is for every nondiscrete LCA group, so for `ℝⁿ`: for `1 < q < p ≤ 2` there is `E`, `|E| > 0`, such that no nonzero integrable `f` carried by `E` has `f̂ ∈ L^q`. Take a compact `K ⊆ E` with `|K| > 0`. It attributes the case of the circle to Katznelson and the general case to Figà-Talamanca and Gaudry. The two references in N-04 are for the circle. I read pages 467–469 of Mantero (check the last page number); I could not open Katznelson's note.

**B-04. M12, step 1.** `∑ w_i a_i` is bilinear, not the inner product. Write `∑ w_i a_i = ⟪star a, w⟫` and take the unitary `U` with `U (star a) = star b`; then `⟪star b, w⟫ = ⟪star a, U⁻¹w⟫`. The name is `Orthonormal.exists_orthonormalBasis_extension(_of_card_eq)`, not `exists_orthonormalBasis_extension`. `EuclideanSpace ℂ ι` has the instances `MeasureSpace` and `InnerProductSpace ℝ`, so `LinearIsometryEquiv.measurePreserving` applies to `U.restrictScalars ℝ` (check that the instances agree).

**B-05. M12, step 2.** Tonelli needs joint measurability in `(w, x)`: first replace `g i`, `h i` by `AEStronglyMeasurable.mk`. The hypothesis `H` is for all `w` and passes to the representatives.

**B-06. M13, missing interface between M11 and M13.** M11 is in `ℝ × ℝ`, `strip` is in `E n`. *Fix:* add to `Fefferman.lean` a lemma
`volume {x : E n | (x i, x j) ∈ S ∧ ∀ l, l ≠ i → l ≠ j → x l ∈ Icc 0 1} = volume S` for `i ≠ j`, `S` measurable in `ℝ × ℝ`.
It gives `|P_k| = |E_k| = δ`, `|⋃P_k| = 1` and `|⋃E_k| ≤ ε`. The same splitting of coordinates (`PiLp.volume_preserving_ofLp`, `measurePreserving_piEquivPiSubtypeProd`) serves for the factorization of `𝓕 1_P` in M13.7; the document only says "by Fubini".

**B-07. M13.6.** `‖M_λ f‖_∞ ≤ CRλ‖f‖_∞` is an integral over lines and `f` is only bounded a.e. *Fix:* first replace `f` by `f·1_{‖f‖ ≤ M}`, `M = ‖f‖_∞`; this changes neither the support condition nor `𝓕 f` nor the norms.

**B-08. `eLpNorm_halfSpace_le`: `hp : 1 ≤ p` is stronger than needed** (`p ≠ 0` is enough, as in M12). Harmless; keep or weaken.

**B-09. M14.4, text.** "Then `y' = (-η, 1-t₀)`, `η` small, and `y'-…`" is broken. *Replace by:* "`A` at the projection of `(0,1)` is `-1`. `A` is continuous, so for small `η > 0` its value at the projection of `(-η, 1-t₀)` is `≤ -1 + t₀/2 < -1 + t₀ = ⟪ν, (-η, 1-t₀)⟫`; so `(-η, 1-t₀) ∈ K`, but `x₀ ≥ 0` in `K`." Take `V` a ball first, so that the segments stay in `V`.

**B-10. M15.7, converse of Hölder for `p < 2`.** `h = 𝓕⁻(1_K 𝓕f)` is not known to be in `L^p` (it is the conclusion), so `TauCeti.MemLp.eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top` does not apply. *Fix:* use `AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_inner_simpleFunc_le` (same file, no membership needed). It tests with simple functions `g`, so approximate `g` by `g_j` with `𝓕⁻g_j ∈ C_c^∞` in `L^q` **and** in `L²` at the same time (`h ∈ L²`). In M15.6 `𝓕⁻F₁ ∈ 𝓢`, so there the first lemma is enough, with the density of `𝓢` in `L^q`.

**B-11. M15.5.** `conv f θ = ∫ θ(y) τ_y f dy` in `Lp` needs the identification of a Bochner integral in `Lp` with the pointwise one. Shorter: for fixed `g`, `B(·, g)` is `f ↦ ∫ f h_g` with `h_g ∈ L^q`, and both sides are double integrals (Fubini); or test the `Lp` integral against `L^q`. Say which one.

**B-12. N-12 and the coverage of Section 4.** "needs `φ` smooth" is too strong: `φ` continuous is enough. The dilations of `φχ_B` at `x₀ ∈ ∂B` converge a.e. and boundedly to `φ(x₀)·1_H`, and Fatou gives Meyer's lemma; `φ ≠ 0` on an arc of `∂B`, and a Kakeya set with slopes in a short interval is a linear image of M11. For an arbitrary function the statement is false (`φ = 0` except at one point). *Fix:* "needs `φ` continuous". This assertion of the paper (p. 347) is not in `Paper.lean`; say so in M16, or add it.

**B-13. (5.5), p. 349: a misprint not in the notebook.** With `x = u + y`, `u ∈ B(0,R) - y`: the ball in the second line is `B(-y,R)`, not `B(y,R)`. No consequence. *Fix:* add to "Clarifications" (and to `fixed/`).

## The other claims of the notebook
- **N-03** right: with both discs closed, `K₁ \ D₂` lacks the arc `∂D₂ ∩ Q` and is not closed, but the paper calls it compact.
- **N-11** right, and correctly a clarification: all `T_x` have the range `E_K^p` and are the identity on it, so `T_R` is a projection, as the paper says.
- **N-14** right: at a minimum of `⟪·,v⟫` on `K` one has `{dρ < 0} ⊆ {⟪·,v⟫ ≥ 0}`, so `dρ = -c⟪·,v⟫`, `c > 0`.
- **N-15**, **N-16** right.

## What was checked
- **M11.** Section at `t ∈ [(l-1)/m, l/m]`: `≤ 2/m + 2^{l-m}`; total `≤ 4/m`. For `m = 1,…,16` the measured area is between 0.75 and 0.088, always below `4/m` (0.25 for `m = 16`), and the sectional bound holds. The minimal gap over `[2,3]` is `(1 + 1/m)·2^{-m}`, larger than the width. Slopes in `[0,1)`.
- **M13.** Orientation: `ζ = ξ_i + sξ_j = ⟪ξ, v_s⟫` agrees with `halfSpace v_s` and with the inner normal of `HasHalfSpaceBlowup`. The constant: `I = -0.083278 i` by quadrature and by `(1/2πi)∬ dx dt/(t-x)`. The conjugate for `p < 2` is right. Edge cases: `ι` empty, `v = 0`, `C = ∅`, `n = 0` (no `v ≠ 0`; `closedBall` is the space, its frontier is empty).
- **M14.** Description of the set, multiplicity one of the translates, `x ∈ K ⇔ x₁ ≥ -h` in `U`, `U∖K + e₁ ⊆ K` with `x₁ > 3/8`, blow-up at `x_s` for `s = 0, 0.3, 0.7, 1`: no mismatch in random tests. The direct proof of M14.5 is valid for every `p ≠ 2`.
- **M15.** `MemLp a p count` for `p < ∞` agrees with summability also for uncountable `Λ` (a function with countable support is measurable). Invariance, (i), (ii), and both cases of step 7 are right; `n = 0`, `K = ∅`, `Λ = ∅` agree.
- **M16.** `ft f ξ = 𝓕f(ξ/2π)`, `invFt F = 𝓕⁻(F(2π·))`, `EK p K = PW p ((2π)⁻¹K)`, translates `K + 2πk`, the sign of `e^{i⟪k,·⟫}` in Lemmas 2.2, 2.3, 3.1 and `F̂(k) = F(e^{-i⟪k,·⟫})` are those of (2.1)–(2.8), (3.1)–(3.2). `∑'`, `∫`, `∧` parse as intended (`pp.parens`). The centres and radii of `feffermanSet` are those of p. 347. Definition 2.2 asks that `Γ` is uniformly separated and `IsStableSampling` does not: harmless (`lattice`; for complete interpolating sequences it is proved), but mention it in the docstring.
- **Hypotheses.** Apart from B-08 I found none that is unused in M11–M15. In `theorem_3_1` connectedness is not used (N-13).
