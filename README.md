# Formalization of Matei, Meyer and Ortega-Cerdà, *Stable sampling and Fourier multipliers* (2014)

A Lean 4 / Mathlib formalization of

> B. Matei, Y. Meyer, J. Ortega-Cerdà, *Stable sampling and Fourier multipliers*, Publ. Mat. **58** (2014), 341–351. MR3264501.

Page numbers are those of the journal. The formalization was directed by one of the authors.

`E_K^p` is the space of the functions of `L^p(ℝⁿ)` with Fourier transform supported in the compact set `K`. The paper asks when these functions can be recovered from their values on `ℤⁿ`, in a stable way. If `K` is a fundamental domain for `2πℤⁿ`, this is related to a classical question: is the indicator function of `K` a Fourier multiplier of `L^p`?

## What is proved

All the numbered statements of the paper, some of them corrected, with complete proofs: no `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`, and **no hypothesis taken from the literature**. The statements in the normalization of the paper are in [`StableSampling/Paper.lean`](StableSampling/Paper.lean), namespace `StableSampling.Paper`.

| Paper | Lean | Proof in |
|---|---|---|
| Introduction: Shannon's theorem in `L^p`, and its failure for `p = 1, ∞` | `shannon`, `shannon_unique`, `shannon_two`, `shannon_top`, `shannon_one` | `Cube.lean`, `Paper.lean` |
| Lemma 2.1 (Plancherel–Pólya) | `lemma_2_1`, `lemma_2_1_top` | `PlancherelPolya.lean` |
| Lemma 2.2 (Poisson formula for distributions) | `lemma_2_2` | `Poisson.lean` |
| Lemma 2.3 | `lemma_2_3` | `Synthesis.lean` |
| Lemma 2.4 (density), and the counterexample of the circle | `lemma_2_4`, `lemma_2_4_circle` | `Density.lean`, `Circle.lean` |
| Lemmas 2.5 and 2.6; the ball of radius `π`; the case `p = 2` | `lemma_2_5_a`, `lemma_2_5_b`, `lemma_2_6_a`, `lemma_2_6_b`, `isStableSampling_ball`, `isStableSampling_two_iff`, `isFundamentalDomain_of_isIsomorphism` | `LatticeSampling.lean`, `Cube.lean`, `Paper.lean` |
| Lemma 3.1 (multipliers and periodic functions), duality | `lemma_3_1`, `isMultiplierFL_conjExponent` | `Multiplier.lean` |
| **Theorem 3.1**, corrected | `theorem_3_1` | `MainTheorem.lean` |
| **Fefferman's theorem** on the ball (quoted in the paper) | `fefferman` | `Kakeya.lean`, `VectorValued.lean`, `Fefferman.lean` |
| **Section 4**: a fundamental domain for which `ℤ²` is not a set of stable sampling, for any `p ≠ 2` | `section_4`, `not_isRegularCompact_feffermanSet` | `Example.lean` |
| **Theorem 5.1**, corrected | `theorem_5_1`, `isIsomorphism_of_isCompleteInterpolatingSeq` | `CompleteInterpolating.lean` |
| **Corollary 5.1**, for `n ≥ 2`; it is false for `n = 1` | `corollary_5_1`, `corollary_5_1_dim_one` | `CompleteInterpolating.lean` |

The results that the paper quotes and uses are proved too: Fefferman's theorem, with an explicit Kakeya set and the vector-valued inequality of Marcinkiewicz and Zygmund, and M. Riesz's theorem for the cube (from the multiplier theorems of Tau Ceti).

**Different from the paper.** The list is in [`NOTEBOOK.md`](NOTEBOOK.md), and the corrected paper is [`fixed/stable_sampling_fixed.pdf`](fixed/stable_sampling_fixed.pdf). The main points:

- *Theorem 3.1.* (a) ⟺ (d), (a) ⟹ (b) and (a) ⟹ (c) are proved for `1 < p < ∞`; (b) ⟹ (a) for `p ≥ 2`, and (c) ⟹ (a) for `p ≤ 2`. The proof in the paper has a gap in the other two cases, and we do not know if they are true.
- *Section 4.* The compact set does not satisfy the hypothesis of Theorem 3.1. The conclusion is right, with a direct proof.
- *Theorem 5.1.* For `p < 2` we assume that the boundary of `K` has measure zero. Without a condition the statement is false; the counterexample (sets of uniqueness of positive measure) is quoted in the notebook and is not formalized.

**Not formalized:** a general lattice `Γ` (p. 341; only `(π/ω)ℤⁿ` for a cube is done); "a Lipschitz domain is regular" (p. 343); the discs of radius `r ≠ π` (p. 345; these are direct cases of Lemma 2.5); the remark of p. 347 on the products `φ χ_B` with a function `φ`; the results of Pavlov and of Lyubarskii and Seip (p. 348), which are quoted and not used; the general remarks without a precise statement.

## Statements

- `EK p K` is `E_K^p`: the continuous functions of `L^p` whose Fourier transform, as a distribution, vanishes on the test functions with support disjoint from `K`. `ft`, `invFt` have the normalization of the paper, `e^{-i x·ξ}`.
- `IsStableSampling`, `IsStableInterpolation`, `IsCompleteInterpolatingSeq`, `IsFundamentalDomain`, `IsMultiplierFL` are the definitions of the paper, except that Definition 2.2 also asks that `Γ` is uniformly separated (N-19). A multiplier is defined by the inequality on Schwartz functions.
- `IsRegularCompact` is Definition 2.1 with rectangular coordinates; `IsC1Domain` are the compact sets with boundary of class `C¹`.
- The other modules use the Fourier transform of Mathlib (`e^{-2πi x·ξ}`, lattice `ℤⁿ` on both sides): [`StableSampling/Defs.lean`](StableSampling/Defs.lean).

## Repository

| Path | Content |
|---|---|
| `StableSampling/` | the formalization |
| `StableSamplingChallenge.lean`, `StableSamplingSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | design and one detailed proof document per part |
| `reviews/` | independent reviews |
| `NOTEBOOK.md` | mistakes, clarifications and simplifications found in the paper |
| `fixed/` | the corrected paper (the TeX and the red-marked version are kept locally) |

## Checks

- `lake build StableSampling`: no errors, no warnings (Mathlib standard linter set).
- Axioms: `propext`, `Classical.choice`, `Quot.sound`.
- `lake comparator` accepts the theorems of [`comparator/config.json`](comparator/config.json) against `StableSamplingChallenge.lean`, which depends only on Mathlib. The log is [`comparator/last_run.log`](comparator/last_run.log), the instructions are in [`comparator/README.md`](comparator/README.md).

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893`, AnalysisToolkit `v0.3.0` (a library by the author who directed the formalization; Mathlib and Tau Ceti come through it).

```sh
lake exe cache get
lake build StableSampling
```
