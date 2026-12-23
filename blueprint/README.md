# Blueprint of MR3264501

B. Matei, Y. Meyer, J. Ortega-Cerdà, *Stable sampling and Fourier multipliers*, Publ. Mat. 58 (2014), 341–351. The PDF is authoritative.

One document for each Lean module: the statements (they are in the Lean file, elaborated with `sorry`), the dependencies and a detailed proof.

| Module | Paper | Depends on |
|---|---|---|
| `Defs` | Defs 2.1–2.3, (2.1), §3, §5 | |
| `Basic` (M01) | (5.1), functions with compact spectrum | Defs |
| `PlancherelPolya` (M02) | Lemma 2.1 | M01 |
| `Poisson` (M03) | Lemma 2.2 | M01 |
| `Synthesis` (M04) | Lemma 2.3 | M02, M03 |
| `Density` (M05) | Lemma 2.4 | M01 |
| `Circle` (M06) | remark after Lemma 2.4 | M01 |
| `LatticeSampling` (M07) | Lemmas 2.5, 2.6, `p = 2` | M04 |
| `Multiplier` (M08) | Lemma 3.1, duality | M04 |
| `MainTheorem` (M09) | Theorem 3.1 | M05, M07, M08 |
| `Cube` (M10) | Introduction, disc after Lemma 2.5 | M09 |
| `Kakeya` (M11) | quoted [1] | |
| `VectorValued` (M12) | quoted [1] | |
| `Fefferman` (M13) | Fefferman's theorem [1], blow-up of C¹ domains | M01, M11, M12 |
| `Example` (M14) | Section 4 | M09, M13 |
| `CompleteInterpolating` (M15) | Section 5 | M02, M08, M13 |
| `Paper` (M16) | all the results in the normalization of the paper | all |

**Normalization.** Internally the Fourier transform is that of Mathlib, `𝓕 f ξ = ∫ e^{-2πi⟪x,ξ⟫} f`, the lattice is `ℤⁿ` on both sides and a spectrum `K` of the paper is `(2π)⁻¹ K`. `Paper` translates.

**Duality convention.** `HasSpectrumIn f K`: `∫ f 𝓕φ = 0` for test functions `φ` with support off `K`. For `f = 𝓕⁻F` this is `∫ F φ = 0`. So `𝓕f` is a distribution `φ ↦ ∫ f 𝓕φ`.

**Nothing is assumed.** Fefferman's theorem and the theorem of M. Riesz are proved (the second one through Tau Ceti's Mihlin–Hörmander theorem).
