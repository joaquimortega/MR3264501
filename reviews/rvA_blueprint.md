# Referee A: modules M01–M10, `Defs`, `Paper` up to `shannon_one`

Read: the PDF (page images of pp. 342–347, text of the rest), `Defs`, the Lean statements and the documents M01–M10, `Paper.lean` to `shannon_one`, M16.
Lean check: `scratch/rvA_1.lean` (local, compiles): `n = 0` cases, A-02 for `hasSpectrumIn_fourierInv` (proved) and the support step of A-02 for `conv_mem_PW`. The parsing of `lemma_2_2`, `lemma_2_3` and `tsum_latticePt_eq` was checked with `pp.parens` (correct). The other claims below were checked by hand only.

## Verdicts

**No blocker. No false statement found.** All signs of the Fourier transform agree (tested by hand with `T = δ_a`, modulations, `trigPoly`, `synth`).

| Module | Verdict |
|---|---|
| `Defs` | correct; A-09 (docstring) |
| M01 Basic | statements true; accept after A-01 (missing interface), A-02 (unused hypotheses) |
| M02 PlancherelPolya | true, proof complete; A-03 (interface) |
| M03 Poisson | true, proof correct; A-12 (text) |
| M04 Synthesis | true, proof complete; accept |
| M05 Density | true, proof complete (uses A-01); accept |
| M06 Circle | true, proof complete; accept |
| M07 LatticeSampling | true, proofs correct; A-05 (unused hypothesis), A-06 (terse proof) |
| M08 Multiplier | true; A-04 (the alternative proof of duality fails for `q < 2`), A-05 |
| M09 MainTheorem | true, proof complete, given A-01 and A-03; accept |
| M10 Cube | true, proof complete, also for `n = 0`; accept |
| `Paper` to `shannon_one` | true and faithful, with the corrections of the notebook; A-05, A-09, A-10 |

## Findings

### Major
**A-01 (`Basic`, missing interface, major).** No statement says that `PW p K` is a vector space, but it is used in M05 (`∑ f_i`, `∑ g_i`), M09.1 (`f_j - f ∈ PW p K`), M09.2, M09.4 ("closed subspace of `Lp`", `f - f_c ∈ PW 2 K`), M10.6 and in uniqueness arguments. `HasSpectrumIn` alone is not additive (junk value of the integral), so integrability of `f 𝓕φ` is needed each time. Without a public statement each implementer proves it again.
Fix, add to `Basic`:
```lean
theorem zero_mem_PW : (0 : E n → ℂ) ∈ PW p K
theorem PW_add (hp : 1 ≤ p) {f g : E n → ℂ} (hf : f ∈ PW p K) (hg : g ∈ PW p K) : f + g ∈ PW p K
theorem PW_sub (hp : 1 ≤ p) {f g : E n → ℂ} (hf : f ∈ PW p K) (hg : g ∈ PW p K) : f - g ∈ PW p K
theorem PW_smul (c : ℂ) {f : E n → ℂ} (hf : f ∈ PW p K) : c • f ∈ PW p K
```
Useful for M05.2, M05.3 and M08.5 too: `conv (𝓕⁻ H) θ = 𝓕⁻ (fun ξ ↦ H ξ * 𝓕 θ ξ)` for `H` integrable.

**A-02 (`Basic`, unused hypotheses, major only because the statements are to be frozen and `GUIDE_impl` tells the implementer to stop on them).** The written proofs do not use:
- `HasSpectrumIn.integral_eq_zero`: `hK`. The cut-off argument is for any set `K`.
- `eq_integral_of_mem_PW`: `hK`. `(1-χ)φ` has support off `K` because `χ = 1` near `K`; then item 1 with `∅`.
- `conv_mem_PW`: `hL` and `hθ`. `tsupport (𝓕θ·φ) ⊆ tsupport 𝓕θ ∩ tsupport φ` is off `L` for any `L`, and it is compact because `φ` has compact support.
- `HasSpectrumIn.mul_schwartz`: `hp`, `hf`, `hK`. `g 𝓕φ = 𝓕Φ` holds at each point, so the two integrals are the same for every `f`, integrable or not; `Φ` is a test function with support off `K` for any `K`.
- `hasSpectrumIn_fourierInv`: `hK`. `Fφ = 0` a.e. for any `K` (proved in the scratch file).

Fix: delete these hypotheses (then `p` disappears from `mul_schwartz`). All the other hypotheses of `Basic` are used; `hK : IsClosed K` in `tsupport_fourier_subset` and in `schwartz_eq_zero_of_mem_PW` is necessary (`K = ℚⁿ`).

**A-03 (`PlancherelPolya`, missing interface, major).** `sampleNorm p (lattice n)` and `IsInterpolating` use functions on the subtype `↥(lattice n)`; `synth`, `trigPoly`, `IsPeriodicMultiplier` and Poisson use functions on `Fin n → ℤ`. M07.3, 7, 8, M08.5 and M09.1–4 pass from one to the other, and no statement does it.
Fix, add to `PlancherelPolya` (true for every `p`, `latticePt` is injective and the lattice is countable):
```lean
theorem latticePt_injective : Function.Injective (latticePt (n := n))
theorem sampleNorm_lattice (p : ℝ≥0∞) (f : E n → ℂ) :
    sampleNorm p (lattice n) f = eLpNorm (fun k : Fin n → ℤ ↦ f (latticePt k)) p Measure.count
theorem isInterpolating_lattice_iff : IsInterpolating p K (lattice n) ↔
    ∀ a : (Fin n → ℤ) → ℂ, MemLp a p Measure.count → ∃ f ∈ PW p K, ∀ k, f (latticePt k) = a k
```
and `latticePt_zero`, `latticePt_add`, `latticePt_sub`, `latticePt_neg` as `simp` lemmas.

**A-04 (M08.2, `IsMultiplier.conjExponent`, major for the document; the statement is true).** The alternative "prove it directly" does not work with the lemma that is quoted: `TauCeti.MemLp.eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top` has the hypothesis `MemLp h q`, and it tests with all simple functions, not with Schwartz functions. For `q < 2` the function `𝓕⁻(m 𝓕g)` is only known in `L² ∩ L^∞`; that it is in `L^q` is the conclusion. (The same circle as in N-01.)
Fix: delete the alternative and use the first route, which is complete: `eLpNorm_fourierInv_precomp_fourier_le` needs `hT` on all integrable `v`, which is `exists_fourierMultiplierBound`, and has no a priori hypothesis on the output. Reflection: with `g~ = g(-·)`, `𝓕g~(ξ) = 𝓕g(-ξ)` and `𝓕⁻(m(-·) 𝓕g~)(x) = 𝓕⁻(m 𝓕g)(-x)`, so the bound for `m(-·)` and `g~` is the bound for `m` and `g`.

### Minor
**A-05 (unused hypotheses in M07, M08, M09).**
- `isInterpolating_of_interior`: `hK`. The unit cube is compact, finitely many `interior K + k` cover it, `D ⊆ interior K` is compact for any `K`; `synth_mem_PW` has no hypothesis on `K`. Delete `hK`, also in `Paper.lemma_2_6_b` (or keep it there and accept a linter exception; the paper has `K` compact).
- `IsPeriodicMultiplier.exists_le_of_summable`: `hp`, `hp'`. Fatou and `‖c_N‖_p ≤ ‖c‖_p` hold for all `p`.
- `isMultiplier_iff_isPeriodicMultiplier`: `hp'`. (a) ⇒ (b) applies `IsMultiplier` to the Schwartz function `synth θ c`; (b) ⇒ (a) uses Lemma 2.1 and Young, true for `p = ∞`.
- `IsSampling.isMultiplier`: `hp'`, once it is removed from the previous one.
- `IsMultiplier.conjExponent`: `hp`. `hpq` gives `1 ≤ p` and Tau Ceti's lemma needs only `p ≠ ∞`.

Fix: delete them, all together (they are chained).

**A-06 (M07.4, M07.5, proofs too short for a literal implementer).** The passage from integrals on `E n` to `UnitAddTorus` is the main work of the module and is one line. Suggestions:
- 5: `IsFundDomain K` gives `IsAddFundamentalDomain (span ℤ (range basis)) K volume`; then `MeasureTheory.IsAddFundamentalDomain.setIntegral_eq` compares `K` with the unit cube, for any periodic function. No series is needed.
- 4: `TauCeti/Analysis/Fourier/Torus/{Periodization,UnitCube,LatticeCube,FourierCoeff}.lean` have the periodization, the measure-preserving map between the torus and the cube, and rules for `mFourierCoeff`. `periodize` is for `d → ℝ` (not `EuclideanSpace`) and most of its lemmas ask for compact support or smoothness, so the `L²` identity `∫|P|² = ∫|F|²` still has to be proved: by `setLIntegral`/`tsum` over the cells, with at most one nonzero term a.e.
- State the private lemma with the hypothesis `∀ k ≠ 0, volume {x | x ∈ K ∧ x - latticePt k ∈ K} = 0`, as the document says; M07.6 needs it.

**A-07 (library results that shorten M01 and M03, optional).** `TemperedDistribution.ae_eq_fourierInv_convolution_of_isVanishingOn` is the reproducing formula (items 3 and 4) for `Lp` functions, `TemperedDistribution.hasTemperateGrowth_schwartzConvolution` with `MeasureTheory.Lp.schwartzConvolution_toTemperedDistribution` is item 12, `Integrable.integral_bilin_fourierInv_eq` (`TauCeti/Analysis/Fourier/Continuous.lean`) is item 14, `SchwartzMap.summable_norm_apply_sum_intCast_smul` helps for `summable_norm_latticePt`. (Check the exact namespaces; `IsVanishingOn` tests with all Schwartz functions, so item 1 is needed first.)

**A-08 (imports).** The lemmas quoted by M02 are in `AnalysisToolkit.Sequences.Carleson`, those of M06 in `TauCeti.Analysis.Fourier.VanDerCorput`, the cut-offs of M01 in `TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff`; the scaffold does not import them. Add the `public import`s before the freeze, or say that adding imports is allowed.

**A-09 (`IsSampling`, `Paper.IsStableSampling`, faithfulness).** Definition 2.2 of the journal is for "a uniformly separated sequence `Γ`" (the arXiv version says "a point set"). The Lean definition does not ask it, so for example `Γ = ℝⁿ` is allowed. It makes no difference for the lattice. Fix: one sentence in both docstrings, and mention it in N-06.

**A-10 (`Paper.lemma_3_1`, `isMultiplierFL_conjExponent`, faithfulness).** The paper has `m ∈ L^∞`; the statement has `∀ ξ, ‖m ξ‖ ≤ B`. Optional: `∀ᵐ ξ, ‖m ξ‖ ≤ B` (also in M08; Tau Ceti's lemmas use this form, and both sides of the equivalence do not change on null sets).

**A-11 (new notebook entry, Lemma 2.5 (b), p. 345).** The proof takes `φ` with `φ(x) = 1` on `K` and concludes `F = φG`. For a distribution `F` with support in `K` this needs `φ = 1` in a neighbourhood of `K`. Example: `n ≥ 4`, `K` the unit sphere, `F` the normal derivative of the surface measure: its Fourier transform is `O(|x|^{-(n-3)/2})`, so `F ∈ 𝓕L^p` for `p > 2n/(n-3)`, and `φF ≠ F` if `φ = 1` on `K` but `∂_rφ ≠ 0` there. The repair is immediate (`φ = 1` on `K + B(0, ε/2)`) and the blueprint does it (`exists_reproducing`). Add as a clarification.

**A-12 (text).** M03.3 and M07.3 contain unfinished phrases ("only finitely many... no:", "`e(⟪x,ξ+… ⟫)(𝓕θ)(-(…))`: compute"). The final formulas are right: `φ_j(ξ) = 𝓕θ(ξ-j) e(⟪x,ξ-j⟫)`. Delete the drafts.

**A-13 (N-09).** The Lean statements of Lemma 2.5 (b) and of Lemma 2.6 (b) also have no hypothesis on `∂K`; only Lemma 2.5 (a) needs it. Say it in N-09.

## Notebook entries, tried to refute

- **N-01: confirmed, it is a gap.** (b) gives the inequality only for functions already in `L^p`. What (b) gives for `p < 2` is the bound for `G` smooth that vanish near `∂K + ℤⁿ` (then `χ_K G ∈ C_c^∞(interior K)`), and these `G` need not be dense in `𝓕ℓ^p`: the obstruction is a nonzero distribution of `𝓕ℓ^q`, `q > 2`, supported in `∂K + ℤⁿ`, for example the arc length of a curved arc for `q > 4`, `n = 2`. Dilation and regularization of `f_c` also fail: the samples move by `O(1)` at the scale where the cut-off acts. I found neither a proof nor a counterexample.
  The claim about (c) is also right: for `K = {0 ≤ x ≤ 1, g(x) ≤ y ≤ g(x) + 1}` with `g` smooth and curved, the arc length of the lower side minus its translate by `(0,1)` is, for `p > 4`, the transform of a nonzero function of `E_K^p` that vanishes on `ℤ²`.
  Optional remark for the notebook: (b) ⇒ (a) does hold for `p < 2` whenever those `G` are dense (Fatou).
- **N-06: right** (the proof is in M15, not in my scope); see A-09.
- **N-07: right.** For `p ≤ 2`, "maps" and the inequality for trigonometric polynomials are equivalent (closed graph theorem and density).
- **N-08: confirmed.** With constant 1, (3.3) is false: `n = 1`, `K = [-π,π]`, `G = 1`: `‖sinc‖_p^p > ∫ sinc² = 1` for `1 < p < 2`, since `0 ≤ |sinc| ≤ 1`.
- **N-09: right.** The proof of M07.7 uses only that `K` is compact; see A-13.
- **N-10: right.** Both directions of M07.6 checked; no hypothesis on `∂K`.
- **N-13: right.** Connectedness is used in no proof of Sections 2 and 3.

No other mistake of the paper found in Sections 1–3, apart from A-11.

## Points checked without findings
- `n = 0`: `lattice 0` is everything, volume is a Dirac mass, `cube 0` is regular with empty boundary, a fundamental domain, and all the statements hold. `K = ∅`: `PW p ∅ = {0}` for `1 ≤ p`; not a fundamental domain, not interpolating.
- `p = 1`, `p = ∞`: Lemmas 2.1, 2.3, 2.5 (b), 2.6 are true at both ends; Lemma 2.4 for `p = 1`; `p ≠ ∞` is necessary there.
- `fourierInv_mem_PW` and `exists_aliasing` for every `p`, also `p = 0`.
- Regularity is necessary in (a) ⇒ (b) for large `p` (a cube with a curved arc outside it added to `K`), and for `p ≤ 2` it is not needed; the Lean statement keeps it, as the paper does.
- `isRegularCompact_cube`: the function `A(y) = max_I |I|^{1/2}(σ_i y_i - 1/2)` is right, at corners too.
- `shannon`, `shannon_unique`, `shannon_two` (factor `√h`), `shannon_top` (`sin(ωx)`), `shannon_one`: true, scalings right.
