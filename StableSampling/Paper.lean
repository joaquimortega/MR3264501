/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.Circle
public import StableSampling.Cube
public import StableSampling.Example
public import StableSampling.CompleteInterpolating

/-!
# The results of the paper, in its normalization

The Fourier transform is `f̂ ξ = ∫ e^{-i⟪x, ξ⟫} f x dx`, the dual lattice of `ℤⁿ` is `2πℤⁿ`, and
`1 < p < ∞` is a real number. The numbers are those of the paper; the corrections are explained in
`NOTEBOOK.md`.
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

namespace Paper

variable {n : ℕ} {p : ℝ} {K : Set (E n)}

/-- The Fourier transform (2.2). -/
def ft (f : E n → ℂ) (ξ : E n) : ℂ := ∫ x, Complex.exp (-Complex.I * (⟪x, ξ⟫ : ℝ)) * f x

/-- The inverse of the Fourier transform (2.2). -/
def invFt (F : E n → ℂ) (x : E n) : ℂ :=
  ((2 * Real.pi) ^ n : ℝ)⁻¹ * ∫ ξ, Complex.exp (Complex.I * (⟪x, ξ⟫ : ℝ)) * F ξ

/-- The space `E_K^p` (2.1): the continuous functions of `L^p` whose Fourier transform, as a
distribution, vanishes on the test functions with support disjoint from `K`. -/
def EK (p : ℝ≥0∞) (K : Set (E n)) : Set (E n → ℂ) :=
  {f | Continuous f ∧ MemLp f p volume ∧
    ∀ φ : 𝓢(E n, ℂ), HasCompactSupport φ → Disjoint (tsupport φ) K → ∫ x, f x * ft φ x = 0}

/-- Stable sampling (Definition 2.2): `‖f‖_p^p ≤ C ∑ |f(γ)|^p`. The paper asks
also that `Γ` is uniformly separated: this holds for lattices, and it is proved for complete
interpolating sequences. -/
def IsStableSampling (p : ℝ) (K Γ : Set (E n)) : Prop :=
  ∃ C : ℝ≥0, ∀ f ∈ EK (ENNReal.ofReal p) K,
    ∫⁻ x, ‖f x‖ₑ ^ p ≤ C * ∑' γ : Γ, ‖f γ‖ₑ ^ p

/-- Stable interpolation (Definition 2.3). -/
def IsStableInterpolation (p : ℝ) (K Γ : Set (E n)) : Prop :=
  ∀ a : Γ → ℂ, Summable (fun γ ↦ ‖a γ‖ ^ p) →
    ∃ f ∈ EK (ENNReal.ofReal p) K, ∀ γ : Γ, f γ = a γ

/-- Complete interpolating sequences (Section 5). -/
def IsCompleteInterpolatingSeq (p : ℝ) (K Λ : Set (E n)) : Prop :=
  ∀ a : Λ → ℂ, Summable (fun l ↦ ‖a l‖ ^ p) →
    ∃! f, f ∈ EK (ENNReal.ofReal p) K ∧ ∀ l : Λ, f l = a l

/-- The translate `K + 2πk`. -/
def translate (K : Set (E n)) (k : Fin n → ℤ) : Set (E n) :=
  {x | x - (2 * Real.pi) • latticePt k ∈ K}

/-- `K` is a fundamental domain for `2πℤⁿ` (p. 346). -/
def IsFundamentalDomain (K : Set (E n)) : Prop :=
  volume (⋃ k, translate K k)ᶜ = 0 ∧ ∀ k, k ≠ 0 → volume (K ∩ translate K k) = 0

/-- `m` is a multiplier of `𝓕L^p`, (3.2). -/
def IsMultiplierFL (p : ℝ) (m : E n → ℂ) : Prop :=
  ∃ C : ℝ≥0, ∀ f : 𝓢(E n, ℂ),
    eLpNorm (invFt fun ξ ↦ m ξ * ft f ξ) (ENNReal.ofReal p) volume ≤
      C * eLpNorm f (ENNReal.ofReal p) volume

/-- The operator `S^p : E_K^p → ℓ^p(Γ)`, `f ↦ (f(γ))`, is an isomorphism. -/
def IsIsomorphism (p : ℝ) (K Γ : Set (E n)) : Prop :=
  (∃ C : ℝ≥0, ∀ f ∈ EK (ENNReal.ofReal p) K,
    ∑' γ : Γ, ‖f γ‖ₑ ^ p ≤ C * ∫⁻ x, ‖f x‖ₑ ^ p) ∧
  IsStableSampling p K Γ ∧ IsStableInterpolation p K Γ

/-- **Lemma 2.1**, for a uniformly separated sequence and `1 ≤ p < ∞`. -/
theorem lemma_2_1 (hp : 1 ≤ p) (hK : IsCompact K) {Γ : Set (E n)} (hΓ : IsSeparatedFor dist Γ) :
    ∃ C : ℝ≥0, ∀ f ∈ EK (ENNReal.ofReal p) K,
      ∑' γ : Γ, ‖f γ‖ₑ ^ p ≤ C * ∫⁻ x, ‖f x‖ₑ ^ p := by
  sorry

/-- **Lemma 2.1** for `p = ∞`. -/
theorem lemma_2_1_top {f : E n → ℂ} (hf : f ∈ EK ∞ K) (x : E n) :
    ‖f x‖ₑ ≤ eLpNorm f ∞ volume := by
  sorry

/-- **Lemma 2.2 (Poisson formula)**: the distribution `G = ∑ F(· - 2πk)` has the Fourier
coefficients `(2π)⁻ⁿ F̂(k)`. Here `F̂(k) = F(e_k)`, where `e_k` is a test function equal to
`e^{-i⟪k, ·⟫}` near the support of `F`. -/
theorem lemma_2_2 (F : 𝓢(E n, ℂ) →L[ℂ] ℂ) (hK : IsCompact K)
    (hF : ∀ φ : 𝓢(E n, ℂ), Disjoint (tsupport φ) K → F φ = 0)
    (e : (Fin n → ℤ) → 𝓢(E n, ℂ))
    (he : ∀ k, ∀ᶠ ξ in 𝓝ˢ K, e k ξ = Complex.exp (-Complex.I * (⟪latticePt k, ξ⟫ : ℝ)))
    (φ : 𝓢(E n, ℂ)) (τ : (Fin n → ℤ) → 𝓢(E n, ℂ))
    (hτ : ∀ k ξ, τ k ξ = φ (ξ + (2 * Real.pi) • latticePt k)) :
    ∑' k, F (τ k) = ∑' k, (((2 * Real.pi) ^ n : ℝ)⁻¹ * F (e k)) *
      ∫ ξ, Complex.exp (Complex.I * (⟪latticePt k, ξ⟫ : ℝ)) * φ ξ := by
  sorry

/-- **Lemma 2.3**: if `F = ∑ c(k) e^{i⟪k, ·⟫}` with `c ∈ ℓ^p`, then `φ F` is the Fourier transform
of a function `u` with `‖u‖_p ≤ C ‖c‖_p`. -/
theorem lemma_2_3 (hp : 1 ≤ p) (φ : 𝓢(E n, ℂ)) :
    ∃ C : ℝ≥0, ∀ c : (Fin n → ℤ) → ℂ, Summable (fun k ↦ ‖c k‖ ^ p) →
      ∃ u : E n → ℂ, MemLp u (ENNReal.ofReal p) volume ∧
        ∫⁻ x, ‖u x‖ₑ ^ p ≤ C * ∑' k, ‖c k‖ₑ ^ p ∧
        ∀ ψ : 𝓢(E n, ℂ), ∫ x, u x * ft ψ x =
          ∑' k, c k * ∫ ξ, Complex.exp (Complex.I * (⟪latticePt k, ξ⟫ : ℝ)) * (φ ξ * ψ ξ) := by
  sorry

/-- **Lemma 2.4**: `𝓢 ∩ E_K^p` is dense in `E_K^p` if `K` is regular. -/
theorem lemma_2_4 (hp : 1 < p) (hK : IsRegularCompact K) {f : E n → ℂ}
    (hf : f ∈ EK (ENNReal.ofReal p) K) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ g : 𝓢(E n, ℂ), (g : E n → ℂ) ∈ EK (ENNReal.ofReal p) K ∧
      eLpNorm (f - (g : E n → ℂ)) (ENNReal.ofReal p) volume ≤ ε := by
  sorry

/-- The remark after Lemma 2.4: for the unit circle and `p > 4` the space is not zero, but it has no
Schwartz function except zero. -/
theorem lemma_2_4_circle (hp : 4 < p) :
    (∃ f ∈ EK (ENNReal.ofReal p) (Metric.sphere (0 : E 2) 1), f ≠ 0) ∧
      ∀ g : 𝓢(E 2, ℂ), (g : E 2 → ℂ) ∈ EK (ENNReal.ofReal p) (Metric.sphere (0 : E 2) 1) →
        g = 0 := by
  sorry

/-- **Lemma 2.5 (a)**. A set is Riemann integrable if its boundary has measure zero. -/
theorem lemma_2_5_a (hp : 1 < p) (hK : IsCompact K) (hb : volume (frontier K) = 0)
    (h : IsStableSampling p K (lattice n)) {k : Fin n → ℤ} (hk : k ≠ 0) :
    volume (K ∩ translate K k) = 0 := by
  sorry

/-- **Lemma 2.5 (b)**. -/
theorem lemma_2_5_b (hp : 1 < p) (hK : IsCompact K)
    (h : Pairwise fun k l ↦ Disjoint (translate K k) (translate K l)) :
    IsStableSampling p K (lattice n) := by
  sorry

/-- The remark after Lemma 2.5: the lattice is a set of stable sampling for the ball of radius
`π`. -/
theorem isStableSampling_ball (hp : 1 < p) :
    IsStableSampling p (Metric.closedBall (0 : E n) Real.pi) (lattice n) := by
  sorry

/-- For `p = 2` stable sampling is equivalent to (2.6) (p. 345). -/
theorem isStableSampling_two_iff (hK : IsCompact K) :
    IsStableSampling 2 K (lattice n) ↔ ∀ k, k ≠ 0 → volume (K ∩ translate K k) = 0 := by
  sorry

/-- **Lemma 2.6 (a)**. -/
theorem lemma_2_6_a (hp : 1 < p) (hK : IsCompact K)
    (h : IsStableInterpolation p K (lattice n)) : ⋃ k, translate K k = univ := by
  sorry

/-- **Lemma 2.6 (b)**; compactness of `K` is not needed. -/
theorem lemma_2_6_b (hp : 1 < p)
    (h : ⋃ k, translate (interior K) k = univ) : IsStableInterpolation p K (lattice n) := by
  sorry

/-- If `S^p` is an isomorphism, `K` is a fundamental domain (p. 346). -/
theorem isFundamentalDomain_of_isIsomorphism (hp : 1 < p) (hK : IsCompact K)
    (hb : volume (frontier K) = 0) (h : IsIsomorphism p K (lattice n)) :
    IsFundamentalDomain K := by
  sorry

/-- A multiplier of `𝓕L^p` is a multiplier of `𝓕L^q`, `1/p + 1/q = 1` (p. 346). -/
theorem isMultiplierFL_conjExponent {q : ℝ} (hpq : p.HolderConjugate q) {m : E n → ℂ}
    (hm : Measurable m) {B : ℝ} (hB : ∀ᵐ ξ, ‖m ξ‖ ≤ B) (h : IsMultiplierFL p m) :
    IsMultiplierFL q m := by
  sorry

/-- **Lemma 3.1**. In (b) the periodic functions are trigonometric polynomials, since for `p > 2`
the product of `m` and a distribution of `𝓕ℓ^p` has no meaning. -/
theorem lemma_3_1 (hp : 1 < p) {m : E n → ℂ} (hm : Measurable m) {B : ℝ}
    (hB : ∀ᵐ ξ, ‖m ξ‖ ≤ B) (hc : HasCompactSupport m) :
    IsMultiplierFL p m ↔ ∃ C : ℝ≥0, ∀ c : (Fin n → ℤ) →₀ ℂ,
      ∫⁻ x, ‖invFt (fun ξ ↦ m ξ *
        c.sum fun k a ↦ a * Complex.exp (Complex.I * (⟪latticePt k, ξ⟫ : ℝ))) x‖ₑ ^ p ≤
          C * ∑' k, ‖c k‖ₑ ^ p := by
  sorry

/-- **Theorem 3.1**, corrected. (a) and (d) are equivalent, and they imply (b) and (c). The
implication (b) ⇒ (a) is for `p ≥ 2` and (c) ⇒ (a) for `p ≤ 2`. -/
theorem theorem_3_1 (hp : 1 < p) (hK : IsRegularCompact K) (hf : IsFundamentalDomain K) :
    (IsMultiplierFL p (K.indicator 1) ↔ IsIsomorphism p K (lattice n)) ∧
    (IsMultiplierFL p (K.indicator 1) → IsStableSampling p K (lattice n)) ∧
    (IsMultiplierFL p (K.indicator 1) → IsStableInterpolation p K (lattice n)) ∧
    (2 ≤ p → IsStableSampling p K (lattice n) → IsMultiplierFL p (K.indicator 1)) ∧
    (p ≤ 2 → IsStableInterpolation p K (lattice n) → IsMultiplierFL p (K.indicator 1)) := by
  sorry

/-- The theorem of Shannon in `L^p` (Introduction), for the cube `[-ω, ω]ⁿ` and `h = π / ω`: the map
`f ↦ (f(hk))` is an isomorphism for `1 < p < ∞`. -/
theorem shannon (hp : 1 < p) {ω : ℝ} (hω : 0 < ω) :
    IsIsomorphism p {ξ : E n | ∀ i, |ξ i| ≤ ω} ((Real.pi / ω) • lattice n) := by
  sorry

/-- The theorem of Shannon: a function of `E_ω^p` is determined by its samples `f(hk)`, for
`0 < h ≤ π / ω`. -/
theorem shannon_unique (hp : 1 < p) {ω h : ℝ} (hω : 0 < ω) (hh : 0 < h) (hhω : h ≤ Real.pi / ω)
    {f g : E n → ℂ} (hf : f ∈ EK (ENNReal.ofReal p) {ξ : E n | ∀ i, |ξ i| ≤ ω})
    (hg : g ∈ EK (ENNReal.ofReal p) {ξ : E n | ∀ i, |ξ i| ≤ ω})
    (hfg : ∀ k : Fin n → ℤ, f (h • latticePt k) = g (h • latticePt k)) : f = g := by
  sorry

/-- For `p = 2` and `h = π / ω` the map `f ↦ (√h f(hk))` is an isometry. -/
theorem shannon_two {ω : ℝ} (hω : 0 < ω) {f : E 1 → ℂ} (hf : f ∈ EK 2 {ξ : E 1 | |ξ 0| ≤ ω}) :
    ∑' k : Fin 1 → ℤ, ‖√(Real.pi / ω) * f ((Real.pi / ω) • latticePt k)‖ₑ ^ 2 =
      ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  sorry

/-- The theorem fails for `p = ∞`: there is aliasing. -/
theorem shannon_top {ω : ℝ} (hω : 0 < ω) :
    ∃ f ∈ EK ∞ {ξ : E 1 | |ξ 0| ≤ ω}, f ≠ 0 ∧
      ∀ k : Fin 1 → ℤ, f ((Real.pi / ω) • latticePt k) = 0 := by
  sorry

/-- The theorem fails for `p = 1`: the map is not onto. -/
theorem shannon_one {ω : ℝ} (hω : 0 < ω) :
    ¬ IsStableInterpolation 1 {ξ : E 1 | |ξ 0| ≤ ω} ((Real.pi / ω) • lattice 1) := by
  sorry

/-- **Fefferman's theorem** [1]: the indicator function of a ball is not a multiplier of `𝓕L^p` if
`n ≥ 2` and `p ≠ 2`. -/
theorem fefferman (hn : 2 ≤ n) (hp : 1 < p) (hp2 : p ≠ 2) (x : E n) {r : ℝ} (hr : 0 < r) :
    ¬ IsMultiplierFL p ((Metric.closedBall x r).indicator 1) := by
  sorry

/-- The set `K = (Q ∪ D₁) \ D₂` of Section 4, with `D₂` the open disc. -/
def feffermanSet : Set (E 2) :=
  ({x | x 0 ∈ Icc (0 : ℝ) (2 * Real.pi) ∧ x 1 ∈ Icc (0 : ℝ) (2 * Real.pi)} ∪
    Metric.closedBall !₂[Real.pi, 0] Real.pi) \ Metric.ball !₂[Real.pi, 2 * Real.pi] Real.pi

/-- **Section 4**: `K` is a compact fundamental domain for `2πℤ²`, Riemann integrable, but its
indicator function is not a multiplier of `𝓕L^p` and `ℤ²` is not a set of stable sampling for
`E_K^p`, for any `p ≠ 2`. -/
theorem section_4 (hp : 1 < p) (hp2 : p ≠ 2) :
    IsCompact feffermanSet ∧ volume (frontier feffermanSet) = 0 ∧
      IsFundamentalDomain feffermanSet ∧ ¬ IsMultiplierFL p (feffermanSet.indicator 1) ∧
      ¬ IsStableSampling p feffermanSet (lattice 2) := by
  sorry

/-- The set of Section 4 does not satisfy Definition 2.1 with rectangular coordinates. -/
theorem not_isRegularCompact_feffermanSet : ¬ IsRegularCompact feffermanSet := by
  sorry

/-- A complete interpolating sequence is uniformly separated, and it is a set of stable sampling and
of stable interpolation (p. 348). -/
theorem isIsomorphism_of_isCompleteInterpolatingSeq (hp : 1 < p) (hK : IsCompact K)
    {Λ : Set (E n)} (h : IsCompleteInterpolatingSeq p K Λ) :
    IsSeparatedFor dist Λ ∧ IsIsomorphism p K Λ := by
  sorry

/-- **Theorem 5.1**, corrected: `K` is any compact set if `p ≥ 2`; for `p < 2` its boundary has
measure zero. -/
theorem theorem_5_1 (hp : 1 < p) (hK : IsCompact K) (hb : 2 ≤ p ∨ volume (frontier K) = 0)
    {Λ : Set (E n)} (h : IsCompleteInterpolatingSeq p K Λ) :
    IsMultiplierFL p (K.indicator 1) := by
  sorry

/-- **Corollary 5.1**, corrected: `n ≥ 2` and `K` is not empty. Class `C¹` is enough. -/
theorem corollary_5_1 (hn : 2 ≤ n) (hK : IsC1Domain K) (hp : 1 < p) (hp2 : p ≠ 2) :
    ¬ ∃ Λ : Set (E n), IsCompleteInterpolatingSeq p K Λ := by
  sorry

/-- Corollary 5.1 is false for `n = 1`: the interval `[-π, π]` and `ℤ`. -/
theorem corollary_5_1_dim_one (hp : 1 < p) :
    IsC1Domain {ξ : E 1 | |ξ 0| ≤ Real.pi} ∧
      IsCompleteInterpolatingSeq p {ξ : E 1 | |ξ 0| ≤ Real.pi} (lattice 1) := by
  sorry

end Paper

end StableSampling
