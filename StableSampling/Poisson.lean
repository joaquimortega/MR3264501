/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.Basic
public import TauCeti.Analysis.Fourier.Poisson.Lattice

/-!
# The Poisson formula (Lemma 2.2)
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

variable {n : ℕ} {p : ℝ≥0∞} {K : Set (E n)}

/-- The Poisson formula for Schwartz functions and the lattice `ℤⁿ`. -/
theorem tsum_latticePt_eq (h : 𝓢(E n, ℂ)) (v : E n) :
    ∑' k : Fin n → ℤ, h (v + latticePt k) =
      ∑' k : Fin n → ℤ, 𝓕 (h : E n → ℂ) (latticePt k) * Real.fourierChar ⟪v, latticePt k⟫ := by
  sorry

theorem summable_norm_latticePt (h : 𝓢(E n, ℂ)) (v : E n) :
    Summable fun k : Fin n → ℤ ↦ ‖h (v + latticePt k)‖ := by
  sorry

/-- **Lemma 2.2 (Poisson formula)**. Let `T` be a distribution with compact support, `χ` a test
function equal to one near the support; the function `𝓕 T` is `x ↦ T (χ e^{-2πi⟪x, ·⟫})`. The
periodic distribution `∑_k T(· - k)` has the Fourier coefficients `c(k) = 𝓕 T (k)`. -/
theorem poisson_distribution (T : 𝓢(E n, ℂ) →L[ℂ] ℂ) (hK : IsCompact K)
    (hT : ∀ φ : 𝓢(E n, ℂ), Disjoint (tsupport φ) K → T φ = 0)
    (e : (Fin n → ℤ) → 𝓢(E n, ℂ))
    (he : ∀ k, ∀ᶠ ξ in 𝓝ˢ K, e k ξ = Real.fourierChar (-⟪latticePt k, ξ⟫)) (φ : 𝓢(E n, ℂ))
    (τ : (Fin n → ℤ) → 𝓢(E n, ℂ)) (hτ : ∀ k ξ, τ k ξ = φ (ξ + latticePt k)) :
    ∑' k, T (τ k) = ∑' k, T (e k) * ∫ ξ, Real.fourierChar ⟪latticePt k, ξ⟫ * φ ξ := by
  sorry

/-- The Poisson formula for the product of a function of `E_K^p` and the Fourier transform of a test
function `φ`: the term `j` of the sum on the right is the pairing of `𝓕 f` and `φ(· - j)`. -/
theorem integral_mul_fourier_eq_tsum (hp : 1 ≤ p) (hK : IsCompact K) {f : E n → ℂ}
    (hf : f ∈ PW p K) (φ : 𝓢(E n, ℂ)) :
    ∑' k : Fin n → ℤ, f (latticePt k) * 𝓕 (φ : E n → ℂ) (latticePt k) =
      ∑' j : Fin n → ℤ, ∫ x, f x * (𝓕 (φ : E n → ℂ) x * Real.fourierChar (-⟪x, latticePt j⟫)) := by
  sorry

end StableSampling
