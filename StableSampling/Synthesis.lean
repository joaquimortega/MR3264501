/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.PlancherelPolya
public import StableSampling.Poisson

/-!
# The product with a Schwartz function (Lemma 2.3)
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

variable {n : ℕ} {p : ℝ≥0∞} {K : Set (E n)}

/-- The function `u(x) = ∑ c(k) θ(x - k)`, whose Fourier transform is `𝓕 θ` times the periodic
distribution with coefficients `c`. -/
def synth (θ : 𝓢(E n, ℂ)) (c : (Fin n → ℤ) → ℂ) (x : E n) : ℂ :=
  ∑' k, c k * θ (x - latticePt k)

theorem summable_synth (hp : 1 ≤ p) (θ : 𝓢(E n, ℂ)) {c : (Fin n → ℤ) → ℂ}
    (hc : MemLp c p Measure.count) (x : E n) :
    Summable fun k ↦ ‖c k * θ (x - latticePt k)‖ := by
  sorry

theorem continuous_synth (hp : 1 ≤ p) (θ : 𝓢(E n, ℂ)) {c : (Fin n → ℤ) → ℂ}
    (hc : MemLp c p Measure.count) : Continuous (synth θ c) := by
  sorry

/-- **Lemma 2.3**: `‖u‖_p ≤ C ‖c‖_p`. -/
theorem exists_eLpNorm_synth_le (hp : 1 ≤ p) (θ : 𝓢(E n, ℂ)) :
    ∃ C : ℝ≥0, ∀ c : (Fin n → ℤ) → ℂ, MemLp c p Measure.count →
      eLpNorm (synth θ c) p volume ≤ C * eLpNorm c p Measure.count := by
  sorry

/-- **Lemma 2.3**: the Fourier transform of `u` is the product of `𝓕 θ` and
`G = ∑ c(k) e^{-2πi⟪k, ·⟫}`. -/
theorem integral_synth_mul_fourier (hp : 1 ≤ p) (θ : 𝓢(E n, ℂ)) {c : (Fin n → ℤ) → ℂ}
    (hc : MemLp c p Measure.count) (φ : 𝓢(E n, ℂ)) :
    ∫ x, synth θ c x * 𝓕 (φ : E n → ℂ) x =
      ∑' k, c k * ∫ ξ, Real.fourierChar (-⟪latticePt k, ξ⟫) * (𝓕 (θ : E n → ℂ) ξ * φ ξ) := by
  sorry

theorem synth_mem_PW (hp : 1 ≤ p) (θ : 𝓢(E n, ℂ)) (hθ : tsupport (𝓕 (θ : E n → ℂ)) ⊆ K)
    {c : (Fin n → ℤ) → ℂ} (hc : MemLp c p Measure.count) : synth θ c ∈ PW p K := by
  sorry

end StableSampling
