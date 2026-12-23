/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.Basic

/-!
# The Plancherel–Pólya inequality (Lemma 2.1)
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

variable {n : ℕ} {p : ℝ≥0∞} {K Λ : Set (E n)}

theorem isSeparatedFor_lattice : IsSeparatedFor dist (lattice n) := by
  sorry

/-- A continuous and rapidly decreasing function is summable on a separated set, uniformly with
respect to translations. -/
theorem exists_tsum_schwartz_le (hΛ : IsSeparatedFor dist Λ) (θ : 𝓢(E n, ℂ)) :
    ∃ C : ℝ≥0, ∀ x, ∑' l : Λ, ‖θ ((l : E n) - x)‖ₑ ≤ C := by
  sorry

/-- **Lemma 2.1 (Plancherel–Pólya)**: the restriction to a separated set is bounded from `E_K^p` to
`ℓ^p`, `1 ≤ p ≤ ∞`. -/
theorem exists_sampleNorm_le (hp : 1 ≤ p) (hK : IsCompact K) (hΛ : IsSeparatedFor dist Λ) :
    ∃ C : ℝ≥0, ∀ f ∈ PW p K, sampleNorm p Λ f ≤ C * eLpNorm f p volume := by
  sorry

end StableSampling
