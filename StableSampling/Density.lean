/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.Basic

/-!
# Density of the Schwartz functions (Lemma 2.4)
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

variable {n : ℕ} {p : ℝ≥0∞} {K : Set (E n)}

/-- **Lemma 2.4**, with test functions supported in the interior of `K`. Connectedness is not
needed. -/
theorem exists_schwartz_near (hp : 1 ≤ p) (hp' : p ≠ ∞) (hK : IsCompact K)
    (hr : IsLocalEpigraph K) {f : E n → ℂ} (hf : f ∈ PW p K) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ F : 𝓢(E n, ℂ), HasCompactSupport F ∧ tsupport F ⊆ interior K ∧
      eLpNorm (f - 𝓕⁻ (F : E n → ℂ)) p volume ≤ ε := by
  sorry

end StableSampling
