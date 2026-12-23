/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# A Kakeya set

Strips over `[0, 1]` with a union of small measure whose continuations over `[2, 3]` are disjoint.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

/-- For every `ε > 0` there are `N` strips `{(t, y) | 0 ≤ y - (s j t + b j) < 1 / N}` with slopes in
`[0, 1]`, which are disjoint for `t ∈ [2, 3]` and have a union of measure at most `ε` for
`t ∈ [0, 1]`. -/
theorem exists_kakeya {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∃ s b : Fin N → ℝ, (∀ j, s j ∈ Icc (0 : ℝ) 1) ∧
      volume {z : ℝ × ℝ | z.1 ∈ Icc (0 : ℝ) 1 ∧
        ∃ j, z.2 - (s j * z.1 + b j) ∈ Ico (0 : ℝ) (1 / N)} ≤ ENNReal.ofReal ε ∧
      ∀ t ∈ Icc (2 : ℝ) 3, ∀ y : ℝ, ∀ i j, y - (s i * t + b i) ∈ Ico (0 : ℝ) (1 / N) →
        y - (s j * t + b j) ∈ Ico (0 : ℝ) (1 / N) → i = j := by
  sorry

end StableSampling
