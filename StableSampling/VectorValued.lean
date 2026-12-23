/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Square functions (Marcinkiewicz and Zygmund)
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

/-- **Marcinkiewicz–Zygmund**: a norm inequality for all linear combinations gives the inequality
for the square functions, with the same constant. -/
theorem eLpNorm_sqrt_sum_sq_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    [Fintype ι] {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞) {g h : ι → α → ℂ}
    (hg : ∀ i, AEStronglyMeasurable (g i) μ) (hh : ∀ i, AEStronglyMeasurable (h i) μ) {C : ℝ≥0}
    (H : ∀ w : ι → ℂ, eLpNorm (fun x ↦ ∑ i, w i * h i x) p μ ≤
      C * eLpNorm (fun x ↦ ∑ i, w i * g i x) p μ) :
    eLpNorm (fun x ↦ √(∑ i, ‖h i x‖ ^ 2)) p μ ≤ C * eLpNorm (fun x ↦ √(∑ i, ‖g i x‖ ^ 2)) p μ := by
  sorry

end StableSampling
