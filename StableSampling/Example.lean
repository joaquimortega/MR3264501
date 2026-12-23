/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.MainTheorem
public import StableSampling.Fefferman

/-!
# A fundamental domain without stable sampling (Section 4)

The square with a disc added below and removed above, divided by `2π`.
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

/-- The set `K = (Q ∪ D₁) \\ D₂` of Section 4, where `D₂` has to be the open disc. -/
def exampleSet : Set (E 2) :=
  ({x | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1} ∪ Metric.closedBall !₂[1 / 2, 0] (1 / 2)) \
    Metric.ball !₂[1 / 2, 1] (1 / 2)

theorem isCompact_exampleSet : IsCompact exampleSet := by
  sorry

theorem isFundDomain_exampleSet : IsFundDomain exampleSet := by
  sorry

theorem volume_frontier_exampleSet : volume (frontier exampleSet) = 0 := by
  sorry

/-- The set of the example has a cusp at `(0, 1)`: it does not satisfy Definition 2.1 with
rectangular coordinates. -/
theorem not_isLocalEpigraph_exampleSet : ¬ IsLocalEpigraph exampleSet := by
  sorry

theorem not_isMultiplier_exampleSet {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) (hp2 : p ≠ 2) :
    ¬ IsMultiplier p (chi exampleSet) := by
  sorry

/-- **Section 4**: `ℤ²` is not a set of stable sampling for `E_K^p`, for any `p ≠ 2`. -/
theorem not_isSampling_exampleSet {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) (hp2 : p ≠ 2) :
    ¬ IsSampling p exampleSet (lattice 2) := by
  sorry

end StableSampling
