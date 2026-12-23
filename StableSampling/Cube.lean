/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.MainTheorem
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Rectangle
public import TauCeti.Analysis.Fourier.RieszTransform.RieszProjection

/-!
# The cube, the theorem of Shannon and the ball

The indicator function of a cube is a multiplier (M. Riesz). So Theorem 3.1 gives the theorem of the
introduction and the remark on the disc after Lemma 2.5.
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

variable {n : ℕ} {p : ℝ≥0∞}

/-- The cube `[-1/2, 1/2]ⁿ`. -/
def cube (n : ℕ) : Set (E n) := {x | ∀ i, |x i| ≤ 1 / 2}

theorem isRegularCompact_cube : IsRegularCompact (cube n) := by
  sorry

theorem isFundDomain_cube : IsFundDomain (cube n) := by
  sorry

theorem isMultiplier_cube (hp : 1 < p) (hp' : p ≠ ∞) : IsMultiplier p (chi (cube n)) := by
  sorry

theorem isRestrictionIso_cube (hp : 1 < p) (hp' : p ≠ ∞) :
    IsRestrictionIso p (cube n) (lattice n) := by
  sorry

/-- The remark after Lemma 2.5: the ball of radius `1/2` (radius `π` in the paper). -/
theorem isSampling_closedBall (hp : 1 < p) (hp' : p ≠ ∞) :
    IsSampling p (Metric.closedBall (0 : E n) (1 / 2)) (lattice n) := by
  sorry

/-- For `p = ∞` there is aliasing. -/
theorem not_isSampling_top : ¬ IsSampling ∞ (cube 1) (lattice 1) := by
  sorry

/-- For `p = 1` the lattice is not a set of interpolation. -/
theorem not_isInterpolating_one : ¬ IsInterpolating 1 (cube 1) (lattice 1) := by
  sorry

end StableSampling
