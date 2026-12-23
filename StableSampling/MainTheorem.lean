/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.LatticeSampling
public import StableSampling.Multiplier
public import StableSampling.Density

/-!
# Sampling on the lattice and multipliers (Theorem 3.1)

The proof in the paper of (b) ⇒ (a) is complete for `p ≥ 2` and that of (c) ⇒ (a) for `p ≤ 2`;
(a) ⇔ (d) holds for all `p`. See `NOTEBOOK.md`.
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

variable {n : ℕ} {p : ℝ≥0∞} {K : Set (E n)}

/-- (a) ⇒ (b). -/
theorem IsMultiplier.isSampling (hp : 1 < p) (hp' : p ≠ ∞) (hK : IsCompact K)
    (hr : IsLocalEpigraph K) (hf : IsFundDomain K) (h : IsMultiplier p (chi K)) :
    IsSampling p K (lattice n) := by
  sorry

/-- (a) ⇒ (c); regularity is not needed. -/
theorem IsMultiplier.isInterpolating (hp : 1 < p) (hp' : p ≠ ∞) (hK : IsCompact K)
    (hf : IsFundDomain K) (h : IsMultiplier p (chi K)) : IsInterpolating p K (lattice n) := by
  sorry

/-- (b) ⇒ (a) for `p ≥ 2`; regularity is not needed. -/
theorem IsSampling.isMultiplier (hp : 2 ≤ p) (hp' : p ≠ ∞) (hK : IsCompact K)
    (hf : IsFundDomain K) (h : IsSampling p K (lattice n)) : IsMultiplier p (chi K) := by
  sorry

/-- (c) ⇒ (a) for `p ≤ 2`; regularity is not needed. -/
theorem IsInterpolating.isMultiplier (hp : 1 < p) (hp' : p ≤ 2) (hK : IsCompact K)
    (hf : IsFundDomain K) (h : IsInterpolating p K (lattice n)) : IsMultiplier p (chi K) := by
  sorry

/-- (a) ⇔ (d). -/
theorem isMultiplier_iff_isRestrictionIso (hp : 1 < p) (hp' : p ≠ ∞) (hK : IsCompact K)
    (hr : IsLocalEpigraph K) (hf : IsFundDomain K) :
    IsMultiplier p (chi K) ↔ IsRestrictionIso p K (lattice n) := by
  sorry

end StableSampling
