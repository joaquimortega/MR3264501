/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.Basic
public import AnalysisToolkit.Sequences.Carleson

/-!
# The Plancherel–Pólya inequality (Lemma 2.1)
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

variable {n : ℕ} {p : ℝ≥0∞} {K Λ : Set (E n)}

@[simp]
theorem latticePt_zero : latticePt (0 : Fin n → ℤ) = 0 := by
  sorry

@[simp]
theorem latticePt_add (k l : Fin n → ℤ) : latticePt (k + l) = latticePt k + latticePt l := by
  sorry

@[simp]
theorem latticePt_sub (k l : Fin n → ℤ) : latticePt (k - l) = latticePt k - latticePt l := by
  sorry

@[simp]
theorem latticePt_neg (k : Fin n → ℤ) : latticePt (-k) = -latticePt k := by
  sorry

theorem latticePt_injective : Function.Injective (latticePt (n := n)) := by
  sorry

/-- The samples on the lattice, as a function on `ℤⁿ`. -/
theorem sampleNorm_lattice (p : ℝ≥0∞) (f : E n → ℂ) :
    sampleNorm p (lattice n) f = eLpNorm (fun k : Fin n → ℤ ↦ f (latticePt k)) p Measure.count := by
  sorry

/-- Interpolation on the lattice, with data on `ℤⁿ`. -/
theorem isInterpolating_lattice_iff : IsInterpolating p K (lattice n) ↔
    ∀ a : (Fin n → ℤ) → ℂ, MemLp a p Measure.count →
      ∃ f ∈ PW p K, ∀ k, f (latticePt k) = a k := by
  sorry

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
