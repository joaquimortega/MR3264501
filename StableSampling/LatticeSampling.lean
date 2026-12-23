/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.Synthesis

/-!
# Sampling and interpolation on the lattice (Lemmas 2.5 and 2.6)
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

variable {n : ℕ} {p : ℝ≥0∞} {K : Set (E n)}

/-- Aliasing: if `K ∩ (K + k)` has interior points, a function of `E_K^p` vanishes on `ℤⁿ`. -/
theorem exists_aliasing (p : ℝ≥0∞) {k : Fin n → ℤ} (hk : k ≠ 0)
    (h : (interior {x | x ∈ K ∧ x - latticePt k ∈ K}).Nonempty) :
    ∃ f ∈ PW p K, f ≠ 0 ∧ ∀ x ∈ lattice n, f x = 0 := by
  sorry

/-- **Lemma 2.5 (a)**. -/
theorem volume_inter_eq_zero_of_isSampling (hp : 1 ≤ p) (hK : IsCompact K)
    (hb : volume (frontier K) = 0) (h : IsSampling p K (lattice n)) {k : Fin n → ℤ} (hk : k ≠ 0) :
    volume {x | x ∈ K ∧ x - latticePt k ∈ K} = 0 := by
  sorry

/-- **Lemma 2.5 (b)**. -/
theorem isSampling_of_disjoint (hp : 1 ≤ p) (hK : IsCompact K)
    (h : ∀ k : Fin n → ℤ, k ≠ 0 → ∀ x ∈ K, x - latticePt k ∉ K) :
    IsSampling p K (lattice n) := by
  sorry

/-- For `p = 2` stable sampling is equivalent to (2.6), for every compact set. -/
theorem isSampling_two_iff (hK : IsCompact K) :
    IsSampling 2 K (lattice n) ↔
      ∀ k : Fin n → ℤ, k ≠ 0 → volume {x | x ∈ K ∧ x - latticePt k ∈ K} = 0 := by
  sorry

/-- For `p = 2` and a fundamental domain the restriction is an isometry. -/
theorem sampleNorm_two_eq (hK : IsCompact K) (hf : IsFundDomain K) {f : E n → ℂ}
    (h : f ∈ PW 2 K) : sampleNorm 2 (lattice n) f = eLpNorm f 2 volume := by
  sorry

/-- The integral of a periodic function over a fundamental domain does not depend on the domain. -/
theorem setIntegral_fourierChar_of_isFundDomain (hK : IsCompact K) (hf : IsFundDomain K)
    (k : Fin n → ℤ) :
    ∫ ξ in K, (Real.fourierChar ⟪latticePt k, ξ⟫ : ℂ) = if k = 0 then 1 else 0 := by
  sorry

/-- **Lemma 2.6 (a)**, for every compact set. -/
theorem exists_sub_mem_of_isInterpolating (hp : 1 ≤ p) (hK : IsCompact K)
    (h : IsInterpolating p K (lattice n)) (x : E n) : ∃ k : Fin n → ℤ, x - latticePt k ∈ K := by
  sorry

/-- **Lemma 2.6 (b)**. -/
theorem isInterpolating_of_interior (hp : 1 ≤ p) (hK : IsCompact K)
    (h : ∀ x : E n, ∃ k : Fin n → ℤ, x - latticePt k ∈ interior K) :
    IsInterpolating p K (lattice n) := by
  sorry

/-- If `S^p` is an isomorphism, `K` is a fundamental domain (p. 346). -/
theorem isFundDomain_of_isRestrictionIso (hp : 1 ≤ p) (hK : IsCompact K)
    (hb : volume (frontier K) = 0) (h : IsRestrictionIso p K (lattice n)) : IsFundDomain K := by
  sorry

end StableSampling
