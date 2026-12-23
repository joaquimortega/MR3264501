/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.PlancherelPolya
public import StableSampling.Multiplier
public import StableSampling.Fefferman

/-!
# Complete interpolating sequences (Section 5)
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

variable {n : ℕ} {p q : ℝ≥0∞} {K Λ : Set (E n)}

/-- The interpolation operator is bounded. -/
theorem IsCompleteInterpolating.isSampling (hp : 1 ≤ p) (hp' : p ≠ ∞) (hK : IsCompact K)
    (h : IsCompleteInterpolating p K Λ) : IsSampling p K Λ := by
  sorry

theorem IsCompleteInterpolating.isInterpolating (h : IsCompleteInterpolating p K Λ) :
    IsInterpolating p K Λ := by
  sorry

/-- A complete interpolating sequence is separated. -/
theorem IsCompleteInterpolating.isSeparatedFor (hp : 1 ≤ p) (hp' : p ≠ ∞) (hK : IsCompact K)
    (h : IsCompleteInterpolating p K Λ) : IsSeparatedFor dist Λ := by
  sorry

/-- The average of the conjugates of the interpolation operator by the translations, in the limit: a
bounded bilinear form, invariant by translations. It represents an operator from `L^p` to `E_K^p`
that is the identity on `E_K^p`. -/
theorem IsCompleteInterpolating.exists_invariant_form [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp' : p ≠ ∞)
    (hq' : q ≠ ∞) (hpq : p.HolderConjugate q) (hK : IsCompact K)
    (h : IsCompleteInterpolating p K Λ) :
    ∃ B : Lp ℂ p (volume : Measure (E n)) →L[ℂ] Lp ℂ q (volume : Measure (E n)) →L[ℂ] ℂ,
      (∀ (y : E n) (f f' : Lp ℂ p (volume : Measure (E n)))
        (g g' : Lp ℂ q (volume : Measure (E n))), f' =ᵐ[volume] (fun x ↦ f (x - y)) →
          g' =ᵐ[volume] (fun x ↦ g (x - y)) → B f' g' = B f g) ∧
      (∀ (f : Lp ℂ p (volume : Measure (E n))) (g : Lp ℂ q (volume : Measure (E n))),
        HasSpectrumIn (f : E n → ℂ) K → B f g = ∫ x, f x * g x) ∧
      ∀ f, ∀ g : 𝓢(E n, ℂ), Disjoint (tsupport (𝓕⁻ (g : E n → ℂ))) K →
        B f (g.toLp q) = 0 := by
  sorry

/-- The proof of Theorem 5.1 for every compact set and every `p`, on the test functions that vanish
near the boundary of `K`. -/
theorem IsCompleteInterpolating.isRestrictedMultiplier (hp : 1 < p) (hp' : p ≠ ∞)
    (hK : IsCompact K) (h : IsCompleteInterpolating p K Λ) :
    IsRestrictedMultiplier p K univ := by
  sorry

/-- **Theorem 5.1**, for `p ≥ 2` or when the boundary of `K` has measure zero. -/
theorem IsCompleteInterpolating.isMultiplier (hp : 1 < p) (hp' : p ≠ ∞) (hK : IsCompact K)
    (hb : 2 ≤ p ∨ volume (frontier K) = 0) (h : IsCompleteInterpolating p K Λ) :
    IsMultiplier p (chi K) := by
  sorry

/-- **Corollary 5.1**, for `n ≥ 2` and boundary of class `C¹`. -/
theorem IsC1Domain.not_isCompleteInterpolating (hK : IsC1Domain K) (hn : 2 ≤ n) (hp : 1 < p)
    (hp' : p ≠ ∞) (hp2 : p ≠ 2) (Λ : Set (E n)) : ¬ IsCompleteInterpolating p K Λ := by
  sorry

end StableSampling
