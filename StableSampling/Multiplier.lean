/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.Synthesis
public import TauCeti.Analysis.Fourier.Multiplier.Duality
public import TauCeti.Analysis.Fourier.Multiplier.Density
public import TauCeti.Analysis.Fourier.Multiplier.Extension
public import TauCeti.Analysis.Fourier.Multiplier.AffineChangeOfVariables

/-!
# Multipliers of `𝓕L^p` and of periodic functions (Lemma 3.1)
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

variable {n : ℕ} {p q : ℝ≥0∞} {m : E n → ℂ}

/-- The multiplier inequality extends from the Schwartz class to all functions of `L^p` that are
inverse Fourier transforms of integrable functions. -/
theorem IsMultiplier.exists_fourierMultiplierBound (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hm : AEStronglyMeasurable m volume) {B : ℝ} (hB : ∀ ξ, ‖m ξ‖ ≤ B) (h : IsMultiplier p m) :
    ∃ C : ℝ≥0, TauCeti.FourierMultiplierBound p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ ℂ) C := by
  sorry

theorem isMultiplier_of_fourierMultiplierBound {C : ℝ≥0}
    (h : TauCeti.FourierMultiplierBound p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ ℂ) C) :
    IsMultiplier p m := by
  sorry

/-- A multiplier of `𝓕L^p` is a multiplier of `𝓕L^q`, `1/p + 1/q = 1` (p. 346). -/
theorem IsMultiplier.conjExponent (hp : 1 < p) (hp' : p ≠ ∞) (hpq : p.HolderConjugate q)
    (hm : AEStronglyMeasurable m volume) {B : ℝ} (hB : ∀ ξ, ‖m ξ‖ ≤ B) (h : IsMultiplier p m) :
    IsMultiplier q m := by
  sorry

/-- The trigonometric polynomial with coefficients `c`. -/
def trigPoly (c : (Fin n → ℤ) →₀ ℂ) (ξ : E n) : ℂ :=
  c.sum fun k a ↦ a * Real.fourierChar (-⟪latticePt k, ξ⟫)

/-- `m` maps `𝓕ℓ^p` into `𝓕L^p`, as a bounded operator. For `p > 2` the product of `m` and an
element of `𝓕ℓ^p` has no meaning in general, so the inequality is for trigonometric polynomials. -/
def IsPeriodicMultiplier (p : ℝ≥0∞) (m : E n → ℂ) : Prop :=
  ∃ C : ℝ≥0, ∀ c : (Fin n → ℤ) →₀ ℂ,
    eLpNorm (𝓕⁻ fun ξ ↦ m ξ * trigPoly c ξ) p volume ≤ C * eLpNorm c p Measure.count

/-- The inequality of a periodic multiplier for absolutely convergent Fourier series. -/
theorem IsPeriodicMultiplier.exists_le_of_summable (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hm : AEStronglyMeasurable m volume) {B : ℝ} (hB : ∀ ξ, ‖m ξ‖ ≤ B) (hc : HasCompactSupport m)
    (h : IsPeriodicMultiplier p m) :
    ∃ C : ℝ≥0, ∀ c : (Fin n → ℤ) → ℂ, Summable (fun k ↦ ‖c k‖) →
      eLpNorm (𝓕⁻ fun ξ ↦ m ξ * ∑' k, c k * Real.fourierChar (-⟪latticePt k, ξ⟫)) p volume ≤
        C * eLpNorm c p Measure.count := by
  sorry

/-- **Lemma 3.1**. -/
theorem isMultiplier_iff_isPeriodicMultiplier (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hm : AEStronglyMeasurable m volume) {B : ℝ} (hB : ∀ ξ, ‖m ξ‖ ≤ B) (hc : HasCompactSupport m) :
    IsMultiplier p m ↔ IsPeriodicMultiplier p m := by
  sorry

end StableSampling
