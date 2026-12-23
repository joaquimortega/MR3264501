/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.Basic
public import StableSampling.Kakeya
public import StableSampling.VectorValued

/-!
# Fefferman's theorem

If the dilations of `K` at its boundary points converge to half-spaces, with enough directions, the
indicator function of `K` is not a multiplier of `𝓕L^p`, `p ≠ 2`, not even on the test functions
that vanish near the boundary of `K`.
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

variable {n : ℕ} {p q : ℝ≥0∞} {K U : Set (E n)}

/-- The open half-space `{ξ | 0 < ⟪ξ, v⟫}`. -/
def halfSpace (v : E n) : Set (E n) := {ξ | 0 < ⟪ξ, v⟫}

/-- **Meyer's lemma**, for test functions that vanish near the hyperplanes. -/
theorem eLpNorm_halfSpace_le {ι : Type*} [Fintype ι] (hp : p ≠ 0) (hp' : p ≠ ∞) (hU : IsOpen U)
    {C : ℝ≥0} (hC : ∀ F : 𝓢(E n, ℂ), HasCompactSupport F → tsupport F ⊆ U →
      Disjoint (tsupport F) (frontier K) →
        eLpNorm (𝓕⁻ (K.indicator F)) p volume ≤ C * eLpNorm (𝓕⁻ (F : E n → ℂ)) p volume)
    {x v : ι → E n} (hx : ∀ i, x i ∈ U) (hv : ∀ i, HasHalfSpaceBlowup K (x i) (v i))
    (G : ι → 𝓢(E n, ℂ)) (hG : ∀ i, HasCompactSupport (G i))
    (hG' : ∀ i, ∀ ξ ∈ tsupport (G i), ⟪ξ, v i⟫ ≠ 0) :
    eLpNorm (fun y ↦ √(∑ i, ‖𝓕⁻ ((halfSpace (v i)).indicator (G i)) y‖ ^ 2)) p volume ≤
      C * eLpNorm (fun y ↦ √(∑ i, ‖𝓕⁻ (G i : E n → ℂ) y‖ ^ 2)) p volume := by
  sorry

/-- The functions whose Fourier transform is a test function that vanishes near a hyperplane are
dense in `L^p`, `1 < p`; here for a bounded function with bounded support, and with convergence of
the Fourier transforms. -/
theorem exists_approx_away_hyperplane (hp : 1 < p) (hp' : p ≠ ∞) {v : E n} (hv : v ≠ 0)
    {f : E n → ℂ} (hf : MemLp f ∞ volume) (hfc : HasCompactSupport f) :
    ∃ G : ℕ → 𝓢(E n, ℂ), (∀ j, HasCompactSupport (G j)) ∧
      (∀ j, ∀ ξ ∈ tsupport (G j), ⟪ξ, v⟫ ≠ 0) ∧
      Tendsto (fun j ↦ eLpNorm (f - 𝓕⁻ (G j : E n → ℂ)) p volume) atTop (𝓝 0) ∧
      (∃ B : ℝ, ∀ j ξ, ‖G j ξ‖ ≤ B * ‖𝓕 f ξ‖) ∧
      ∀ ξ, ⟪ξ, v⟫ ≠ 0 → Tendsto (fun j ↦ G j ξ) atTop (𝓝 (𝓕 f ξ)) := by
  sorry

/-- The strip of slope `s` over `[a, a + 1]` in the coordinates `i` (the variable) and `j`, times a
cube. -/
def strip (i j : Fin n) (a s b δ : ℝ) : Set (E n) :=
  {x | x i ∈ Icc a (a + 1) ∧ x j - (s * x i + b) ∈ Ico 0 δ ∧ ∀ l, l ≠ i → l ≠ j → x l ∈ Icc 0 1}

/-- The volume of a planar set times a cube. -/
theorem volume_planar_prod_cube {i j : Fin n} (hij : i ≠ j) {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) :
    volume {x : E n | (x i, x j) ∈ S ∧ ∀ l, l ≠ i → l ≠ j → x l ∈ Icc (0 : ℝ) 1} = volume S := by
  sorry

/-- The half-space multiplier along a strip: the pairing of the indicator functions of the two parts
of the strip. -/
theorem exists_pairing_strip :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (n : ℕ) (i j : Fin n), i ≠ j → ∀ s b δ : ℝ, 0 < δ →
      ∫ ξ in halfSpace (EuclideanSpace.single i 1 + s • EuclideanSpace.single j 1 : E n),
        𝓕 (chi (strip i j 2 s b δ)) ξ * star (𝓕 (chi (strip i j 0 s b δ)) ξ) = c * δ := by
  sorry

/-- **Fefferman's theorem**. -/
theorem not_isRestrictedMultiplier (hp : 1 < p) (hp' : p ≠ ∞) (hp2 : p ≠ 2) (hU : IsOpen U)
    {i j : Fin n} (hij : i ≠ j)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∃ x ∈ U,
      HasHalfSpaceBlowup K x (EuclideanSpace.single i 1 + s • EuclideanSpace.single j 1)) :
    ¬ IsRestrictedMultiplier p K U := by
  sorry

theorem IsMultiplier.isRestrictedMultiplier (h : IsMultiplier p (chi K)) (U : Set (E n)) :
    IsRestrictedMultiplier p K U := by
  sorry

/-- The blow-up at a boundary point where the boundary is of class `C¹` with inner normal `v`. -/
theorem hasHalfSpaceBlowup_of_defining {x v : E n} {ρ : E n → ℝ} (hρ : DifferentiableAt ℝ ρ x)
    (h0 : ρ x = 0) {c : ℝ} (hc : 0 < c) (hv : ∀ ξ, fderiv ℝ ρ x ξ = -c * ⟪ξ, v⟫)
    (hcont : ∀ᶠ y in 𝓝 x, ContinuousAt ρ y) (hK : ∀ᶠ y in 𝓝 x, y ∈ K ↔ ρ y ≤ 0) :
    HasHalfSpaceBlowup K x v := by
  sorry

/-- Every direction is the inner normal at some point of a `C¹` domain. -/
theorem IsC1Domain.exists_hasHalfSpaceBlowup (hK : IsC1Domain K) {v : E n} (hv : v ≠ 0) :
    ∃ x ∈ K, HasHalfSpaceBlowup K x v := by
  sorry

theorem isC1Domain_closedBall (x : E n) {r : ℝ} (hr : 0 < r) :
    IsC1Domain (Metric.closedBall x r) := by
  sorry

/-- Fefferman's theorem for `C¹` domains; the ball is a particular case. -/
theorem IsC1Domain.not_isMultiplier (hK : IsC1Domain K) (hn : 2 ≤ n) (hp : 1 < p) (hp' : p ≠ ∞)
    (hp2 : p ≠ 2) : ¬ IsMultiplier p (chi K) := by
  sorry

end StableSampling
