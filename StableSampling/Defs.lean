/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import AnalysisToolkit.Sequences.Separated

/-!
# Definitions, in the normalization of Mathlib

B. Matei, Y. Meyer and J. Ortega-Cerdà, *Stable sampling and Fourier multipliers*, Publ. Mat. **58**
(2014), 341–351.

The Fourier transform of Mathlib is `𝓕 f ξ = ∫ e^{-2πi ⟪x, ξ⟫} f x dx`, that of the paper is
`∫ e^{-i ⟪x, ξ⟫} f x dx`. A spectrum `K` of the paper is `(2π)⁻¹ • K` here, and the translates
`K + 2πk` are here `K + k`. The statements with the normalization of the paper are in
`StableSampling.Paper`.
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

variable {n : ℕ}

/-- The space `ℝⁿ`. -/
abbrev E (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The point `k ∈ ℤⁿ` of `ℝⁿ`. -/
def latticePt (k : Fin n → ℤ) : E n := WithLp.toLp 2 fun i ↦ (k i : ℝ)

/-- The lattice `ℤⁿ` in `ℝⁿ`. -/
def lattice (n : ℕ) : Set (E n) := range latticePt

/-- The Fourier transform of `f`, as a distribution, is supported by the closed set `K`: it
vanishes on the test functions with support disjoint from `K`. -/
def HasSpectrumIn (f : E n → ℂ) (K : Set (E n)) : Prop :=
  ∀ φ : 𝓢(E n, ℂ), HasCompactSupport φ → Disjoint (tsupport φ) K →
    ∫ x, f x * 𝓕 (φ : E n → ℂ) x = 0

/-- The space `E_K^p` (2.1): the functions of `L^p(ℝⁿ)` with spectrum in `K`. We take the continuous
representative, so that the values at points make sense (`exists_mem_PW_ae_eq`). -/
def PW (p : ℝ≥0∞) (K : Set (E n)) : Set (E n → ℂ) :=
  {f | Continuous f ∧ MemLp f p volume ∧ HasSpectrumIn f K}

/-- The `ℓ^p` norm of the values of `f` on `Λ`. -/
def sampleNorm (p : ℝ≥0∞) (Λ : Set (E n)) (f : E n → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun x : Λ ↦ f x) p Measure.count

/-- `Λ` is a set of stable sampling for `E_K^p` (Definition 2.2; the paper asks also that `Λ` is
uniformly separated, which holds for the lattice). -/
def IsSampling (p : ℝ≥0∞) (K Λ : Set (E n)) : Prop :=
  ∃ C : ℝ≥0, ∀ f ∈ PW p K, eLpNorm f p volume ≤ C * sampleNorm p Λ f

/-- `Λ` is a set of stable interpolation for `E_K^p` (Definition 2.3). -/
def IsInterpolating (p : ℝ≥0∞) (K Λ : Set (E n)) : Prop :=
  ∀ a : Λ → ℂ, MemLp a p Measure.count → ∃ f ∈ PW p K, ∀ x : Λ, f x = a x

/-- `Λ` is a complete interpolating sequence for `E_K^p` (Section 5). -/
def IsCompleteInterpolating (p : ℝ≥0∞) (K Λ : Set (E n)) : Prop :=
  ∀ a : Λ → ℂ, MemLp a p Measure.count → ∃! f, f ∈ PW p K ∧ ∀ x : Λ, f x = a x

/-- The restriction operator `S^p : E_K^p → ℓ^p(Λ)` is an isomorphism: it is bounded, bounded below
and onto. -/
def IsRestrictionIso (p : ℝ≥0∞) (K Λ : Set (E n)) : Prop :=
  (∃ C : ℝ≥0, ∀ f ∈ PW p K, sampleNorm p Λ f ≤ C * eLpNorm f p volume) ∧
    IsSampling p K Λ ∧ IsInterpolating p K Λ

/-- `K` is a fundamental domain for `ℤⁿ`: its translates are a partition of `ℝⁿ` up to sets of
measure zero. -/
def IsFundDomain (K : Set (E n)) : Prop :=
  (∀ᵐ x, ∃ k : Fin n → ℤ, x - latticePt k ∈ K) ∧
    ∀ k : Fin n → ℤ, k ≠ 0 → volume {x | x ∈ K ∧ x - latticePt k ∈ K} = 0

/-- Condition (b) of Definition 2.1: near each boundary point, `K` is the epigraph of a continuous
function `A` in the direction of a unit vector `ν`; `A` is a function on the hyperplane `νᗮ`. The
coordinate systems are rectangular, as the proof of Lemma 2.4 needs. -/
def IsLocalEpigraph (K : Set (E n)) : Prop :=
  ∀ x₀ ∈ frontier K, ∃ V ∈ 𝓝 x₀, ∃ ν : E n, ‖ν‖ = 1 ∧ ∃ A : (ℝ ∙ ν)ᗮ → ℝ, Continuous A ∧
    (∀ x ∈ V, x ∈ K ↔ A ((ℝ ∙ ν)ᗮ.orthogonalProjectionOnto x) ≤ ⟪ν, x⟫) ∧
    ∀ x ∈ V, x ∈ frontier K ↔ A ((ℝ ∙ ν)ᗮ.orthogonalProjectionOnto x) = ⟪ν, x⟫

/-- A regular compact set (Definition 2.1). -/
structure IsRegularCompact (K : Set (E n)) : Prop where
  isCompact : IsCompact K
  isConnected : IsConnected K
  isLocalEpigraph : IsLocalEpigraph K

/-- `m` is a multiplier of `𝓕L^p`: `‖m F‖ ≤ C ‖F‖`, where the norm of `F = 𝓕 f` is `‖f‖_p`. It is
enough to ask it for `f` in the Schwartz class (`IsMultiplier.exists_fourierMultiplierBound`). -/
def IsMultiplier (p : ℝ≥0∞) (m : E n → ℂ) : Prop :=
  ∃ C : ℝ≥0, ∀ f : 𝓢(E n, ℂ),
    eLpNorm (𝓕⁻ fun ξ ↦ m ξ * 𝓕 (f : E n → ℂ) ξ) p volume ≤ C * eLpNorm f p volume

/-- The indicator function of `K`. -/
def chi (K : Set (E n)) : E n → ℂ := K.indicator 1

/-- The multiplier inequality for `χ_K`, only for test functions with support in `U` that vanish
near the boundary of `K`. -/
def IsRestrictedMultiplier (p : ℝ≥0∞) (K U : Set (E n)) : Prop :=
  ∃ C : ℝ≥0, ∀ F : 𝓢(E n, ℂ), HasCompactSupport F → tsupport F ⊆ U →
    Disjoint (tsupport F) (frontier K) →
      eLpNorm (𝓕⁻ (K.indicator F)) p volume ≤ C * eLpNorm (𝓕⁻ (F : E n → ℂ)) p volume

/-- The dilations of `K` with centre `x` converge to the half-space `{ξ | 0 < ⟪ξ, v⟫}`, uniformly on
the compact sets that do not meet its boundary. -/
def HasHalfSpaceBlowup (K : Set (E n)) (x v : E n) : Prop :=
  ∀ C : Set (E n), IsCompact C →
    ((∀ ξ ∈ C, 0 < ⟪ξ, v⟫) → ∀ᶠ r : ℝ in atTop, ∀ ξ ∈ C, x + r⁻¹ • ξ ∈ interior K) ∧
    ((∀ ξ ∈ C, ⟪ξ, v⟫ < 0) → ∀ᶠ r : ℝ in atTop, ∀ ξ ∈ C, x + r⁻¹ • ξ ∉ closure K)

/-- A nonempty compact set with boundary of class `C¹`: near each boundary point it is
`{ρ ≤ 0}` with `ρ` of class `C¹` and `dρ ≠ 0`. -/
structure IsC1Domain (K : Set (E n)) : Prop where
  isCompact : IsCompact K
  nonempty : K.Nonempty
  exists_defining : ∀ x ∈ frontier K, ∃ ρ : E n → ℝ, ContDiffAt ℝ 1 ρ x ∧ fderiv ℝ ρ x ≠ 0 ∧
    ∀ᶠ y in 𝓝 x, y ∈ K ↔ ρ y ≤ 0

end StableSampling
