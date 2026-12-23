/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.Defs
public import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff

/-!
# Functions with compact spectrum

The reproducing formula `f = f ⋆ θ` and its consequences.
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

variable {n : ℕ} {p q : ℝ≥0∞} {K L U : Set (E n)}

theorem zero_mem_PW : (0 : E n → ℂ) ∈ PW p K := by
  sorry

theorem PW_add (hp : 1 ≤ p) {f g : E n → ℂ} (hf : f ∈ PW p K) (hg : g ∈ PW p K) :
    f + g ∈ PW p K := by
  sorry

theorem PW_sub (hp : 1 ≤ p) {f g : E n → ℂ} (hf : f ∈ PW p K) (hg : g ∈ PW p K) :
    f - g ∈ PW p K := by
  sorry

theorem PW_smul (c : ℂ) {f : E n → ℂ} (hf : f ∈ PW p K) : c • f ∈ PW p K := by
  sorry

/-- The spectral condition for Schwartz functions that do not have compact support. -/
theorem HasSpectrumIn.integral_eq_zero {f : E n → ℂ} (hp : 1 ≤ p) (hf : MemLp f p volume)
    (h : HasSpectrumIn f K) (φ : 𝓢(E n, ℂ)) (hφ : Disjoint (tsupport φ) K) :
    ∫ x, f x * 𝓕 (φ : E n → ℂ) x = 0 := by
  sorry

/-- A Schwartz function with Fourier transform equal to one near `K` and supported in `U`. -/
theorem exists_reproducing (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ θ : 𝓢(E n, ℂ), HasCompactSupport (𝓕 (θ : E n → ℂ)) ∧ tsupport (𝓕 (θ : E n → ℂ)) ⊆ U ∧
      ∀ᶠ ξ in 𝓝ˢ K, 𝓕 (θ : E n → ℂ) ξ = 1 := by
  sorry

/-- **Reproducing formula** `f = f ⋆ θ` (5.1). -/
theorem eq_integral_of_mem_PW (hp : 1 ≤ p) {f : E n → ℂ} (hf : f ∈ PW p K)
    (θ : 𝓢(E n, ℂ)) (hθ : ∀ᶠ ξ in 𝓝ˢ K, 𝓕 (θ : E n → ℂ) ξ = 1) (x : E n) :
    f x = ∫ y, f y * θ (x - y) := by
  sorry

/-- A function of `L^p` with compact spectrum has a representative in `E_K^p`. -/
theorem exists_mem_PW_ae_eq (hp : 1 ≤ p) (hK : IsCompact K) {f : E n → ℂ} (hf : MemLp f p volume)
    (h : HasSpectrumIn f K) : ∃ g ∈ PW p K, g =ᵐ[volume] f := by
  sorry

/-- The functions of `E_K^p` are bounded by their `L^p` norm. -/
theorem exists_norm_le_of_mem_PW (hp : 1 ≤ p) (hK : IsCompact K) :
    ∃ C : ℝ≥0, ∀ f ∈ PW p K, ∀ x, ‖f x‖ₑ ≤ C * eLpNorm f p volume := by
  sorry

/-- The functions of the unit ball of `E_K^p` are uniformly Lipschitz. -/
theorem exists_norm_sub_le_of_mem_PW (hp : 1 ≤ p) (hK : IsCompact K) :
    ∃ C : ℝ≥0, ∀ f ∈ PW p K, ∀ x y, ‖f x - f y‖ₑ ≤ C * ‖x - y‖ₑ * eLpNorm f p volume := by
  sorry

/-- `E_K^p ⊆ E_K^q` for `p ≤ q`. -/
theorem PW_mono_exponent (hp : 1 ≤ p) (hpq : p ≤ q) (hK : IsCompact K) :
    PW p K ⊆ PW q K := by
  sorry

theorem PW_mono_set (hKL : K ⊆ L) : PW p K ⊆ PW p L := by
  sorry

/-- The Fourier transform of a Schwartz function with spectrum in `K` is supported in `K`. -/
theorem tsupport_fourier_subset (hK : IsClosed K) (f : 𝓢(E n, ℂ)) (h : HasSpectrumIn f K) :
    tsupport (𝓕 (f : E n → ℂ)) ⊆ K := by
  sorry

/-- The convolution of `f` with a Schwartz function. -/
def conv (f : E n → ℂ) (θ : 𝓢(E n, ℂ)) (x : E n) : ℂ := ∫ y, f y * θ (x - y)

theorem eLpNorm_conv_le (hp : 1 ≤ p) {f : E n → ℂ} (hf : MemLp f p volume) (θ : 𝓢(E n, ℂ)) :
    eLpNorm (conv f θ) p volume ≤ eLpNorm θ 1 volume * eLpNorm f p volume := by
  sorry

/-- The convolution localizes the spectrum. -/
theorem conv_mem_PW (hp : 1 ≤ p) {f : E n → ℂ} (hf : MemLp f p volume)
    (h : HasSpectrumIn f L) (θ : 𝓢(E n, ℂ)) :
    conv f θ ∈ PW p (L ∩ tsupport (𝓕 (θ : E n → ℂ))) := by
  sorry

/-- The convolution multiplies the Fourier transform by `𝓕 θ`. -/
theorem conv_fourierInv {H : E n → ℂ} (hH : Integrable H) (θ : 𝓢(E n, ℂ)) :
    conv (𝓕⁻ H) θ = 𝓕⁻ (fun ξ ↦ H ξ * 𝓕 (θ : E n → ℂ) ξ) := by
  sorry

/-- Every function has its spectrum in the whole space. -/
theorem hasSpectrumIn_univ (f : E n → ℂ) : HasSpectrumIn f univ := by
  sorry

/-- A modulation translates the spectrum. -/
theorem HasSpectrumIn.modulate {f : E n → ℂ} (h : HasSpectrumIn f K) (v : E n) :
    HasSpectrumIn (fun x ↦ Real.fourierChar ⟪v, x⟫ * f x) ((v + ·) '' K) := by
  sorry

/-- A translation does not change the spectrum. -/
theorem HasSpectrumIn.translate {f : E n → ℂ} (h : HasSpectrumIn f K) (y : E n) :
    HasSpectrumIn (fun x ↦ f (x - y)) K := by
  sorry

/-- The spectrum of a product with a Schwartz function. -/
theorem HasSpectrumIn.mul_schwartz {f : E n → ℂ} (h : HasSpectrumIn f K) (g : 𝓢(E n, ℂ))
    (hg : HasCompactSupport (𝓕 (g : E n → ℂ))) :
    HasSpectrumIn (fun x ↦ f x * g x) (K + tsupport (𝓕 (g : E n → ℂ))) := by
  sorry

/-- The product of a function with compact spectrum and a Schwartz function is a Schwartz
function. -/
theorem exists_schwartz_eq_mul (hp : 1 ≤ p) (hK : IsCompact K) {f : E n → ℂ} (hf : f ∈ PW p K)
    (h : 𝓢(E n, ℂ)) : ∃ g : 𝓢(E n, ℂ), ∀ x, g x = f x * h x := by
  sorry

/-- `E_K^p` is closed in `L^p`. -/
theorem exists_mem_PW_of_tendsto (hp : 1 ≤ p) (hK : IsCompact K) {f : ℕ → E n → ℂ} {g : E n → ℂ}
    (hf : ∀ j, f j ∈ PW p K) (hg : MemLp g p volume)
    (h : Tendsto (fun j ↦ eLpNorm (f j - g) p volume) atTop (𝓝 0)) :
    ∃ g' ∈ PW p K, g' =ᵐ[volume] g := by
  sorry

/-- The inverse Fourier transform of a test function with support in `K` is in `E_K^p`. -/
theorem fourierInv_mem_PW (F : 𝓢(E n, ℂ)) (hF : tsupport F ⊆ K) (p : ℝ≥0∞) :
    𝓕⁻ (F : E n → ℂ) ∈ PW p K := by
  sorry

/-- The spectrum of the inverse Fourier transform of an integrable function. -/
theorem hasSpectrumIn_fourierInv {F : E n → ℂ} (hF : Integrable F) (h : ∀ᵐ ξ, ξ ∉ K → F ξ = 0) :
    HasSpectrumIn (𝓕⁻ F) K := by
  sorry

/-- A function of `E_K^p`, `p ≤ 2`, is the inverse Fourier transform of a function that vanishes
outside `K`. -/
theorem exists_eq_fourierInv_of_mem_PW (hp : 1 ≤ p) (hp2 : p ≤ 2) (hK : IsCompact K)
    {f : E n → ℂ} (hf : f ∈ PW p K) :
    ∃ F : E n → ℂ, MemLp F 2 volume ∧ Integrable F ∧ (∀ ξ ∉ K, F ξ = 0) ∧ f = 𝓕⁻ F := by
  sorry

end StableSampling
