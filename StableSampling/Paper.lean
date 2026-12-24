/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.Circle
public import StableSampling.Cube
public import StableSampling.Example
public import StableSampling.CompleteInterpolating
public import StableSampling.Normalization

/-!
# The results of the paper, in its normalization

The Fourier transform is `f̂ ξ = ∫ e^{-i⟪x, ξ⟫} f x dx`, the dual lattice of `ℤⁿ` is `2πℤⁿ`, and
`1 < p < ∞` is a real number. The numbers are those of the paper.
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

namespace Paper

variable {n : ℕ} {p : ℝ} {K : Set (E n)}

/-- The Fourier transform (2.2). -/
def ft (f : E n → ℂ) (ξ : E n) : ℂ := ∫ x, Complex.exp (-Complex.I * (⟪x, ξ⟫ : ℝ)) * f x

/-- The inverse of the Fourier transform (2.2). -/
def invFt (F : E n → ℂ) (x : E n) : ℂ :=
  ((2 * Real.pi) ^ n : ℝ)⁻¹ * ∫ ξ, Complex.exp (Complex.I * (⟪x, ξ⟫ : ℝ)) * F ξ

/-- The space `E_K^p` (2.1): the continuous functions of `L^p` whose Fourier transform, as a
distribution, vanishes on the test functions with support disjoint from `K`. -/
def EK (p : ℝ≥0∞) (K : Set (E n)) : Set (E n → ℂ) :=
  {f | Continuous f ∧ MemLp f p volume ∧
    ∀ φ : 𝓢(E n, ℂ), HasCompactSupport φ → Disjoint (tsupport φ) K → ∫ x, f x * ft φ x = 0}

/-- Stable sampling (Definition 2.2): `‖f‖_p^p ≤ C ∑ |f(γ)|^p`. The paper asks
also that `Γ` is uniformly separated: this holds for lattices, and it is proved for complete
interpolating sequences. -/
def IsStableSampling (p : ℝ) (K Γ : Set (E n)) : Prop :=
  ∃ C : ℝ≥0, ∀ f ∈ EK (ENNReal.ofReal p) K,
    ∫⁻ x, ‖f x‖ₑ ^ p ≤ C * ∑' γ : Γ, ‖f γ‖ₑ ^ p

/-- Stable interpolation (Definition 2.3). -/
def IsStableInterpolation (p : ℝ) (K Γ : Set (E n)) : Prop :=
  ∀ a : Γ → ℂ, Summable (fun γ ↦ ‖a γ‖ ^ p) →
    ∃ f ∈ EK (ENNReal.ofReal p) K, ∀ γ : Γ, f γ = a γ

/-- Complete interpolating sequences (Section 5). -/
def IsCompleteInterpolatingSeq (p : ℝ) (K Λ : Set (E n)) : Prop :=
  ∀ a : Λ → ℂ, Summable (fun l ↦ ‖a l‖ ^ p) →
    ∃! f, f ∈ EK (ENNReal.ofReal p) K ∧ ∀ l : Λ, f l = a l

/-- The translate `K + 2πk`. -/
def translate (K : Set (E n)) (k : Fin n → ℤ) : Set (E n) :=
  {x | x - (2 * Real.pi) • latticePt k ∈ K}

/-- `K` is a fundamental domain for `2πℤⁿ` (p. 346). -/
def IsFundamentalDomain (K : Set (E n)) : Prop :=
  volume (⋃ k, translate K k)ᶜ = 0 ∧ ∀ k, k ≠ 0 → volume (K ∩ translate K k) = 0

/-- `m` is a multiplier of `𝓕L^p`, (3.2). The definition is meant for measurable and locally bounded
`m`, as in all the statements below. -/
def IsMultiplierFL (p : ℝ) (m : E n → ℂ) : Prop :=
  ∃ C : ℝ≥0, ∀ f : 𝓢(E n, ℂ),
    eLpNorm (invFt fun ξ ↦ m ξ * ft f ξ) (ENNReal.ofReal p) volume ≤
      C * eLpNorm f (ENNReal.ofReal p) volume

/-- The operator `S^p : E_K^p → ℓ^p(Γ)`, `f ↦ (f(γ))`, is an isomorphism. -/
def IsIsomorphism (p : ℝ) (K Γ : Set (E n)) : Prop :=
  (∃ C : ℝ≥0, ∀ f ∈ EK (ENNReal.ofReal p) K,
    ∑' γ : Γ, ‖f γ‖ₑ ^ p ≤ C * ∫⁻ x, ‖f x‖ₑ ^ p) ∧
  IsStableSampling p K Γ ∧ IsStableInterpolation p K Γ

/-! ### The dictionary between the two normalizations -/

/-- `2π ≠ 0`. -/
private theorem two_pi_ne_zero' : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'

/-- `(2π)⁻¹ ≠ 0`. -/
private theorem inv_two_pi_ne_zero : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero two_pi_ne_zero'

/-- The Fourier transform of the paper is that of Mathlib at the frequency `ξ / 2π`. -/
private theorem ft_eq (f : E n → ℂ) (ξ : E n) : ft f ξ = 𝓕 f ((2 * Real.pi)⁻¹ • ξ) := by
  rw [ft, Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have : (-2 * Real.pi * ⟪x, (2 * Real.pi)⁻¹ • ξ⟫) = -⟪x, ξ⟫ := by
    rw [real_inner_smul_right]
    field_simp
  simp only [this, smul_eq_mul]
  push_cast
  ring_nf

/-- At the frequency `2πξ` the transform of the paper is that of Mathlib. -/
private theorem ft_smul (f : E n → ℂ) (ξ : E n) : ft f ((2 * Real.pi) • ξ) = 𝓕 f ξ := by
  rw [ft_eq, inv_smul_smul₀ two_pi_ne_zero']

/-- The inverse transform of the paper is that of Mathlib applied to `F (2π·)`. -/
private theorem invFt_eq (F : E n → ℂ) : invFt F = 𝓕⁻ fun ξ ↦ F ((2 * Real.pi) • ξ) := by
  funext x
  set G : E n → ℂ := fun ξ ↦ Complex.exp (Complex.I * (⟪x, ξ⟫ : ℝ)) * F ξ with hG
  have h : 𝓕⁻ (fun ξ ↦ F ((2 * Real.pi) • ξ)) x = ∫ ξ, G ((2 * Real.pi) • ξ) := by
    rw [Real.fourierInv_eq']
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    have : 2 * Real.pi * ⟪ξ, x⟫ = ⟪x, (2 * Real.pi) • ξ⟫ := by
      rw [real_inner_smul_right, real_inner_comm]
    simp only [this, smul_eq_mul, hG]
    rw [mul_comm Complex.I]
  rw [h, Measure.integral_comp_smul volume G, finrank_euclideanSpace_fin,
    abs_of_pos (by positivity), Complex.real_smul]
  rfl

/-- The transform of the paper of a test function is `(2π)ⁿ` times the Fourier transform of
its dilation by `2π`. -/
private theorem fourier_dilate_two_pi (ψ : 𝓢(E n, ℂ)) (x : E n) :
    ft ψ x = ((2 * Real.pi) ^ n : ℝ) *
      𝓕 (dilate (2 * Real.pi) two_pi_ne_zero' ψ : E n → ℂ) x := by
  have h := fourier_comp_inv_smul (ψ : E n → ℂ) (2 * Real.pi)⁻¹ x
  rw [inv_inv] at h
  rw [ft_eq, coe_dilate, h, abs_of_pos (by positivity), ← mul_assoc, ← Complex.ofReal_mul,
    ← mul_pow, mul_inv_cancel₀ two_pi_ne_zero', one_pow, Complex.ofReal_one, one_mul]

/-- `E_K^p` is the space of functions with spectrum in `(2π)⁻¹K`. -/
private theorem mem_EK_iff {q : ℝ≥0∞} {f : E n → ℂ} :
    f ∈ EK q K ↔ f ∈ PW q ((2 * Real.pi)⁻¹ • K) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h φ hφ hd ↦ ?_,
    fun h ψ hψ hd ↦ ?_⟩
  · set ψ := dilate (2 * Real.pi)⁻¹ inv_two_pi_ne_zero φ with hψ
    have hd' : Disjoint (tsupport ψ) K := by
      rw [hψ, tsupport_dilate, inv_inv]
      refine disjoint_left.2 fun x hx hxK ↦ ?_
      obtain ⟨y, hy, rfl⟩ := mem_smul_set.1 hx
      exact disjoint_left.1 hd hy ((mem_inv_smul_set_iff₀ two_pi_ne_zero' _ _).2 hxK)
    have h0 := h ψ (hasCompactSupport_dilate _ hφ) hd'
    have h1 : ∀ x, ft ψ x = ((2 * Real.pi) ^ n : ℝ) * 𝓕 (φ : E n → ℂ) x := by
      intro x
      rw [ft_eq, hψ, coe_dilate, fourier_comp_inv_smul,
        abs_of_pos (by positivity), smul_inv_smul₀ two_pi_ne_zero']
    simp_rw [h1, mul_left_comm (f _)] at h0
    rw [integral_const_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left (by simp [Real.pi_ne_zero])
  · have hd' : Disjoint (tsupport (dilate (2 * Real.pi) two_pi_ne_zero' ψ))
        ((2 * Real.pi)⁻¹ • K) := by
      rw [tsupport_dilate]
      refine disjoint_left.2 fun x hx hxK ↦ ?_
      rw [mem_inv_smul_set_iff₀ two_pi_ne_zero'] at hx hxK
      exact disjoint_left.1 hd hx hxK
    have h0 := h _ (hasCompactSupport_dilate _ hψ) hd'
    simp_rw [fourier_dilate_two_pi, mul_left_comm (f _)]
    rw [integral_const_mul, h0, mul_zero]

/-- Stable sampling for `K` is sampling for `(2π)⁻¹K`. -/
private theorem isStableSampling_iff (hp : 0 < p) {Γ : Set (E n)} :
    IsStableSampling p K Γ ↔ IsSampling (ENNReal.ofReal p) ((2 * Real.pi)⁻¹ • K) Γ := by
  rw [IsSampling, exists_le_mul_iff_rpow hp]
  refine exists_congr fun C ↦ forall_congr' fun f ↦ ?_
  rw [mem_EK_iff]
  refine imp_congr_right fun hf ↦ ?_
  rw [lintegral_rpow_eq hf.1.aestronglyMeasurable hp, tsum_rpow_eq_sampleNorm hf.1 hp]

/-- The restriction to `Γ` is bounded on `E_K^p` if and only if the sample norm is bounded by the
`L^p` norm. -/
private theorem restriction_bounded_iff (hp : 0 < p) {Γ : Set (E n)} :
    (∃ C : ℝ≥0, ∀ f ∈ EK (ENNReal.ofReal p) K,
      ∑' γ : Γ, ‖f γ‖ₑ ^ p ≤ C * ∫⁻ x, ‖f x‖ₑ ^ p) ↔
    ∃ C : ℝ≥0, ∀ f ∈ PW (ENNReal.ofReal p) ((2 * Real.pi)⁻¹ • K),
      sampleNorm (ENNReal.ofReal p) Γ f ≤ C * eLpNorm f (ENNReal.ofReal p) volume := by
  refine Iff.symm ((exists_le_mul_iff_rpow (s := PW (ENNReal.ofReal p) ((2 * Real.pi)⁻¹ • K))
    (u := sampleNorm (ENNReal.ofReal p) Γ) (v := fun f ↦ eLpNorm f (ENNReal.ofReal p) volume)
    hp).trans (exists_congr fun C ↦ forall_congr' fun f ↦ ?_))
  rw [mem_EK_iff]
  refine imp_congr_right fun hf ↦ ?_
  rw [lintegral_rpow_eq hf.1.aestronglyMeasurable hp, tsum_rpow_eq_sampleNorm hf.1 hp]

/-- Stable interpolation for `K` is interpolation for `(2π)⁻¹K`. -/
private theorem isStableInterpolation_iff (hp : 0 < p) {Γ : Set (E n)} :
    IsStableInterpolation p K Γ ↔
      IsInterpolating (ENNReal.ofReal p) ((2 * Real.pi)⁻¹ • K) Γ := by
  refine forall_congr' fun a ↦ ?_
  rw [memLp_count_iff_summable hp]
  simp only [mem_EK_iff]

/-- The complete interpolating sequences for `K` are those for `(2π)⁻¹K` in the normalization of
Mathlib. -/
private theorem isCompleteInterpolatingSeq_iff (hp : 0 < p) {Γ : Set (E n)} :
    IsCompleteInterpolatingSeq p K Γ ↔
      IsCompleteInterpolating (ENNReal.ofReal p) ((2 * Real.pi)⁻¹ • K) Γ := by
  refine forall_congr' fun a ↦ ?_
  rw [memLp_count_iff_summable hp]
  simp only [mem_EK_iff]

/-- The restriction to `Γ` is an isomorphism for `K` if and only if it is one for `(2π)⁻¹K`. -/
private theorem isIsomorphism_iff (hp : 0 < p) {Γ : Set (E n)} :
    IsIsomorphism p K Γ ↔
      IsRestrictionIso (ENNReal.ofReal p) ((2 * Real.pi)⁻¹ • K) Γ :=
  and_congr (restriction_bounded_iff hp)
    (and_congr (isStableSampling_iff hp) (isStableInterpolation_iff hp))

/-- `x` belongs to `K + 2πk` if and only if `x / 2π` belongs to `(2π)⁻¹K + k`. -/
private theorem sub_latticePt_mem_iff (x : E n) (k : Fin n → ℤ) :
    (2 * Real.pi)⁻¹ • x - latticePt k ∈ (2 * Real.pi)⁻¹ • K ↔ x ∈ translate K k := by
  rw [mem_inv_smul_set_iff₀ two_pi_ne_zero', smul_sub, smul_inv_smul₀ two_pi_ne_zero']
  rfl

/-- Membership is preserved by the dilation by `(2π)⁻¹`. -/
private theorem inv_two_pi_smul_mem_iff (x : E n) :
    (2 * Real.pi)⁻¹ • x ∈ (2 * Real.pi)⁻¹ • K ↔ x ∈ K :=
  smul_mem_smul_set_iff₀ inv_two_pi_ne_zero _ _

/-- `K` and `K + 2πk` overlap in a null set if and only if `(2π)⁻¹K` and its translate by `k` do. -/
private theorem volume_inter_translate_eq_zero_iff (k : Fin n → ℤ) :
    volume (K ∩ translate K k) = 0 ↔
      volume {x | x ∈ (2 * Real.pi)⁻¹ • K ∧ x - latticePt k ∈ (2 * Real.pi)⁻¹ • K} = 0 := by
  have h : K ∩ translate K k = (2 * Real.pi) •
      {x | x ∈ (2 * Real.pi)⁻¹ • K ∧ x - latticePt k ∈ (2 * Real.pi)⁻¹ • K} := by
    refine Set.ext fun x ↦ ?_
    rw [mem_smul_set_iff_inv_smul_mem₀ two_pi_ne_zero']
    change x ∈ K ∧ x ∈ translate K k ↔ (2 * Real.pi)⁻¹ • x ∈ (2 * Real.pi)⁻¹ • K ∧
      (2 * Real.pi)⁻¹ • x - latticePt k ∈ (2 * Real.pi)⁻¹ • K
    rw [inv_two_pi_smul_mem_iff, sub_latticePt_mem_iff]
  rw [h, volume_smul_eq_zero_iff two_pi_ne_zero']

/-- `K` is a fundamental domain for `2πℤⁿ` if and only if `(2π)⁻¹K` is one for `ℤⁿ`. -/
private theorem isFundamentalDomain_iff :
    IsFundamentalDomain K ↔ IsFundDomain ((2 * Real.pi)⁻¹ • K) := by
  refine and_congr ?_ (forall₂_congr fun k _ ↦ volume_inter_translate_eq_zero_iff k)
  have h : (⋃ k, translate K k)ᶜ = (2 * Real.pi) •
      {x : E n | ¬ ∃ k, x - latticePt k ∈ (2 * Real.pi)⁻¹ • K} := by
    refine Set.ext fun x ↦ ?_
    rw [mem_smul_set_iff_inv_smul_mem₀ two_pi_ne_zero']
    change x ∉ ⋃ k, translate K k ↔
      ¬ ∃ k, (2 * Real.pi)⁻¹ • x - latticePt k ∈ (2 * Real.pi)⁻¹ • K
    simp only [mem_iUnion, sub_latticePt_mem_iff]
  rw [h, volume_smul_eq_zero_iff two_pi_ne_zero', ae_iff]

/-- `m` is a multiplier in the normalization of the paper if and only if `m (2π·)` is one in that of
Mathlib. -/
private theorem isMultiplierFL_iff {m : E n → ℂ} :
    IsMultiplierFL p m ↔
      StableSampling.IsMultiplier (ENNReal.ofReal p) fun ξ ↦ m ((2 * Real.pi) • ξ) := by
  have h : ∀ f : E n → ℂ, invFt (fun ξ ↦ m ξ * ft f ξ) =
      𝓕⁻ fun ξ ↦ m ((2 * Real.pi) • ξ) * 𝓕 f ξ := fun f ↦ by
    simp only [invFt_eq, ft_smul]
  simp only [IsMultiplierFL, StableSampling.IsMultiplier, h]

/-- The dilation by `2π` of the indicator of `K` is the indicator of `(2π)⁻¹K`. -/
private theorem indicator_two_pi_smul :
    (fun ξ : E n ↦ K.indicator (1 : E n → ℂ) ((2 * Real.pi) • ξ)) =
      chi ((2 * Real.pi)⁻¹ • K) := by
  funext ξ
  have : ξ ∈ (2 * Real.pi)⁻¹ • K ↔ (2 * Real.pi) • ξ ∈ K :=
    mem_inv_smul_set_iff₀ two_pi_ne_zero' _ _
  by_cases h : (2 * Real.pi) • ξ ∈ K
  · rw [chi, indicator_of_mem h, indicator_of_mem (this.2 h), Pi.one_apply, Pi.one_apply]
  · rw [chi, indicator_of_notMem h, indicator_of_notMem (mt this.1 h)]

/-- The indicator of `K` is a multiplier if and only if that of `(2π)⁻¹K` is. -/
private theorem isMultiplierFL_indicator_iff :
    IsMultiplierFL p (K.indicator 1) ↔
      StableSampling.IsMultiplier (ENNReal.ofReal p) (chi ((2 * Real.pi)⁻¹ • K)) := by
  rw [isMultiplierFL_iff, indicator_two_pi_smul]

/-- The exponent `p > 1`, as an extended number. -/
private theorem one_lt_ofReal (hp : 1 < p) : 1 < ENNReal.ofReal p :=
  ENNReal.one_lt_ofReal.2 hp

/-- The exponent `p > 1` is at least one, as an extended number. -/
private theorem one_le_ofReal (hp : 1 < p) : 1 ≤ ENNReal.ofReal p := (one_lt_ofReal hp).le

/-- The exponent `p ≠ 2`, as an extended number. -/
private theorem ofReal_ne_two (hp : 1 < p) (hp2 : p ≠ 2) : ENNReal.ofReal p ≠ 2 := by
  intro h
  have := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (zero_le_one.trans hp.le), ENNReal.toReal_ofNat] at this
  exact hp2 this

/-- The change of variables `ξ ↦ 2πξ` in an integral against a character of the lattice. -/
private theorem integral_exp_latticePt (k : Fin n → ℤ) (g : E n → ℂ) :
    ∫ ξ, Complex.exp (Complex.I * (⟪latticePt k, ξ⟫ : ℝ)) * g ξ =
      ((2 * Real.pi) ^ n : ℝ) *
        ∫ ξ, (Real.fourierChar ⟪latticePt k, ξ⟫ : ℂ) * g ((2 * Real.pi) • ξ) := by
  set G : E n → ℂ := fun ξ ↦ Complex.exp (Complex.I * (⟪latticePt k, ξ⟫ : ℝ)) * g ξ with hG
  have h : ∫ ξ, (Real.fourierChar ⟪latticePt k, ξ⟫ : ℂ) * g ((2 * Real.pi) • ξ) =
      ∫ ξ, G ((2 * Real.pi) • ξ) := by
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp only [hG, Real.fourierChar_apply, real_inner_smul_right]
    rw [mul_comm Complex.I]
  rw [h, Measure.integral_comp_smul volume G, finrank_euclideanSpace_fin,
    abs_of_pos (by positivity), Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (pow_ne_zero _ two_pi_ne_zero'), Complex.ofReal_one, one_mul]

/-- A Riemann integrable set stays so after the dilation by `(2π)⁻¹`. -/
private theorem volume_frontier_inv_two_pi_smul (hb : volume (frontier K) = 0) :
    volume (frontier ((2 * Real.pi)⁻¹ • K)) = 0 := by
  rwa [TauCeti.frontier_smul₀ inv_two_pi_ne_zero, volume_smul_eq_zero_iff inv_two_pi_ne_zero]

/-! ### Dilations of the sampling properties -/

/-- The sample norm on a dilated set is that of the dilated function on the set. -/
private theorem sampleNorm_smul (hp : 0 < p) {a : ℝ} (ha : a ≠ 0) {Λ : Set (E n)}
    {f : E n → ℂ} (hf : Continuous f) :
    sampleNorm (ENNReal.ofReal p) (a • Λ) f =
      sampleNorm (ENNReal.ofReal p) Λ fun x ↦ f (a • x) := by
  refine ENNReal.rpow_left_injective hp.ne' ?_
  simp only
  rw [← tsum_rpow_eq_sampleNorm hf hp,
    ← tsum_rpow_eq_sampleNorm (f := fun x ↦ f (a • x)) (hf.comp (continuous_const_smul a)) hp]
  exact tsum_image (fun x ↦ ‖f x‖ₑ ^ p) (smul_right_injective (E n) ha).injOn

/-- Interpolation is preserved when the spectrum and the set are dilated by inverse factors. -/
private theorem isInterpolating_smul (hp : 0 < p) {a : ℝ} (ha : a ≠ 0) {L Λ : Set (E n)}
    (h : IsInterpolating (ENNReal.ofReal p) L Λ) :
    IsInterpolating (ENNReal.ofReal p) (a⁻¹ • L) (a • Λ) := by
  intro b hb
  rw [memLp_count_iff_summable hp] at hb
  let e : Λ ≃ (a • Λ : Set (E n)) :=
    Equiv.Set.image (a • ·) Λ (smul_right_injective (E n) ha)
  have hb' : MemLp (fun l ↦ b (e l)) (ENNReal.ofReal p) Measure.count :=
    (memLp_count_iff_summable hp).2 (e.summable_iff.2 hb)
  obtain ⟨g, hg, hgb⟩ := h _ hb'
  refine ⟨fun x ↦ g (a⁻¹ • x), comp_smul_mem_PW hg (inv_ne_zero ha), fun γ ↦ ?_⟩
  obtain ⟨l, rfl⟩ := e.surjective γ
  have : (e l : E n) = a • (l : E n) := rfl
  simp only [this, inv_smul_smul₀ ha]
  exact hgb l

/-- The isomorphism property is preserved when the spectrum and the set are dilated by inverse
factors. -/
private theorem isRestrictionIso_smul (hp : 0 < p) {a : ℝ} (ha : a ≠ 0) {L Λ : Set (E n)}
    (h : IsRestrictionIso (ENNReal.ofReal p) L Λ) :
    IsRestrictionIso (ENNReal.ofReal p) (a⁻¹ • L) (a • Λ) := by
  obtain ⟨⟨C, hC⟩, ⟨D, hD⟩, hI⟩ := h
  obtain ⟨A, hA⟩ := exists_eLpNorm_comp_smul_le (n := n) (q := ENNReal.ofReal p)
    ENNReal.ofReal_ne_top ha
  obtain ⟨B, hB⟩ := exists_eLpNorm_comp_smul_le (n := n) (q := ENNReal.ofReal p)
    ENNReal.ofReal_ne_top (inv_ne_zero ha)
  have hmem : ∀ f ∈ PW (ENNReal.ofReal p) (a⁻¹ • L),
      (fun x ↦ f (a • x)) ∈ PW (ENNReal.ofReal p) L := fun f hf ↦ by
    simpa only [smul_inv_smul₀ ha] using comp_smul_mem_PW hf ha
  refine ⟨⟨C * A, fun f hf ↦ ?_⟩, ⟨B * D, fun f hf ↦ ?_⟩, isInterpolating_smul hp ha hI⟩
  · rw [sampleNorm_smul hp ha hf.1, ENNReal.coe_mul, mul_assoc]
    exact (hC _ (hmem f hf)).trans (mul_le_mul_right (hA f hf.1) _)
  · rw [sampleNorm_smul hp ha hf.1, ENNReal.coe_mul, mul_assoc]
    have h1 := hB (fun x ↦ f (a • x)) (hmem f hf).1
    simp only [smul_inv_smul₀ ha] at h1
    exact h1.trans (mul_le_mul_right (hD _ (hmem f hf)) _)

/-- The dilation by `(2π)⁻¹` of the cube `[-ω, ω]ⁿ` is the unit cube dilated by `ω / π`. -/
private theorem inv_two_pi_smul_box {ω : ℝ} (hω : 0 < ω) :
    (2 * Real.pi)⁻¹ • {ξ : E n | ∀ i, |ξ i| ≤ ω} = (Real.pi / ω)⁻¹ • cube n := by
  have ha : (Real.pi / ω)⁻¹ ≠ 0 := by positivity
  ext x
  rw [mem_inv_smul_set_iff₀ two_pi_ne_zero', mem_smul_set_iff_inv_smul_mem₀ ha, inv_inv]
  refine forall_congr' fun i ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos Real.two_pi_pos,
    abs_of_pos (div_pos Real.pi_pos hω)]
  rw [div_mul_eq_mul_div, div_le_iff₀ hω]
  constructor <;> intro h <;> linarith

/-- In dimension one the cube is described by its only coordinate. -/
private theorem box_one (ω : ℝ) :
    {ξ : E 1 | |ξ 0| ≤ ω} = {ξ : E 1 | ∀ i, |ξ i| ≤ ω} := by
  ext x
  exact ⟨fun h i ↦ by rwa [Subsingleton.elim i 0], fun h ↦ h 0⟩

/-! ### The results -/

/-- **Lemma 2.1**, for a uniformly separated sequence and `1 ≤ p < ∞`. -/
theorem lemma_2_1 (hp : 1 ≤ p) (hK : IsCompact K) {Γ : Set (E n)} (hΓ : IsSeparatedFor dist Γ) :
    ∃ C : ℝ≥0, ∀ f ∈ EK (ENNReal.ofReal p) K,
      ∑' γ : Γ, ‖f γ‖ₑ ^ p ≤ C * ∫⁻ x, ‖f x‖ₑ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [restriction_bounded_iff hp0]
  exact exists_sampleNorm_le (ENNReal.one_le_ofReal.2 hp) (hK.smul _) hΓ

/-- **Lemma 2.1** for `p = ∞`. -/
theorem lemma_2_1_top {f : E n → ℂ} (hf : f ∈ EK ∞ K) (x : E n) :
    ‖f x‖ₑ ≤ eLpNorm f ∞ volume := by
  have h : ∀ᵐ y, ‖f y‖ₑ ≤ eLpNorm f ∞ volume := by
    rw [eLpNorm_exponent_top hf.1.aestronglyMeasurable]
    exact eNorm_ae_le_eLpNormEssSup f volume
  exact (isClosed_le hf.1.eNorm continuous_const).closure_subset_iff.2 Subset.rfl
    (Measure.dense_of_ae h x)

/-- **Lemma 2.2 (Poisson formula)**: the distribution `G = ∑ F(· - 2πk)` has the Fourier
coefficients `(2π)⁻ⁿ F̂(k)`. Here `F̂(k) = F(e_k)`, where `e_k` is a test function equal to
`e^{-i⟪k, ·⟫}` near the support of `F`. Both series converge. -/
theorem lemma_2_2 (F : 𝓢(E n, ℂ) →L[ℂ] ℂ) (hK : IsCompact K)
    (hF : ∀ φ : 𝓢(E n, ℂ), Disjoint (tsupport φ) K → F φ = 0)
    (e : (Fin n → ℤ) → 𝓢(E n, ℂ))
    (he : ∀ k, ∀ᶠ ξ in 𝓝ˢ K, e k ξ = Complex.exp (-Complex.I * (⟪latticePt k, ξ⟫ : ℝ)))
    (φ : 𝓢(E n, ℂ)) (τ : (Fin n → ℤ) → 𝓢(E n, ℂ))
    (hτ : ∀ k ξ, τ k ξ = φ (ξ + (2 * Real.pi) • latticePt k)) :
    Summable (fun k ↦ F (τ k)) ∧
      Summable (fun k ↦ (((2 * Real.pi) ^ n : ℝ)⁻¹ * F (e k)) *
        ∫ ξ, Complex.exp (Complex.I * (⟪latticePt k, ξ⟫ : ℝ)) * φ ξ) ∧
      ∑' k, F (τ k) = ∑' k, (((2 * Real.pi) ^ n : ℝ)⁻¹ * F (e k)) *
        ∫ ξ, Complex.exp (Complex.I * (⟪latticePt k, ξ⟫ : ℝ)) * φ ξ := by
  set T : 𝓢(E n, ℂ) →L[ℂ] ℂ := F.comp (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := E n)
      (Units.mk0 (2 * Real.pi)⁻¹ inv_two_pi_ne_zero)))
  have hTa : ∀ ψ, T ψ = F (dilate (2 * Real.pi)⁻¹ inv_two_pi_ne_zero ψ) := fun _ ↦ rfl
  have hcancel : ∀ ψ : 𝓢(E n, ℂ), dilate (2 * Real.pi)⁻¹ inv_two_pi_ne_zero
      (dilate (2 * Real.pi) two_pi_ne_zero' ψ) = ψ := fun ψ ↦ by
    ext x
    rw [dilate_apply, dilate_apply, smul_inv_smul₀ two_pi_ne_zero']
  have hsupp : ∀ ψ : 𝓢(E n, ℂ), Disjoint (tsupport ψ) ((2 * Real.pi)⁻¹ • K) → T ψ = 0 := by
    intro ψ hψ
    rw [hTa]
    refine hF _ ?_
    rw [tsupport_dilate, inv_inv]
    refine disjoint_left.2 fun x hx hxK ↦ ?_
    obtain ⟨y, hy, rfl⟩ := mem_smul_set.1 hx
    exact disjoint_left.1 hψ hy ((mem_inv_smul_set_iff₀ two_pi_ne_zero' _ _).2 hxK)
  have he' : ∀ k, ∀ᶠ ξ in 𝓝ˢ ((2 * Real.pi)⁻¹ • K),
      dilate (2 * Real.pi) two_pi_ne_zero' (e k) ξ = Real.fourierChar (-⟪latticePt k, ξ⟫) := by
    intro k
    have ht : Tendsto (fun x : E n ↦ (2 * Real.pi) • x) (𝓝ˢ ((2 * Real.pi)⁻¹ • K)) (𝓝ˢ K) :=
      (continuous_const_smul _).tendsto_nhdsSet fun x hx ↦
        (mem_inv_smul_set_iff₀ two_pi_ne_zero' _ _).1 hx
    filter_upwards [ht.eventually (he k)] with ξ hξ
    rw [dilate_apply, hξ, Real.fourierChar_apply, real_inner_smul_right]
    congr 1
    push_cast
    ring
  have h := poisson_distribution T (hK.smul _) hsupp
    (fun k ↦ dilate (2 * Real.pi) two_pi_ne_zero' (e k)) he'
    (dilate (2 * Real.pi) two_pi_ne_zero' φ)
    (fun k ↦ dilate (2 * Real.pi) two_pi_ne_zero' (τ k)) (fun k ξ ↦ by
      rw [dilate_apply, dilate_apply, hτ, smul_add])
  simp only [hTa, hcancel, dilate_apply] at h
  have ht (k : Fin n → ℤ) : F (e k) *
      ∫ ξ, (Real.fourierChar ⟪latticePt k, ξ⟫ : ℂ) * φ ((2 * Real.pi) • ξ) =
        (((2 * Real.pi) ^ n : ℝ)⁻¹ * F (e k)) *
          ∫ ξ, Complex.exp (Complex.I * (⟪latticePt k, ξ⟫ : ℝ)) * φ ξ := by
    rw [integral_exp_latticePt]
    have : (((2 * Real.pi) ^ n : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero n two_pi_ne_zero'
    rw [Complex.ofReal_inv]
    field_simp
  exact ⟨h.1, (summable_congr ht).1 h.2.1, h.2.2.trans (tsum_congr ht)⟩

/-- **Lemma 2.3**: if `F = ∑ c(k) e^{i⟪k, ·⟫}` with `c ∈ ℓ^p`, then `φ F` is the Fourier transform
of a function `u` with `‖u‖_p ≤ C ‖c‖_p`. The series converges as a distribution. -/
theorem lemma_2_3 (hp : 1 ≤ p) (φ : 𝓢(E n, ℂ)) :
    ∃ C : ℝ≥0, ∀ c : (Fin n → ℤ) → ℂ, Summable (fun k ↦ ‖c k‖ ^ p) →
      ∃ u : E n → ℂ, MemLp u (ENNReal.ofReal p) volume ∧
        ∫⁻ x, ‖u x‖ₑ ^ p ≤ C * ∑' k, ‖c k‖ₑ ^ p ∧
        ∀ ψ : 𝓢(E n, ℂ),
          Summable (fun k ↦
            c k * ∫ ξ, Complex.exp (Complex.I * (⟪latticePt k, ξ⟫ : ℝ)) * (φ ξ * ψ ξ)) ∧
          ∫ x, u x * ft ψ x =
            ∑' k, c k * ∫ ξ, Complex.exp (Complex.I * (⟪latticePt k, ξ⟫ : ℝ)) * (φ ξ * ψ ξ) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  set θ : 𝓢(E n, ℂ) := 𝓕⁻ (dilate (2 * Real.pi) two_pi_ne_zero' φ) with hθ
  have hFθ : 𝓕 (θ : E n → ℂ) = fun ξ ↦ φ ((2 * Real.pi) • ξ) := by
    rw [hθ, ← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq, coe_dilate]
  obtain ⟨C, hC⟩ := exists_eLpNorm_synth_le hp1 θ
  refine ⟨C ^ p, fun c hc ↦ ?_⟩
  set c' : (Fin n → ℤ) → ℂ := fun k ↦ c (-k) with hc'
  have hsum : Summable fun k ↦ ‖c' k‖ ^ p := (Equiv.neg (Fin n → ℤ)).summable_iff.2 hc
  have hmem : MemLp c' (ENNReal.ofReal p) Measure.count := (memLp_count_iff_summable hp0).2 hsum
  have hle := hC c' hmem
  have hu : MemLp (synth θ c') (ENNReal.ofReal p) volume :=
    (memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.2 hp0).ne').2
      (hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hmem.eLpNorm_lt_top))
  refine ⟨synth θ c', hu, ?_, fun ψ ↦ ⟨?_, ?_⟩⟩
  · have h1 : ∫⁻ k, ‖c' k‖ₑ ^ p ∂Measure.count = ∑' k, ‖c k‖ₑ ^ p := by
      rw [lintegral_count]
      exact (Equiv.neg (Fin n → ℤ)).tsum_eq fun k ↦ ‖c k‖ₑ ^ p
    rw [← h1, lintegral_rpow_eq hu.aestronglyMeasurable hp0,
      lintegral_rpow_eq hmem.aestronglyMeasurable hp0,
      ENNReal.coe_rpow_of_nonneg _ hp0.le, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    exact ENNReal.rpow_le_rpow hle hp0.le
  · set ψ' : 𝓢(E n, ℂ) :=
      dilate (2 * Real.pi) two_pi_ne_zero' (SchwartzMap.smulLeftCLM ℂ φ ψ) with hψ'
    have h := (summable_mul_fourier_latticePt hp1 hmem ψ').mul_left (((2 * Real.pi) ^ n : ℝ) : ℂ)
    rw [← (Equiv.neg (Fin n → ℤ)).summable_iff] at h
    refine (summable_congr fun k ↦ ?_).1 h
    have h1 : 𝓕 (ψ' : E n → ℂ) (latticePt (-k)) = ∫ ξ, (Real.fourierChar ⟪latticePt k, ξ⟫ : ℂ) *
        (φ ((2 * Real.pi) • ξ) * ψ ((2 * Real.pi) • ξ)) := by
      rw [Real.fourier_eq]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp only [latticePt_neg, inner_neg_right, neg_neg, Circle.smul_def, smul_eq_mul, hψ',
        dilate_apply, SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth,
        real_inner_comm ξ]
    simp only [Function.comp_apply, Equiv.neg_apply, hc', neg_neg]
    rw [h1, integral_exp_latticePt]
    ring
  · simp_rw [fourier_dilate_two_pi ψ, mul_left_comm (synth θ c' _)]
    rw [integral_const_mul, integral_synth_mul_fourier hp1 θ hmem, ← tsum_mul_left]
    rw [← (Equiv.neg (Fin n → ℤ)).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [integral_exp_latticePt]
    simp only [Equiv.neg_apply, hc', neg_neg, latticePt_neg, inner_neg_left, hFθ, dilate_apply]
    ring

/-- **Lemma 2.4**: `𝓢 ∩ E_K^p` is dense in `E_K^p` if `K` is regular. -/
theorem lemma_2_4 (hp : 1 < p) (hK : IsRegularCompact K) {f : E n → ℂ}
    (hf : f ∈ EK (ENNReal.ofReal p) K) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ g : 𝓢(E n, ℂ), (g : E n → ℂ) ∈ EK (ENNReal.ofReal p) K ∧
      eLpNorm (f - (g : E n → ℂ)) (ENNReal.ofReal p) volume ≤ ε := by
  have hK' := isRegularCompact_smul (inv_pos.2 Real.two_pi_pos) hK
  obtain ⟨F, -, hFK, hF⟩ := exists_schwartz_near (one_le_ofReal hp) ENNReal.ofReal_ne_top
    hK'.isCompact hK'.isLocalEpigraph (mem_EK_iff.1 hf) hε
  refine ⟨𝓕⁻ F, mem_EK_iff.2 ?_, ?_⟩
  · rw [SchwartzMap.fourierInv_coe]
    exact fourierInv_mem_PW F (hFK.trans interior_subset)
      (ENNReal.ofReal_pos.2 (zero_lt_one.trans hp)).ne'
  · rwa [SchwartzMap.fourierInv_coe]

/-- The remark after Lemma 2.4: for the unit circle and `p > 4` the space is not zero, but it has no
Schwartz function except zero. -/
theorem lemma_2_4_circle (hp : 4 < p) :
    (∃ f ∈ EK (ENNReal.ofReal p) (Metric.sphere (0 : E 2) 1), f ≠ 0) ∧
      ∀ g : 𝓢(E 2, ℂ), (g : E 2 → ℂ) ∈ EK (ENNReal.ofReal p) (Metric.sphere (0 : E 2) 1) →
        g = 0 := by
  have hp4 : 4 < ENNReal.ofReal p := by
    rwa [← ENNReal.ofReal_ofNat, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
  refine ⟨⟨fun x ↦ circleWave ((2 * Real.pi)⁻¹ • x),
    mem_EK_iff.2 (comp_smul_mem_PW (circleWave_mem_PW hp4) inv_two_pi_ne_zero), fun h ↦ ?_⟩,
    fun g hg ↦ ?_⟩
  · refine circleWave_ne_zero (funext fun y ↦ ?_)
    have := congrFun h ((2 * Real.pi) • y)
    simpa only [inv_smul_smul₀ two_pi_ne_zero', Pi.zero_apply] using this
  · refine schwartz_eq_zero_of_mem_PW ((isCompact_sphere _ _).smul _).isClosed ?_ g
      (mem_EK_iff.1 hg)
    rw [volume_smul_eq_zero_iff inv_two_pi_ne_zero]
    exact Measure.addHaar_sphere volume _ _

/-- **Lemma 2.5 (a)**. A set is Riemann integrable if its boundary has measure zero. -/
theorem lemma_2_5_a (hp : 1 < p) (hK : IsCompact K) (hb : volume (frontier K) = 0)
    (h : IsStableSampling p K (lattice n)) {k : Fin n → ℤ} (hk : k ≠ 0) :
    volume (K ∩ translate K k) = 0 := by
  rw [volume_inter_translate_eq_zero_iff]
  refine volume_inter_eq_zero_of_isSampling (one_le_ofReal hp) (hK.smul _)
    (volume_frontier_inv_two_pi_smul hb) ((isStableSampling_iff (zero_lt_one.trans hp)).1 h) hk

/-- **Lemma 2.5 (b)**. -/
theorem lemma_2_5_b (hp : 1 < p) (hK : IsCompact K)
    (h : Pairwise fun k l ↦ Disjoint (translate K k) (translate K l)) :
    IsStableSampling p K (lattice n) := by
  rw [isStableSampling_iff (zero_lt_one.trans hp)]
  refine isSampling_of_disjoint (one_le_ofReal hp) (hK.smul _) fun k hk x hx hxk ↦ ?_
  obtain ⟨y, -, rfl⟩ := mem_smul_set.1 hx
  rw [inv_two_pi_smul_mem_iff] at hx
  rw [sub_latticePt_mem_iff] at hxk
  have h0 : y ∈ translate K 0 := by simpa [translate, latticePt_zero] using hx
  exact disjoint_left.1 (h hk.symm) h0 hxk

/-- The remark after Lemma 2.5: the lattice is a set of stable sampling for the ball of radius
`π`. -/
theorem isStableSampling_ball (hp : 1 < p) :
    IsStableSampling p (Metric.closedBall (0 : E n) Real.pi) (lattice n) := by
  rw [isStableSampling_iff (zero_lt_one.trans hp)]
  have h : (2 * Real.pi)⁻¹ • Metric.closedBall (0 : E n) Real.pi =
      Metric.closedBall (0 : E n) (1 / 2) := by
    rw [smul_closedBall _ _ Real.pi_pos.le, smul_zero,
      Real.norm_of_nonneg (inv_nonneg.2 Real.two_pi_pos.le)]
    congr 1
    field_simp
  rw [h]
  exact isSampling_closedBall (one_lt_ofReal hp) ENNReal.ofReal_ne_top

/-- For `p = 2` stable sampling is equivalent to (2.6) (p. 345). -/
theorem isStableSampling_two_iff (hK : IsCompact K) :
    IsStableSampling 2 K (lattice n) ↔ ∀ k, k ≠ 0 → volume (K ∩ translate K k) = 0 := by
  rw [isStableSampling_iff two_pos, ENNReal.ofReal_ofNat, isSampling_two_iff (hK.smul _)]
  exact forall₂_congr fun k _ ↦ (volume_inter_translate_eq_zero_iff k).symm

/-- **Lemma 2.6 (a)**. -/
theorem lemma_2_6_a (hp : 1 < p) (hK : IsCompact K)
    (h : IsStableInterpolation p K (lattice n)) : ⋃ k, translate K k = univ := by
  refine eq_univ_of_forall fun x ↦ mem_iUnion.2 ?_
  obtain ⟨k, hk⟩ := exists_sub_mem_of_isInterpolating (one_le_ofReal hp) (hK.smul _)
    ((isStableInterpolation_iff (zero_lt_one.trans hp)).1 h) ((2 * Real.pi)⁻¹ • x)
  exact ⟨k, (sub_latticePt_mem_iff x k).1 hk⟩

/-- **Lemma 2.6 (b)**; compactness of `K` is not needed. -/
theorem lemma_2_6_b (hp : 1 < p)
    (h : ⋃ k, translate (interior K) k = univ) : IsStableInterpolation p K (lattice n) := by
  rw [isStableInterpolation_iff (zero_lt_one.trans hp)]
  refine isInterpolating_of_interior (one_le_ofReal hp) fun x ↦ ?_
  obtain ⟨k, hk⟩ := mem_iUnion.1 (h.ge (mem_univ ((2 * Real.pi) • x)))
  refine ⟨k, ?_⟩
  rw [interior_smul₀ inv_two_pi_ne_zero]
  simpa only [inv_smul_smul₀ two_pi_ne_zero'] using
    (sub_latticePt_mem_iff (K := interior K) ((2 * Real.pi) • x) k).2 hk

/-- If `S^p` is an isomorphism, `K` is a fundamental domain (p. 346). -/
theorem isFundamentalDomain_of_isIsomorphism (hp : 1 < p) (hK : IsCompact K)
    (hb : volume (frontier K) = 0) (h : IsIsomorphism p K (lattice n)) :
    IsFundamentalDomain K := by
  rw [isFundamentalDomain_iff]
  refine isFundDomain_of_isRestrictionIso (one_le_ofReal hp) (hK.smul _)
    (volume_frontier_inv_two_pi_smul hb) ((isIsomorphism_iff (zero_lt_one.trans hp)).1 h)

/-- A bounded multiplier of `𝓕L^p` is a multiplier of `𝓕L^q`, `1/p + 1/q = 1` (p. 346). -/
theorem isMultiplierFL_conjExponent {q : ℝ} (hpq : p.HolderConjugate q) {m : E n → ℂ}
    (hm : Measurable m) {B : ℝ} (hB : ∀ᵐ ξ, ‖m ξ‖ ≤ B) (h : IsMultiplierFL p m) :
    IsMultiplierFL q m := by
  rw [isMultiplierFL_iff] at h ⊢
  have hpq' : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) := by
    rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos hpq.pos,
      ← ENNReal.ofReal_inv_of_pos hpq.symm.pos,
      ← ENNReal.ofReal_add (inv_nonneg.2 hpq.pos.le) (inv_nonneg.2 hpq.symm.pos.le),
      hpq.inv_add_inv_eq_one, ENNReal.ofReal_one]
  refine h.conjExponent ENNReal.ofReal_ne_top hpq'
    (hm.comp (measurable_const_smul _)).aestronglyMeasurable (B := B) ?_
  exact (Measure.quasiMeasurePreserving_smul volume two_pi_ne_zero').ae hB

/-- **Lemma 3.1**. In (b) the periodic functions are trigonometric polynomials, since for `p > 2`
the product of `m` and a distribution of `𝓕ℓ^p` has no meaning. -/
theorem lemma_3_1 (hp : 1 < p) {m : E n → ℂ} (hm : Measurable m) {B : ℝ}
    (hB : ∀ᵐ ξ, ‖m ξ‖ ≤ B) (hc : HasCompactSupport m) :
    IsMultiplierFL p m ↔ ∃ C : ℝ≥0, ∀ c : (Fin n → ℤ) →₀ ℂ,
      ∫⁻ x, ‖invFt (fun ξ ↦ m ξ *
        c.sum fun k a ↦ a * Complex.exp (Complex.I * (⟪latticePt k, ξ⟫ : ℝ))) x‖ₑ ^ p ≤
          C * ∑' k, ‖c k‖ₑ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  set m' : E n → ℂ := fun ξ ↦ m ((2 * Real.pi) • ξ) with hm'
  have hm'm : AEStronglyMeasurable m' volume :=
    (hm.comp (measurable_const_smul _)).aestronglyMeasurable
  have hB' : ∀ᵐ ξ, ‖m' ξ‖ ≤ B :=
    (Measure.quasiMeasurePreserving_smul volume two_pi_ne_zero').ae hB
  have hc' : HasCompactSupport m' :=
    hc.comp_homeomorph (Homeomorph.smulOfNeZero _ two_pi_ne_zero')
  have hint : Integrable m' := by
    refine (integrableOn_iff_integrable_of_support_subset (subset_tsupport m')).1 ?_
    exact Measure.integrableOn_of_bounded hc'.isCompact.measure_lt_top.ne hm'm
      (ae_restrict_of_ae hB')
  have hcont : ∀ c : (Fin n → ℤ) →₀ ℂ,
      Continuous (𝓕⁻ fun ξ ↦ m' ξ * trigPoly c ξ) := by
    intro c
    have htc : Continuous (trigPoly c) := by
      unfold trigPoly Finsupp.sum
      refine continuous_finsetSum _ fun k _ ↦ continuous_const.mul ?_
      exact continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
        (continuous_const.inner continuous_id).neg)
    have hbd : ∀ ξ, ‖trigPoly c ξ‖ ≤ ∑ k ∈ c.support, ‖c k‖ := by
      intro ξ
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [norm_mul, Circle.norm_coe, mul_one]
    have hi : Integrable fun ξ ↦ m' ξ * trigPoly c ξ :=
      hint.mul_bdd htc.aestronglyMeasurable (.of_forall hbd)
    exact hi.continuous_fourierInv
  rw [isMultiplierFL_iff, isMultiplier_iff_isPeriodicMultiplier (one_le_ofReal hp) hm'm hB' hc',
    IsPeriodicMultiplier, exists_le_mul_iff_rpow (s := univ) hp0 |>.trans Iff.rfl |> fun h ↦
      show (∃ C : ℝ≥0, ∀ c : (Fin n → ℤ) →₀ ℂ,
        eLpNorm (𝓕⁻ fun ξ ↦ m' ξ * trigPoly c ξ) (ENNReal.ofReal p) volume ≤
          C * eLpNorm c (ENNReal.ofReal p) Measure.count) ↔ _ by
        simpa only [mem_univ, forall_const] using h]
  refine exists_congr fun C ↦ ?_
  refine (Finsupp.equivCongrLeft (M := ℂ) (Equiv.neg (Fin n → ℤ))).forall_congr_left.trans
    (forall_congr' fun c ↦ ?_)
  set c' := (Finsupp.equivCongrLeft (M := ℂ) (Equiv.neg (Fin n → ℤ))).symm c
  have htrig : ∀ ξ, trigPoly c' ξ =
      c.sum fun k a ↦ a * Complex.exp (Complex.I * (⟪latticePt k, (2 * Real.pi) • ξ⟫ : ℝ)) := by
    intro ξ
    have h1 : c' = Finsupp.equivMapDomain (Equiv.neg (Fin n → ℤ)) c := rfl
    rw [trigPoly, h1, Finsupp.sum_equivMapDomain]
    refine Finsupp.sum_congr fun k _ ↦ ?_
    rw [Equiv.neg_apply, latticePt_neg, inner_neg_left, neg_neg, Real.fourierChar_apply,
      real_inner_smul_right, mul_comm Complex.I]
  have hinv : invFt (fun ξ ↦ m ξ *
      c.sum fun k a ↦ a * Complex.exp (Complex.I * (⟪latticePt k, ξ⟫ : ℝ))) =
      𝓕⁻ fun ξ ↦ m' ξ * trigPoly c' ξ := by
    simp only [invFt_eq, htrig, hm']
  have hsum : ∫⁻ k, ‖c' k‖ₑ ^ p ∂Measure.count = ∑' k, ‖c k‖ₑ ^ p := by
    rw [lintegral_count]
    exact (Equiv.neg (Fin n → ℤ)).tsum_eq fun k ↦ ‖c k‖ₑ ^ p
  rw [hinv, ← hsum, lintegral_rpow_eq (hcont c').aestronglyMeasurable hp0,
    lintegral_rpow_eq (measurable_of_countable _).aestronglyMeasurable hp0]

/-- **Theorem 3.1**, corrected. (a) and (d) are equivalent, and they imply (b) and (c). The
implication (b) ⇒ (a) is for `p ≥ 2` and (c) ⇒ (a) for `p ≤ 2`. -/
theorem theorem_3_1 (hp : 1 < p) (hK : IsRegularCompact K) (hf : IsFundamentalDomain K) :
    (IsMultiplierFL p (K.indicator 1) ↔ IsIsomorphism p K (lattice n)) ∧
    (IsMultiplierFL p (K.indicator 1) → IsStableSampling p K (lattice n)) ∧
    (IsMultiplierFL p (K.indicator 1) → IsStableInterpolation p K (lattice n)) ∧
    (2 ≤ p → IsStableSampling p K (lattice n) → IsMultiplierFL p (K.indicator 1)) ∧
    (p ≤ 2 → IsStableInterpolation p K (lattice n) → IsMultiplierFL p (K.indicator 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hK' := isRegularCompact_smul (inv_pos.2 Real.two_pi_pos) hK
  have hf' := isFundamentalDomain_iff.1 hf
  have hp1 := one_lt_ofReal hp
  have htop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  rw [isMultiplierFL_indicator_iff, isIsomorphism_iff hp0, isStableSampling_iff hp0,
    isStableInterpolation_iff hp0]
  refine ⟨isMultiplier_iff_isRestrictionIso hp1 htop hK'.isCompact hK'.isLocalEpigraph hf',
    fun h ↦ h.isSampling hp1 htop hK'.isCompact hK'.isLocalEpigraph hf',
    fun h ↦ h.isInterpolating hp1 htop hK'.isCompact hf', fun h2 h ↦ ?_, fun h2 h ↦ ?_⟩
  · exact h.isMultiplier (by simpa using ENNReal.ofReal_le_ofReal h2) hK'.isCompact hf'
  · exact h.isMultiplier hp1 (by simpa using ENNReal.ofReal_le_ofReal h2) hK'.isCompact hf'

/-- The theorem of Shannon in `L^p` (Introduction), for the cube `[-ω, ω]ⁿ` and `h = π / ω`: the map
`f ↦ (f(hk))` is an isomorphism for `1 < p < ∞`. -/
theorem shannon (hp : 1 < p) {ω : ℝ} (hω : 0 < ω) :
    IsIsomorphism p {ξ : E n | ∀ i, |ξ i| ≤ ω} ((Real.pi / ω) • lattice n) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [isIsomorphism_iff hp0, inv_two_pi_smul_box hω]
  exact isRestrictionIso_smul hp0 (div_pos Real.pi_pos hω).ne'
    (isRestrictionIso_cube (one_lt_ofReal hp) ENNReal.ofReal_ne_top)

/-- The theorem of Shannon: a function of `E_ω^p` is determined by its samples `f(hk)`, for
`0 < h ≤ π / ω`. -/
theorem shannon_unique (hp : 1 < p) {ω h : ℝ} (hω : 0 < ω) (hh : 0 < h) (hhω : h ≤ Real.pi / ω)
    {f g : E n → ℂ} (hf : f ∈ EK (ENNReal.ofReal p) {ξ : E n | ∀ i, |ξ i| ≤ ω})
    (hg : g ∈ EK (ENNReal.ofReal p) {ξ : E n | ∀ i, |ξ i| ≤ ω})
    (hfg : ∀ k : Fin n → ℤ, f (h • latticePt k) = g (h • latticePt k)) : f = g := by
  have hsub : (2 * Real.pi)⁻¹ • {ξ : E n | ∀ i, |ξ i| ≤ ω} ⊆ h⁻¹ • cube n := by
    rw [inv_two_pi_smul_box hω]
    intro x hx
    rw [mem_smul_set_iff_inv_smul_mem₀ (by positivity), inv_inv] at hx ⊢
    intro i
    refine le_trans ?_ (hx i)
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul]
    rw [abs_of_pos hh, abs_of_pos (div_pos Real.pi_pos hω)]
    exact mul_le_mul_of_nonneg_right hhω (abs_nonneg _)
  have hd := PW_sub (one_le_ofReal hp) (mem_EK_iff.1 hf) (mem_EK_iff.1 hg)
  have hd' : (fun x ↦ (f - g) (h • x)) ∈ PW (ENNReal.ofReal p) (cube n) := by
    simpa only [smul_inv_smul₀ hh.ne'] using comp_smul_mem_PW (PW_mono_set hsub hd) hh.ne'
  obtain ⟨C, hC⟩ := (isRestrictionIso_cube (n := n) (one_lt_ofReal hp) ENNReal.ofReal_ne_top).2.1
  have hs : sampleNorm (ENNReal.ofReal p) (lattice n) (fun x ↦ (f - g) (h • x)) = 0 := by
    have : (fun x : lattice n ↦ (f - g) (h • (x : E n))) = 0 := by
      funext ⟨x, k, hk⟩
      subst hk
      rw [Pi.sub_apply, hfg, sub_self, Pi.zero_apply]
    rw [sampleNorm, this, eLpNorm_zero]
  have h0 := hC _ hd'
  rw [hs, mul_zero, nonpos_iff_eq_zero,
    eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.2 (zero_lt_one.trans hp)).ne'] at h0
  replace h0 := (hd'.1.ae_eq_iff_eq volume continuous_const).1 h0
  funext x
  have := congrFun h0 (h⁻¹ • x)
  simp only [smul_inv_smul₀ hh.ne', Pi.sub_apply] at this
  exact sub_eq_zero.1 this

/-- For `p = 2` and `h = π / ω` the map `f ↦ (√h f(hk))` is an isometry. -/
theorem shannon_two {ω : ℝ} (hω : 0 < ω) {f : E 1 → ℂ} (hf : f ∈ EK 2 {ξ : E 1 | |ξ 0| ≤ ω}) :
    ∑' k : Fin 1 → ℤ, ‖√(Real.pi / ω) * f ((Real.pi / ω) • latticePt k)‖ₑ ^ 2 =
      ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  set h : ℝ := Real.pi / ω
  have hh0 : 0 < h := div_pos Real.pi_pos hω
  have hf' : f ∈ PW 2 (h⁻¹ • cube 1) := by
    have hf2 : f ∈ EK (ENNReal.ofReal 2) {ξ : E 1 | ∀ i, |ξ i| ≤ ω} := by
      rwa [ENNReal.ofReal_ofNat, ← box_one]
    have := mem_EK_iff.1 hf2
    rwa [inv_two_pi_smul_box hω, ENNReal.ofReal_ofNat] at this
  have hg : (fun x ↦ f (h • x)) ∈ PW 2 (cube 1) := by
    simpa only [smul_inv_smul₀ hh0.ne'] using comp_smul_mem_PW hf' hh0.ne'
  have hs := sampleNorm_two_eq isRegularCompact_cube.isCompact isFundDomain_cube hg
  have h2 : ∑' k : Fin 1 → ℤ, ‖f (h • latticePt k)‖ₑ ^ 2 = ∫⁻ x, ‖f (h • x)‖ₑ ^ 2 := by
    rw [sampleNorm_lattice] at hs
    simp_rw [← ENNReal.rpow_two]
    rw [← lintegral_count, lintegral_rpow_eq (measurable_of_countable _).aestronglyMeasurable
      two_pos, lintegral_rpow_eq hg.1.aestronglyMeasurable two_pos, ENNReal.ofReal_ofNat, hs]
  have h3 : ∫⁻ x, ‖f (h • x)‖ₑ ^ 2 = ENNReal.ofReal h⁻¹ * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
    have hm : Measurable fun x ↦ ‖f x‖ₑ ^ 2 := hf'.1.eNorm.measurable.pow_const 2
    rw [← lintegral_map hm (measurable_const_smul h), Measure.map_addHaar_smul volume hh0.ne',
      finrank_euclideanSpace_fin, pow_one, abs_of_pos (inv_pos.2 hh0), lintegral_smul_measure,
      smul_eq_mul]
  have h4 : ∀ z : ℂ, ‖√h * z‖ₑ ^ 2 = ENNReal.ofReal h * ‖z‖ₑ ^ 2 := by
    intro z
    rw [eNorm_mul, mul_pow]
    congr 1
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hh0.le]
  simp_rw [h4]
  rw [ENNReal.tsum_mul_left, h2, h3, ← mul_assoc, ← ENNReal.ofReal_mul hh0.le,
    mul_inv_cancel₀ hh0.ne', ENNReal.ofReal_one, one_mul]

/-- The theorem fails for `p = ∞`: there is aliasing. -/
theorem shannon_top {ω : ℝ} (hω : 0 < ω) :
    ∃ f ∈ EK ∞ {ξ : E 1 | |ξ 0| ≤ ω}, f ≠ 0 ∧
      ∀ k : Fin 1 → ℤ, f ((Real.pi / ω) • latticePt k) = 0 := by
  have h1 : HasSpectrumIn (fun _ : E 1 ↦ (1 : ℂ)) {0} := by
    intro φ _ hd
    have h2 : 𝓕⁻ (𝓕 (φ : E 1 → ℂ)) = (φ : E 1 → ℂ) := by
      rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
        FourierTransform.fourierInv_fourier_eq]
    have h3 := congrFun h2 0
    rw [Real.fourierInv_eq] at h3
    simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul] at h3
    simp only [one_mul]
    rw [h3]
    exact image_eq_zero_of_notMem_tsupport fun h ↦ disjoint_left.1 hd h rfl
  have hchar : ∀ w ∈ cube 1,
      (fun x : E 1 ↦ (Real.fourierChar ⟪w, x⟫ : ℂ)) ∈ PW ∞ (cube 1) := by
    intro w hw
    have hc : Continuous fun x : E 1 ↦ (Real.fourierChar ⟪w, x⟫ : ℂ) :=
      continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
        (continuous_const.inner continuous_id))
    refine PW_mono_set (K := {w}) (singleton_subset_iff.2 hw)
      ⟨hc, memLp_top_of_bound hc.aestronglyMeasurable 1
        (.of_forall fun x ↦ (Circle.norm_coe _).le), ?_⟩
    simpa only [mul_one, image_singleton, add_zero] using h1.modulate w
  set v : E 1 := EuclideanSpace.single 0 (1 / 2) with hv
  have hvK : v ∈ cube 1 ∧ -v ∈ cube 1 := by
    have : ∀ i : Fin 1, |v i| ≤ 1 / 2 := fun i ↦ by
      rw [Subsingleton.elim i 0]
      norm_num [hv]
    exact ⟨this, fun i ↦ by simpa using this i⟩
  set f : E 1 → ℂ := (fun x ↦ (Real.fourierChar ⟪v, x⟫ : ℂ)) -
    fun x ↦ (Real.fourierChar ⟪-v, x⟫ : ℂ) with hf
  have hfm : f ∈ PW ∞ (cube 1) := PW_sub le_top (hchar _ hvK.1) (hchar _ hvK.2)
  have hh : 0 < Real.pi / ω := div_pos Real.pi_pos hω
  refine ⟨fun x ↦ f ((Real.pi / ω)⁻¹ • x), ?_, fun h0 ↦ ?_, fun k ↦ ?_⟩
  · rw [mem_EK_iff, box_one, inv_two_pi_smul_box hω]
    exact comp_smul_mem_PW hfm (inv_ne_zero hh.ne')
  · have h2 := congrFun h0 ((Real.pi / ω) • v)
    simp only [inv_smul_smul₀ hh.ne', Pi.zero_apply] at h2
    have h3 : ⟪v, v⟫ = 1 / 4 := by
      rw [real_inner_self_eq_norm_sq, hv, PiLp.norm_single]
      norm_num
    have h4 : (2 * Real.pi * (1 / 4) : ℝ) = Real.pi / 2 := by ring
    have h5 : (2 * Real.pi * -(1 / 4) : ℝ) = -(Real.pi / 2) := by ring
    rw [hf, Pi.sub_apply, inner_neg_left, h3, Real.fourierChar_apply, Real.fourierChar_apply,
      h4, h5] at h2
    push_cast at h2
    rw [show -(↑Real.pi / 2 : ℂ) = -↑Real.pi / 2 from (neg_div _ _).symm,
      Complex.exp_pi_div_two_mul_I, Complex.exp_neg_pi_div_two_mul_I, sub_neg_eq_add,
      ← two_mul] at h2
    exact mul_ne_zero two_ne_zero Complex.I_ne_zero h2
  · simp only [inv_smul_smul₀ hh.ne']
    have h2 : ⟪v, latticePt k⟫ = -⟪v, latticePt k⟫ + (k 0 : ℝ) := by
      have : ⟪v, latticePt k⟫ = (k 0 : ℝ) / 2 := by
        simp [hv, latticePt, EuclideanSpace.inner_single_left]
        ring
      rw [this]
      ring
    have h3 : Real.fourierChar (k 0 : ℝ) = 1 := by
      refine Circle.ext ?_
      rw [Real.fourierChar_apply, Circle.coe_one, ← Complex.exp_int_mul_two_pi_mul_I (k 0)]
      congr 1
      push_cast
      ring
    rw [hf, Pi.sub_apply, inner_neg_left, sub_eq_zero]
    conv_lhs => rw [h2, AddChar.map_add_eq_mul, h3, mul_one]

/-- The theorem fails for `p = 1`: the map is not onto. -/
theorem shannon_one {ω : ℝ} (hω : 0 < ω) :
    ¬ IsStableInterpolation 1 {ξ : E 1 | |ξ 0| ≤ ω} ((Real.pi / ω) • lattice 1) := by
  intro h
  rw [isStableInterpolation_iff one_pos, box_one, inv_two_pi_smul_box hω] at h
  have hh : 0 < Real.pi / ω := div_pos Real.pi_pos hω
  have h' := isInterpolating_smul one_pos (inv_ne_zero hh.ne') h
  rw [inv_inv, smul_inv_smul₀ hh.ne', inv_smul_smul₀ hh.ne', ENNReal.ofReal_one] at h'
  exact not_isInterpolating_one h'

/-- **Fefferman's theorem** [1]: the indicator function of a ball is not a multiplier of `𝓕L^p` if
`n ≥ 2` and `p ≠ 2`. -/
theorem fefferman (hn : 2 ≤ n) (hp : 1 < p) (hp2 : p ≠ 2) (x : E n) {r : ℝ} (hr : 0 < r) :
    ¬ IsMultiplierFL p ((Metric.closedBall x r).indicator 1) := by
  rw [isMultiplierFL_indicator_iff, smul_closedBall _ _ hr.le,
    Real.norm_of_nonneg (inv_nonneg.2 Real.two_pi_pos.le)]
  exact (isC1Domain_closedBall _ (mul_pos (inv_pos.2 Real.two_pi_pos) hr)).not_isMultiplier hn
    (one_lt_ofReal hp) ENNReal.ofReal_ne_top (ofReal_ne_two hp hp2)

/-- The set `K = (Q ∪ D₁) \ D₂` of Section 4, with `D₂` the open disc. -/
def feffermanSet : Set (E 2) :=
  ({x | x 0 ∈ Icc (0 : ℝ) (2 * Real.pi) ∧ x 1 ∈ Icc (0 : ℝ) (2 * Real.pi)} ∪
    Metric.closedBall !₂[Real.pi, 0] Real.pi) \ Metric.ball !₂[Real.pi, 2 * Real.pi] Real.pi

/-- `(2π)⁻¹` times the set of the paper is the set of Section 4 in the normalization of Mathlib. -/
private theorem inv_two_pi_smul_feffermanSet :
    (2 * Real.pi)⁻¹ • feffermanSet = exampleSet := by
  have hn : ‖(2 * Real.pi)⁻¹‖ = (2 * Real.pi)⁻¹ :=
    Real.norm_of_nonneg (inv_nonneg.2 Real.two_pi_pos.le)
  have hc : ∀ a b : ℝ, (2 * Real.pi)⁻¹ • !₂[a, b] =
      !₂[(2 * Real.pi)⁻¹ * a, (2 * Real.pi)⁻¹ * b] := fun a b ↦ by
    ext i
    fin_cases i <;> simp
  have h1 : (2 * Real.pi)⁻¹ * Real.pi = 1 / 2 := by field_simp
  have h2 : (2 * Real.pi)⁻¹ * (2 * Real.pi) = 1 := inv_mul_cancel₀ two_pi_ne_zero'
  have hsq : (2 * Real.pi)⁻¹ • {x : E 2 | x 0 ∈ Icc (0 : ℝ) (2 * Real.pi) ∧
      x 1 ∈ Icc (0 : ℝ) (2 * Real.pi)} = {x | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1} := by
    have h : ∀ t : ℝ, (2 * Real.pi) * t ∈ Icc (0 : ℝ) (2 * Real.pi) ↔ t ∈ Icc (0 : ℝ) 1 := by
      intro t
      rw [mem_Icc, mem_Icc, mul_nonneg_iff_of_pos_left Real.two_pi_pos,
        mul_le_iff_le_one_right Real.two_pi_pos]
    ext x
    rw [mem_inv_smul_set_iff₀ two_pi_ne_zero']
    exact and_congr (h (x 0)) (h (x 1))
  rw [feffermanSet, exampleSet, smul_set_sdiff₀ inv_two_pi_ne_zero, smul_set_union, hsq,
    smul_closedBall _ _ Real.pi_pos.le, _root_.smul_ball inv_two_pi_ne_zero, hc, hc, hn, h1, h2,
    mul_zero]

/-- **Section 4**: `K` is a compact fundamental domain for `2πℤ²`, Riemann integrable, but its
indicator function is not a multiplier of `𝓕L^p` and `ℤ²` is not a set of stable sampling for
`E_K^p`, for any `p ≠ 2`. -/
theorem section_4 (hp : 1 < p) (hp2 : p ≠ 2) :
    IsCompact feffermanSet ∧ volume (frontier feffermanSet) = 0 ∧
      IsFundamentalDomain feffermanSet ∧ ¬ IsMultiplierFL p (feffermanSet.indicator 1) ∧
      ¬ IsStableSampling p feffermanSet (lattice 2) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h := inv_two_pi_smul_feffermanSet
  have h' : feffermanSet = (2 * Real.pi) • exampleSet := by
    rw [← h, smul_inv_smul₀ two_pi_ne_zero']
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h']
    exact isCompact_exampleSet.smul _
  · rw [h', TauCeti.frontier_smul₀ two_pi_ne_zero', volume_smul_eq_zero_iff two_pi_ne_zero']
    exact volume_frontier_exampleSet
  · rw [isFundamentalDomain_iff, h]
    exact isFundDomain_exampleSet
  · rw [isMultiplierFL_indicator_iff, h]
    exact not_isMultiplier_exampleSet (one_lt_ofReal hp) ENNReal.ofReal_ne_top
      (ofReal_ne_two hp hp2)
  · rw [isStableSampling_iff hp0, h]
    exact not_isSampling_exampleSet (one_lt_ofReal hp) ENNReal.ofReal_ne_top
      (ofReal_ne_two hp hp2)

/-- The set of Section 4 does not satisfy Definition 2.1 with rectangular coordinates. -/
theorem not_isRegularCompact_feffermanSet : ¬ IsRegularCompact feffermanSet := by
  intro h
  have h' := isRegularCompact_smul (inv_pos.2 Real.two_pi_pos) h
  rw [inv_two_pi_smul_feffermanSet] at h'
  exact not_isLocalEpigraph_exampleSet h'.isLocalEpigraph

/-- A complete interpolating sequence is uniformly separated, and it is a set of stable sampling and
of stable interpolation (p. 348). -/
theorem isIsomorphism_of_isCompleteInterpolatingSeq (hp : 1 < p) (hK : IsCompact K)
    {Λ : Set (E n)} (h : IsCompleteInterpolatingSeq p K Λ) :
    IsSeparatedFor dist Λ ∧ IsIsomorphism p K Λ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h' := (isCompleteInterpolatingSeq_iff hp0).1 h
  have hsep := h'.isSeparatedFor (one_le_ofReal hp) ENNReal.ofReal_ne_top (hK.smul _)
  exact ⟨hsep, (isIsomorphism_iff hp0).2
    ⟨exists_sampleNorm_le (one_le_ofReal hp) (hK.smul _) hsep,
      h'.isSampling (one_le_ofReal hp) (hK.smul _), h'.isInterpolating⟩⟩

/-- **Theorem 5.1**, corrected: `K` is any compact set if `p ≥ 2`; for `p < 2` its boundary has
measure zero. -/
theorem theorem_5_1 (hp : 1 < p) (hK : IsCompact K) (hb : 2 ≤ p ∨ volume (frontier K) = 0)
    {Λ : Set (E n)} (h : IsCompleteInterpolatingSeq p K Λ) :
    IsMultiplierFL p (K.indicator 1) := by
  have h' := (isCompleteInterpolatingSeq_iff (zero_lt_one.trans hp)).1 h
  rw [isMultiplierFL_indicator_iff]
  refine h'.isMultiplier (one_lt_ofReal hp) ENNReal.ofReal_ne_top (hK.smul _) ?_
  exact hb.imp (fun h2 ↦ by simpa using ENNReal.ofReal_le_ofReal h2)
    volume_frontier_inv_two_pi_smul

/-- **Corollary 5.1**, corrected: `n ≥ 2` and `K` is not empty. Class `C¹` is enough. -/
theorem corollary_5_1 (hn : 2 ≤ n) (hK : IsC1Domain K) (hp : 1 < p) (hp2 : p ≠ 2) :
    ¬ ∃ Λ : Set (E n), IsCompleteInterpolatingSeq p K Λ := by
  rintro ⟨Λ, h⟩
  exact (isC1Domain_smul inv_two_pi_ne_zero hK).not_isCompleteInterpolating hn
    (one_lt_ofReal hp) ENNReal.ofReal_ne_top (ofReal_ne_two hp hp2) Λ
    ((isCompleteInterpolatingSeq_iff (zero_lt_one.trans hp)).1 h)

/-- Corollary 5.1 is false for `n = 1`: the interval `[-π, π]` and `ℤ`. -/
theorem corollary_5_1_dim_one (hp : 1 < p) :
    IsC1Domain {ξ : E 1 | |ξ 0| ≤ Real.pi} ∧
      IsCompleteInterpolatingSeq p {ξ : E 1 | |ξ 0| ≤ Real.pi} (lattice 1) := by
  have hball : {ξ : E 1 | |ξ 0| ≤ Real.pi} = Metric.closedBall 0 Real.pi := by
    ext x
    rw [mem_ofPred_eq, mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_one,
      Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]
  refine ⟨hball ▸ isC1Domain_closedBall 0 Real.pi_pos, ?_⟩
  have hcube : (2 * Real.pi)⁻¹ • {ξ : E 1 | |ξ 0| ≤ Real.pi} = cube 1 := by
    rw [box_one, inv_two_pi_smul_box Real.pi_pos, div_self Real.pi_ne_zero, inv_one, one_smul]
  rw [isCompleteInterpolatingSeq_iff (zero_lt_one.trans hp), hcube]
  obtain ⟨-, ⟨C, hC⟩, hI⟩ := isRestrictionIso_cube (n := 1) (one_lt_ofReal hp)
    ENNReal.ofReal_ne_top
  intro a ha
  obtain ⟨f, hf, hfa⟩ := hI a ha
  refine ⟨f, ⟨hf, hfa⟩, fun g hg ↦ ?_⟩
  have hd := PW_sub (one_le_ofReal hp) hg.1 hf
  have hs : sampleNorm (ENNReal.ofReal p) (lattice 1) (g - f) = 0 := by
    have : (fun x : lattice 1 ↦ (g - f) x) = 0 := by
      funext x
      rw [Pi.sub_apply, hg.2 x, hfa x, sub_self, Pi.zero_apply]
    rw [sampleNorm, this, eLpNorm_zero]
  have h0 := hC _ hd
  rw [hs, mul_zero, nonpos_iff_eq_zero,
    eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.2 (zero_lt_one.trans hp)).ne'] at h0
  exact sub_eq_zero.1 ((hd.1.ae_eq_iff_eq volume continuous_const).1 h0)

end Paper

end StableSampling
