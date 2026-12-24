/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.Basic

/-!
# Dilations and exponents

The facts that translate the normalization of Mathlib into that of the paper: a dilation of a
function dilates its spectrum, `L^p` norms written as integrals of `p`-th powers, and the invariance
of the classes of sets under dilations.
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

variable {n : ℕ} {K Γ : Set (E n)} {a c p : ℝ}

/-! ### Dilations of functions -/

/-- The Fourier transform of a dilation. -/
theorem fourier_comp_inv_smul (g : E n → ℂ) (ha : a ≠ 0) (x : E n) :
    𝓕 (fun v ↦ g (a⁻¹ • v)) x = (|a ^ n| : ℝ) * 𝓕 g (a • x) := by
  have h : ∀ v : E n, Real.fourierChar (-⟪v, x⟫) • g (a⁻¹ • v) =
      (fun u ↦ Real.fourierChar (-⟪u, a • x⟫) • g u) (a⁻¹ • v) := fun v ↦ by
    have : ⟪a⁻¹ • v, a • x⟫ = ⟪v, x⟫ := by
      rw [real_inner_smul_left, real_inner_smul_right, inv_mul_cancel_left₀ ha]
    simp only [this]
  rw [Real.fourier_eq, Real.fourier_eq]
  simp_rw [h]
  rw [Measure.integral_comp_inv_smul volume
    (fun u ↦ Real.fourierChar (-⟪u, a • x⟫) • g u) a, finrank_euclideanSpace_fin,
    Complex.real_smul]

/-- The dilation `x ↦ φ (a • x)` of a Schwartz function. -/
def dilate (a : ℝ) (ha : a ≠ 0) (φ : 𝓢(E n, ℂ)) : 𝓢(E n, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := E n) (Units.mk0 a ha)) φ

@[simp]
theorem dilate_apply (ha : a ≠ 0) (φ : 𝓢(E n, ℂ)) (x : E n) : dilate a ha φ x = φ (a • x) :=
  rfl

theorem coe_dilate (ha : a ≠ 0) (φ : 𝓢(E n, ℂ)) :
    (dilate a ha φ : E n → ℂ) = fun x ↦ φ (a • x) :=
  rfl

theorem tsupport_dilate (ha : a ≠ 0) (φ : 𝓢(E n, ℂ)) :
    tsupport (dilate a ha φ) = a⁻¹ • tsupport φ := by
  rw [← preimage_smul₀ ha]
  exact tsupport_comp_eq_preimage φ (Homeomorph.smulOfNeZero a ha)

theorem hasCompactSupport_dilate (ha : a ≠ 0) {φ : 𝓢(E n, ℂ)} (hφ : HasCompactSupport φ) :
    HasCompactSupport (dilate a ha φ) :=
  hφ.comp_homeomorph (Homeomorph.smulOfNeZero a ha)

/-- A dilation of a function dilates its spectrum. -/
theorem HasSpectrumIn.comp_smul {f : E n → ℂ} (h : HasSpectrumIn f K) (ha : a ≠ 0) :
    HasSpectrumIn (fun x ↦ f (a • x)) (a • K) := by
  intro ψ hψ hd
  have hd' : Disjoint (tsupport (dilate a ha ψ)) K := by
    rw [tsupport_dilate]
    refine disjoint_left.2 fun x hx hxK ↦ ?_
    rw [mem_inv_smul_set_iff₀ ha] at hx
    exact disjoint_left.1 hd hx (smul_mem_smul_set hxK)
  have h0 := h _ (hasCompactSupport_dilate ha hψ) hd'
  have h1 : 𝓕 (dilate a ha ψ : E n → ℂ) =
      fun y ↦ (|a⁻¹ ^ n| : ℝ) * 𝓕 (ψ : E n → ℂ) (a⁻¹ • y) := by
    funext y
    rw [← fourier_comp_inv_smul (ψ : E n → ℂ) (inv_ne_zero ha), inv_inv, coe_dilate]
  rw [h1] at h0
  simp_rw [mul_left_comm (f _)] at h0
  rw [integral_const_mul] at h0
  have h2 : ∫ y, f y * 𝓕 (ψ : E n → ℂ) (a⁻¹ • y) = 0 :=
    (mul_eq_zero.1 h0).resolve_left (by simp [ha])
  have h3 := Measure.integral_comp_smul volume
    (fun y ↦ f y * 𝓕 (ψ : E n → ℂ) (a⁻¹ • y)) a
  simp only [inv_smul_smul₀ ha] at h3
  rw [h3, h2, smul_zero]

/-- A dilation preserves `L^p`, with a change of the norm by a constant. -/
theorem exists_eLpNorm_comp_smul_le {q : ℝ≥0∞} (hq : q ≠ ∞) (ha : a ≠ 0) :
    ∃ C : ℝ≥0, ∀ f : E n → ℂ, Continuous f →
      eLpNorm (fun x ↦ f (a • x)) q volume ≤ C * eLpNorm f q volume := by
  set d : ℝ≥0∞ := ENNReal.ofReal |(a ^ n)⁻¹|
  have hdt : d ^ (1 / q).toReal ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  refine ⟨(d ^ (1 / q).toReal).toNNReal, fun f hf ↦ ?_⟩
  have hmap : Measure.map (a • ·) (volume : Measure (E n)) = d • volume := by
    rw [Measure.map_addHaar_smul volume ha, finrank_euclideanSpace_fin]
  have h1 : eLpNorm f q (Measure.map (a • ·) volume) = eLpNorm (fun x ↦ f (a • x)) q volume :=
    eLpNorm_map_measure hf.aestronglyMeasurable (continuous_const_smul a).aemeasurable
  rw [← h1, hmap, ENNReal.coe_toNNReal hdt,
    eLpNorm_smul_measure_of_ne_top hq f d hf.aestronglyMeasurable, smul_eq_mul]

theorem memLp_comp_smul {q : ℝ≥0∞} {f : E n → ℂ} (hf : Continuous f) (h : MemLp f q volume)
    (ha : a ≠ 0) : MemLp (fun x ↦ f (a • x)) q volume := by
  have hmap : Measure.map (a • ·) (volume : Measure (E n)) =
      ENNReal.ofReal |(a ^ n)⁻¹| • volume := by
    rw [Measure.map_addHaar_smul volume ha, finrank_euclideanSpace_fin]
  have h1 : MemLp f q (Measure.map (a • ·) volume) := by
    rw [hmap]
    exact h.smul_measure ENNReal.ofReal_ne_top
  exact (memLp_map_measure_iff (hf.aestronglyMeasurable)
    (continuous_const_smul a).aemeasurable).1 h1

/-- A dilation of a function of `E_K^p`. -/
theorem comp_smul_mem_PW {q : ℝ≥0∞} {f : E n → ℂ} (hf : f ∈ PW q K) (ha : a ≠ 0) :
    (fun x ↦ f (a • x)) ∈ PW q (a • K) :=
  ⟨hf.1.comp (continuous_const_smul a), memLp_comp_smul hf.1 hf.2.1 ha,
    HasSpectrumIn.comp_smul hf.2.2 ha⟩

/-! ### Powers -/

/-- An inequality with a constant is equivalent to the inequality between the `p`-th powers. -/
theorem exists_le_mul_iff_rpow {α : Type*} {s : Set α} {u v : α → ℝ≥0∞} (hp : 0 < p) :
    (∃ C : ℝ≥0, ∀ x ∈ s, u x ≤ C * v x) ↔ ∃ C : ℝ≥0, ∀ x ∈ s, u x ^ p ≤ C * v x ^ p := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C ^ p, fun x hx ↦ ?_⟩
    rw [ENNReal.coe_rpow_of_nonneg _ hp.le, ← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    exact ENNReal.rpow_le_rpow (hC x hx) hp.le
  · rintro ⟨C, hC⟩
    refine ⟨C ^ p⁻¹, fun x hx ↦ ?_⟩
    have h := ENNReal.rpow_le_rpow (hC x hx) (inv_nonneg.2 hp.le)
    rwa [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp.le), ENNReal.rpow_rpow_inv hp.ne',
      ENNReal.rpow_rpow_inv hp.ne', ← ENNReal.coe_rpow_of_nonneg _ (inv_nonneg.2 hp.le)] at h

/-- The integral of `|f|^p` is the `p`-th power of the `L^p` norm. -/
theorem lintegral_rpow_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : AEStronglyMeasurable f μ) (hp : 0 < p) :
    ∫⁻ x, ‖f x‖ₑ ^ p ∂μ = eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
    hf, ENNReal.toReal_ofReal hp.le, one_div, ENNReal.rpow_inv_rpow hp.ne']

/-- The sum of `|f γ|^p` is the `p`-th power of the `ℓ^p` norm of the samples. -/
theorem tsum_rpow_eq_sampleNorm {f : E n → ℂ} (hf : Continuous f) (hp : 0 < p) :
    ∑' γ : Γ, ‖f γ‖ₑ ^ p = sampleNorm (ENNReal.ofReal p) Γ f ^ p := by
  rw [sampleNorm, ← lintegral_rpow_eq _ hp, lintegral_count]
  exact (hf.comp continuous_subtypeVal).aestronglyMeasurable

/-- `ℓ^p` in terms of summability, on any set of indices. -/
theorem memLp_count_iff_summable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {b : α → ℂ} (hp : 0 < p) :
    MemLp b (ENNReal.ofReal p) Measure.count ↔ Summable fun x ↦ ‖b x‖ ^ p := by
  have h0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hr : Summable (fun x ↦ ‖b x‖ ^ p) ↔
      Integrable (fun x ↦ ‖b x‖ ^ p) Measure.count := by
    rw [integrable_count_iff]
    refine summable_congr fun x ↦ ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have key : AEStronglyMeasurable b Measure.count →
      (MemLp b (ENNReal.ofReal p) Measure.count ↔ Summable fun x ↦ ‖b x‖ ^ p) := fun hb ↦ by
    rw [hr, ← integrable_norm_rpow_iff hb h0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  refine ⟨fun h ↦ (key h.aestronglyMeasurable).1 h, fun h ↦ (key ?_).2 h⟩
  have hs : (Function.support b).Countable := by
    refine h.countable_support.mono fun x hx ↦ ?_
    exact (Real.rpow_pos_of_pos (norm_pos_iff.2 hx) p).ne'
  refine (measurable_const.measurable_of_countable_ne (f := fun _ ↦ (0 : ℂ))
    (hs.mono fun x hx ↦ Ne.symm hx)).aestronglyMeasurable

/-! ### Dilations of sets -/

theorem volume_smul_eq_zero_iff (hc : c ≠ 0) (S : Set (E n)) :
    volume (c • S) = 0 ↔ volume S = 0 := by
  rw [Measure.addHaar_smul, mul_eq_zero, ENNReal.ofReal_eq_zero]
  exact or_iff_right (not_le.2 (abs_pos.2 (pow_ne_zero _ hc)))

theorem frontier_smul_set (hc : c ≠ 0) (S : Set (E n)) : frontier (c • S) = c • frontier S :=
  ((Homeomorph.smulOfNeZero c hc).image_frontier S).symm

theorem isLocalEpigraph_smul (hc : 0 < c) (h : IsLocalEpigraph K) :
    IsLocalEpigraph (c • K) := by
  intro x₀ hx₀
  rw [frontier_smul_set hc.ne', mem_smul_set_iff_inv_smul_mem₀ hc.ne'] at hx₀
  obtain ⟨V, hV, ν, hν, A, hA, h1, h2⟩ := h _ hx₀
  have hVmem : c • V ∈ 𝓝 x₀ := by
    rw [← preimage_smul_inv₀ hc.ne']
    exact (continuous_const_smul c⁻¹).continuousAt.preimage_mem_nhds hV
  have hiff : ∀ x : E n, (c * A (c⁻¹ • (ℝ ∙ ν)ᗮ.orthogonalProjectionOnto x) ≤ ⟪ν, x⟫ ↔
      A ((ℝ ∙ ν)ᗮ.orthogonalProjectionOnto (c⁻¹ • x)) ≤ ⟪ν, c⁻¹ • x⟫) ∧
      (c * A (c⁻¹ • (ℝ ∙ ν)ᗮ.orthogonalProjectionOnto x) = ⟪ν, x⟫ ↔
      A ((ℝ ∙ ν)ᗮ.orthogonalProjectionOnto (c⁻¹ • x)) = ⟪ν, c⁻¹ • x⟫) := by
    intro x
    rw [map_smul, real_inner_smul_right, inv_mul_eq_div, le_div_iff₀' hc, eq_div_iff hc.ne',
      mul_comm (A _) c]
    exact ⟨Iff.rfl, Iff.rfl⟩
  refine ⟨c • V, hVmem, ν, hν, fun y ↦ c * A (c⁻¹ • y),
    continuous_const.mul (hA.comp (continuous_const_smul _)), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [mem_smul_set_iff_inv_smul_mem₀ hc.ne'] at hx ⊢
    rw [h1 _ hx, (hiff x).1]
  · rw [frontier_smul_set hc.ne', mem_smul_set_iff_inv_smul_mem₀ hc.ne']
    rw [mem_smul_set_iff_inv_smul_mem₀ hc.ne'] at hx
    rw [h2 _ hx, (hiff x).2]

theorem isRegularCompact_smul (hc : 0 < c) (h : IsRegularCompact K) :
    IsRegularCompact (c • K) :=
  ⟨h.isCompact.smul c, h.isConnected.image _ (continuous_const_smul c).continuousOn,
    isLocalEpigraph_smul hc h.isLocalEpigraph⟩

theorem isC1Domain_smul (hc : c ≠ 0) (h : IsC1Domain K) : IsC1Domain (c • K) := by
  refine ⟨h.isCompact.smul c, h.nonempty.smul_set, fun x hx ↦ ?_⟩
  rw [frontier_smul_set hc, mem_smul_set_iff_inv_smul_mem₀ hc] at hx
  obtain ⟨ρ, hρ, hρ0, hρK⟩ := h.exists_defining _ hx
  set L : E n →L[ℝ] E n := c⁻¹ • ContinuousLinearMap.id ℝ (E n)
  have hLx : ∀ y, L y = c⁻¹ • y := fun y ↦ rfl
  refine ⟨ρ ∘ L, hρ.comp x L.contDiff.contDiffAt, ?_, ?_⟩
  · have hd : DifferentiableAt ℝ ρ (L x) := hρ.differentiableAt one_ne_zero
    rw [fderiv_comp x hd L.differentiableAt, L.fderiv]
    intro h0
    refine hρ0 (ContinuousLinearMap.ext fun y ↦ ?_)
    have := congrArg (fun T : E n →L[ℝ] ℝ ↦ T (c • y)) h0
    simp only [ContinuousLinearMap.comp_apply, hLx, inv_smul_smul₀ hc] at this
    exact this
  · have : Tendsto L (𝓝 x) (𝓝 (c⁻¹ • x)) := L.continuous.tendsto x
    filter_upwards [this.eventually hρK] with y hy
    rw [mem_smul_set_iff_inv_smul_mem₀ hc]
    exact hy

end StableSampling
