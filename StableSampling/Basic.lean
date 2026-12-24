/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.Defs
public import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
public import TauCeti.Analysis.Distribution.TemperedDistribution.Regularization
public import TauCeti.Analysis.Convolution.Young
public import TauCeti.Analysis.Fourier.Continuous

/-!
# Functions with compact spectrum

The reproducing formula `f = f ⋆ θ` and its consequences.

The spectral condition `HasSpectrumIn` is stated with compactly supported test functions; for
`f ∈ Lᵖ` it extends to all Schwartz functions (`HasSpectrumIn.integral_eq_zero`). The reproducing
formula follows from this and Fubini's theorem, and smoothness of `f` from the fact that
`conv f θ` is the convolution of the tempered distribution `f` with `θ`
(`TemperedDistribution.schwartzConvolution`).

## Implementation notes

* `fourierInv_mem_PW` excludes `p = 0`, since `MemLp f 0` asks for a support of finite measure.
* The compactness of `K` is not needed for the reproducing formula once it holds near `K`.
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

variable {n : ℕ} {p q : ℝ≥0∞} {K L U : Set (E n)}

/-- A function of `Lᵖ`, `1 ≤ p`, times a Schwartz function is integrable. -/
private theorem integrable_mul_schwartz (hp : 1 ≤ p) {f : E n → ℂ} (hf : MemLp f p volume)
    (ψ : 𝓢(E n, ℂ)) : Integrable (fun x ↦ f x * ψ x) := by
  have : p.HolderConjugate (1 - p⁻¹)⁻¹ := ENNReal.HolderConjugate.inv_one_sub_inv' hp
  have hq : (1 - p⁻¹)⁻¹ ≠ 0 :=
    (zero_lt_one.trans_le (ENNReal.one_le_inv.2 tsub_le_self)).ne'
  exact hf.integrable_mul (ψ.memLp (1 - p⁻¹)⁻¹ hq)

/-- Hölder's inequality for the integral of a product. -/
private theorem eNorm_integral_mul_le (hp : 1 ≤ p) {f g : E n → ℂ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    ‖∫ x, f x * g x‖ₑ ≤ eLpNorm f p volume * eLpNorm g (1 - p⁻¹)⁻¹ volume := by
  have : p.HolderConjugate (1 - p⁻¹)⁻¹ := ENNReal.HolderConjugate.inv_one_sub_inv' hp
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have h1 : AEStronglyMeasurable (f • g) volume := hf.smul hg
  have h2 : (∫⁻ x, ‖f x * g x‖ₑ) = eLpNorm (f • g) 1 volume := by
    rw [eLpNorm_one_eq_lintegral_eNorm h1]
    rfl
  rw [h2]
  exact eLpNorm_smul_le_mul_eLpNorm hf hg

theorem zero_mem_PW : (0 : E n → ℂ) ∈ PW p K :=
  ⟨continuous_const, MemLp.zero, fun φ _ _ ↦ by simp⟩

theorem PW_add (hp : 1 ≤ p) {f g : E n → ℂ} (hf : f ∈ PW p K) (hg : g ∈ PW p K) :
    f + g ∈ PW p K := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, fun φ hφ hd ↦ ?_⟩
  have h1 := integrable_mul_schwartz hp hf.2.1 (𝓕 φ)
  have h2 := integrable_mul_schwartz hp hg.2.1 (𝓕 φ)
  rw [SchwartzMap.fourier_coe] at h1 h2
  simp only [Pi.add_apply, add_mul]
  rw [integral_add h1 h2, hf.2.2 φ hφ hd, hg.2.2 φ hφ hd, add_zero]

theorem PW_sub (hp : 1 ≤ p) {f g : E n → ℂ} (hf : f ∈ PW p K) (hg : g ∈ PW p K) :
    f - g ∈ PW p K := by
  refine ⟨hf.1.sub hg.1, hf.2.1.sub hg.2.1, fun φ hφ hd ↦ ?_⟩
  have h1 := integrable_mul_schwartz hp hf.2.1 (𝓕 φ)
  have h2 := integrable_mul_schwartz hp hg.2.1 (𝓕 φ)
  rw [SchwartzMap.fourier_coe] at h1 h2
  simp only [Pi.sub_apply, sub_mul]
  rw [integral_sub h1 h2, hf.2.2 φ hφ hd, hg.2.2 φ hφ hd, sub_zero]

theorem PW_smul (c : ℂ) {f : E n → ℂ} (hf : f ∈ PW p K) : c • f ∈ PW p K := by
  refine ⟨hf.1.const_smul c, hf.2.1.const_smul c, fun φ hφ hd ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [integral_const_mul, hf.2.2 φ hφ hd, mul_zero]

/-- The tempered distribution of an `Lᵖ` function, evaluated on a Schwartz function. -/
private theorem toTemperedDistribution_toLp_apply [Fact (1 ≤ p)] {f : E n → ℂ}
    (hf : MemLp f p volume) (ψ : 𝓢(E n, ℂ)) :
    (hf.toLp f : 𝓢'(E n, ℂ)) ψ = ∫ x, f x * ψ x := by
  rw [Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, smul_eq_mul, mul_comm]

/-- The spectral condition for Schwartz functions that do not have compact support. -/
theorem HasSpectrumIn.integral_eq_zero {f : E n → ℂ} (hp : 1 ≤ p) (hf : MemLp f p volume)
    (h : HasSpectrumIn f K) (φ : 𝓢(E n, ℂ)) (hφ : Disjoint (tsupport φ) K) :
    ∫ x, f x * 𝓕 (φ : E n → ℂ) x = 0 := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  let b : ContDiffBump (0 : E n) := ⟨1, 2, one_pos, one_lt_two⟩
  set T : 𝓢'(E n, ℂ) := (hf.toLp f : 𝓢'(E n, ℂ))
  set Φ : ℝ → 𝓢(E n, ℂ) := fun R ↦
    SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (b (R⁻¹ • ξ) : ℂ)) φ
  have hΦ : Tendsto Φ atTop (𝓝 φ) :=
    SchwartzMap.tendsto_smulLeftCLM_contDiffBump tendsto_id b φ
  have hT : Tendsto (fun R ↦ T (𝓕 (Φ R))) atTop (𝓝 (T (𝓕 φ))) :=
    ((T.continuous.comp (FourierTransform.fourierCLM ℂ 𝓢(E n, ℂ)).continuous).tendsto φ).comp hΦ
  have h0 : ∀ᶠ R in atTop, T (𝓕 (Φ R)) = 0 := by
    filter_upwards [eventually_ne_atTop 0] with R hR
    have hb : (fun ξ ↦ b (R⁻¹ • ξ)).HasTemperateGrowth :=
      (b.hasCompactSupport.comp_smul (inv_ne_zero hR)).hasTemperateGrowth
        (b.contDiff.comp (contDiff_const_smul R⁻¹))
    have hbc : (fun ξ ↦ (b (R⁻¹ • ξ) : ℂ)).HasTemperateGrowth :=
      Complex.ofRealCLM.hasTemperateGrowth.comp hb
    have happ : ⇑(Φ R) = fun ξ ↦ (b (R⁻¹ • ξ) : ℂ) * φ ξ :=
      funext fun ξ ↦ SchwartzMap.smulLeftCLM_apply_apply hbc φ ξ
    have hc : HasCompactSupport (Φ R) := by
      rw [happ]
      exact ((b.hasCompactSupport.comp_smul (inv_ne_zero hR)).comp_left
        Complex.ofReal_zero).mul_right
    have hs : tsupport (Φ R) ⊆ tsupport φ := by
      rw [happ]
      exact tsupport_mul_subset_right
    rw [toTemperedDistribution_toLp_apply, SchwartzMap.fourier_coe]
    exact h (Φ R) hc (hφ.mono_left hs)
  have := tendsto_nhds_unique (hT.congr' h0) tendsto_const_nhds
  rwa [toTemperedDistribution_toLp_apply, SchwartzMap.fourier_coe] at this

/-- A Schwartz function with Fourier transform equal to one near `K` and supported in `U`. -/
theorem exists_reproducing (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ θ : 𝓢(E n, ℂ), HasCompactSupport (𝓕 (θ : E n → ℂ)) ∧ tsupport (𝓕 (θ : E n → ℂ)) ⊆ U ∧
      ∀ᶠ ξ in 𝓝ˢ K, 𝓕 (θ : E n → ℂ) ξ = 1 := by
  obtain ⟨χ, hχc, hχU, hχ1⟩ := hK.exists_schwartzMap_cutoff hU hKU
  have h : 𝓕 ((𝓕⁻ χ : 𝓢(E n, ℂ)) : E n → ℂ) = χ := by
    rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
  exact ⟨𝓕⁻ χ, by rwa [h], by rwa [h], by rwa [h]⟩

/-- The convolution of `f` with a Schwartz function. -/
def conv (f : E n → ℂ) (θ : 𝓢(E n, ℂ)) (x : E n) : ℂ := ∫ y, f y * θ (x - y)

/-- `conv` is a convolution in the sense of Mathlib. -/
private theorem conv_eq_convolution (f : E n → ℂ) (θ : 𝓢(E n, ℂ)) :
    conv f θ =
      convolution (θ : E n → ℂ) f (ContinuousLinearMap.lsmul ℂ ℂ) volume := by
  funext x
  rw [convolution_eq_swap]
  simp [conv, mul_comm]

/-- For `f ∈ Lᵖ`, `conv f θ` is the convolution of the tempered distribution `f` with `θ`. -/
private theorem conv_eq_schwartzConvolution [Fact (1 ≤ p)] {f : E n → ℂ} (hf : MemLp f p volume)
    (θ : 𝓢(E n, ℂ)) :
    conv f θ = TemperedDistribution.schwartzConvolution (hf.toLp f : 𝓢'(E n, ℂ)) θ := by
  funext x
  rw [TemperedDistribution.schwartzConvolution_apply, toTemperedDistribution_toLp_apply]
  simp [conv]

private theorem hasTemperateGrowth_conv (hp : 1 ≤ p) {f : E n → ℂ} (hf : MemLp f p volume)
    (θ : 𝓢(E n, ℂ)) : (conv f θ).HasTemperateGrowth := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  rw [conv_eq_schwartzConvolution hf]
  exact TemperedDistribution.hasTemperateGrowth_schwartzConvolution _ θ

private theorem continuous_conv (hp : 1 ≤ p) {f : E n → ℂ} (hf : MemLp f p volume)
    (θ : 𝓢(E n, ℂ)) : Continuous (conv f θ) :=
  (hasTemperateGrowth_conv hp hf θ).1.continuous

theorem eLpNorm_conv_le (hp : 1 ≤ p) {f : E n → ℂ} (hf : MemLp f p volume) (θ : 𝓢(E n, ℂ)) :
    eLpNorm (conv f θ) p volume ≤ eLpNorm θ 1 volume * eLpNorm f p volume := by
  rw [conv_eq_convolution]
  refine (MeasureTheory.eLpNorm_convolution_le _ θ.continuous.aestronglyMeasurable
    hf.aestronglyMeasurable hp).trans ?_
  rw [mul_assoc]
  refine mul_le_of_le_one_left' ?_
  simp [eNorm_eq_nnNorm]

private theorem memLp_conv (hp : 1 ≤ p) {f : E n → ℂ} (hf : MemLp f p volume)
    (θ : 𝓢(E n, ℂ)) : MemLp (conv f θ) p volume := by
  have h : eLpNorm (conv f θ) p volume < ∞ :=
    (eLpNorm_conv_le hp hf θ).trans_lt
      (ENNReal.mul_lt_top (θ.eLpNorm_lt_top 1 volume) hf.eLpNorm_lt_top)
  exact (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2 h

/-- The Fourier transform of a translate. -/
private theorem fourier_comp_add (g : E n → ℂ) (v x : E n) :
    𝓕 (fun ξ ↦ g (ξ + v)) x = Real.fourierChar ⟪v, x⟫ * 𝓕 g x := by
  simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul]
  rw [← integral_const_mul,
    ← integral_add_right_eq_self (fun η ↦ (Real.fourierChar ⟪v, x⟫ : ℂ) *
      ((Real.fourierChar (-⟪η, x⟫) : ℂ) * g η)) v]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only
  rw [← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_add_left]
  congr 4
  ring

/-- The inverse Fourier transform of a translate. -/
private theorem fourierInv_comp_add (g : E n → ℂ) (v x : E n) :
    𝓕⁻ (fun ξ ↦ g (ξ + v)) x = Real.fourierChar (-⟪v, x⟫) * 𝓕⁻ g x := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg, fourier_comp_add,
    inner_neg_right]

/-- The integral of a convolution against a Fourier transform. -/
private theorem integral_conv_mul_fourier (hp : 1 ≤ p) {f : E n → ℂ} (hf : MemLp f p volume)
    (θ φ : 𝓢(E n, ℂ)) :
    ∫ x, conv f θ x * 𝓕 (φ : E n → ℂ) x =
      ∫ y, f y * 𝓕 ((SchwartzMap.smulLeftCLM ℂ (𝓕 (θ : E n → ℂ)) φ : 𝓢(E n, ℂ)) :
        E n → ℂ) y := by
  have hg : (𝓕 (θ : E n → ℂ)).HasTemperateGrowth := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 θ).hasTemperateGrowth
  set ψ : 𝓢(E n, ℂ) := 𝓕 φ
  have hψ : 𝓕 (φ : E n → ℂ) = ψ := (SchwartzMap.fourier_coe φ).symm
  have hF : Integrable (Function.uncurry fun x y ↦ f y * θ (x - y) * ψ x)
      (volume.prod volume) := by
    have hm : AEStronglyMeasurable (Function.uncurry fun x y ↦ f y * θ (x - y) * ψ x)
        (volume.prod volume) :=
      (hf.aestronglyMeasurable.comp_snd.mul
        (θ.continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable).mul
        (ψ.continuous.comp continuous_fst).aestronglyMeasurable
    refine (integrable_prod_iff hm).2 ⟨.of_forall fun x ↦ ?_, ?_⟩
    · have := integrable_mul_schwartz hp hf (SchwartzMap.reflectTranslateCLM ℂ x θ)
      simp only [SchwartzMap.reflectTranslateCLM_apply] at this
      exact this.mul_const (ψ x)
    · set H : E n → ℝ := convolution (fun t ↦ ‖θ t‖) (fun t ↦ ‖f t‖)
        (ContinuousLinearMap.lsmul ℝ ℝ) volume
      have hH : MemLp H p volume := by
        have hb : eLpNorm H p volume < ∞ := by
          refine (MeasureTheory.eLpNorm_convolution_le _
            θ.continuous.norm.aestronglyMeasurable hf.aestronglyMeasurable.norm hp).trans_lt ?_
          rw [eLpNorm_norm _ θ.continuous.aestronglyMeasurable,
            eLpNorm_norm _ hf.aestronglyMeasurable]
          exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (θ.eLpNorm_lt_top 1 volume))
            hf.eLpNorm_lt_top
        exact (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2 hb
      have : p.HolderConjugate (1 - p⁻¹)⁻¹ := ENNReal.HolderConjugate.inv_one_sub_inv' hp
      have hq : (1 - p⁻¹)⁻¹ ≠ 0 :=
        (zero_lt_one.trans_le (ENNReal.one_le_inv.2 tsub_le_self)).ne'
      have hi := hH.integrable_mul ((ψ.memLp (1 - p⁻¹)⁻¹ hq).norm)
      refine hi.congr (.of_forall fun x ↦ ?_)
      have : H x = ∫ y, ‖θ (x - y)‖ * ‖f y‖ := by
        simp only [H, convolution_eq_swap, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      simp only [Function.uncurry_apply_pair, Pi.mul_apply, norm_mul]
      rw [this, ← integral_mul_const]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      ring
  have hinner : ∀ y, ∫ x, θ (x - y) * ψ x =
      𝓕 ((SchwartzMap.smulLeftCLM ℂ (𝓕 (θ : E n → ℂ)) φ : 𝓢(E n, ℂ)) : E n → ℂ) y := by
    intro y
    set τ : 𝓢(E n, ℂ) := SchwartzMap.compSubConstCLM ℂ y θ
    have h1 := SchwartzMap.integral_fourier_mul_eq τ φ
    have h2 : ∀ ξ, (𝓕 τ) ξ = Real.fourierChar (-⟪y, ξ⟫) * 𝓕 (θ : E n → ℂ) ξ := by
      intro ξ
      have : (τ : E n → ℂ) = fun x ↦ θ (x + -y) := by
        funext x
        simp [τ, sub_eq_add_neg]
      rw [SchwartzMap.fourier_coe, this, fourier_comp_add, inner_neg_left]
    have h3 : ∫ x, θ (x - y) * ψ x = ∫ x, τ x * (𝓕 φ) x := by simp [τ, ψ]
    rw [h3, ← h1, Real.fourier_eq]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp only [h2, Circle.smul_def, smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply hg]
    rw [real_inner_comm y ξ, mul_assoc]
  rw [hψ]
  calc ∫ x, conv f θ x * ψ x = ∫ x, ∫ y, f y * θ (x - y) * ψ x := by
        simp only [conv, ← integral_mul_const]
    _ = ∫ y, ∫ x, f y * θ (x - y) * ψ x := integral_integral_swap hF
    _ = _ := by
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        simp only [mul_assoc]
        rw [integral_const_mul, hinner]

/-- The reproducing formula almost everywhere, for any set `K`. -/
private theorem ae_eq_conv (hp : 1 ≤ p) {f : E n → ℂ} (hf : MemLp f p volume)
    (h : HasSpectrumIn f K) (θ : 𝓢(E n, ℂ)) (hθ : ∀ᶠ ξ in 𝓝ˢ K, 𝓕 (θ : E n → ℂ) ξ = 1) :
    f =ᵐ[volume] conv f θ := by
  have hg : (𝓕 (θ : E n → ℂ)).HasTemperateGrowth := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 θ).hasTemperateGrowth
  have key : ∀ φ : 𝓢(E n, ℂ), ∫ x, f x * 𝓕 (φ : E n → ℂ) x =
      ∫ x, conv f θ x * 𝓕 (φ : E n → ℂ) x := by
    intro φ
    set χ : 𝓢(E n, ℂ) := SchwartzMap.smulLeftCLM ℂ (𝓕 (θ : E n → ℂ)) φ with hχ
    have hd : Disjoint (tsupport (φ - χ : 𝓢(E n, ℂ))) K := by
      rw [Set.disjoint_right]
      intro ξ hξ
      rw [notMem_tsupport_iff_eventuallyEq]
      filter_upwards [hθ.filter_mono (nhds_le_nhdsSet hξ)] with η hη
      simp [hχ, SchwartzMap.smulLeftCLM_apply_apply hg, hη]
    have h0 := h.integral_eq_zero hp hf (φ - χ) hd
    have h1 := integrable_mul_schwartz hp hf (𝓕 φ)
    have h2 := integrable_mul_schwartz hp hf (𝓕 χ)
    have h3 : 𝓕 ((φ - χ : 𝓢(E n, ℂ)) : E n → ℂ) = fun x ↦ (𝓕 φ) x - (𝓕 χ) x := by
      rw [← SchwartzMap.fourier_coe,
        ← SchwartzMap.fourierTransformCLM_apply ℂ, map_sub]
      rfl
    simp only [h3, mul_sub] at h0
    rw [integral_sub h1 h2, sub_eq_zero] at h0
    rw [integral_conv_mul_fourier hp hf θ φ, ← hχ]
    simpa only [SchwartzMap.fourier_coe] using h0
  refine ae_eq_of_integral_contDiff_smul_eq (hf.locallyIntegrable hp)
    (continuous_conv hp hf θ).locallyIntegrable fun g hg hgc ↦ ?_
  have hc : HasCompactSupport fun x ↦ (g x : ℂ) := hgc.comp_left Complex.ofReal_zero
  have hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x ↦ (g x : ℂ) :=
    Complex.ofRealCLM.contDiff.comp hg
  set G : 𝓢(E n, ℂ) := hc.toSchwartzMap hd
  have hG : 𝓕 ((𝓕⁻ G : 𝓢(E n, ℂ)) : E n → ℂ) = fun x ↦ (g x : ℂ) := by
    rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
    exact funext (hc.toSchwartzMap_toFun hd)
  have := key (𝓕⁻ G)
  simp only [hG] at this
  simpa only [Complex.real_smul, mul_comm] using this

/-- **Reproducing formula** `f = f ⋆ θ` (5.1). -/
theorem eq_integral_of_mem_PW (hp : 1 ≤ p) {f : E n → ℂ} (hf : f ∈ PW p K)
    (θ : 𝓢(E n, ℂ)) (hθ : ∀ᶠ ξ in 𝓝ˢ K, 𝓕 (θ : E n → ℂ) ξ = 1) (x : E n) :
    f x = ∫ y, f y * θ (x - y) :=
  congrFun ((hf.1.ae_eq_iff_eq volume (continuous_conv hp hf.2.1 θ)).1
    (ae_eq_conv hp hf.2.1 hf.2.2 θ hθ)) x

/-- A function of `L^p` with compact spectrum has a representative in `E_K^p`. -/
theorem exists_mem_PW_ae_eq (hp : 1 ≤ p) (hK : IsCompact K) {f : E n → ℂ} (hf : MemLp f p volume)
    (h : HasSpectrumIn f K) : ∃ g ∈ PW p K, g =ᵐ[volume] f := by
  obtain ⟨θ, -, -, hθ⟩ := exists_reproducing hK isOpen_univ (subset_univ K)
  have he := ae_eq_conv hp hf h θ hθ
  refine ⟨conv f θ, ⟨continuous_conv hp hf θ, memLp_conv hp hf θ, fun φ hφ hd ↦ ?_⟩, he.symm⟩
  rw [← h φ hφ hd]
  refine integral_congr_ae ?_
  filter_upwards [he] with x hx
  rw [hx]

/-- A function of `E_K^p` is the convolution with a reproducing kernel. -/
private theorem eq_conv_of_mem_PW (hp : 1 ≤ p) {f : E n → ℂ} (hf : f ∈ PW p K)
    (θ : 𝓢(E n, ℂ)) (hθ : ∀ᶠ ξ in 𝓝ˢ K, 𝓕 (θ : E n → ℂ) ξ = 1) : f = conv f θ :=
  funext fun x ↦ eq_integral_of_mem_PW hp hf θ hθ x

/-- Hölder's inequality for `conv`. -/
private theorem eNorm_conv_le (hp : 1 ≤ p) {f : E n → ℂ} (hf : MemLp f p volume)
    (θ : 𝓢(E n, ℂ)) (x : E n) :
    ‖conv f θ x‖ₑ ≤ eLpNorm θ (1 - p⁻¹)⁻¹ volume * eLpNorm f p volume := by
  set τ : 𝓢(E n, ℂ) := SchwartzMap.reflectTranslateCLM ℂ x θ with hτ
  have h1 : conv f θ x = ∫ y, f y * τ y := by simp [conv, hτ]
  have h2 : eLpNorm τ (1 - p⁻¹)⁻¹ volume = eLpNorm θ (1 - p⁻¹)⁻¹ volume := by
    have : (τ : E n → ℂ) = θ ∘ fun y ↦ x - y := by
      funext y
      simp [hτ]
    rw [this]
    exact eLpNorm_comp_measurePreserving θ.continuous.aestronglyMeasurable
      (Measure.measurePreserving_sub_left volume x)
  rw [h1, mul_comm, ← h2]
  exact eNorm_integral_mul_le hp hf.aestronglyMeasurable τ.continuous.aestronglyMeasurable

/-- The functions of `E_K^p` are bounded by their `L^p` norm. -/
theorem exists_norm_le_of_mem_PW (hp : 1 ≤ p) (hK : IsCompact K) :
    ∃ C : ℝ≥0, ∀ f ∈ PW p K, ∀ x, ‖f x‖ₑ ≤ C * eLpNorm f p volume := by
  obtain ⟨θ, -, -, hθ⟩ := exists_reproducing hK isOpen_univ (subset_univ K)
  refine ⟨(eLpNorm θ (1 - p⁻¹)⁻¹ volume).toNNReal, fun f hf x ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (θ.eLpNorm_lt_top _ volume).ne, eq_conv_of_mem_PW hp hf θ hθ]
  rw [← eq_conv_of_mem_PW hp hf θ hθ]
  conv_lhs => rw [eq_conv_of_mem_PW hp hf θ hθ]
  exact eNorm_conv_le hp hf.2.1 θ x

/-- The functions of the unit ball of `E_K^p` are uniformly Lipschitz. -/
theorem exists_norm_sub_le_of_mem_PW (hp : 1 ≤ p) (hK : IsCompact K) :
    ∃ C : ℝ≥0, ∀ f ∈ PW p K, ∀ x y, ‖f x - f y‖ₑ ≤ C * ‖x - y‖ₑ * eLpNorm f p volume := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨θ, -, -, hθ⟩ := exists_reproducing hK isOpen_univ (subset_univ K)
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let c : Fin n → ℝ≥0 := fun i ↦
    (eLpNorm (LineDeriv.lineDerivOp (e i) θ : 𝓢(E n, ℂ)) (1 - p⁻¹)⁻¹ volume).toNNReal
  refine ⟨∑ i, c i, fun f hf x y ↦ ?_⟩
  set N : ℝ≥0 := (eLpNorm f p volume).toNNReal
  have hN' : (N : ℝ≥0∞) = eLpNorm f p volume := ENNReal.coe_toNNReal hf.2.1.eLpNorm_ne_top
  have hfs : f = TemperedDistribution.schwartzConvolution (hf.2.1.toLp f : 𝓢'(E n, ℂ)) θ :=
    (eq_conv_of_mem_PW hp hf θ hθ).trans (conv_eq_schwartzConvolution hf.2.1 θ)
  have hdiff : Differentiable ℝ f := by
    rw [eq_conv_of_mem_PW hp hf θ hθ]
    exact (hasTemperateGrowth_conv hp hf.2.1 θ).1.differentiable (by simp)
  have hpart : ∀ z i, ‖fderiv ℝ f z (e i)‖ ≤ c i * N := by
    intro z i
    have h1 : fderiv ℝ f z (e i) = conv f (LineDeriv.lineDerivOp (e i) θ) z := by
      rw [conv_eq_schwartzConvolution hf.2.1,
        ← TemperedDistribution.fderiv_schwartzConvolution_apply, ← hfs]
    have h2 := eNorm_conv_le hp hf.2.1 (LineDeriv.lineDerivOp (e i) θ) z
    rw [← h1, ← hN', ← ENNReal.coe_toNNReal
      ((LineDeriv.lineDerivOp (e i) θ : 𝓢(E n, ℂ)).eLpNorm_lt_top _ volume).ne,
      eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe] at h2
    exact_mod_cast h2
  have hbound : ∀ z, ‖fderiv ℝ f z‖ ≤ (∑ i, c i : ℝ≥0) * N := by
    intro z
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    conv_lhs => rw [← e.sum_repr v]
    rw [map_sum, NNReal.coe_sum, Finset.sum_mul, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ ↦ ?_
    rw [map_smul, norm_smul, mul_comm]
    exact mul_le_mul (hpart z i) (by simpa [e] using PiLp.norm_apply_le v i)
      (norm_nonneg _) (by positivity)
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f)
    (fun z _ ↦ hdiff z) (fun z _ ↦ hbound z) (mem_univ y) (mem_univ x)
  rw [← hN', eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← ENNReal.coe_mul, ← ENNReal.coe_mul,
    ENNReal.coe_le_coe, mul_right_comm]
  exact_mod_cast h

/-- `E_K^p ⊆ E_K^q` for `p ≤ q`. -/
theorem PW_mono_exponent (hp : 1 ≤ p) (hpq : p ≤ q) (hK : IsCompact K) :
    PW p K ⊆ PW q K := by
  intro f hf
  obtain ⟨C, hC⟩ := exists_norm_le_of_mem_PW hp hK
  refine ⟨hf.1, ?_, hf.2.2⟩
  set M : ℝ≥0∞ := C * eLpNorm f p volume
  have hMt : M ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top hf.2.1.eLpNorm_ne_top
  have hfm : AEStronglyMeasurable f volume := hf.1.aestronglyMeasurable
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (hp.trans hpq)).ne'
  rcases eq_or_ne q ∞ with rfl | hq
  · refine memLp_top_of_bound hfm M.toReal (.of_forall fun x ↦ ?_)
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono hMt (hC f hf x)
  have hpt : p ≠ ∞ := ne_top_of_le_ne_top hq hpq
  have hpq' : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq hpq
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  refine (memLp_iff_eLpNorm_of_ne_zero hq0).2
    ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq0 hq hfm).2 ?_)
  have hfin := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hpt hfm).1
    hf.2.1.eLpNorm_lt_top
  have hle : ∀ x, ‖f x‖ₑ ^ q.toReal ≤ M ^ (q.toReal - p.toReal) * ‖f x‖ₑ ^ p.toReal := by
    intro x
    calc ‖f x‖ₑ ^ q.toReal = ‖f x‖ₑ ^ (q.toReal - p.toReal) * ‖f x‖ₑ ^ p.toReal := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 hpq') hp'.le, sub_add_cancel]
      _ ≤ _ := by
          gcongr
          exact hC f hf x
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hpq') hMt)]
  exact ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.2 hpq') hMt) hfin

theorem PW_mono_set (hKL : K ⊆ L) : PW p K ⊆ PW p L :=
  fun _ hf ↦ ⟨hf.1, hf.2.1, fun φ hφ hd ↦ hf.2.2 φ hφ (hd.mono_right hKL)⟩

/-- The Fourier transform of a Schwartz function with spectrum in `K` is supported in `K`. -/
theorem tsupport_fourier_subset (hK : IsClosed K) (f : 𝓢(E n, ℂ)) (h : HasSpectrumIn f K) :
    tsupport (𝓕 (f : E n → ℂ)) ⊆ K := by
  refine closure_minimal (fun ξ hξ ↦ ?_) hK
  by_contra hξK
  have hc : Continuous (𝓕 (f : E n → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 f).continuous
  have hae : ∀ᵐ x, x ∈ Kᶜ → 𝓕 (f : E n → ℂ) x = 0 := by
    refine hK.isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hc.locallyIntegrable.locallyIntegrableOn _) fun g hg hgc hgs ↦ ?_
    have hc' : HasCompactSupport fun x ↦ (g x : ℂ) := hgc.comp_left Complex.ofReal_zero
    have hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x ↦ (g x : ℂ) :=
      Complex.ofRealCLM.contDiff.comp hg
    set G : 𝓢(E n, ℂ) := hc'.toSchwartzMap hd
    have hG : (G : E n → ℂ) = fun x ↦ (g x : ℂ) := funext (hc'.toSchwartzMap_toFun hd)
    have hGs : tsupport (G : E n → ℂ) ⊆ Kᶜ := by
      rw [hG]
      exact (tsupport_comp_subset Complex.ofReal_zero g).trans hgs
    have h0 := h G (by rwa [hG]) (subset_compl_iff_disjoint_right.1 hGs)
    have h1 := SchwartzMap.integral_fourier_mul_eq f G
    simp only [SchwartzMap.fourier_coe] at h1
    rw [h0, hG] at h1
    simpa only [Complex.real_smul, mul_comm] using h1
  have heq : EqOn (𝓕 (f : E n → ℂ)) 0 Kᶜ := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume)
      ((ae_restrict_iff' hK.isOpen_compl.measurableSet).2 ?_)
      hK.isOpen_compl hc.continuousOn continuousOn_const
    exact hae
  exact hξ (heq hξK)

/-- The convolution localizes the spectrum. -/
theorem conv_mem_PW (hp : 1 ≤ p) {f : E n → ℂ} (hf : MemLp f p volume)
    (h : HasSpectrumIn f L) (θ : 𝓢(E n, ℂ)) :
    conv f θ ∈ PW p (L ∩ tsupport (𝓕 (θ : E n → ℂ))) := by
  refine ⟨continuous_conv hp hf θ, memLp_conv hp hf θ, fun φ hφ hd ↦ ?_⟩
  have hg : (𝓕 (θ : E n → ℂ)).HasTemperateGrowth := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 θ).hasTemperateGrowth
  rw [integral_conv_mul_fourier hp hf θ φ]
  set χ : 𝓢(E n, ℂ) := SchwartzMap.smulLeftCLM ℂ (𝓕 (θ : E n → ℂ)) φ
  have hχ : (χ : E n → ℂ) = fun ξ ↦ 𝓕 (θ : E n → ℂ) ξ * φ ξ :=
    funext fun ξ ↦ SchwartzMap.smulLeftCLM_apply_apply hg φ ξ
  refine h χ ?_ ?_
  · rw [hχ]
    exact hφ.mul_left
  · rw [hχ, Set.disjoint_left]
    intro ξ hξ hL
    exact Set.disjoint_left.1 hd (tsupport_mul_subset_right hξ)
      ⟨hL, tsupport_mul_subset_left hξ⟩

/-- The convolution multiplies the Fourier transform by `𝓕 θ`. -/
theorem conv_fourierInv {H : E n → ℂ} (hH : Integrable H) (θ : 𝓢(E n, ℂ)) :
    conv (𝓕⁻ H) θ = 𝓕⁻ (fun ξ ↦ H ξ * 𝓕 (θ : E n → ℂ) ξ) := by
  funext x
  set τ : 𝓢(E n, ℂ) := SchwartzMap.reflectTranslateCLM ℂ x θ with hτ
  have hτ' : (τ : E n → ℂ) = fun y ↦ θ (x - y) := by
    funext y
    simp [hτ]
  have hinv : ∀ ξ, 𝓕⁻ (τ : E n → ℂ) ξ =
      Real.fourierChar ⟪ξ, x⟫ * 𝓕 (θ : E n → ℂ) ξ := by
    intro ξ
    rw [Real.fourierInv_eq, Real.fourier_eq,
      ← integral_sub_left_eq_self (fun y ↦ Real.fourierChar ⟪y, ξ⟫ • τ y) volume x,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [hτ', sub_sub_cancel, Circle.smul_def, smul_eq_mul]
    rw [← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_sub_left,
      sub_eq_add_neg, real_inner_comm x ξ]
  have h := hH.integral_bilin_fourierInv_eq τ.integrable (ContinuousLinearMap.mul ℂ ℂ)
  simp only [ContinuousLinearMap.mul_apply', hinv] at h
  have h1 : conv (𝓕⁻ H) θ x = ∫ y, 𝓕⁻ H y * τ y := by simp [conv, hτ']
  rw [h1, h, Real.fourierInv_eq]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only [Circle.smul_def, smul_eq_mul]
  ring

/-- Every function has its spectrum in the whole space. -/
theorem hasSpectrumIn_univ (f : E n → ℂ) : HasSpectrumIn f univ := by
  intro φ _ h
  rw [disjoint_univ, tsupport_eq_empty_iff] at h
  have : 𝓕 (0 : E n → ℂ) = 0 := by
    ext x
    simp [Real.fourier_eq]
  simp [h, this]

/-- A modulation translates the spectrum. -/
theorem HasSpectrumIn.modulate {f : E n → ℂ} (h : HasSpectrumIn f K) (v : E n) :
    HasSpectrumIn (fun x ↦ Real.fourierChar ⟪v, x⟫ * f x) ((v + ·) '' K) := by
  intro φ hφ hd
  set χ : 𝓢(E n, ℂ) := SchwartzMap.compSubConstCLM ℂ (-v) φ with hχ
  have hχ' : (χ : E n → ℂ) = φ ∘ Homeomorph.addRight v := by
    funext x
    simp [hχ]
  have h1 := h χ (by rw [hχ']; exact hφ.comp_homeomorph _) (by
    rw [hχ', tsupport_comp_eq_preimage, Set.disjoint_left]
    intro ξ hξ hK
    exact Set.disjoint_left.1 hd hξ ⟨ξ, hK, add_comm _ _⟩)
  rw [← h1]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have h2 : 𝓕 (χ : E n → ℂ) x = Real.fourierChar ⟪v, x⟫ * 𝓕 (φ : E n → ℂ) x := by
    rw [hχ']
    exact fourier_comp_add _ v x
  simp only [h2]
  ring

/-- A translation does not change the spectrum. -/
theorem HasSpectrumIn.translate {f : E n → ℂ} (h : HasSpectrumIn f K) (y : E n) :
    HasSpectrumIn (fun x ↦ f (x - y)) K := by
  intro φ hφ hd
  set χ : 𝓢(E n, ℂ) := 𝓕⁻ (SchwartzMap.compSubConstCLM ℂ (-y) (𝓕 φ)) with hχ
  have hF : 𝓕 (χ : E n → ℂ) = fun x ↦ 𝓕 (φ : E n → ℂ) (x + y) := by
    rw [← SchwartzMap.fourier_coe, hχ, FourierTransform.fourier_fourierInv_eq]
    funext x
    simp [SchwartzMap.fourier_coe]
  have hχ' : (χ : E n → ℂ) = fun ξ ↦ (Real.fourierChar (-⟪y, ξ⟫) : ℂ) * φ ξ := by
    funext ξ
    have h1 : (SchwartzMap.compSubConstCLM ℂ (-y) (𝓕 φ) : E n → ℂ) =
        fun x ↦ (𝓕 φ) (x + y) := by
      funext x
      simp
    have h2 : 𝓕⁻ ((𝓕 φ : 𝓢(E n, ℂ)) : E n → ℂ) = φ := by
      rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
    rw [hχ, SchwartzMap.fourierInv_coe, h1, fourierInv_comp_add, h2]
  have h0 := h χ (by rw [hχ']; exact hφ.mul_left) (by
    rw [hχ']
    exact hd.mono_left tsupport_mul_subset_right)
  rw [hF] at h0
  rw [← h0, ← integral_add_right_eq_self (fun x ↦ f (x - y) * 𝓕 (φ : E n → ℂ) x) y]
  simp only [add_sub_cancel_right]

/-- The spectrum of a product with a Schwartz function. -/
theorem HasSpectrumIn.mul_schwartz {f : E n → ℂ} (h : HasSpectrumIn f K) (g : 𝓢(E n, ℂ))
    (hg : HasCompactSupport (𝓕 (g : E n → ℂ))) :
    HasSpectrumIn (fun x ↦ f x * g x) (K + tsupport (𝓕 (g : E n → ℂ))) := by
  intro φ hφ hd
  set B := ContinuousLinearMap.mul ℂ ℂ
  set Φ : 𝓢(E n, ℂ) := SchwartzMap.convolution B (𝓕⁻ g) φ with hΦ
  have hF : ∀ x, 𝓕 (Φ : E n → ℂ) x = g x * 𝓕 (φ : E n → ℂ) x := by
    intro x
    rw [← SchwartzMap.fourier_coe, hΦ, SchwartzMap.fourier_convolution,
      FourierTransform.fourier_fourierInv_eq, ← SchwartzMap.fourier_coe]
    simp [B]
  set S : Set (E n) := tsupport φ + -tsupport (𝓕 (g : E n → ℂ))
  have hSc : IsCompact S := IsCompact.add hφ hg.isCompact.neg
  have hsupp : Function.support Φ ⊆ S := by
    intro ξ hξ
    by_contra hξS
    refine hξ ?_
    rw [hΦ, SchwartzMap.convolution_apply, convolution_def]
    refine integral_eq_zero_of_ae (.of_forall fun η ↦ ?_)
    by_contra h0
    rw [Pi.zero_apply] at h0
    have h1 : (𝓕⁻ g : 𝓢(E n, ℂ)) η ≠ 0 := fun h' ↦ h0 (by simp [h'])
    have h2 : φ (ξ - η) ≠ 0 := fun h' ↦ h0 (by simp [h'])
    have h3 : -η ∈ tsupport (𝓕 (g : E n → ℂ)) := by
      refine subset_tsupport _ ?_
      rwa [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg] at h1
    exact hξS ⟨ξ - η, subset_tsupport _ h2, η, by simpa using h3, sub_add_cancel _ _⟩
  have hts : tsupport Φ ⊆ S := closure_minimal hsupp hSc.isClosed
  have h0 := h Φ (hSc.of_isClosed_subset (isClosed_tsupport _) hts) (by
    refine Disjoint.mono_left hts (Set.disjoint_left.2 ?_)
    rintro _ ⟨a, ha, b, hb, rfl⟩ hK
    refine Set.disjoint_left.1 hd ha ⟨a + b, hK, -b, hb, ?_⟩
    exact add_neg_cancel_right a b)
  rw [← h0]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [hF]
  ring

/-- The product of a function with compact spectrum and a Schwartz function is a Schwartz
function. -/
theorem exists_schwartz_eq_mul (hp : 1 ≤ p) (hK : IsCompact K) {f : E n → ℂ} (hf : f ∈ PW p K)
    (h : 𝓢(E n, ℂ)) : ∃ g : 𝓢(E n, ℂ), ∀ x, g x = f x * h x := by
  obtain ⟨θ, -, -, hθ⟩ := exists_reproducing hK isOpen_univ (subset_univ K)
  have hfg : f.HasTemperateGrowth := by
    rw [eq_conv_of_mem_PW hp hf θ hθ]
    exact hasTemperateGrowth_conv hp hf.2.1 θ
  exact ⟨SchwartzMap.smulLeftCLM ℂ f h, fun x ↦ SchwartzMap.smulLeftCLM_apply_apply hfg h x⟩

/-- `E_K^p` is closed in `L^p`. -/
theorem exists_mem_PW_of_tendsto (hp : 1 ≤ p) (hK : IsCompact K) {f : ℕ → E n → ℂ} {g : E n → ℂ}
    (hf : ∀ j, f j ∈ PW p K) (hg : MemLp g p volume)
    (h : Tendsto (fun j ↦ eLpNorm (f j - g) p volume) atTop (𝓝 0)) :
    ∃ g' ∈ PW p K, g' =ᵐ[volume] g := by
  refine exists_mem_PW_ae_eq hp hK hg fun φ hφ hd ↦ ?_
  set ψ : 𝓢(E n, ℂ) := 𝓕 φ
  have hψ : 𝓕 (φ : E n → ℂ) = ψ := (SchwartzMap.fourier_coe φ).symm
  have hle : ∀ j, ‖∫ x, g x * ψ x‖ₑ ≤
      eLpNorm (f j - g) p volume * eLpNorm ψ (1 - p⁻¹)⁻¹ volume := by
    intro j
    have h0 : ∫ x, f j x * ψ x = 0 := by
      rw [← hψ]
      exact (hf j).2.2 φ hφ hd
    have h1 : ∫ x, (f j - g) x * ψ x = -∫ x, g x * ψ x := by
      simp only [Pi.sub_apply, sub_mul]
      rw [integral_sub (integrable_mul_schwartz hp (hf j).2.1 ψ)
        (integrable_mul_schwartz hp hg ψ), h0, zero_sub]
    rw [← eNorm_neg, ← h1]
    exact eNorm_integral_mul_le hp ((hf j).2.1.sub hg).aestronglyMeasurable
      ψ.continuous.aestronglyMeasurable
  have hlim : Tendsto (fun j ↦ eLpNorm (f j - g) p volume * eLpNorm ψ (1 - p⁻¹)⁻¹ volume)
      atTop (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const h (Or.inr (ψ.eLpNorm_lt_top (1 - p⁻¹)⁻¹ volume).ne)
    rwa [zero_mul] at this
  have h0 := ge_of_tendsto' hlim hle
  rw [hψ]
  simpa using h0

/-- The spectrum of the inverse Fourier transform of an integrable function. -/
theorem hasSpectrumIn_fourierInv {F : E n → ℂ} (hF : Integrable F) (h : ∀ᵐ ξ, ξ ∉ K → F ξ = 0) :
    HasSpectrumIn (𝓕⁻ F) K := by
  intro φ _ hd
  have key : ∫ x, 𝓕⁻ F x * 𝓕 (φ : E n → ℂ) x = ∫ ξ, F ξ * φ ξ := by
    have h1 := hF.integral_bilin_fourierInv_eq (𝓕 φ).integrable (ContinuousLinearMap.mul ℂ ℂ)
    have h2 : 𝓕⁻ (𝓕 (φ : E n → ℂ)) = φ := by
      rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
        FourierTransform.fourierInv_fourier_eq]
    simpa [SchwartzMap.fourier_coe, h2] using h1
  rw [key]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h] with ξ hξ
  by_cases hk : ξ ∈ K
  · have : φ ξ = 0 := by
      by_contra h0
      exact hd.le_bot ⟨subset_tsupport _ h0, hk⟩
    simp [this]
  · simp [hξ hk]

/-- The inverse Fourier transform of a test function with support in `K` is in `E_K^p`. The case
`p = 0` is excluded, since `MemLp f 0` asks for a support of finite measure. -/
theorem fourierInv_mem_PW (F : 𝓢(E n, ℂ)) (hF : tsupport F ⊆ K) {p : ℝ≥0∞}
    (hp : p ≠ 0) : 𝓕⁻ (F : E n → ℂ) ∈ PW p K := by
  have hs : HasSpectrumIn (𝓕⁻ (F : E n → ℂ)) K :=
    hasSpectrumIn_fourierInv F.integrable
      (.of_forall fun ξ hξ ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hξ (hF h))
  rw [← SchwartzMap.fourierInv_coe] at hs ⊢
  exact ⟨(𝓕⁻ F).continuous, (𝓕⁻ F).memLp p hp, hs⟩

/-- A function of `E_K^p`, `p ≤ 2`, is the inverse Fourier transform of a function that vanishes
outside `K`. -/
theorem exists_eq_fourierInv_of_mem_PW (hp : 1 ≤ p) (hp2 : p ≤ 2) (hK : IsCompact K)
    {f : E n → ℂ} (hf : f ∈ PW p K) :
    ∃ F : E n → ℂ, MemLp F 2 volume ∧ Integrable F ∧ (∀ ξ ∉ K, F ξ = 0) ∧ f = 𝓕⁻ F := by
  have hf2 := PW_mono_exponent hp hp2 hK hf
  set u : Lp ℂ 2 (volume : Measure (E n)) := hf2.2.1.toLp f
  set F₀ : Lp ℂ 2 (volume : Measure (E n)) := 𝓕 u
  have hF₀ : MemLp F₀ 2 volume := Lp.memLp F₀
  have hdist : ∀ ψ : 𝓢(E n, ℂ), ∫ x, f x * 𝓕 (ψ : E n → ℂ) x = ∫ ξ, F₀ ξ * ψ ξ := by
    intro ψ
    have h1 := congrArg (fun T : 𝓢'(E n, ℂ) ↦ T ψ) (Lp.fourier_toTemperedDistribution_eq u)
    simp only [TemperedDistribution.fourier_apply] at h1
    rw [toTemperedDistribution_toLp_apply hf2.2.1, Lp.toTemperedDistribution_apply,
      SchwartzMap.fourier_coe] at h1
    rw [h1]
    exact integral_congr_ae (.of_forall fun ξ ↦ by simp [F₀, mul_comm])
  have hzero : ∀ᵐ ξ, ξ ∈ Kᶜ → F₀ ξ = 0 := by
    refine hK.isClosed.isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hF₀.locallyIntegrable one_le_two).locallyIntegrableOn _) fun g hg hgc hgs ↦ ?_
    have hc : HasCompactSupport fun x ↦ (g x : ℂ) := hgc.comp_left Complex.ofReal_zero
    have hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x ↦ (g x : ℂ) :=
      Complex.ofRealCLM.contDiff.comp hg
    set G : 𝓢(E n, ℂ) := hc.toSchwartzMap hd
    have hG : (G : E n → ℂ) = fun x ↦ (g x : ℂ) := funext (hc.toSchwartzMap_toFun hd)
    have hGs : tsupport (G : E n → ℂ) ⊆ Kᶜ := by
      rw [hG]
      exact (tsupport_comp_subset Complex.ofReal_zero g).trans hgs
    have h0 := hf.2.2 G (by rwa [hG]) (subset_compl_iff_disjoint_right.1 hGs)
    rw [hdist G, hG] at h0
    simpa only [Complex.real_smul, mul_comm] using h0
  set F : E n → ℂ := K.indicator F₀ with hFdef
  have hFae : F =ᵐ[volume] F₀ := by
    filter_upwards [hzero] with ξ hξ
    by_cases hk : ξ ∈ K
    · rw [hFdef, indicator_of_mem hk]
    · rw [hFdef, indicator_of_notMem hk, hξ hk]
  have hF2 : MemLp F 2 volume := hF₀.indicator hK.measurableSet.nullMeasurableSet
  have hF1 : Integrable F :=
    (integrable_indicator_iff hK.measurableSet).2
      ((hF₀.locallyIntegrable one_le_two).integrableOn_isCompact hK)
  refine ⟨F, hF2, hF1, fun ξ hξ ↦ indicator_of_notMem hξ _, ?_⟩
  have hc : Continuous (𝓕⁻ F) := by
    have h : Continuous (𝓕 F) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (by exact continuous_inner) hF1
    have : 𝓕⁻ F = fun x ↦ 𝓕 F (-x) := funext fun x ↦ Real.fourierInv_eq_fourier_neg F x
    rw [this]
    exact h.comp continuous_neg
  refine (hf.1.ae_eq_iff_eq volume hc).1 ?_
  refine ae_eq_of_integral_contDiff_smul_eq hf.1.locallyIntegrable hc.locallyIntegrable
    fun g hg hgc ↦ ?_
  have hcs : HasCompactSupport fun x ↦ (g x : ℂ) := hgc.comp_left Complex.ofReal_zero
  have hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x ↦ (g x : ℂ) :=
    Complex.ofRealCLM.contDiff.comp hg
  set G : 𝓢(E n, ℂ) := hcs.toSchwartzMap hd
  have hG : (G : E n → ℂ) = fun x ↦ (g x : ℂ) := funext (hcs.toSchwartzMap_toFun hd)
  have h1 := hdist (𝓕⁻ G)
  have h2 : 𝓕 ((𝓕⁻ G : 𝓢(E n, ℂ)) : E n → ℂ) = G := by
    rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
  have h3 := hF1.integral_bilin_fourierInv_eq G.integrable (ContinuousLinearMap.mul ℂ ℂ)
  simp only [ContinuousLinearMap.mul_apply'] at h3
  rw [h2, hG] at h1
  rw [hG] at h3
  have h4 : ∫ ξ, F₀ ξ * (𝓕⁻ G) ξ = ∫ ξ, F ξ * 𝓕⁻ (fun x ↦ (g x : ℂ)) ξ := by
    refine integral_congr_ae ?_
    filter_upwards [hFae] with ξ hξ
    rw [hξ, SchwartzMap.fourierInv_coe, hG]
  simp only [Complex.real_smul, mul_comm (g _ : ℂ)]
  rw [h1, h4, h3]

end StableSampling
