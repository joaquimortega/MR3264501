/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.Fefferman.Meyer
public import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
public import TauCeti.Analysis.Fourier.Convolution
public import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
public import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# Approximation by functions whose spectrum avoids a hyperplane
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

variable {n : ℕ} {p : ℝ≥0∞}

/-! ### Approximation away from a hyperplane -/

/-- The average of `f` along the lines of direction `v`, with weight `r`. -/
private def lineAvg (v : E n) (r : ℝ → ℂ) (f : E n → ℂ) (x : E n) : ℂ :=
  ∫ t : ℝ, f (x - t • v) * r t

/-- The integrand of the average along lines is integrable in both variables. -/
private theorem integrable_lineAvg_prod {v : E n} {r : ℝ → ℂ} (hr : Integrable r)
    (hrm : Measurable r) {f : E n → ℂ} (hf : Integrable f) (hfm : Measurable f) :
    Integrable (fun z : E n × ℝ ↦ f (z.1 - z.2 • v) * r z.2) (volume.prod volume) := by
  have hm : Measurable fun z : E n × ℝ ↦ f (z.1 - z.2 • v) * r z.2 :=
    (hfm.comp (by fun_prop)).mul (hrm.comp measurable_snd)
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun t ↦ (hf.comp_sub_right (t • v)).mul_const (r t), ?_⟩
  have : (fun t : ℝ ↦ ∫ x : E n, ‖f (x - t • v) * r t‖) = fun t ↦ (∫ x, ‖f x‖) * ‖r t‖ := by
    funext t
    simp_rw [norm_mul]
    rw [integral_mul_const, integral_sub_right_eq_self fun x ↦ ‖f x‖]
  rw [this]
  exact hr.norm.const_mul _

/-- Averaging along lines is bounded in `L^1`. -/
private theorem lintegral_enorm_lineAvg_le {v : E n} {r : ℝ → ℂ} (hrm : Measurable r)
    {f : E n → ℂ} (hfm : Measurable f) :
    ∫⁻ x, ‖lineAvg v r f x‖ₑ ≤ (∫⁻ t, ‖r t‖ₑ) * ∫⁻ x, ‖f x‖ₑ := by
  have hm : Measurable fun z : E n × ℝ ↦ ‖f (z.1 - z.2 • v)‖ₑ * ‖r z.2‖ₑ :=
    (hfm.comp (by fun_prop)).eNorm.mul (hrm.comp measurable_snd).eNorm
  calc ∫⁻ x, ‖lineAvg v r f x‖ₑ
      ≤ ∫⁻ x, ∫⁻ t, ‖f (x - t • v)‖ₑ * ‖r t‖ₑ := by
        refine lintegral_mono fun x ↦ (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
        simp_rw [eNorm_mul]
    _ = ∫⁻ t, ∫⁻ x, ‖f (x - t • v)‖ₑ * ‖r t‖ₑ := lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ t, ‖r t‖ₑ * ∫⁻ x, ‖f x‖ₑ := by
        refine lintegral_congr fun t ↦ ?_
        rw [lintegral_mul_const _ (by exact (hfm.comp (measurable_sub_const _)).eNorm),
          lintegral_sub_right_eq_self fun x ↦ ‖f x‖ₑ, mul_comm]
    _ = (∫⁻ t, ‖r t‖ₑ) * ∫⁻ x, ‖f x‖ₑ := lintegral_mul_const _ hrm.eNorm

/-- The average along lines of a function with bounded support is small in `L^∞`. -/
private theorem enorm_lineAvg_le {v : E n} (hv : v ≠ 0) {r : ℝ → ℂ} {f : E n → ℂ} {M R B : ℝ}
    (hM : ∀ x, ‖f x‖ ≤ M) (hR : ∀ x, R < ‖x‖ → f x = 0) (hB : ∀ t, ‖r t‖ ≤ B) (x : E n) :
    ‖lineAvg v r f x‖ₑ ≤ ENNReal.ofReal (M * B) * ENNReal.ofReal (2 * R / ‖v‖) := by
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set T : Set ℝ := {t | ‖x - t • v‖ ≤ R}
  have hTm : MeasurableSet T :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hTv : volume T ≤ ENNReal.ofReal (2 * R / ‖v‖) := by
    refine (Real.volume_le_diam T).trans (Metric.ediam_le fun s hs t ht ↦ ?_)
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hv', Real.dist_eq]
    have h1 : ‖(s - t) • v‖ = |s - t| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
    have h2 : (s - t) • v = (x - t • v) - (x - s • v) := by
      rw [sub_smul]; abel
    rw [← h1, h2, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add ht hs)
  calc ‖lineAvg v r f x‖ₑ
      ≤ ∫⁻ t, ‖f (x - t • v) * r t‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ t, T.indicator (fun _ ↦ ENNReal.ofReal (M * B)) t := by
        refine lintegral_mono fun t ↦ ?_
        by_cases ht : t ∈ T
        · rw [indicator_of_mem ht, ← ofReal_norm, norm_mul]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul (hM _) (hB _) (norm_nonneg _) hM0)
        · rw [hR _ (not_le.1 ht)]
          simp
    _ = ENNReal.ofReal (M * B) * volume T := lintegral_indicator_const hTm _
    _ ≤ _ := by gcongr

/-- Averaging along the lines of direction `v` multiplies the Fourier transform by the transform
of the weight evaluated at `⟪v, ξ⟫`. -/
private theorem fourier_lineAvg {v : E n} {r : ℝ → ℂ} (hr : Integrable r) (hrm : Measurable r)
    {f : E n → ℂ} (hf : Integrable f) (hfm : Measurable f) (ξ : E n) :
    𝓕 (lineAvg v r f) ξ = 𝓕 f ξ * 𝓕 r ⟪v, ξ⟫ := by
  have hint : Integrable (fun z : E n × ℝ ↦
      (Real.fourierChar (-⟪z.1, ξ⟫) : ℂ) * (f (z.1 - z.2 • v) * r z.2))
      (volume.prod volume) := by
    refine (integrable_lineAvg_prod (v := v) hr hrm hf hfm).bdd_mul (c := 1) ?_
      (Eventually.of_forall fun z ↦ (Circle.norm_coe _).le)
    exact (continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
      (continuous_fst.inner continuous_const).neg)).aestronglyMeasurable
  have h1 : 𝓕 (lineAvg v r f) ξ =
      ∫ x, ∫ t, (Real.fourierChar (-⟪x, ξ⟫) : ℂ) * (f (x - t • v) * r t) := by
    rw [Real.fourier_eq]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [lineAvg, Circle.smul_def, smul_eq_mul]
    rw [integral_const_mul]
  have h2 : ∀ t : ℝ, ∫ x : E n, (Real.fourierChar (-⟪x, ξ⟫) : ℂ) * (f (x - t • v) * r t) =
      𝓕 f ξ * ((Real.fourierChar (-(t * ⟪v, ξ⟫)) : ℂ) * r t) := by
    intro t
    rw [← integral_add_right_eq_self
      (fun x ↦ (Real.fourierChar (-⟪x, ξ⟫) : ℂ) * (f (x - t • v) * r t)) (t • v),
      Real.fourier_eq, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [add_sub_cancel_right, inner_add_left, real_inner_smul_left, neg_add,
      AddChar.map_add_eq_mul, Circle.coe_mul, Circle.smul_def, smul_eq_mul]
    ring
  rw [h1, integral_integral_swap hint]
  simp_rw [h2]
  rw [integral_const_mul, Real.fourier_real_eq]
  rfl

/-- The convolution of `f` with the inverse Fourier transform of a Schwartz function `Φ` is the
multiplier `Φ` applied to `f`. -/
private theorem conv_fourierInv_schwartz {f : E n → ℂ} (hf : Integrable f) (Φ : 𝓢(E n, ℂ)) :
    conv f (𝓕⁻ Φ : 𝓢(E n, ℂ)) = 𝓕⁻ (fun ξ ↦ 𝓕 f ξ * Φ ξ) := by
  funext x
  simp only [conv, SchwartzMap.fourierInv_coe]
  exact Real.convolution_fourierInv_eq (ContinuousLinearMap.mul ℂ ℂ) hf Φ.integrable x

/-- A smooth cut-off between the balls of radii one and two, as a Schwartz function. -/
private theorem exists_schwartz_cutoff (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    ∃ χ : 𝓢(V, ℂ), HasCompactSupport χ ∧ (∀ t : V, ‖t‖ ≤ 1 → χ t = 1) ∧
      (∀ t : V, 2 ≤ ‖t‖ → χ t = 0) ∧ (∀ t, ‖χ t‖ ≤ 1) ∧ (∀ t, ‖1 - χ t‖ ≤ 1) ∧
      ∫ x, (𝓕⁻ χ : 𝓢(V, ℂ)) x = 1 := by
  let β : ContDiffBump (0 : V) := ⟨1, 2, one_pos, one_lt_two⟩
  have hβc : HasCompactSupport (fun t ↦ (β t : ℂ)) :=
    β.hasCompactSupport.comp_left (g := fun t : ℝ ↦ (t : ℂ)) rfl
  have hβd : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ (β t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp β.contDiff
  refine ⟨hβc.toSchwartzMap hβd, hβc, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, ?_⟩
  · change (β t : ℂ) = 1
    rw [β.one_of_mem_closedBall (by simpa [β] using ht), Complex.ofReal_one]
  · change (β t : ℂ) = 0
    rw [β.zero_of_le_dist (by simpa [β] using ht), Complex.ofReal_zero]
  · change ‖(β t : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg β.nonneg]
    exact β.le_one
  · change ‖1 - (β t : ℂ)‖ ≤ 1
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h1 := β.nonneg (x := t)
    have h2 := β.le_one (x := t)
    constructor <;> linarith
  · rw [SchwartzMap.fourierInv_coe]
    exact β.integral_fourierInv

/-- An approximate identity `f ⋆ θ_j → f` in `L^p` whose kernels have compactly supported Fourier
transforms, bounded by one, and a constant `L^1` norm. -/
private theorem exists_approx_identity (hp : 1 ≤ p) (hp' : p ≠ ∞) {f : E n → ℂ}
    (hf : MemLp f p volume) :
    ∃ Φ : ℕ → 𝓢(E n, ℂ), (∀ j, HasCompactSupport (Φ j)) ∧ (∀ j ξ, ‖Φ j ξ‖ ≤ 1) ∧
      (∀ ξ, Tendsto (fun j ↦ Φ j ξ) atTop (𝓝 1)) ∧
      (∃ L : ℝ≥0∞, L ≠ ∞ ∧ ∀ j, eLpNorm (𝓕⁻ (Φ j) : 𝓢(E n, ℂ)) 1 volume = L) ∧
      Tendsto (fun j ↦ eLpNorm (fun x ↦ conv f (𝓕⁻ (Φ j)) x - f x) p volume) atTop (𝓝 0) := by
  have := Fact.mk hp
  obtain ⟨χ, hχc, hχ1, -, hχle, -, hθ1⟩ := exists_schwartz_cutoff (E n)
  set e : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1)
  have he0 : ∀ j, 0 < e j := fun j ↦ by positivity
  have het : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose Φ hΦ using fun j ↦ exists_schwartz_dilate χ hχc (he0 j) 0
  have hΦf : ∀ j, (Φ j : E n → ℂ) = fun ζ ↦ χ (e j • ζ) := fun j ↦
    funext fun ζ ↦ by rw [hΦ, sub_zero]
  set θ : 𝓢(E n, ℂ) := 𝓕⁻ χ with hθ
  have hθj : ∀ j, ⇑(𝓕⁻ (Φ j) : 𝓢(E n, ℂ)) =
      fun y ↦ ((e j) ^ n)⁻¹ • θ ((e j)⁻¹ • y) := by
    intro j
    funext y
    rw [hθ, SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, hΦf j,
      TauCeti.fourierInv_comp_smul, finrank_euclideanSpace_fin, abs_of_pos (pow_pos (he0 j) n)]
  refine ⟨Φ, fun j ↦ ?_, fun j ξ ↦ ?_, fun ξ ↦ ?_,
    ⟨eLpNorm θ 1 volume, (θ.eLpNorm_lt_top 1 volume).ne, fun j ↦ ?_⟩, ?_⟩
  · have h := hχc.comp_homeomorph (Homeomorph.smulOfNeZero (e j) (he0 j).ne' : E n ≃ₜ E n)
    rw [hΦf j]
    simpa [Function.comp_def] using h
  · rw [hΦf j]
    exact hχle _
  · have h1 : Tendsto (fun j ↦ χ (e j • ξ)) atTop (𝓝 (χ ((0 : ℝ) • ξ))) :=
      (χ.continuous.tendsto _).comp (het.smul_const _)
    rw [zero_smul, hχ1 0 (by simp)] at h1
    exact h1.congr fun j ↦ (congrFun (hΦf j) ξ).symm
  · rw [hθ, SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, hΦf j,
      TauCeti.eLpNorm_fourierInv_comp_smul _ (he0 j).ne', ENNReal.toReal_one, div_one, sub_self,
      Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  · have hconv : ∀ j, conv f (𝓕⁻ (Φ j)) =
        convolution (fun y ↦ ((e j) ^ n)⁻¹ • θ ((e j)⁻¹ • y)) f
          (ContinuousLinearMap.lsmul ℂ ℂ) volume := by
      intro j
      funext x
      rw [convolution_eq_swap]
      simp only [conv, hθj j, ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_comm]
    have h := TauCeti.tendsto_eLpNorm_convolution_comp_inv_smul_sub (μ := volume) hp'
      (θ.integrable (μ := volume)) hf
    rw [hθ1, one_smul] at h
    have he : Tendsto e atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨het, Eventually.of_forall he0⟩
    refine (h.comp he).congr fun j ↦ ?_
    rw [Function.comp_apply, finrank_euclideanSpace_fin, hconv]
    rfl

/-- A bounded function with bounded support has a measurable representative with these bounds
everywhere. -/
private theorem exists_bounded_representative {f : E n → ℂ} (hf : MemLp f ∞ volume) {R : ℝ}
    (hR : ∀ x ∈ tsupport f, ‖x‖ ≤ R) :
    ∃ f₀ : E n → ℂ, ∃ M : ℝ, Measurable f₀ ∧ (∀ x, ‖f₀ x‖ ≤ M) ∧ (∀ x, R < ‖x‖ → f₀ x = 0) ∧
      f =ᵐ[volume] f₀ := by
  set M : ℝ := (eLpNorm f ∞ volume).toReal
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have haeM : ∀ᵐ x, ‖f x‖ ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with x hx
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at hx
    have := ENNReal.toReal_mono hf.eLpNorm_ne_top hx
    simpa using this
  -- a representative with bounds everywhere
  set g₀ : E n → ℂ := hf.aestronglyMeasurable.mk f
  have hg₀ : Measurable g₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  set S : Set (E n) := {x | ‖g₀ x‖ ≤ M ∧ ‖x‖ ≤ R}
  have hS : MeasurableSet S :=
    (measurableSet_le hg₀.norm measurable_const).inter
      (measurableSet_le measurable_norm measurable_const)
  set f₀ : E n → ℂ := S.indicator g₀
  have hf₀m : Measurable f₀ := hg₀.indicator hS
  have hf₀M : ∀ x, ‖f₀ x‖ ≤ M := by
    intro x
    by_cases hx : x ∈ S
    · rw [show f₀ x = g₀ x from indicator_of_mem hx _]; exact hx.1
    · rw [show f₀ x = 0 from indicator_of_notMem hx _, norm_zero]; exact hM0
  have hf₀R : ∀ x, R < ‖x‖ → f₀ x = 0 := fun x hx ↦
    indicator_of_notMem (fun h : _ ∧ _ ↦ h.2.not_gt hx) _
  have hae : f =ᵐ[volume] f₀ := by
    filter_upwards [haeM, hf.aestronglyMeasurable.ae_eq_mk] with x h1 h2
    change f x = g₀ x at h2
    by_cases hx : ‖x‖ ≤ R
    · have : x ∈ S := ⟨h2 ▸ h1, hx⟩
      rw [show f₀ x = g₀ x from indicator_of_mem this _, h2]
    · rw [hf₀R x (not_le.1 hx)]
      exact image_eq_zero_of_notMem_tsupport fun h ↦ hx (hR x h)
  exact ⟨f₀, M, hf₀m, hf₀M, hf₀R, hae⟩

/-- The average along lines of a bounded function with bounded support is bounded in `L^∞`. -/
private theorem eLpNorm_top_lineAvg_le {v : E n} (hv : v ≠ 0) {r : ℝ → ℂ} {f : E n → ℂ} {M R B : ℝ}
    (hM : ∀ x, ‖f x‖ ≤ M) (hR : ∀ x, R < ‖x‖ → f x = 0) (hB : ∀ t, ‖r t‖ ≤ B)
    (hm : AEStronglyMeasurable (lineAvg v r f) volume) :
    eLpNorm (lineAvg v r f) ∞ volume ≤
      ENNReal.ofReal (M * B) * ENNReal.ofReal (2 * R / ‖v‖) := by
  rw [eLpNorm_exponent_top hm]
  exact eLpNormEssSup_le_of_ae_eNorm_bound
    (Eventually.of_forall (enorm_lineAvg_le hv hM hR hB))

/-- The weight `e ρ(e t)`: it has the `L^1` norm of `ρ`, and it is wider the smaller `e` is. -/
private def wideWeight (ρ : 𝓢(ℝ, ℂ)) (e t : ℝ) : ℂ := e * ρ (e * t)

/-- The wide weights are integrable. -/
private theorem integrable_wideWeight (ρ : 𝓢(ℝ, ℂ)) {e : ℝ} (he : e ≠ 0) :
    Integrable (wideWeight ρ e) :=
  (ρ.integrable.comp_mul_left' he).const_mul _

/-- The wide weights are measurable. -/
private theorem measurable_wideWeight (ρ : 𝓢(ℝ, ℂ)) (e : ℝ) : Measurable (wideWeight ρ e) :=
  (continuous_const.mul (ρ.continuous.comp (continuous_const_mul _))).measurable

/-- The wide weights are uniformly small. -/
private theorem norm_wideWeight_le (ρ : 𝓢(ℝ, ℂ)) {e : ℝ} (he : 0 ≤ e) (t : ℝ) :
    ‖wideWeight ρ e t‖ ≤ e * SchwartzMap.seminorm ℝ 0 0 ρ := by
  rw [wideWeight, norm_mul, Complex.norm_real, Real.norm_of_nonneg he]
  exact mul_le_mul_of_nonneg_left (ρ.norm_le_seminorm ℝ _) he

/-- Dilating a weight does not change its `L^1` norm. -/
private theorem lintegral_enorm_wideWeight (ρ : 𝓢(ℝ, ℂ)) {e : ℝ} (he : 0 < e) :
    ∫⁻ t, ‖wideWeight ρ e t‖ₑ = ∫⁻ t, ‖ρ t‖ₑ := by
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (integrable_wideWeight ρ he.ne'),
    ← ofReal_integral_norm_eq_lintegral_eNorm ρ.integrable]
  simp_rw [wideWeight, norm_mul, Complex.norm_real, Real.norm_of_nonneg he.le]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun t ↦ ‖ρ t‖), smul_eq_mul,
    abs_of_pos (inv_pos.2 he), mul_inv_cancel_left₀ he.ne']

/-- The Fourier transform of a wide weight is the dilated transform of the weight. -/
private theorem fourier_wideWeight (ρ : 𝓢(ℝ, ℂ)) {e : ℝ} (he : 0 < e) (w : ℝ) :
    𝓕 (wideWeight ρ e) w = 𝓕 (ρ : ℝ → ℂ) (e⁻¹ * w) := by
  have h : wideWeight ρ e = (e : ℂ) • fun t ↦ ρ (e • t) := rfl
  rw [h, Real.fourier_const_smul, Pi.smul_apply, TauCeti.fourier_comp_smul,
    Module.finrank_self, pow_one, abs_of_pos he, Complex.real_smul, smul_eq_mul,
    ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ he.ne', Complex.ofReal_one,
    one_mul, smul_eq_mul]

/-- The averages of a bounded function with bounded support along lines, with weights
`e_j ρ(e_j t)` that get wider and wider, tend to zero in `L^p`, `1 < p`: they are bounded in `L^1`
and tend to zero in `L^∞`. -/
private theorem tendsto_eLpNorm_lineAvg (hp : 1 < p) (hp' : p ≠ ∞) {v : E n} (hv : v ≠ 0)
    {f : E n → ℂ} (hfi : Integrable f) (hfm : Measurable f) {M R : ℝ} (hfM : ∀ x, ‖f x‖ ≤ M)
    (hfR : ∀ x, R < ‖x‖ → f x = 0) (ρ : 𝓢(ℝ, ℂ)) {e : ℕ → ℝ} (he0 : ∀ j, 0 < e j)
    (het : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun j ↦ eLpNorm (lineAvg v (wideWeight ρ (e j)) f) p volume) atTop (𝓝 0) := by
  set m : ℕ → E n → ℂ := fun j ↦ lineAvg v (wideWeight ρ (e j)) f
  have hmm : ∀ j, AEStronglyMeasurable (m j) volume := fun j ↦
    (integrable_lineAvg_prod (integrable_wideWeight ρ (he0 j).ne') (measurable_wideWeight ρ _)
      hfi hfm).integral_prod_left.aestronglyMeasurable
  set B : ℝ := SchwartzMap.seminorm ℝ 0 0 ρ
  set A : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (M * (e j * B)) * ENNReal.ofReal (2 * R / ‖v‖)
  have hA : Tendsto A atTop (𝓝 0) := by
    have h1 : Tendsto (fun j ↦ ENNReal.ofReal (M * (e j * B))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal ((het.mul_const B).const_mul M)
    simpa using ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (2 * R / ‖v‖)) h1
      (Or.inr ENNReal.ofReal_ne_top)
  have htop : ∀ j, eLpNorm (m j) ∞ volume ≤ A j := fun j ↦
    eLpNorm_top_lineAvg_le hv hfM hfR (norm_wideWeight_le ρ (he0 j).le) (hmm j)
  set I : ℝ≥0∞ := (∫⁻ t, ‖ρ t‖ₑ) * ∫⁻ x, ‖f x‖ₑ
  have hIt : I ≠ ∞ :=
    ENNReal.mul_ne_top ρ.integrable.hasFiniteIntegral.ne hfi.hasFiniteIntegral.ne
  have hone : ∀ j, eLpNorm (m j) 1 volume ≤ I := fun j ↦ by
    rw [eLpNorm_one_eq_lintegral_eNorm (hmm j)]
    exact (lintegral_enorm_lineAvg_le (measurable_wideWeight ρ _) hfm).trans_eq
      (by rw [lintegral_enorm_wideWeight ρ (he0 j)])
  have hP : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp').2 hp
  set θ : ℝ := 1 - p.toReal⁻¹ with hθdef
  have hθ0 : 0 < θ := sub_pos.2 (inv_lt_one_of_one_lt₀ hP)
  have hθ1 : θ ≤ 1 := sub_le_self _ (by positivity)
  have hpθ : p⁻¹ = ENNReal.ofReal (1 - θ) * 1⁻¹ + ENNReal.ofReal θ * ∞⁻¹ := by
    rw [ENNReal.inv_top, mul_zero, add_zero, inv_one, mul_one, hθdef, sub_sub_cancel,
      ENNReal.ofReal_inv_of_pos (zero_lt_one.trans hP), ENNReal.ofReal_toReal hp']
  have hle : ∀ j, eLpNorm (m j) p volume ≤ I ^ (1 - θ) * A j ^ θ := fun j ↦ by
    refine (eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow ⟨hθ0.le, hθ1⟩ hpθ).trans ?_
    gcongr
    · exact hone j
    · exact htop j
  have hlim := ENNReal.Tendsto.const_mul (a := I ^ (1 - θ)) (hA.ennrpow_const θ)
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hθ1) hIt))
  rw [ENNReal.zero_rpow_of_pos hθ0, mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) hle

/-- The averages of `f₀` along the lines of direction `v`, with wider and wider weights, are small
in `L^p`, and they keep the Fourier transform of `f₀` near the hyperplane `vᗮ`. -/
private theorem exists_small_lineAvg (hp : 1 < p) (hp' : p ≠ ∞) {v : E n} (hv : v ≠ 0)
    {f₀ : E n → ℂ} (hf₀i : Integrable f₀) (hf₀m : Measurable f₀) {M R : ℝ}
    (hf₀M : ∀ x, ‖f₀ x‖ ≤ M) (hf₀R : ∀ x, R < ‖x‖ → f₀ x = 0) :
    ∃ χ : 𝓢(ℝ, ℂ), ∃ m : ℕ → E n → ℂ,
      (∀ t : ℝ, |t| ≤ 1 → χ t = 1) ∧ (∀ t : ℝ, 2 ≤ |t| → χ t = 0) ∧ (∀ t : ℝ, ‖1 - χ t‖ ≤ 1) ∧
      (∀ j, Integrable (m j)) ∧ (∀ j, MemLp (m j) p volume) ∧
      Tendsto (fun j ↦ eLpNorm (m j) p volume) atTop (𝓝 0) ∧
      ∀ (j : ℕ) ξ, 𝓕 (m j) ξ = 𝓕 f₀ ξ * χ ((1 / ((j : ℝ) + 1))⁻¹ * ⟪v, ξ⟫) := by
  obtain ⟨χ, -, hχ1, hχ0, -, hχle, -⟩ := exists_schwartz_cutoff ℝ
  set ρ : 𝓢(ℝ, ℂ) := 𝓕⁻ χ with hρ
  have hρχ : 𝓕 (ρ : ℝ → ℂ) = χ := by
    rw [← SchwartzMap.fourier_coe, hρ, FourierTransform.fourier_fourierInv_eq]
  set e : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1)
  have he0 : ∀ j, 0 < e j := fun j ↦ by positivity
  have het : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hri : ∀ j, Integrable (wideWeight ρ (e j)) := fun j ↦ integrable_wideWeight ρ (he0 j).ne'
  have hrm : ∀ j, Measurable (wideWeight ρ (e j)) := fun j ↦ measurable_wideWeight ρ _
  set m : ℕ → E n → ℂ := fun j ↦ lineAvg v (wideWeight ρ (e j)) f₀
  have hmi : ∀ j, Integrable (m j) := fun j ↦
    (integrable_lineAvg_prod (hri j) (hrm j) hf₀i hf₀m).integral_prod_left
  have hmp : ∀ j, MemLp (m j) p volume := fun j ↦ by
    have htop : MemLp (m j) ∞ volume :=
      (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2 <|
        (eLpNorm_top_lineAvg_le hv hf₀M hf₀R (norm_wideWeight_le ρ (he0 j).le)
          (hmi j).aestronglyMeasurable).trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    exact (memLp_one_iff_integrable.2 (hmi j)).of_le_of_le htop one_ne_zero hp.le le_top
  refine ⟨χ, m, fun t ht ↦ hχ1 t ht, fun t ht ↦ hχ0 t ht, hχle, hmi, hmp,
    tendsto_eLpNorm_lineAvg hp hp' hv hf₀i hf₀m hf₀M hf₀R ρ he0 het, fun j ξ ↦ ?_⟩
  change 𝓕 (lineAvg v (wideWeight ρ (e j)) f₀) ξ = 𝓕 f₀ ξ * χ ((e j)⁻¹ * ⟪v, ξ⟫)
  rw [fourier_lineAvg (hri j) (hrm j) hf₀i hf₀m, fourier_wideWeight ρ (he0 j), hρχ]

/-- The test function `𝓕f · (1 - χ(⟪v, ·⟫ / e)) · Φ` of the approximation, and its inverse
Fourier transform `f ⋆ θ - m ⋆ θ`, where `θ = 𝓕⁻Φ` and `m` is the average of `f` along lines. -/
private theorem exists_testFunction_sub_lineAvg {v : E n} {f m : E n → ℂ} (hf : Integrable f)
    (hm : Integrable m) {R : ℝ} (hfR : ∀ x, R < ‖x‖ → f x = 0) (χ : 𝓢(ℝ, ℂ)) (c : ℝ)
    (hmF : ∀ ξ, 𝓕 m ξ = 𝓕 f ξ * χ (c * ⟪v, ξ⟫)) (Φ : 𝓢(E n, ℂ)) (hΦ : HasCompactSupport Φ) :
    ∃ G : 𝓢(E n, ℂ), (∀ ξ, G ξ = 𝓕 f ξ * (1 - χ (c * ⟪v, ξ⟫)) * Φ ξ) ∧ HasCompactSupport G ∧
      ∀ x, 𝓕⁻ (G : E n → ℂ) x = conv f (𝓕⁻ Φ) x - conv m (𝓕⁻ Φ) x := by
  have hfd : ContDiff ℝ (⊤ : ℕ∞) (𝓕 f) := by
    refine Real.contDiff_fourier fun k _ ↦ ?_
    refine (hf.norm.const_mul (R ^ k)).mono'
      ((continuous_norm.pow k).aestronglyMeasurable.mul hf.aestronglyMeasurable.norm)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases hx : ‖x‖ ≤ R
    · gcongr
    · simp [hfR x (not_le.1 hx)]
  set Gf : E n → ℂ := fun ξ ↦ 𝓕 f ξ * (1 - χ (c * ⟪v, ξ⟫)) * Φ ξ with hGf
  have hGc : HasCompactSupport Gf := hΦ.mul_left
  have hGd : ContDiff ℝ (⊤ : ℕ∞) Gf :=
    (hfd.mul (contDiff_const.sub ((χ.smooth ⊤).comp
      (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id))))).mul (Φ.smooth ⊤)
  refine ⟨hGc.toSchwartzMap hGd, fun _ ↦ rfl, hGc, fun x ↦ ?_⟩
  have hprod : ∀ g : E n → ℂ, Integrable g → Integrable (fun ξ ↦ 𝓕 g ξ * Φ ξ) := by
    intro g hg
    refine Φ.integrable.bdd_mul (c := ∫ x, ‖g x‖) hg.continuous_fourier.aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ ?_)
    exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  have h : Gf = (fun ξ ↦ 𝓕 f ξ * Φ ξ) - fun ξ ↦ 𝓕 m ξ * Φ ξ := by
    funext ξ
    rw [Pi.sub_apply, hmF ξ, hGf]
    ring
  change 𝓕⁻ Gf x = _
  rw [conv_fourierInv_schwartz hf, conv_fourierInv_schwartz hm, h,
    (hprod _ hf).fourierInv_sub (hprod _ hm), Pi.sub_apply]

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
  have hfi : Integrable f := memLp_one_iff_integrable.1 <|
    hf.mono_exponent_of_measure_support_ne_top (s := tsupport f)
      (fun x hx ↦ image_eq_zero_of_notMem_tsupport hx) hfc.isCompact.measure_lt_top.ne le_top
  obtain ⟨R, -, hR⟩ := hfc.isCompact.isBounded.exists_pos_norm_le
  obtain ⟨f₀, M, hf₀m, hf₀M, hf₀R, hae⟩ := exists_bounded_representative hf hR
  have hf₀i : Integrable f₀ := hfi.congr hae
  have hF : 𝓕 f = 𝓕 f₀ := by
    funext ξ
    simp only [Real.fourier_eq]
    exact integral_congr_ae (hae.mono fun x hx ↦ by simp only [hx])
  have hf₀p : MemLp f₀ p volume :=
    (memLp_one_iff_integrable.2 hf₀i).of_le_of_le
      (memLp_top_of_bound hf₀i.aestronglyMeasurable M (Eventually.of_forall hf₀M)) one_ne_zero
      hp.le le_top
  obtain ⟨χ, m, hχ1, hχ0, hχle, hmi, hmp, hm0, hmF⟩ :=
    exists_small_lineAvg hp hp' hv hf₀i hf₀m hf₀M hf₀R
  set e : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1)
  have he0 : ∀ j, 0 < e j := fun j ↦ by positivity
  have het : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨Φ, hΦc, hΦ1, hΦlim, ⟨L, hLt, hL⟩, hΦ⟩ := exists_approx_identity hp.le hp' hf₀p
  choose G hGf hGc hinv using fun j ↦ exists_testFunction_sub_lineAvg hf₀i (hmi j) hf₀R χ
    (e j)⁻¹ (hmF j) (Φ j) (hΦc j)
  refine ⟨G, hGc, fun j ξ hξ ↦ ?_, ?_, ⟨1, fun j ξ ↦ ?_⟩, fun ξ hξ ↦ ?_⟩
  · have hsub : tsupport (G j) ⊆ {ξ | e j ≤ |⟪ξ, v⟫|} := by
      refine closure_minimal (fun ζ hζ ↦ ?_)
        (isClosed_le continuous_const (continuous_id.inner continuous_const).abs)
      by_contra hc
      rw [mem_ofPred_eq, not_le, real_inner_comm] at hc
      refine hζ ?_
      have : χ ((e j)⁻¹ * ⟪v, ζ⟫) = 1 := by
        refine hχ1 _ ?_
        rw [abs_mul, abs_of_pos (inv_pos.2 (he0 j)), inv_mul_le_iff₀ (he0 j), mul_one]
        exact hc.le
      rw [hGf, this, sub_self, mul_zero, zero_mul]
    intro h0
    have h1 := hsub hξ
    rw [mem_ofPred_eq, h0, abs_zero] at h1
    exact (he0 j).not_ge h1
  · have hle : ∀ j, eLpNorm (f - 𝓕⁻ (G j : E n → ℂ)) p volume ≤
        eLpNorm (fun x ↦ conv f₀ (𝓕⁻ (Φ j)) x - f₀ x) p volume + L * eLpNorm (m j) p volume := by
      intro j
      have h1 : (f - 𝓕⁻ (G j : E n → ℂ)) =ᵐ[volume]
          (fun x ↦ f₀ x - conv f₀ (𝓕⁻ (Φ j)) x) + conv (m j) (𝓕⁻ (Φ j)) := by
        filter_upwards [hae] with x hx
        rw [Pi.sub_apply, Pi.add_apply, hinv, hx]
        ring
      rw [eLpNorm_congr_ae h1]
      refine (eLpNorm_add_le hp.le).trans (add_le_add ?_ ?_)
      · exact (eLpNorm_sub_comm f₀ (conv f₀ (𝓕⁻ (Φ j))) p volume).le
      · rw [← hL j]
        exact eLpNorm_conv_le hp.le (hmp j) _
    have h1 := hΦ.add (ENNReal.Tendsto.const_mul (a := L) hm0 (Or.inr hLt))
    rw [mul_zero, add_zero] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le) hle
  · rw [one_mul, hF, hGf, norm_mul, norm_mul]
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (hχle _) (norm_nonneg _)) (hΦ1 j ξ)
      (norm_nonneg _) (by positivity)) (by rw [mul_one, mul_one])
  · rw [hF]
    have h1 : ∀ᶠ j in atTop, G j ξ = 𝓕 f₀ ξ * Φ j ξ := by
      have h2 : 0 < |⟪v, ξ⟫| := by
        rw [abs_pos, real_inner_comm]; exact hξ
      filter_upwards [het.eventually_lt_const (show 0 < |⟪v, ξ⟫| / 2 by positivity)] with j hj
      have : χ ((e j)⁻¹ * ⟪v, ξ⟫) = 0 := by
        refine hχ0 _ ?_
        rw [abs_mul, abs_of_pos (inv_pos.2 (he0 j)), le_inv_mul_iff₀ (he0 j)]
        linarith
      rw [hGf, this, sub_zero, mul_one]
    have h3 := (hΦlim ξ).const_mul (𝓕 f₀ ξ)
    rw [mul_one] at h3
    exact h3.congr' (h1.mono fun j hj ↦ hj.symm)

end StableSampling
