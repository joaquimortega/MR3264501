/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.Fefferman.Meyer

/-!
# Approximation by functions whose spectrum avoids a hyperplane
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

variable {n : ℕ} {p q : ℝ≥0∞} {K U : Set (E n)}

/-! ### Approximation away from a hyperplane -/

/-- Convergence in `L^p`, `1 < p`, from bounds in `L^∞` and `L^1`. -/
theorem tendsto_eLpNorm_of_bound (hp : 1 ≤ p) (hp' : p ≠ ∞) {g : ℕ → E n → ℂ} {A : ℕ → ℝ≥0∞}
    (hA : ∀ j x, ‖g j x‖ₑ ≤ A j) (hAt : ∀ j, A j ≠ ∞)
    (hm : ∀ j, AEStronglyMeasurable (g j) volume)
    (h : Tendsto (fun j ↦ A j ^ (p.toReal - 1) * ∫⁻ x, ‖g j x‖ₑ) atTop (𝓝 0)) :
    Tendsto (fun j ↦ eLpNorm (g j) p volume) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hP : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp' hp
  have hle : ∀ j, ∫⁻ x, ‖g j x‖ₑ ^ p.toReal ≤ A j ^ (p.toReal - 1) * ∫⁻ x, ‖g j x‖ₑ := by
    intro j
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (hAt j))]
    refine lintegral_mono fun x ↦ ?_
    have : ‖g j x‖ₑ ^ p.toReal = ‖g j x‖ₑ ^ (p.toReal - 1) * ‖g j x‖ₑ := by
      conv_lhs => rw [show p.toReal = (p.toReal - 1) + 1 by ring]
      rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]
    rw [this]
    gcongr
    exact hA j x
  have h1 : Tendsto (fun j ↦ ∫⁻ x, ‖g j x‖ₑ ^ p.toReal) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le) hle
  have h2 := h1.ennrpow_const (1 / p.toReal)
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun j ↦ ?_)
  exact (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' (hm j)).le

/-- The average of `f` along the lines of direction `v`, with weight `r`. -/
def lineAvg (v : E n) (r : ℝ → ℂ) (f : E n → ℂ) (x : E n) : ℂ := ∫ t : ℝ, f (x - t • v) * r t

theorem integrable_lineAvg_prod {v : E n} {r : ℝ → ℂ} (hr : Integrable r) (hrm : Measurable r)
    {f : E n → ℂ} (hf : Integrable f) (hfm : Measurable f) :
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

theorem lintegral_enorm_lineAvg_le {v : E n} {r : ℝ → ℂ} (hrm : Measurable r)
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
theorem enorm_lineAvg_le {v : E n} (hv : v ≠ 0) {r : ℝ → ℂ} {f : E n → ℂ} {M R B : ℝ}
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

theorem fourier_lineAvg {v : E n} {r : ℝ → ℂ} (hr : Integrable r) (hrm : Measurable r)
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

/-- The convolution of `f` with the inverse Fourier transform of an integrable function. -/
theorem fourierInv_fourier_mul {f Φ : E n → ℂ} (hf : Integrable f) (hΦ : Integrable Φ) (x : E n) :
    𝓕⁻ (fun ξ ↦ 𝓕 f ξ * Φ ξ) x = ∫ y, f y * 𝓕⁻ Φ (x - y) := by
  have hint : Integrable (fun z : E n × E n ↦
      (Real.fourierChar (⟪z.1, x⟫ - ⟪z.2, z.1⟫) : ℂ) * (Φ z.1 * f z.2))
      (volume.prod volume) := by
    refine (hΦ.mul_prod hf).bdd_mul (c := 1) ?_
      (Eventually.of_forall fun z ↦ (Circle.norm_coe _).le)
    exact (continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
      ((continuous_fst.inner continuous_const).sub
        (continuous_snd.inner continuous_fst)))).aestronglyMeasurable
  have h1 : 𝓕⁻ (fun ξ ↦ 𝓕 f ξ * Φ ξ) x =
      ∫ ξ, ∫ y, (Real.fourierChar (⟪ξ, x⟫ - ⟪y, ξ⟫) : ℂ) * (Φ ξ * f y) := by
    rw [Real.fourierInv_eq]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul]
    rw [← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [sub_eq_add_neg, AddChar.map_add_eq_mul, Circle.coe_mul]
    ring
  rw [h1, integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  have : ⟪ξ, x⟫ - ⟪y, ξ⟫ = ⟪ξ, x - y⟫ := by rw [inner_sub_right, real_inner_comm y ξ]
  simp only [this]
  ring

/-- Continuity of the translations in `L^1`. -/
theorem tendsto_lintegral_translate {f : E n → ℂ} (hf : Integrable f) (w : E n) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫⁻ x, ‖f (x - e j • w) - f x‖ₑ) atTop (𝓝 0) := by
  have hf1 : MemLp f 1 volume := memLp_one_iff_integrable.2 hf
  set F := hf1.toLp f
  let g : ℝ → C(E n, E n) := fun t ↦ ⟨fun x ↦ x - t • w, by fun_prop⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous fun z : ℝ × E n ↦ z.2 - z.1 • w
    fun_prop)
  have hgm : ∀ t, MeasurePreserving (g t) volume volume := fun t ↦
    measurePreserving_sub_right volume (t • w)
  have h := Filter.Tendsto.compMeasurePreservingLp (tendsto_const_nhds (x := F))
    ((hg.tendsto 0).comp he) (fun j ↦ hgm (e j)) (hgm 0) ENNReal.one_ne_top
  have h0 : Lp.compMeasurePreserving (g 0) (hgm 0) F = F := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving F (hgm 0)] with x hx
    rw [hx]
    simp [g]
  rw [h0, tendsto_iff_edist_tendsto_0] at h
  refine h.congr fun j ↦ ?_
  rw [Lp.edist_def, eLpNorm_one_eq_lintegral_eNorm
    ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))]
  refine lintegral_congr_ae ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving F (hgm (e j)), hf1.coeFn_toLp,
    (hgm (e j)).quasiMeasurePreserving.ae_eq_comp hf1.coeFn_toLp] with x h1 h2 h3
  simp only [Function.comp_apply, Pi.sub_apply] at h1 h2 h3 ⊢
  rw [h1, h3, h2]
  rfl

/-- The approximate identity `f ⋆ θ_ε → f` in `L^1`, and the uniform bounds. -/
theorem exists_approx_identity {f : E n → ℂ} (hf : Integrable f) (hfm : Measurable f)
    {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) :
    ∃ Φ : ℕ → 𝓢(E n, ℂ), (∀ j, HasCompactSupport (Φ j)) ∧ (∀ j ξ, ‖Φ j ξ‖ ≤ 1) ∧
      (∀ ξ, Tendsto (fun j ↦ Φ j ξ) atTop (𝓝 1)) ∧
      (∃ L : ℝ≥0∞, L ≠ ∞ ∧ ∀ j, eLpNorm (𝓕⁻ (Φ j) : 𝓢(E n, ℂ)) 1 volume = L ∧
        ∀ x, ‖conv f (𝓕⁻ (Φ j)) x - f x‖ₑ ≤ L * ENNReal.ofReal M + ENNReal.ofReal M) ∧
      Tendsto (fun j ↦ ∫⁻ x, ‖conv f (𝓕⁻ (Φ j)) x - f x‖ₑ) atTop (𝓝 0) := by
  let β : ContDiffBump (0 : E n) := ⟨1, 2, one_pos, one_lt_two⟩
  have hβc : HasCompactSupport (fun ξ ↦ (β ξ : ℂ)) :=
    β.hasCompactSupport.comp_left (g := fun t : ℝ ↦ (t : ℂ)) rfl
  have hβd : ContDiff ℝ (⊤ : ℕ∞) (fun ξ ↦ (β ξ : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp β.contDiff
  set φ : 𝓢(E n, ℂ) := hβc.toSchwartzMap hβd
  have hφc : HasCompactSupport (φ : E n → ℂ) := hβc
  set e : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1)
  have he0 : ∀ j, 0 < e j := fun j ↦ by positivity
  have het : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hD : ∀ j, ∃ H : 𝓢(E n, ℂ), ∀ ζ, H ζ = φ (e j • (ζ - 0)) := fun j ↦
    exists_schwartz_dilate φ hφc (he0 j) 0
  choose Φ hΦ using hD
  have hΦf : ∀ j, (Φ j : E n → ℂ) = fun ζ ↦ φ (e j • (ζ - 0)) := fun j ↦ funext (hΦ j)
  set θ : 𝓢(E n, ℂ) := 𝓕⁻ φ with hθ
  have hθj : ∀ j w, (𝓕⁻ (Φ j) : 𝓢(E n, ℂ)) (e j • w) = ((e j ^ n)⁻¹ : ℝ) • θ w := by
    intro j w
    rw [hθ, SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, hΦf j,
      fourierInv_comp_smul_sub _ (he0 j), inner_zero_left, AddChar.map_zero_eq_one, Circle.coe_one,
      one_mul, inv_smul_smul₀ (he0 j).ne']
  have hscale : ∀ (j : ℕ) (F : E n → ℂ), ∫ z, F z = (e j ^ n) • ∫ w, F (e j • w) := by
    intro j F
    rw [Measure.integral_comp_smul volume F, finrank_euclideanSpace_fin,
      abs_of_pos (inv_pos.2 (pow_pos (he0 j) _)), smul_smul,
      mul_inv_cancel₀ (pow_ne_zero _ (he0 j).ne'), one_smul]
  have hθ1 : ∫ w, θ w = 1 := by
    have h1 : 𝓕 (θ : E n → ℂ) 0 = φ 0 := by
      rw [← SchwartzMap.fourier_coe, hθ, FourierTransform.fourier_fourierInv_eq]
    have h2 : φ 0 = 1 := by
      change (β 0 : ℂ) = 1
      rw [β.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), Complex.ofReal_one]
    rw [h2, Real.fourier_eq] at h1
    simpa using h1
  have hconv : ∀ j x, conv f (𝓕⁻ (Φ j)) x = ∫ w, θ w * f (x - e j • w) := by
    intro j x
    rw [conv, ← integral_sub_left_eq_self _ volume x, hscale j, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    simp only [sub_sub_cancel]
    rw [hθj, mul_smul_comm, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ (he0 j).ne'), one_smul,
      mul_comm]
  have hθi : Integrable (θ : E n → ℂ) := θ.integrable
  have hint : ∀ j x, Integrable fun w ↦ θ w * f (x - e j • w) := by
    intro j x
    exact hθi.mul_bdd (hfm.comp (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun w ↦ hM _)
  have hdiff : ∀ j x, conv f (𝓕⁻ (Φ j)) x - f x = ∫ w, θ w * (f (x - e j • w) - f x) := by
    intro j x
    simp_rw [mul_sub]
    rw [integral_sub (hint j x) (hθi.mul_const _), integral_mul_const, hθ1, one_mul, hconv]
  set L : ℝ≥0∞ := ∫⁻ w, ‖θ w‖ₑ with hL
  have hLt : L ≠ ∞ := hθi.hasFiniteIntegral.ne
  have hMe : ∀ x, ‖f x‖ₑ ≤ ENNReal.ofReal M := fun x ↦ by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hM x)
  refine ⟨Φ, fun j ↦ ?_, fun j ξ ↦ ?_, fun ξ ↦ ?_, ⟨L, hLt, fun j ↦ ⟨?_, fun x ↦ ?_⟩⟩, ?_⟩
  · have h := hφc.comp_homeomorph (Homeomorph.smulOfNeZero (e j) (he0 j).ne' : E n ≃ₜ E n)
    rw [hΦf j]
    simpa [Function.comp_def] using h
  · rw [hΦ]
    change ‖(β _ : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg β.nonneg]
    exact β.le_one
  · have h1 : Tendsto (fun j ↦ φ (e j • (ξ - 0))) atTop (𝓝 (φ ((0 : ℝ) • (ξ - 0)))) :=
      (φ.continuous.tendsto _).comp (het.smul_const _)
    have h2 : φ ((0 : ℝ) • (ξ - 0)) = 1 := by
      rw [zero_smul]
      change (β 0 : ℂ) = 1
      rw [β.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), Complex.ofReal_one]
    rw [h2] at h1
    exact h1.congr fun j ↦ (hΦ j ξ).symm
  · rw [eLpNorm_one_eq_lintegral_eNorm (SchwartzMap.continuous _).aestronglyMeasurable]
    rw [hL, ← ofReal_integral_norm_eq_lintegral_eNorm (𝓕⁻ (Φ j) : 𝓢(E n, ℂ)).integrable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hθi]
    congr 1
    have h1 := Measure.integral_comp_smul volume
      (fun w ↦ ‖(𝓕⁻ (Φ j) : 𝓢(E n, ℂ)) w‖) (e j)
    rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.2 (pow_pos (he0 j) _))] at h1
    simp_rw [hθj, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (pow_pos (he0 j) n).le)] at h1
    rw [integral_const_mul, smul_eq_mul] at h1
    exact (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ (he0 j).ne')) h1).symm
  · refine (eNorm_sub_le).trans (add_le_add ?_ (hMe x))
    rw [hconv]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [hL, ← lintegral_mul_const _ θ.continuous.measurable.eNorm]
    refine lintegral_mono fun w ↦ ?_
    rw [eNorm_mul]
    gcongr
    exact hMe _
  · set I : ℝ≥0∞ := ∫⁻ x, ‖f x‖ₑ
    have hIt : I ≠ ∞ := hf.hasFiniteIntegral.ne
    have hmeas : ∀ j, Measurable fun z : E n × E n ↦ ‖θ z.2‖ₑ * ‖f (z.1 - e j • z.2) - f z.1‖ₑ :=
      fun j ↦ (θ.continuous.measurable.comp measurable_snd).eNorm.mul
        ((hfm.comp (by fun_prop)).sub (hfm.comp measurable_fst)).eNorm
    have hle : ∀ j, ∫⁻ x, ‖conv f (𝓕⁻ (Φ j)) x - f x‖ₑ ≤
        ∫⁻ w, ‖θ w‖ₑ * ∫⁻ x, ‖f (x - e j • w) - f x‖ₑ := by
      intro j
      calc ∫⁻ x, ‖conv f (𝓕⁻ (Φ j)) x - f x‖ₑ
          ≤ ∫⁻ x, ∫⁻ w, ‖θ w‖ₑ * ‖f (x - e j • w) - f x‖ₑ := by
            refine lintegral_mono fun x ↦ ?_
            rw [hdiff]
            refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
            simp_rw [eNorm_mul]
        _ = ∫⁻ w, ∫⁻ x, ‖θ w‖ₑ * ‖f (x - e j • w) - f x‖ₑ :=
            lintegral_lintegral_swap (hmeas j).aemeasurable
        _ = _ := lintegral_congr fun w ↦ lintegral_const_mul' _ _ eNorm_ne_top
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) hle
    have := tendsto_lintegral_of_dominated_convergence (μ := (volume : Measure (E n)))
      (F := fun j w ↦ ‖θ w‖ₑ * ∫⁻ x, ‖f (x - e j • w) - f x‖ₑ) (f := fun _ ↦ 0)
      (fun w ↦ ‖θ w‖ₑ * (I + I)) (fun j ↦ by
        simpa only [lintegral_const_mul' _ _ eNorm_ne_top] using (hmeas j).lintegral_prod_left')
      (fun j ↦ Eventually.of_forall fun w ↦ by
        simp only []
        gcongr
        refine (lintegral_mono fun x ↦ eNorm_sub_le).trans_eq ?_
        rw [lintegral_add_right _ hfm.eNorm, lintegral_sub_right_eq_self fun x ↦ ‖f x‖ₑ])
      (by
        rw [lintegral_mul_const _ θ.continuous.measurable.eNorm]
        exact ENNReal.mul_ne_top hLt (ENNReal.add_ne_top.2 ⟨hIt, hIt⟩))
      (Eventually.of_forall fun w ↦ by
        have h := ENNReal.Tendsto.const_mul (a := ‖θ w‖ₑ)
          (tendsto_lintegral_translate hf w het) (Or.inr eNorm_ne_top)
        simpa using h)
    simpa using this

/-- A bounded integrable function is in every `L^p`. -/
theorem memLp_of_bound_of_integrable (hp : 1 ≤ p) (hp' : p ≠ ∞) {g : E n → ℂ} (hg : Integrable g)
    {A : ℝ} (hA : ∀ x, ‖g x‖ ≤ A) : MemLp g p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hP : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp' hp
  rw [← integrable_norm_rpow_iff hg.aestronglyMeasurable hp0 hp']
  refine (hg.norm.const_mul (A ^ (p.toReal - 1))).mono'
    (hg.aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  have h1 : ‖g x‖ ^ p.toReal = ‖g x‖ ^ (p.toReal - 1) * ‖g x‖ := by
    conv_lhs => rw [show p.toReal = (p.toReal - 1) + 1 by ring]
    rw [Real.rpow_add_of_nonneg (norm_nonneg _) (by linarith) zero_le_one, Real.rpow_one]
  rw [Real.norm_of_nonneg (by positivity), h1]
  gcongr
  exact hA x

/-- A bounded function with bounded support has a measurable representative with these bounds
everywhere. -/
theorem exists_bounded_representative {f : E n → ℂ} (hf : MemLp f ∞ volume) {R : ℝ}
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

/-- The averages of `f₀` along the lines of direction `v`, with wider and wider weights, are small
in `L^p`, and they keep the Fourier transform of `f₀` near the hyperplane `vᗮ`. -/
theorem exists_small_lineAvg (hp : 1 < p) (hp' : p ≠ ∞) {v : E n} (hv : v ≠ 0) {f₀ : E n → ℂ}
    (hf₀i : Integrable f₀) (hf₀m : Measurable f₀) {M R : ℝ} (hf₀M : ∀ x, ‖f₀ x‖ ≤ M)
    (hf₀R : ∀ x, R < ‖x‖ → f₀ x = 0) :
    ∃ χ : 𝓢(ℝ, ℂ), ∃ m : ℕ → E n → ℂ,
      (∀ t : ℝ, |t| ≤ 1 → χ t = 1) ∧ (∀ t : ℝ, 2 ≤ |t| → χ t = 0) ∧ (∀ t : ℝ, ‖1 - χ t‖ ≤ 1) ∧
      (∀ j, Integrable (m j)) ∧ (∀ j, MemLp (m j) p volume) ∧
      Tendsto (fun j ↦ eLpNorm (m j) p volume) atTop (𝓝 0) ∧
      ∀ (j : ℕ) ξ, 𝓕 (m j) ξ = 𝓕 f₀ ξ * χ ((1 / ((j : ℝ) + 1))⁻¹ * ⟪v, ξ⟫) := by
  -- the weights of the averages along the lines
  let β : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hβc : HasCompactSupport (fun t ↦ (β t : ℂ)) :=
    β.hasCompactSupport.comp_left (g := fun t : ℝ ↦ (t : ℂ)) rfl
  have hβd : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ (β t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp β.contDiff
  set χ : 𝓢(ℝ, ℂ) := hβc.toSchwartzMap hβd
  set ρ : 𝓢(ℝ, ℂ) := 𝓕⁻ χ with hρ
  have hρχ : 𝓕 (ρ : ℝ → ℂ) = χ := by
    rw [← SchwartzMap.fourier_coe, hρ, FourierTransform.fourier_fourierInv_eq]
  set e : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1)
  have he0 : ∀ j, 0 < e j := fun j ↦ by positivity
  have het : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set r : ℕ → ℝ → ℂ := fun j t ↦ (e j : ℂ) * ρ (e j * t)
  have hri : ∀ j, Integrable (r j) := fun j ↦ (ρ.integrable.comp_mul_left' (he0 j).ne').const_mul _
  have hrm : ∀ j, Measurable (r j) := fun j ↦
    (continuous_const.mul (ρ.continuous.comp (continuous_const_mul _))).measurable
  have hrn : ∀ j t, ‖r j t‖ = e j * ‖ρ (e j * t)‖ := fun j t ↦ by
    simp only [r, norm_mul, Complex.norm_real, Real.norm_of_nonneg (he0 j).le]
  have hr1 : ∀ j, ∫⁻ t, ‖r j t‖ₑ = ∫⁻ t, ‖ρ t‖ₑ := by
    intro j
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hri j),
      ← ofReal_integral_norm_eq_lintegral_eNorm ρ.integrable]
    simp_rw [hrn]
    rw [integral_const_mul, Measure.integral_comp_mul_left (fun t ↦ ‖ρ t‖), smul_eq_mul,
      abs_of_pos (inv_pos.2 (he0 j)), mul_inv_cancel_left₀ (he0 j).ne']
  have hrF : ∀ j w, 𝓕 (r j) w = χ ((e j)⁻¹ * w) := by
    intro j w
    rw [← hρχ, Real.fourier_real_eq, Real.fourier_real_eq]
    have h1 : ∀ t : ℝ, Real.fourierChar (-(t * w)) • r j t = (e j : ℂ) *
        (fun u ↦ Real.fourierChar (-(u * ((e j)⁻¹ * w))) • ρ u) (e j * t) := by
      intro t
      have : e j * t * ((e j)⁻¹ * w) = t * w := by
        have := (he0 j).ne'
        field_simp
      simp only [r, this, Circle.smul_def, smul_eq_mul]
      ring
    simp_rw [h1]
    rw [integral_const_mul, Measure.integral_comp_mul_left
      (fun u ↦ Real.fourierChar (-(u * ((e j)⁻¹ * w))) • ρ u), abs_of_pos (inv_pos.2 (he0 j)),
      Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (he0 j).ne',
      Complex.ofReal_one, one_mul]
  set m : ℕ → E n → ℂ := fun j ↦ lineAvg v (r j) f₀
  have hmi : ∀ j, Integrable (m j) := fun j ↦
    (integrable_lineAvg_prod (hri j) (hrm j) hf₀i hf₀m).integral_prod_left
  -- the averages are small in `L^p`
  set B : ℝ := SchwartzMap.seminorm ℝ 0 0 ρ
  have hB : ∀ t, ‖ρ t‖ ≤ B := fun t ↦ ρ.norm_le_seminorm ℝ t
  have hrB : ∀ j t, ‖r j t‖ ≤ e j * B := fun j t ↦ by
    rw [hrn]; exact mul_le_mul_of_nonneg_left (hB _) (he0 j).le
  set A : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (M * (e j * B)) * ENNReal.ofReal (2 * R / ‖v‖)
  have hmA : ∀ j x, ‖m j x‖ₑ ≤ A j := fun j x ↦ enorm_lineAvg_le hv hf₀M hf₀R (hrB j) x
  have hAt : ∀ j, A j ≠ ∞ := fun j ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hP : 0 < p.toReal - 1 := by
    have : 1 < p.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp').2 hp
    linarith
  have hfl : ∫⁻ x, ‖f₀ x‖ₑ ≠ ∞ := hf₀i.hasFiniteIntegral.ne
  have hρl : ∫⁻ t, ‖ρ t‖ₑ ≠ ∞ := ρ.integrable.hasFiniteIntegral.ne
  have hm0 : Tendsto (fun j ↦ eLpNorm (m j) p volume) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_of_bound hp.le hp' hmA hAt (fun j ↦ (hmi j).aestronglyMeasurable) ?_
    have hA0 : Tendsto A atTop (𝓝 0) := by
      have h1 : Tendsto (fun j ↦ ENNReal.ofReal (M * (e j * B))) atTop (𝓝 0) := by
        have := ENNReal.tendsto_ofReal ((het.mul_const B).const_mul M)
        simpa using this
      have := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (2 * R / ‖v‖)) h1
        (Or.inr ENNReal.ofReal_ne_top)
      simpa using this
    have h2 := hA0.ennrpow_const (p.toReal - 1)
    rw [ENNReal.zero_rpow_of_pos hP] at h2
    set I : ℝ≥0∞ := (∫⁻ t, ‖ρ t‖ₑ) * ∫⁻ x, ‖f₀ x‖ₑ with hI
    have h3 := ENNReal.Tendsto.mul_const (b := I) h2 (Or.inr (ENNReal.mul_ne_top hρl hfl))
    rw [zero_mul] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ ↦ zero_le)
      fun j ↦ ?_
    change A j ^ (p.toReal - 1) * ∫⁻ x, ‖m j x‖ₑ ≤ A j ^ (p.toReal - 1) * I
    gcongr
    rw [hI, ← hr1 j]
    exact lintegral_enorm_lineAvg_le (hrm j) hf₀m
  have hmp : ∀ j, MemLp (m j) p volume := by
    intro j
    refine memLp_of_bound_of_integrable hp.le hp' (hmi j) (A := (A j).toReal) fun x ↦ ?_
    have := ENNReal.toReal_mono (hAt j) (hmA j x)
    simpa using this
  have hχ1 : ∀ t : ℝ, |t| ≤ 1 → χ t = 1 := by
    intro t ht
    change (β t : ℂ) = 1
    rw [β.one_of_mem_closedBall (by simpa [β] using ht), Complex.ofReal_one]
  have hχ0 : ∀ t : ℝ, 2 ≤ |t| → χ t = 0 := by
    intro t ht
    change (β t : ℂ) = 0
    rw [β.zero_of_le_dist (by simpa [β] using ht), Complex.ofReal_zero]
  have hχle : ∀ t : ℝ, ‖1 - χ t‖ ≤ 1 := by
    intro t
    change ‖1 - (β t : ℂ)‖ ≤ 1
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h1 := β.nonneg (x := t)
    have h2 := β.le_one (x := t)
    constructor <;> linarith
  refine ⟨χ, m, hχ1, hχ0, hχle, hmi, hmp, hm0, fun j ξ ↦ ?_⟩
  change 𝓕 (lineAvg v (r j) f₀) ξ = 𝓕 f₀ ξ * χ ((e j)⁻¹ * ⟪v, ξ⟫)
  rw [fourier_lineAvg (hri j) (hrm j) hf₀i hf₀m, hrF]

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
  have hfi : Integrable f := by
    have h1 : MemLp f 1 volume :=
      hf.mono_exponent_of_measure_support_ne_top (s := tsupport f)
        (fun x hx ↦ image_eq_zero_of_notMem_tsupport hx) hfc.isCompact.measure_lt_top.ne le_top
    exact memLp_one_iff_integrable.1 h1
  obtain ⟨R, -, hR⟩ := hfc.isCompact.isBounded.exists_pos_norm_le
  obtain ⟨f₀, M, hf₀m, hf₀M, hf₀R, hae⟩ := exists_bounded_representative hf hR
  have hf₀i : Integrable f₀ := hfi.congr hae
  have hF : 𝓕 f = 𝓕 f₀ := by
    funext ξ
    simp only [Real.fourier_eq]
    exact integral_congr_ae (hae.mono fun x hx ↦ by simp only [hx])
  obtain ⟨χ, m, hχ1, hχ0, hχle, hmi, hmp, hm0, hmF⟩ :=
    exists_small_lineAvg hp hp' hv hf₀i hf₀m hf₀M hf₀R
  set e : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1)
  have he0 : ∀ j, 0 < e j := fun j ↦ by positivity
  have het : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hP : 0 < p.toReal - 1 := by
    have : 1 < p.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp').2 hp
    linarith
  -- the approximate identity
  obtain ⟨Φ, hΦc, hΦ1, hΦlim, ⟨L, hLt, hL⟩, hΦ⟩ := exists_approx_identity hf₀i hf₀m hf₀M
  set h : ℕ → E n → ℂ := fun j ↦ conv f₀ (𝓕⁻ (Φ j))
  have hh : ∀ j, h j = 𝓕⁻ (fun ξ ↦ 𝓕 f₀ ξ * Φ j ξ) := by
    intro j
    funext x
    rw [fourierInv_fourier_mul hf₀i (Φ j).integrable]
    simp only [h, conv, SchwartzMap.fourierInv_coe]
  have hcont : ∀ F : E n → ℂ, Integrable F → Continuous (𝓕⁻ F) := by
    intro F hF
    rw [Real.fourierInv_eq_fourier_comp_neg]
    have := (Measure.measurePreserving_neg (volume : Measure (E n))).integrable_comp_of_integrable
      hF
    exact this.continuous_fourier
  have hprod : ∀ F : E n → ℂ, Integrable F → ∀ j, Integrable (fun ξ ↦ 𝓕 F ξ * Φ j ξ) := by
    intro F hF j
    refine (Φ j).integrable.bdd_mul (c := ∫ x, ‖F x‖) hF.continuous_fourier.aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ ?_)
    exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  have hhc : ∀ j, Continuous (h j) := fun j ↦ by rw [hh]; exact hcont _ (hprod _ hf₀i j)
  have hh0 : Tendsto (fun j ↦ eLpNorm (fun x ↦ h j x - f₀ x) p volume) atTop (𝓝 0) := by
    set D : ℝ≥0∞ := L * ENNReal.ofReal M + ENNReal.ofReal M
    have hDt : D ≠ ∞ := ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top hLt ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
    refine tendsto_eLpNorm_of_bound hp.le hp' (A := fun _ ↦ D) (fun j x ↦ (hL j).2 x)
      (fun _ ↦ hDt) (fun j ↦ (hhc j).aestronglyMeasurable.sub hf₀i.aestronglyMeasurable) ?_
    have := ENNReal.Tendsto.const_mul (a := D ^ (p.toReal - 1)) hΦ
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg hP.le hDt))
    rwa [mul_zero] at this
  -- the test functions
  set ℓ : E n → ℝ := fun ξ ↦ ⟪v, ξ⟫
  have hfd : ContDiff ℝ (⊤ : ℕ∞) (𝓕 f₀) := by
    refine Real.contDiff_fourier fun k _ ↦ ?_
    refine (hf₀i.norm.const_mul (R ^ k)).mono'
      ((continuous_norm.pow k).aestronglyMeasurable.mul hf₀i.aestronglyMeasurable.norm)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases hx : ‖x‖ ≤ R
    · gcongr
    · simp [hf₀R x (not_le.1 hx)]
  set Gf : ℕ → E n → ℂ := fun j ξ ↦ 𝓕 f₀ ξ * (1 - χ ((e j)⁻¹ * ℓ ξ)) * Φ j ξ with hGf
  have hGc : ∀ j, HasCompactSupport (Gf j) := fun j ↦ (hΦc j).mul_left
  have hGd : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (Gf j) := fun j ↦
    (hfd.mul (contDiff_const.sub ((χ.smooth ⊤).comp
      (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id))))).mul ((Φ j).smooth ⊤)
  set G : ℕ → 𝓢(E n, ℂ) := fun j ↦ (hGc j).toSchwartzMap (hGd j)
  have hGG : ∀ j, (G j : E n → ℂ) = Gf j := fun j ↦ rfl
  have hinv : ∀ j x, 𝓕⁻ (G j : E n → ℂ) x = h j x - conv (m j) (𝓕⁻ (Φ j)) x := by
    intro j x
    have h1 : conv (m j) (𝓕⁻ (Φ j)) x = 𝓕⁻ (fun ξ ↦ 𝓕 (m j) ξ * Φ j ξ) x := by
      rw [fourierInv_fourier_mul (hmi j) (Φ j).integrable]
      simp only [conv, SchwartzMap.fourierInv_coe]
    have h2 : Gf j = fun ξ ↦ 𝓕 f₀ ξ * Φ j ξ - 𝓕 (m j) ξ * Φ j ξ := by
      funext ξ
      rw [show 𝓕 (m j) ξ = 𝓕 f₀ ξ * χ ((e j)⁻¹ * ℓ ξ) from hmF j ξ]
      simp only [hGf]
      ring
    have hint : ∀ F : E n → ℂ, Integrable F →
        Integrable fun ξ ↦ Real.fourierChar ⟪ξ, x⟫ • F ξ := by
      intro F hF
      have := (Real.fourierIntegral_convergent_iff (μ := volume) (-x)).2 hF
      simpa only [inner_neg_right, neg_neg] using this
    rw [h1, hh, hGG, h2]
    simp only [Real.fourierInv_eq, smul_sub]
    exact integral_sub (hint _ (hprod _ hf₀i j)) (hint _ (hprod _ (hmi j) j))
  refine ⟨G, hGc, fun j ξ hξ ↦ ?_, ?_, ⟨1, fun j ξ ↦ ?_⟩, fun ξ hξ ↦ ?_⟩
  · have hsub : tsupport (G j) ⊆ {ξ | e j ≤ |⟪ξ, v⟫|} := by
      refine closure_minimal (fun ζ hζ ↦ ?_)
        (isClosed_le continuous_const (continuous_id.inner continuous_const).abs)
      by_contra hc
      rw [mem_ofPred_eq, not_le, real_inner_comm] at hc
      refine hζ ?_
      have : χ ((e j)⁻¹ * ℓ ζ) = 1 := by
        refine hχ1 _ ?_
        rw [abs_mul, abs_of_pos (inv_pos.2 (he0 j)), inv_mul_le_iff₀ (he0 j), mul_one]
        exact hc.le
      rw [hGG]
      simp only [hGf, this, sub_self, mul_zero, zero_mul]
    intro h0
    have h1 := hsub hξ
    rw [mem_ofPred_eq, h0, abs_zero] at h1
    exact (he0 j).not_ge h1
  · have hle : ∀ j, eLpNorm (f - 𝓕⁻ (G j : E n → ℂ)) p volume ≤
        eLpNorm (fun x ↦ h j x - f₀ x) p volume + L * eLpNorm (m j) p volume := by
      intro j
      have h1 : (f - 𝓕⁻ (G j : E n → ℂ)) =ᵐ[volume]
          (fun x ↦ f₀ x - h j x) + conv (m j) (𝓕⁻ (Φ j)) := by
        filter_upwards [hae] with x hx
        rw [Pi.sub_apply, Pi.add_apply, hinv, hx]
        ring
      rw [eLpNorm_congr_ae h1]
      refine (eLpNorm_add_le hp.le).trans (add_le_add ?_ ?_)
      · exact (eLpNorm_sub_comm f₀ (h j) p volume).le
      · rw [← (hL j).1]
        exact eLpNorm_conv_le hp.le (hmp j) _
    have h1 := hh0.add (ENNReal.Tendsto.const_mul (a := L) hm0 (Or.inr hLt))
    rw [mul_zero, add_zero] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le) hle
  · rw [one_mul, hF, hGG]
    simp only [hGf, norm_mul]
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (hχle _) (norm_nonneg _)) (hΦ1 j ξ)
      (norm_nonneg _) (by positivity)) (by rw [mul_one, mul_one])
  · rw [hF]
    have h1 : ∀ᶠ j in atTop, Gf j ξ = 𝓕 f₀ ξ * Φ j ξ := by
      have h2 : 0 < |ℓ ξ| := by
        change 0 < |⟪v, ξ⟫|
        rw [abs_pos, real_inner_comm]; exact hξ
      filter_upwards [het.eventually_lt_const (show 0 < |ℓ ξ| / 2 by positivity)] with j hj
      have : χ ((e j)⁻¹ * ℓ ξ) = 0 := by
        refine hχ0 _ ?_
        rw [abs_mul, abs_of_pos (inv_pos.2 (he0 j)), le_inv_mul_iff₀ (he0 j)]
        linarith
      simp only [hGf, this, sub_zero, mul_one]
    have h3 := (hΦlim ξ).const_mul (𝓕 f₀ ξ)
    rw [mul_one] at h3
    exact h3.congr' (h1.mono fun j hj ↦ hj.symm)

end StableSampling
