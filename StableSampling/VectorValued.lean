/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Square functions (Marcinkiewicz and Zygmund)
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

section Average

variable {ι : Type*} [Fintype ι]

/-- The `r`-th moment of the linear form `⟪v, ·⟫` on the unit ball. -/
private def ballMoment (r : ℝ) (v : EuclideanSpace ℂ ι) : ℝ≥0∞ :=
  ∫⁻ w in Metric.ball (0 : EuclideanSpace ℂ ι) 1, ‖inner ℂ v w‖ₑ ^ r

/-- The moment is invariant under the unitary maps. -/
private lemma ballMoment_unit {r : ℝ} {u u' : EuclideanSpace ℂ ι}
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (hU : U u = u') :
    ballMoment r u' = ballMoment r u := by
  let V : EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℂ ι :=
    ⟨U.symm.toLinearEquiv.restrictScalars ℝ, U.symm.norm_map⟩
  have hV : ∀ w, V w = U.symm w := fun _ ↦ rfl
  have hpre : V ⁻¹' Metric.ball 0 1 = Metric.ball 0 1 := by
    ext w; simp [V]
  unfold ballMoment
  conv_rhs => rw [← V.measurePreserving.setLIntegral_comp_preimage_emb
    V.toHomeomorph.measurableEmbedding, hpre]
  refine lintegral_congr fun w ↦ ?_
  rw [hV, ← hU, ← U.inner_map_map u (U.symm w), U.apply_symm_apply]

/-- A unitary map sends a basis vector to any given unit vector. -/
private lemma exists_isometry_apply_single [DecidableEq ι] (i₀ : ι) {u : EuclideanSpace ℂ ι}
    (hu : ‖u‖ = 1) :
    ∃ U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι, U (EuclideanSpace.single i₀ 1) = u := by
  have horth : Orthonormal ℂ (({i₀} : Set ι).domRestrict fun _ ↦ u) :=
    ⟨fun _ ↦ hu, fun a b hab ↦ (hab (Subsingleton.elim a b)).elim⟩
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := ι))
  refine ⟨(EuclideanSpace.basisFun ι ℂ).equiv b (Equiv.refl ι), ?_⟩
  rw [← EuclideanSpace.basisFun_apply, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply]
  exact hb i₀ rfl

/-- The `r`-th moment of `⟪v, ·⟫` on the unit ball is a constant, neither zero nor infinite,
times `‖v‖ ^ r`. -/
private lemma exists_ballMoment_eq [Nonempty ι] {r : ℝ} (hr : 0 < r) :
    ∃ κ : ℝ≥0∞, κ ≠ 0 ∧ κ ≠ ∞ ∧
      ∀ v : EuclideanSpace ℂ ι, ballMoment r v = κ * ‖v‖ₑ ^ r := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set e : EuclideanSpace ℂ ι := EuclideanSpace.single i₀ 1 with he
  have hen : ‖e‖ = 1 := by simp [he]
  refine ⟨ballMoment r e, ?_, ?_, fun v ↦ ?_⟩
  · set c : EuclideanSpace ℂ ι := (1 / 2 : ℂ) • e with hc
    have hcn : ‖c‖ = 1 / 2 := by rw [hc, norm_smul, hen]; norm_num
    have hsub : Metric.ball c (1 / 4) ⊆ Metric.ball 0 1 := by
      refine Metric.ball_subset_ball' ?_
      rw [dist_zero_right, hcn]; norm_num
    have hlow : ∀ w ∈ Metric.ball c (1 / 4), ENNReal.ofReal (1 / 4) ^ r ≤ ‖inner ℂ e w‖ₑ ^ r := by
      intro w hw
      refine ENNReal.rpow_le_rpow ?_ hr.le
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ‖inner ℂ e (w - c)‖ ≤ 1 / 4 := by
        refine (norm_inner_le_norm _ _).trans ?_
        rw [hen, one_mul, ← dist_eq_norm]
        exact (Metric.mem_ball.1 hw).le
      have h2 : inner ℂ e c = (1 / 2 : ℂ) := by
        rw [hc, inner_smul_right, inner_self_eq_norm_sq_to_K, hen]; simp
      have h3 := norm_sub_norm_le (inner ℂ e c) (inner ℂ e w)
      rw [← inner_sub_right, ← neg_sub w c, inner_neg_right, norm_neg, h2] at h3
      norm_num at h3 h1
      linarith
    refine (lt_of_lt_of_le ?_ (lintegral_mono_set hsub)).ne'
    refine lt_of_lt_of_le ?_ (setLIntegral_mono' measurableSet_ball hlow)
    rw [setLIntegral_const]
    refine ENNReal.mul_pos ?_ (Metric.measure_ball_pos volume c (by norm_num)).ne'
    exact (ENNReal.rpow_pos (by norm_num) ENNReal.ofReal_ne_top).ne'
  · refine (lt_of_le_of_lt (setLIntegral_mono' measurableSet_ball (g := fun _ ↦ 1)
      fun w hw ↦ ?_) ?_).ne
    · refine ENNReal.rpow_le_one ?_ hr.le
      rw [← ofReal_norm, ENNReal.ofReal_le_one]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [hen, one_mul]
      exact (mem_ball_zero_iff.1 hw).le
    · rw [setLIntegral_const, one_mul]
      exact measure_ball_lt_top
  · rcases eq_or_ne v 0 with rfl | hv
    · simp [ballMoment, hr]
    have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    set u : EuclideanSpace ℂ ι := (‖v‖⁻¹ : ℂ) • v with hu
    have hun : ‖u‖ = 1 := by
      rw [hu, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hv']
    have hvu : v = (‖v‖ : ℂ) • u := by
      rw [hu, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hv'), one_smul]
    obtain ⟨U, hU⟩ := exists_isometry_apply_single i₀ hun
    have h1 : ballMoment r v = ‖v‖ₑ ^ r * ballMoment r u := by
      unfold ballMoment
      rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hr.le eNorm_ne_top)]
      refine lintegral_congr fun w ↦ ?_
      conv_lhs => rw [hvu]
      rw [inner_smul_left, Complex.conj_ofReal, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hr.le,
        ← ofReal_norm (‖v‖ : ℂ), Complex.norm_real, norm_norm, ofReal_norm]
    rw [h1, ballMoment_unit U hU, mul_comm]

/-- The average over the unit ball of the `r`-th power of a linear combination is a multiple of
the `r`-th power of the `ℓ²` norm of the coefficients. -/
private lemma exists_lintegral_ball_eq [Nonempty ι] {r : ℝ} (hr : 0 < r) :
    ∃ κ : ℝ≥0∞, κ ≠ 0 ∧ κ ≠ ∞ ∧ ∀ a : ι → ℂ,
      ∫⁻ w in Metric.ball (0 : EuclideanSpace ℂ ι) 1, ‖∑ i, w i * a i‖ₑ ^ r
        = κ * ‖√(∑ i, ‖a i‖ ^ 2)‖ₑ ^ r := by
  obtain ⟨κ, h0, htop, h⟩ := exists_ballMoment_eq (ι := ι) hr
  refine ⟨κ, h0, htop, fun a ↦ ?_⟩
  set v : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i ↦ starRingEnd ℂ (a i) with hv
  have hvn : ‖v‖ = √(∑ i, ‖a i‖ ^ 2) := by
    simp [hv, EuclideanSpace.norm_eq]
  have hin : ∀ w : EuclideanSpace ℂ ι, inner ℂ v w = ∑ i, w i * a i := by
    intro w
    simp [hv, PiLp.inner_apply]
  have := h v
  unfold ballMoment at this
  simp_rw [hin] at this
  rw [this, ← hvn, ← ofReal_norm v, ← ofReal_norm (‖v‖), norm_norm]

/-- Averaging the hypothesis over the unit ball. -/
private lemma lintegral_sqrt_sum_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    [Nonempty ι] {r : ℝ} (hr : 0 < r) {g h : ι → α → ℂ} (hg : ∀ i, StronglyMeasurable (g i))
    (hh : ∀ i, StronglyMeasurable (h i)) {D : ℝ≥0∞} (hD : D ≠ ∞)
    (H : ∀ w : ι → ℂ, ∫⁻ x, ‖∑ i, w i * h i x‖ₑ ^ r ∂μ
      ≤ D * ∫⁻ x, ‖∑ i, w i * g i x‖ₑ ^ r ∂μ) :
    ∫⁻ x, ‖√(∑ i, ‖h i x‖ ^ 2)‖ₑ ^ r ∂μ ≤ D * ∫⁻ x, ‖√(∑ i, ‖g i x‖ ^ 2)‖ₑ ^ r ∂μ := by
  obtain ⟨κ, h0, htop, hκ⟩ := exists_lintegral_ball_eq (ι := ι) hr
  have hmeas : ∀ f : ι → α → ℂ, (∀ i, StronglyMeasurable (f i)) →
      Measurable (Function.uncurry fun (x : α) (w : EuclideanSpace ℂ ι) ↦
        ‖∑ i, w i * f i x‖ₑ ^ r) := by
    intro f hf
    refine (Measurable.eNorm ?_).pow_const r
    refine Finset.measurable_sum _ fun i _ ↦ Measurable.mul ?_ ?_
    · exact (PiLp.continuous_apply 2 (fun _ : ι ↦ ℂ) i).measurable.comp measurable_snd
    · exact (hf i).measurable.comp measurable_fst
  have hswap : ∀ f : ι → α → ℂ, (∀ i, StronglyMeasurable (f i)) →
      κ * ∫⁻ x, ‖√(∑ i, ‖f i x‖ ^ 2)‖ₑ ^ r ∂μ
        = ∫⁻ w in Metric.ball (0 : EuclideanSpace ℂ ι) 1,
          ∫⁻ x, ‖∑ i, w i * f i x‖ₑ ^ r ∂μ := by
    intro f hf
    rw [← lintegral_const_mul' _ _ htop]
    simp_rw [← hκ]
    exact lintegral_lintegral_swap (hmeas f hf).aemeasurable
  refine (ENNReal.mul_le_mul_iff_right h0 htop).1 ?_
  rw [← mul_assoc, mul_comm κ D, mul_assoc, hswap h hh, hswap g hg,
    ← lintegral_const_mul' _ _ hD]
  exact lintegral_mono fun w ↦ H _

end Average

/-- **Marcinkiewicz–Zygmund**: a norm inequality for all linear combinations gives the inequality
for the square functions, with the same constant. -/
theorem eLpNorm_sqrt_sum_sq_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    [Fintype ι] {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞) {g h : ι → α → ℂ}
    (hg : ∀ i, AEStronglyMeasurable (g i) μ) (hh : ∀ i, AEStronglyMeasurable (h i) μ) {C : ℝ≥0}
    (H : ∀ w : ι → ℂ, eLpNorm (fun x ↦ ∑ i, w i * h i x) p μ ≤
      C * eLpNorm (fun x ↦ ∑ i, w i * g i x) p μ) :
    eLpNorm (fun x ↦ √(∑ i, ‖h i x‖ ^ 2)) p μ ≤ C * eLpNorm (fun x ↦ √(∑ i, ‖g i x‖ ^ 2)) p μ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  set g' : ι → α → ℂ := fun i ↦ (hg i).mk (g i)
  set h' : ι → α → ℂ := fun i ↦ (hh i).mk (h i)
  have hgae : ∀ᵐ x ∂μ, ∀ i, g i x = g' i x := ae_all_iff.2 fun i ↦ (hg i).ae_eq_mk
  have hhae : ∀ᵐ x ∂μ, ∀ i, h i x = h' i x := ae_all_iff.2 fun i ↦ (hh i).ae_eq_mk
  have hgm : ∀ i, StronglyMeasurable (g' i) := fun i ↦ (hg i).stronglyMeasurable_mk
  have hhm : ∀ i, StronglyMeasurable (h' i) := fun i ↦ (hh i).stronglyMeasurable_mk
  have e1 : (fun x ↦ √(∑ i, ‖h i x‖ ^ 2)) =ᵐ[μ] fun x ↦ √(∑ i, ‖h' i x‖ ^ 2) := by
    filter_upwards [hhae] with x hx
    simp only [hx]
  have e2 : (fun x ↦ √(∑ i, ‖g i x‖ ^ 2)) =ᵐ[μ] fun x ↦ √(∑ i, ‖g' i x‖ ^ 2) := by
    filter_upwards [hgae] with x hx
    simp only [hx]
  have H' : ∀ w : ι → ℂ, eLpNorm (fun x ↦ ∑ i, w i * h' i x) p μ ≤
      C * eLpNorm (fun x ↦ ∑ i, w i * g' i x) p μ := by
    intro w
    have a1 : (fun x ↦ ∑ i, w i * h i x) =ᵐ[μ] fun x ↦ ∑ i, w i * h' i x := by
      filter_upwards [hhae] with x hx
      simp only [hx]
    have a2 : (fun x ↦ ∑ i, w i * g i x) =ᵐ[μ] fun x ↦ ∑ i, w i * g' i x := by
      filter_upwards [hgae] with x hx
      simp only [hx]
    rw [← eLpNorm_congr_ae a1, ← eLpNorm_congr_ae a2]
    exact H w
  rw [eLpNorm_congr_ae e1, eLpNorm_congr_ae e2]
  have hsq : ∀ f : ι → α → ℂ, (∀ i, StronglyMeasurable (f i)) →
      AEStronglyMeasurable (fun x ↦ √(∑ i, ‖f i x‖ ^ 2)) μ := fun f hf ↦
    (Real.continuous_sqrt.comp_stronglyMeasurable
      (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
        (hf i).norm.pow 2)).aestronglyMeasurable
  have hlc : ∀ f : ι → α → ℂ, (∀ i, StronglyMeasurable (f i)) → ∀ w : ι → ℂ,
      AEStronglyMeasurable (fun x ↦ ∑ i, w i * f i x) μ := fun f hf w ↦
    (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ (hf i).const_mul (w i)).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hp' (hsq h' hhm),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hp' (hsq g' hgm)]
  have hC : (C : ℝ≥0∞) = ((C : ℝ≥0∞) ^ p.toReal) ^ (1 / p.toReal) := by
    rw [one_div, ENNReal.rpow_rpow_inv hr.ne']
  conv_rhs => rw [hC, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / p.toReal)]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  refine lintegral_sqrt_sum_sq_le hr hgm hhm
    (ENNReal.rpow_ne_top_of_nonneg hr.le ENNReal.coe_ne_top) fun w ↦ ?_
  have := ENNReal.rpow_le_rpow (H' w) hr.le
  rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hp' (hlc h' hhm w),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hp' (hlc g' hgm w),
    ENNReal.mul_rpow_of_nonneg _ _ hr.le, one_div, ENNReal.rpow_inv_rpow hr.ne',
    ENNReal.rpow_inv_rpow hr.ne'] at this

end StableSampling
