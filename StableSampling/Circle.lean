/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.Basic
public import TauCeti.Analysis.Fourier.VanDerCorput

/-!
# Lemma 2.4 fails for the circle

The remark after Lemma 2.4: for `K = {|ξ| = 1}` in the plane and `p > 4`, the Schwartz functions
are not dense in `E_K^p`.
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

/-- The Fourier transform of the arc length of the unit circle. -/
def circleWave (x : E 2) : ℂ :=
  ∫ t in (0 : ℝ)..2 * Real.pi, Real.fourierChar (x 0 * Real.cos t + x 1 * Real.sin t)

/-- Van der Corput on an interval where `cos (2x) ≥ 0`: second derivative of the phase. -/
private lemma norm_integral_cexp_cos_le_of_nonneg {a b t : ℝ} (hab : a < b) (ht : 0 < t)
    (h : ∀ x ∈ Icc a b, 0 ≤ Real.cos (2 * x)) :
    ‖∫ x in a..b, Complex.exp (t * Real.cos x * Complex.I)‖ ≤ 6 * (t / 2) ^ (-(1 / 2) : ℝ) := by
  have := TauCeti.norm_integral_cexp_le_of_le_abs_iteratedDerivWithin (k := 2) (φ := Real.cos)
    (a := a) (b := b) (t := t) (μ := 1 / 2) le_rfl hab.le ht.ne' (by norm_num)
    Real.contDiff_cos.contDiffOn fun x hx ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
        Real.contDiff_cos.contDiffAt hx]
      have h2 : iteratedDeriv 2 Real.cos x = -Real.cos x := by
        simp [iteratedDeriv_succ, iteratedDeriv_zero]
      have h3 := h x hx
      rw [Real.cos_two_mul] at h3
      rw [h2, abs_neg]
      nlinarith [sq_abs (Real.cos x), abs_nonneg (Real.cos x)]
  rw [abs_of_pos ht, mul_one_div] at this
  norm_num at this ⊢
  exact this

/-- Van der Corput on an interval where `cos (2x) ≤ 0`: first derivative of the phase. -/
private lemma norm_integral_cexp_cos_le_of_nonpos {a b t : ℝ} (hab : a ≤ b) (ht : 0 < t)
    (h : ∀ x ∈ Icc a b, Real.cos (2 * x) ≤ 0)
    (hmono : MonotoneOn Real.sin (Icc a b) ∨ AntitoneOn Real.sin (Icc a b)) :
    ‖∫ x in a..b, Complex.exp (t * Real.cos x * Complex.I)‖ ≤ 4 / t := by
  have := TauCeti.norm_integral_cexp_le_of_le_abs_deriv (φ := Real.cos)
    (φ' := fun x ↦ -Real.sin x) (a := a) (b := b) (t := t) (μ := 1 / 2) hab ht.ne' (by norm_num)
    (fun x _ ↦ (Real.hasDerivAt_cos x).hasDerivWithinAt)
    Real.continuous_sin.neg.continuousOn
    (hmono.symm.imp (fun h ↦ h.neg) fun h ↦ h.neg) fun x hx ↦ by
      have h3 := h x hx
      rw [Real.cos_two_mul] at h3
      rw [abs_neg]
      nlinarith [sq_abs (Real.sin x), abs_nonneg (Real.sin x), Real.sin_sq_add_cos_sq x]
  rw [abs_of_pos ht] at this
  exact this.trans_eq (by ring)

/-- The decay of the Bessel integral `∫₀^{2π} e^{it cos x} dx`, from van der Corput's lemma on the
eight arcs of length `π / 4`. -/
private lemma norm_integral_cexp_cos_two_pi_le {t : ℝ} (ht : 0 < t) :
    ‖∫ x in (0 : ℝ)..2 * Real.pi, Complex.exp (t * Real.cos x * Complex.I)‖
      ≤ 24 * (t / 2) ^ (-(1 / 2) : ℝ) + 16 / t := by
  set F : ℝ → ℂ := fun x ↦ Complex.exp (t * Real.cos x * Complex.I)
  have hπ := Real.pi_pos
  have hint : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b ↦
    (by fun_prop : Continuous F).intervalIntegrable a b
  set c : ℕ → ℝ := fun k ↦ k * (Real.pi / 4) with hc
  have hsum : ∫ x in (0 : ℝ)..2 * Real.pi, F x
      = ∑ k ∈ Finset.range 8, ∫ x in c k..c (k + 1), F x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦ hint _ _]
    congr 1
    · simp [hc]
    · simp only [hc]; push_cast; ring
  have hcos : ∀ (m : ℤ) (y : ℝ), -(Real.pi / 2) ≤ y - m * (2 * Real.pi) →
      y - m * (2 * Real.pi) ≤ Real.pi / 2 → 0 ≤ Real.cos y := by
    intro m y h1 h2
    rw [← Real.cos_sub_int_mul_two_pi y m]
    exact Real.cos_nonneg_of_mem_Icc ⟨h1, h2⟩
  have hsin : ∀ (m : ℤ) (y : ℝ), Real.pi / 2 ≤ y - m * (2 * Real.pi) →
      y - m * (2 * Real.pi) ≤ 3 * Real.pi / 2 → Real.cos y ≤ 0 := by
    intro m y h1 h2
    rw [← Real.cos_sub_int_mul_two_pi y m]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith)
  have mono := Real.strictMonoOn_sin.monotoneOn
  have A : ∀ a b : ℝ, a < b → (∀ x ∈ Icc a b, 0 ≤ Real.cos (2 * x)) →
      ‖∫ x in a..b, F x‖ ≤ 6 * (t / 2) ^ (-(1 / 2) : ℝ) :=
    fun a b hab h ↦ norm_integral_cexp_cos_le_of_nonneg hab ht h
  have B : ∀ a b : ℝ, a ≤ b → (∀ x ∈ Icc a b, Real.cos (2 * x) ≤ 0) →
      (MonotoneOn Real.sin (Icc a b) ∨ AntitoneOn Real.sin (Icc a b)) →
      ‖∫ x in a..b, F x‖ ≤ 4 / t :=
    fun a b hab h hm ↦ norm_integral_cexp_cos_le_of_nonpos hab ht h hm
  have h0 : ‖∫ x in c 0..c 1, F x‖ ≤ 6 * (t / 2) ^ (-(1 / 2) : ℝ) := by
    refine A _ _ (by simp only [hc]; push_cast; linarith) fun x hx ↦ ?_
    simp only [hc, mem_Icc] at hx; push_cast at hx
    exact hcos 0 _ (by push_cast; linarith) (by push_cast; linarith)
  have h1 : ‖∫ x in c 1..c 2, F x‖ ≤ 4 / t := by
    refine B _ _ (by simp only [hc]; push_cast; linarith) (fun x hx ↦ ?_) (Or.inl ?_)
    · simp only [hc, mem_Icc] at hx; push_cast at hx
      exact hsin 0 _ (by push_cast; linarith) (by push_cast; linarith)
    · refine mono.mono (Icc_subset_Icc ?_ ?_) <;> simp only [hc] <;> push_cast <;> linarith
  have h2 : ‖∫ x in c 2..c 3, F x‖ ≤ 4 / t := by
    refine B _ _ (by simp only [hc]; push_cast; linarith) (fun x hx ↦ ?_) (Or.inr ?_)
    · simp only [hc, mem_Icc] at hx; push_cast at hx
      exact hsin 0 _ (by push_cast; linarith) (by push_cast; linarith)
    · intro x hx y hy hxy
      simp only [hc, mem_Icc] at hx hy; push_cast at hx hy
      rw [← Real.sin_pi_sub x, ← Real.sin_pi_sub y]
      exact mono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have h3 : ‖∫ x in c 3..c 4, F x‖ ≤ 6 * (t / 2) ^ (-(1 / 2) : ℝ) := by
    refine A _ _ (by simp only [hc]; push_cast; linarith) fun x hx ↦ ?_
    simp only [hc, mem_Icc] at hx; push_cast at hx
    exact hcos 1 _ (by push_cast; linarith) (by push_cast; linarith)
  have h4 : ‖∫ x in c 4..c 5, F x‖ ≤ 6 * (t / 2) ^ (-(1 / 2) : ℝ) := by
    refine A _ _ (by simp only [hc]; push_cast; linarith) fun x hx ↦ ?_
    simp only [hc, mem_Icc] at hx; push_cast at hx
    exact hcos 1 _ (by push_cast; linarith) (by push_cast; linarith)
  have h5 : ‖∫ x in c 5..c 6, F x‖ ≤ 4 / t := by
    refine B _ _ (by simp only [hc]; push_cast; linarith) (fun x hx ↦ ?_) (Or.inr ?_)
    · simp only [hc, mem_Icc] at hx; push_cast at hx
      exact hsin 1 _ (by push_cast; linarith) (by push_cast; linarith)
    · intro x hx y hy hxy
      simp only [hc, mem_Icc] at hx hy; push_cast at hx hy
      have key := mono (a := x - Real.pi) ⟨by linarith, by linarith⟩
        (b := y - Real.pi) ⟨by linarith, by linarith⟩ (by linarith)
      rw [Real.sin_sub_pi, Real.sin_sub_pi] at key
      linarith
  have h6 : ‖∫ x in c 6..c 7, F x‖ ≤ 4 / t := by
    refine B _ _ (by simp only [hc]; push_cast; linarith) (fun x hx ↦ ?_) (Or.inl ?_)
    · simp only [hc, mem_Icc] at hx; push_cast at hx
      exact hsin 1 _ (by push_cast; linarith) (by push_cast; linarith)
    · intro x hx y hy hxy
      simp only [hc, mem_Icc] at hx hy; push_cast at hx hy
      rw [← Real.sin_sub_two_pi x, ← Real.sin_sub_two_pi y]
      exact mono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have h7 : ‖∫ x in c 7..c 8, F x‖ ≤ 6 * (t / 2) ^ (-(1 / 2) : ℝ) := by
    refine A _ _ (by simp only [hc]; push_cast; linarith) fun x hx ↦ ?_
    simp only [hc, mem_Icc] at hx; push_cast at hx
    exact hcos 2 _ (by push_cast; linarith) (by push_cast; linarith)
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd]
  have h16 : (16 : ℝ) / t = 4 * (4 / t) := by ring
  linarith

/-- In polar coordinates `circleWave` is a Bessel integral. -/
private lemma circleWave_eq (x : E 2) :
    circleWave x = ∫ t in (0 : ℝ)..2 * Real.pi,
      Complex.exp ((2 * Real.pi * ‖x‖ : ℝ) * Real.cos t * Complex.I) := by
  set z : ℂ := ⟨x 0, x 1⟩ with hz
  have hzn : ‖z‖ = ‖x‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [hz]
  have h0 : ‖x‖ * Real.cos z.arg = x 0 := by rw [← hzn, Complex.norm_mul_cos_arg]
  have h1 : ‖x‖ * Real.sin z.arg = x 1 := by rw [← hzn, Complex.norm_mul_sin_arg]
  set F : ℝ → ℂ := fun t ↦ Complex.exp ((2 * Real.pi * ‖x‖ : ℝ) * Real.cos t * Complex.I)
    with hF
  have hper : Function.Periodic F (2 * Real.pi) := fun t ↦ by
    simp only [hF, Real.cos_add_two_pi]
  have h2 : circleWave x = ∫ t in (0 : ℝ)..2 * Real.pi, F (t - z.arg) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [hF, Real.fourierChar_apply]
    congr 1
    rw [← h0, ← h1, Real.cos_sub]
    push_cast
    ring
  rw [h2, intervalIntegral.integral_comp_sub_right,
    show 2 * Real.pi - z.arg = (0 - z.arg) + 2 * Real.pi by ring,
    hper.intervalIntegral_add_eq _ 0, zero_add]

/-- The trivial bound of `circleWave` by the length of the circle. -/
private lemma norm_circleWave_le_two_pi (x : E 2) : ‖circleWave x‖ ≤ 2 * Real.pi := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun t _ ↦ ?_).trans_eq ?_
  · exact (Circle.norm_coe _).le
  · rw [sub_zero, abs_of_pos Real.two_pi_pos, one_mul]

/-- `circleWave` is continuous. -/
private lemma continuous_circleWave : Continuous circleWave := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
  refine continuous_subtypeVal.comp (Real.continuous_fourierChar.comp ?_)
  have h : ∀ i : Fin 2, Continuous fun p : E 2 × ℝ ↦ p.1 i := fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).comp continuous_fst
  exact ((h 0).mul (Real.continuous_cos.comp continuous_snd)).add
    ((h 1).mul (Real.continuous_sin.comp continuous_snd))

/-- `circleWave` decays like `|x|^(-1/2)` at infinity. -/
theorem exists_norm_circleWave_le :
    ∃ C : ℝ, ∀ x : E 2, ‖circleWave x‖ ≤ C * (1 + ‖x‖) ^ (-(1 / 2) : ℝ) := by
  refine ⟨64, fun x ↦ ?_⟩
  have hr0 := norm_nonneg x
  set r := ‖x‖
  have hrpow : ∀ a : ℝ, 0 < a → a ^ (-(1 / 2) : ℝ) = (√a)⁻¹ := fun a ha ↦ by
    rw [Real.rpow_neg ha.le, Real.sqrt_eq_rpow]
  have h1r : 0 < 1 + r := by linarith
  have hs : 0 < √(1 + r) := Real.sqrt_pos.2 h1r
  rw [hrpow _ h1r, ← div_eq_mul_inv, le_div_iff₀ hs]
  rcases le_total r 1 with h | h
  · have h2 : √(1 + r) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    have h3 := norm_circleWave_le_two_pi x
    nlinarith [Real.pi_le_four, norm_nonneg (circleWave x)]
  · have hr1 : 0 < r := by linarith
    have hπ : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have ht : 0 < 2 * Real.pi * r := by positivity
    have h2 := norm_integral_cexp_cos_two_pi_le ht
    rw [← circleWave_eq x, show 2 * Real.pi * r / 2 = Real.pi * r by ring,
      hrpow _ (by positivity)] at h2
    have hsr : 0 < √r := Real.sqrt_pos.2 hr1
    have h3 : (√(Real.pi * r))⁻¹ ≤ (√r)⁻¹ :=
      inv_anti₀ hsr (Real.sqrt_le_sqrt (by nlinarith))
    have h4 : 16 / (2 * Real.pi * r) ≤ 8 * (√r)⁻¹ := by
      have h5 : √r ≤ r := by
        rw [Real.sqrt_le_left hr0]; nlinarith
      rw [← div_eq_mul_inv, div_le_div_iff₀ ht hsr]
      nlinarith [mul_le_mul_of_nonneg_right hπ.le hr0]
    have h6 : √(1 + r) ≤ 2 * √r := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hr0]; linarith
    have h7 : ‖circleWave x‖ ≤ 32 * (√r)⁻¹ := by linarith
    calc ‖circleWave x‖ * √(1 + r) ≤ 32 * (√r)⁻¹ * (2 * √r) := by gcongr
      _ = 64 := by field_simp; ring

/-- `circleWave` belongs to `PW p` of the unit circle for `p > 4`. -/
theorem circleWave_mem_PW {p : ℝ≥0∞} (hp : 4 < p) :
    circleWave ∈ PW p (Metric.sphere (0 : E 2) 1) := by
  refine ⟨continuous_circleWave, ?_, fun φ _ hφ ↦ ?_⟩
  · rcases eq_or_ne p ∞ with rfl | hp'
    · exact memLp_top_of_bound continuous_circleWave.aestronglyMeasurable (2 * Real.pi)
        (ae_of_all _ norm_circleWave_le_two_pi)
    have hp0 : p ≠ 0 := (lt_trans (by norm_num) hp).ne'
    have hr : 4 < p.toReal := by
      have := (ENNReal.toReal_lt_toReal (by norm_num) hp').2 hp
      simpa using this
    obtain ⟨C, hC⟩ := exists_norm_circleWave_le
    set g : E 2 → ℝ := fun x ↦ (1 + ‖x‖) ^ (-(1 / 2) : ℝ) with hg
    have hgc : Continuous g :=
      (continuous_const.add continuous_norm).rpow_const fun x ↦
        Or.inl (by positivity : (0 : ℝ) < 1 + ‖x‖).ne'
    have hgp : MemLp g p volume := by
      refine (integrable_norm_rpow_iff hgc.aestronglyMeasurable hp0 hp').1 ?_
      have hi : Integrable (fun x : E 2 ↦ (1 + ‖x‖) ^ (-(p.toReal / 2))) volume := by
        refine integrable_one_add_norm ?_
        rw [finrank_euclideanSpace_fin]
        push_cast
        linarith
      refine hi.congr (ae_of_all _ fun x ↦ ?_)
      have h0 : (0 : ℝ) ≤ 1 + ‖x‖ := by positivity
      simp only [hg]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 _), ← Real.rpow_mul h0]
      ring_nf
    exact MemLp.of_le_mul hgp continuous_circleWave.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        exact hC x)
  · set ω : ℝ → E 2 := fun t ↦ WithLp.toLp 2 ![Real.cos t, Real.sin t] with hω
    have hin : ∀ (x : E 2) t, ⟪x, ω t⟫ = x 0 * Real.cos t + x 1 * Real.sin t := by
      intro x t
      simp [hω, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    have hF : Integrable (𝓕 (φ : E 2 → ℂ)) volume := by
      rw [← SchwartzMap.fourier_coe]
      exact (𝓕 φ).integrable
    have hinner : ∀ t, ∫ x, (Real.fourierChar (x 0 * Real.cos t + x 1 * Real.sin t) : ℂ)
        * 𝓕 (φ : E 2 → ℂ) x = 0 := by
      intro t
      have h1 : ∫ x, (Real.fourierChar (x 0 * Real.cos t + x 1 * Real.sin t) : ℂ)
          * 𝓕 (φ : E 2 → ℂ) x = 𝓕⁻ (𝓕 (φ : E 2 → ℂ)) (ω t) := by
        rw [Real.fourierInv_eq]
        simp_rw [hin, Circle.smul_def, smul_eq_mul]
      have h2 : ω t ∈ Metric.sphere (0 : E 2) 1 := by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [hω]
      rw [h1, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
        FourierTransform.fourierInv_fourier_eq]
      exact image_eq_zero_of_notMem_tsupport fun h ↦ hφ.le_bot ⟨h, h2⟩
    have hprod : Integrable (Function.uncurry fun (t : ℝ) (x : E 2) ↦
        (Real.fourierChar (x 0 * Real.cos t + x 1 * Real.sin t) : ℂ) * 𝓕 (φ : E 2 → ℂ) x)
        ((volume.restrict (Ioc 0 (2 * Real.pi))).prod volume) := by
      refine Integrable.bdd_mul (c := 1) (hF.comp_snd _) ?_
        (ae_of_all _ fun _ ↦ (Circle.norm_coe _).le)
      refine (continuous_subtypeVal.comp
        (Real.continuous_fourierChar.comp ?_)).aestronglyMeasurable
      have h : ∀ i : Fin 2, Continuous fun p : ℝ × E 2 ↦ p.2 i := fun i ↦
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).comp continuous_snd
      exact ((h 0).mul (Real.continuous_cos.comp continuous_fst)).add
        ((h 1).mul (Real.continuous_sin.comp continuous_fst))
    simp_rw [circleWave, ← intervalIntegral.integral_mul_const,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
    rw [← integral_integral_swap hprod]
    simp [hinner]

/-- `circleWave` is not the zero function: its value at the origin is `2π`. -/
theorem circleWave_ne_zero : circleWave ≠ 0 := by
  intro h
  have := congr_fun h 0
  simp [circleWave, Real.pi_ne_zero] at this

/-- A Schwartz function with spectrum in a null set is zero. -/
theorem schwartz_eq_zero_of_mem_PW {n : ℕ} {p : ℝ≥0∞} {K : Set (E n)} (hK : IsClosed K)
    (h0 : volume K = 0) (f : 𝓢(E n, ℂ)) (hf : (f : E n → ℂ) ∈ PW p K) : f = 0 := by
  have hsupp := tsupport_fourier_subset hK f hf.2.2
  have hae : 𝓕 (f : E n → ℂ) =ᵐ[volume] 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ξ hξ
    exact image_eq_zero_of_notMem_tsupport fun h ↦ hξ (hsupp h)
  have hc : Continuous (𝓕 (f : E n → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 f).continuous
  have hz : 𝓕 (f : E n → ℂ) = 0 := (Continuous.ae_eq_iff_eq volume hc continuous_const).1 hae
  have hF : 𝓕 f = 0 := by
    ext ξ
    rw [SchwartzMap.fourier_coe, hz]
    rfl
  rw [← FourierTransform.fourierInv_fourier_eq (F := 𝓢(E n, ℂ)) f, hF]
  exact (FourierTransform.fourierInvCLM ℂ 𝓢(E n, ℂ)).map_zero

end StableSampling
