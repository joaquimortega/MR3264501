/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.Basic
public import StableSampling.VectorValued
public import TauCeti.Analysis.Fourier.LpSpace

/-!
# Meyer's lemma

The half-space multipliers are bounded in the vector-valued sense if `χ_K` is a multiplier and the
dilations of `K` converge to the half-spaces.
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

variable {n : ℕ} {p q : ℝ≥0∞} {K U : Set (E n)}

/-- The open half-space `{ξ | 0 < ⟪ξ, v⟫}`. -/
def halfSpace (v : E n) : Set (E n) := {ξ | 0 < ⟪ξ, v⟫}

theorem measurableSet_halfSpace (v : E n) : MeasurableSet (halfSpace v) :=
  (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet

/-! ### Dilations -/

/-- The inverse Fourier transform of a dilated and translated function. -/
theorem fourierInv_comp_smul_sub (f : E n → ℂ) {r : ℝ} (hr : 0 < r) (x y : E n) :
    𝓕⁻ (fun ζ ↦ f (r • (ζ - x))) y =
      ((r ^ n)⁻¹ : ℝ) • ((Real.fourierChar ⟪x, y⟫ : ℂ) * 𝓕⁻ f (r⁻¹ • y)) := by
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  rw [← integral_add_right_eq_self
    (fun v ↦ Real.fourierChar ⟪v, y⟫ • f (r • (v - x))) x]
  have h : ∀ v : E n, Real.fourierChar ⟪v + x, y⟫ • f (r • (v + x - x)) =
      (Real.fourierChar ⟪x, y⟫ : ℂ) *
        (fun w ↦ Real.fourierChar ⟪w, r⁻¹ • y⟫ • f w) (r • v) := by
    intro v
    have h1 : ⟪r • v, r⁻¹ • y⟫ = ⟪v, y⟫ := by
      rw [real_inner_smul_left, real_inner_smul_right, mul_inv_cancel_left₀ hr.ne']
    simp only [add_sub_cancel_right, h1, inner_add_left, Circle.smul_def, smul_eq_mul,
      AddChar.map_add_eq_mul, Circle.coe_mul]
    ring
  simp_rw [h]
  rw [integral_const_mul, Measure.integral_comp_smul volume
    (fun w ↦ Real.fourierChar ⟪w, r⁻¹ • y⟫ • f w) r, finrank_euclideanSpace_fin,
    abs_of_pos (by positivity), mul_smul_comm]

/-! ### Meyer's lemma -/

/-- A test function, dilated and translated, is a test function. -/
theorem exists_schwartz_dilate (G : 𝓢(E n, ℂ)) (hG : HasCompactSupport G) {r : ℝ} (hr : 0 < r)
    (x : E n) : ∃ H : 𝓢(E n, ℂ), ∀ ζ, H ζ = G (r • (ζ - x)) := by
  let e : E n ≃ₜ E n := (Homeomorph.addRight (-x)).trans (Homeomorph.smulOfNeZero r hr.ne')
  have h1 : HasCompactSupport (fun ζ ↦ G (r • (ζ - x))) := by
    have := hG.comp_homeomorph e
    simpa [e, Function.comp_def, sub_eq_add_neg] using this
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun ζ ↦ G (r • (ζ - x))) :=
    (G.smooth ⊤).comp ((contDiff_id.sub contDiff_const).const_smul r)
  exact ⟨h1.toSchwartzMap h2, fun _ ↦ rfl⟩

/-- A compact set on one side of the hyperplane goes, for large dilations, to one side of `∂K`. -/
theorem eventually_dilate {x v : E n} (hx : x ∈ U) (hU : IsOpen U) (hv : HasHalfSpaceBlowup K x v)
    {C : Set (E n)} (hC : IsCompact C) (h0 : ∀ ξ ∈ C, ⟪ξ, v⟫ ≠ 0) :
    ∀ᶠ r : ℝ in atTop, ∀ ξ ∈ C, x + r⁻¹ • ξ ∈ U ∧
      (0 < ⟪ξ, v⟫ → x + r⁻¹ • ξ ∈ interior K) ∧
      (¬ 0 < ⟪ξ, v⟫ → x + r⁻¹ • ξ ∉ closure K) := by
  have hcont : Continuous fun ξ : E n ↦ ⟪ξ, v⟫ := continuous_id.inner continuous_const
  have hpos : IsCompact (C ∩ {ξ | 0 ≤ ⟪ξ, v⟫}) :=
    hC.inter_right (isClosed_le continuous_const hcont)
  have hneg : IsCompact (C ∩ {ξ | ⟪ξ, v⟫ ≤ 0}) :=
    hC.inter_right (isClosed_le hcont continuous_const)
  have h1 := (hv _ hpos).1 fun ξ hξ ↦ lt_of_le_of_ne hξ.2 (h0 ξ hξ.1).symm
  have h2 := (hv _ hneg).2 fun ξ hξ ↦ lt_of_le_of_ne hξ.2 (h0 ξ hξ.1)
  have h3 : ∀ᶠ r : ℝ in atTop, ∀ ξ ∈ C, x + r⁻¹ • ξ ∈ U := by
    have : ∀ᶠ t : ℝ in 𝓝 0, ∀ ξ ∈ C, x + t • ξ ∈ U := by
      apply hC.eventually_forall_of_forall_eventually
      intro ξ _
      have : ContinuousAt (fun z : ℝ × E n ↦ x + z.1 • z.2) (0, ξ) := by fun_prop
      exact this.preimage_mem_nhds (hU.mem_nhds (by simpa using hx))
    exact tendsto_inv_atTop_zero.eventually this
  filter_upwards [h1, h2, h3] with r h1 h2 h3 ξ hξ
  refine ⟨h3 ξ hξ, fun h ↦ h1 ξ ⟨hξ, h.le⟩, fun h ↦ h2 ξ ⟨hξ, not_lt.1 h⟩⟩

/-- The scaling of the `L^p` norm. -/
theorem exists_eLpNorm_smul_comp_smul (p : ℝ≥0∞) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ ∀ f : E n → ℝ, AEStronglyMeasurable f volume →
      eLpNorm (fun y ↦ a * f (r • y)) p volume = c * eLpNorm f p volume := by
  set d : ℝ≥0∞ := ENNReal.ofReal |(r ^ Module.finrank ℝ (E n))⁻¹| with hd
  have hd0 : d ≠ 0 := by
    rw [hd, Ne, ENNReal.ofReal_eq_zero, not_le]
    exact abs_pos.2 (inv_ne_zero (pow_ne_zero _ hr.ne'))
  have hdt : d ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨‖a‖ₑ * d ^ (1 / p).toReal, ?_, ?_, fun f hf ↦ ?_⟩
  · refine mul_ne_zero (by simpa using ha.ne') ?_
    simp [ENNReal.rpow_eq_zero_iff, hd0, hdt]
  · exact ENNReal.mul_ne_top eNorm_ne_top (ENNReal.rpow_ne_top_of_nonneg' (pos_iff_ne_zero.2 hd0)
      hdt)
  · have hmap : Measure.map (fun y : E n ↦ r • y) volume = d • volume :=
      Measure.map_addHaar_smul volume hr.ne'
    have hf' : AEStronglyMeasurable f (Measure.map (fun y : E n ↦ r • y) volume) := by
      rw [hmap]; exact hf.smul_measure d
    have h1 : eLpNorm (f ∘ fun y : E n ↦ r • y) p volume = eLpNorm f p (d • volume) := by
      rw [← hmap, eLpNorm_map_measure hf' (measurable_const_smul r).aemeasurable]
    have h2 : (fun y ↦ a * f (r • y)) = a • (f ∘ fun y : E n ↦ r • y) := rfl
    rw [h2, eLpNorm_const_smul, h1, eLpNorm_smul_measure_of_ne_zero hd0, smul_eq_mul, mul_assoc]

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
  have hev : ∀ᶠ r : ℝ in atTop, 0 < r ∧ ∀ i, ∀ ξ ∈ tsupport (G i), x i + r⁻¹ • ξ ∈ U ∧
      (0 < ⟪ξ, v i⟫ → x i + r⁻¹ • ξ ∈ interior K) ∧
      (¬ 0 < ⟪ξ, v i⟫ → x i + r⁻¹ • ξ ∉ closure K) :=
    (eventually_gt_atTop 0).and <| eventually_all.2 fun i ↦
      eventually_dilate (hx i) hU (hv i) (hG i) (hG' i)
  obtain ⟨r, hr, hr'⟩ := hev.exists
  choose D hD using fun i ↦ exists_schwartz_dilate (G i) (hG i) hr (x i)
  have hGi : ∀ i, Integrable (G i : E n → ℂ) := fun i ↦ (G i).integrable
  have hHi : ∀ i, Integrable ((halfSpace (v i)).indicator (G i)) := fun i ↦
    (hGi i).indicator (measurableSet_halfSpace _)
  set g : ι → E n → ℂ := fun i ↦ 𝓕⁻ (D i : E n → ℂ) with hgdef
  set h : ι → E n → ℂ := fun i ↦ 𝓕⁻ (K.indicator (D i)) with hhdef
  have hKD : ∀ i, K.indicator (D i) =
      fun ζ ↦ (halfSpace (v i)).indicator (G i) (r • (ζ - x i)) := by
    intro i
    funext ζ
    by_cases h0 : G i (r • (ζ - x i)) = 0
    · have a : K.indicator (D i) ζ = 0 := indicator_apply_eq_zero.2 fun _ ↦ by rw [hD]; exact h0
      have b : (halfSpace (v i)).indicator (G i) (r • (ζ - x i)) = 0 :=
        indicator_apply_eq_zero.2 fun _ ↦ h0
      rw [a, b]
    have hmem := subset_tsupport (G i) h0
    have hζ : x i + r⁻¹ • r • (ζ - x i) = ζ := by
      rw [inv_smul_smul₀ hr.ne', add_sub_cancel]
    obtain ⟨-, h1, h2⟩ := hr' i _ hmem
    rw [hζ] at h1 h2
    by_cases hs : 0 < ⟪r • (ζ - x i), v i⟫
    · have hK : ζ ∈ K := interior_subset (h1 hs)
      have hH : r • (ζ - x i) ∈ halfSpace (v i) := hs
      rw [indicator_of_mem hK, indicator_of_mem hH, hD]
    · have hK : ζ ∉ K := fun hc ↦ h2 hs (subset_closure hc)
      have hH : r • (ζ - x i) ∉ halfSpace (v i) := hs
      rw [indicator_of_notMem hK, indicator_of_notMem hH]
  have hDG : ∀ i, (D i : E n → ℂ) = fun ζ ↦ G i (r • (ζ - x i)) := fun i ↦ funext (hD i)
  have hDint : ∀ i, Integrable (D i : E n → ℂ) := fun i ↦ (D i).integrable
  have hKDint : ∀ i, Integrable (K.indicator (D i)) := by
    intro i
    rw [hKD i]
    exact ((hHi i).comp_smul hr.ne').comp_sub_right (x i)
  have hcont : ∀ f : E n → ℂ, Integrable f → Continuous (𝓕⁻ f) := by
    intro f hf
    rw [Real.fourierInv_eq_fourier_comp_neg]
    have := (Measure.measurePreserving_neg (volume : Measure (E n))).integrable_comp_of_integrable
      hf
    exact this.continuous_fourier
  have hsum : ∀ (w : ι → ℂ) (f : ι → E n → ℂ), (∀ i, Integrable (f i)) → ∀ y,
      𝓕⁻ (fun ζ ↦ ∑ i, w i * f i ζ) y = ∑ i, w i * 𝓕⁻ (f i) y := by
    intro w f hf y
    simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul, Finset.mul_sum]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp only []; ring)
    · intro i _
      have := (Real.fourierIntegral_convergent_iff (μ := volume) (-y)).2 ((hf i).const_mul (w i))
      simpa only [Circle.smul_def, smul_eq_mul, inner_neg_right, neg_neg] using this
  have key : eLpNorm (fun y ↦ √(∑ i, ‖h i y‖ ^ 2)) p volume ≤
      C * eLpNorm (fun y ↦ √(∑ i, ‖g i y‖ ^ 2)) p volume := by
    refine eLpNorm_sqrt_sum_sq_le hp hp' (fun i ↦ (hcont _ (hDint i)).aestronglyMeasurable)
      (fun i ↦ (hcont _ (hKDint i)).aestronglyMeasurable) fun w ↦ ?_
    have hF : HasCompactSupport (∑ i, w i • D i : 𝓢(E n, ℂ)) ∧
        tsupport (∑ i, w i • D i : 𝓢(E n, ℂ)) ⊆ U ∧
        Disjoint (tsupport (∑ i, w i • D i : 𝓢(E n, ℂ))) (frontier K) := by
      set S : Set (E n) := ⋃ i, (fun ξ ↦ x i + r⁻¹ • ξ) '' tsupport (G i)
      have hSc : IsCompact S := isCompact_iUnion fun i ↦ (hG i).image (by fun_prop)
      have hsub : tsupport (∑ i, w i • D i : 𝓢(E n, ℂ)) ⊆ S := by
        refine closure_minimal (fun ζ hζ ↦ ?_) hSc.isClosed
        rw [Function.mem_support, sum_apply] at hζ
        obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hζ
        have hi' : G i (r • (ζ - x i)) ≠ 0 := by
          rw [smul_apply, hD] at hi
          exact right_ne_zero_of_smul hi
        refine mem_iUnion.2 ⟨i, _, subset_tsupport (G i) hi', ?_⟩
        simp only [inv_smul_smul₀ hr.ne', add_sub_cancel]
      refine ⟨hSc.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans ?_,
        Disjoint.mono_left hsub ?_⟩
      · rintro ζ hζ
        obtain ⟨i, ξ, hξ, rfl⟩ := mem_iUnion.1 hζ
        exact (hr' i ξ hξ).1
      · rw [disjoint_left]
        rintro ζ hζ hfr
        obtain ⟨i, ξ, hξ, rfl⟩ := mem_iUnion.1 hζ
        obtain ⟨-, h1, h2⟩ := hr' i ξ hξ
        by_cases hs : 0 < ⟪ξ, v i⟫
        · exact hfr.2 (h1 hs)
        · exact h2 hs hfr.1
    have := hC _ hF.1 hF.2.1 hF.2.2
    have e1 : ((∑ i, w i • D i : 𝓢(E n, ℂ)) : E n → ℂ) = fun ζ ↦ ∑ i, w i * D i ζ := by
      funext ζ
      simp [sum_apply, smul_apply]
    have e2 : K.indicator (∑ i, w i • D i : 𝓢(E n, ℂ)) =
        fun ζ ↦ ∑ i, w i * K.indicator (D i) ζ := by
      funext ζ
      by_cases hζ : ζ ∈ K <;> simp [e1, hζ]
    have e3 : 𝓕⁻ ((∑ i, w i • D i : 𝓢(E n, ℂ)) : E n → ℂ) = fun y ↦ ∑ i, w i * g i y := by
      funext y
      rw [e1]
      exact hsum w _ hDint y
    have e4 : 𝓕⁻ (K.indicator (∑ i, w i • D i : 𝓢(E n, ℂ))) = fun y ↦ ∑ i, w i * h i y := by
      funext y
      rw [e2]
      exact hsum w _ hKDint y
    rwa [e3, e4] at this
  obtain ⟨c, hc0, hct, hc⟩ := exists_eLpNorm_smul_comp_smul (n := n) p
    (a := (r ^ n)⁻¹) (r := r⁻¹) (by positivity) (inv_pos.2 hr)
  have hscale : ∀ (f : ι → E n → ℂ) (F : ι → E n → ℂ), (∀ i, Integrable (f i)) →
      (∀ i, F i = 𝓕⁻ fun ζ ↦ f i (r • (ζ - x i))) →
      eLpNorm (fun y ↦ √(∑ i, ‖F i y‖ ^ 2)) p volume =
        c * eLpNorm (fun y ↦ √(∑ i, ‖𝓕⁻ (f i) y‖ ^ 2)) p volume := by
    intro f F hf hF
    have hm : Continuous fun y ↦ √(∑ i, ‖𝓕⁻ (f i) y‖ ^ 2) :=
      (continuous_finsetSum _ fun i _ ↦ ((hcont _ (hf i)).norm.pow 2)).sqrt
    rw [← hc _ hm.aestronglyMeasurable]
    congr 1
    funext y
    have : ∀ i, ‖F i y‖ ^ 2 = ((r ^ n)⁻¹) ^ 2 * ‖𝓕⁻ (f i) (r⁻¹ • y)‖ ^ 2 := by
      intro i
      rw [hF i, fourierInv_comp_smul_sub _ hr, norm_smul, norm_mul, Circle.norm_coe, one_mul,
        mul_pow, Real.norm_of_nonneg (by positivity)]
    simp_rw [this]
    rw [← Finset.mul_sum, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hscale (fun i ↦ (halfSpace (v i)).indicator (G i)) h hHi
      (fun i ↦ by rw [hhdef]; simp only [hKD i]),
    hscale (fun i ↦ (G i : E n → ℂ)) g hGi (fun i ↦ by rw [hgdef]; simp only [hDG i]),
    mul_left_comm] at key
  exact (ENNReal.mul_le_mul_iff_right hc0 hct).1 key

end StableSampling
