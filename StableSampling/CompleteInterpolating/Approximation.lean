/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.Basic
public import TauCeti.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
public import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic

/-!
# Approximation lemmas for Section 5
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise
  Convolution

@[expose] public noncomputable section

namespace StableSampling.Section5

variable {n : ℕ} {r : ℝ≥0∞}

/-- Dominated convergence in `L^r`, with limit zero. -/
theorem tendsto_eLpNorm_zero_of_dominated {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hr : r ≠ 0) (hr' : r ≠ ∞) {F : ℕ → α → ℂ} {G : α → ℂ} (hG : MemLp G r μ)
    (hF : ∀ j, AEStronglyMeasurable (F j) μ) (hle : ∀ j, ∀ᵐ x ∂μ, ‖F j x‖ ≤ ‖G x‖)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j ↦ F j x) atTop (𝓝 0)) :
    Tendsto (fun j ↦ eLpNorm (F j) r μ) atTop (𝓝 0) := by
  have ht : 0 < r.toReal := ENNReal.toReal_pos hr hr'
  have h0 : Tendsto (fun j ↦ ∫⁻ x, ‖F j x‖ₑ ^ r.toReal ∂μ) atTop (𝓝 (∫⁻ _, 0 ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun x ↦ ‖G x‖ₑ ^ r.toReal)
      (fun j ↦ (hF j).eNorm.pow_const _) (fun j ↦ ?_) ?_ ?_
    · filter_upwards [hle j] with x hx
      refine ENNReal.rpow_le_rpow ?_ ht.le
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hx
    · have := hG.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr hr' hG.aestronglyMeasurable] at this
      exact (ENNReal.rpow_lt_top_iff_of_pos (by positivity)).1 this |>.ne
    · filter_upwards [hlim] with x hx
      have := (ENNReal.continuous_rpow_const (y := r.toReal)).tendsto _ |>.comp hx.eNorm
      simpa [ENNReal.zero_rpow_of_pos ht, Function.comp_def] using this
  rw [lintegral_zero] at h0
  have h1 := (ENNReal.continuous_rpow_const (y := 1 / r.toReal)).tendsto _ |>.comp h0
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at h1
  refine h1.congr fun j ↦ ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr hr' (hF j), Function.comp_apply]

/-- Smooth cut-off functions that increase to the indicator of an open set. -/
theorem exists_cutoff_seq {O : Set (E n)} (hO : IsOpen O) :
    ∃ χ : ℕ → E n → ℝ, (∀ j, ContDiff ℝ (⊤ : ℕ∞) (χ j) ∧ HasCompactSupport (χ j) ∧
      tsupport (χ j) ⊆ O ∧
      ∀ x, χ j x ∈ Icc (0 : ℝ) 1) ∧ ∀ x ∈ O, ∀ᶠ j in atTop, χ j x = 1 := by
  have := hO.locallyCompactSpace
  set L := CompactExhaustion.choice O
  have h (j : ℕ) : ∃ χ : E n → ℝ, (ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
      ∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ ∀ x ∈ Subtype.val '' L j, χ x = 1 := by
    have hc : IsCompact (Subtype.val '' L j) := (L.isCompact j).image continuous_subtypeVal
    obtain ⟨ψ, hψ, h01, hψ1, hψc, hψO⟩ := hc.exists_contDiff_cutoff hO
      (Subtype.coe_image_subset _ _)
    refine ⟨ψ, ⟨hψ, hψc, hψO, fun x ↦ h01 (mem_range_self x)⟩, fun x hx ↦ ?_⟩
    exact subset_of_mem_nhdsSet (subset_interior_iff_mem_nhdsSet.1 hψ1) hx
  choose χ hχ h1 using h
  refine ⟨χ, hχ, fun x hx ↦ ?_⟩
  obtain ⟨m, hm⟩ := L.exists_mem ⟨x, hx⟩
  filter_upwards [eventually_ge_atTop m] with j hj
  exact h1 j x ⟨⟨x, hx⟩, L.subset hj hm, rfl⟩

/-- A Schwartz function cut off to an open set is approximated in `L¹` and `L²` by test functions
with support in the set. -/
theorem exists_schwartz_cutoff_tendsto {O : Set (E n)} (hO : IsOpen O) (u : 𝓢(E n, ℂ)) :
    ∃ W : ℕ → 𝓢(E n, ℂ), (∀ j, HasCompactSupport (W j)) ∧ (∀ j, tsupport (W j) ⊆ O) ∧
      Tendsto (fun j ↦ eLpNorm (⇑(W j) - O.indicator u) 1 volume) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ eLpNorm (⇑(W j) - O.indicator u) 2 volume) atTop (𝓝 0) := by
  obtain ⟨χ, hχ, hχ1⟩ := exists_cutoff_seq hO
  have hc (j : ℕ) : HasCompactSupport fun x ↦ (χ j x : ℂ) * u x :=
    ((hχ j).2.1.comp_left Complex.ofReal_zero).mul_right
  have hd (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) fun x ↦ (χ j x : ℂ) * u x :=
    (Complex.ofRealCLM.contDiff.comp (hχ j).1).mul (u.smooth ⊤)
  set W : ℕ → 𝓢(E n, ℂ) := fun j ↦ (hc j).toSchwartzMap (hd j)
  have hW (j : ℕ) : (W j : E n → ℂ) = fun x ↦ (χ j x : ℂ) * u x :=
    funext ((hc j).toSchwartzMap_toFun (hd j))
  have key (s : ℝ≥0∞) (hs : s ≠ 0) (hs' : s ≠ ∞) :
      Tendsto (fun j ↦ eLpNorm (⇑(W j) - O.indicator u) s volume) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_zero_of_dominated hs hs' (u.memLp s hs)
      (fun j ↦ (W j).continuous.aestronglyMeasurable.sub
        (u.continuous.aestronglyMeasurable.indicator hO.measurableSet))
      (fun j ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · have h01 := (hχ j).2.2.2 x
      rw [Pi.sub_apply, hW]
      by_cases hx : x ∈ O
      · simp only [indicator_of_mem hx]
        rw [← sub_one_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨?_, ?_⟩)
        · linarith [h01.1]
        · linarith [h01.2]
      · have : χ j x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx ((hχ j).2.2.1 h)
        simp [indicator_of_notMem hx, this]
    · by_cases hx : x ∈ O
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hχ1 x hx] with j hj
        simp [hW, indicator_of_mem hx, hj]
      · refine tendsto_const_nhds.congr fun j ↦ ?_
        have : χ j x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx ((hχ j).2.2.1 h)
        simp [hW, indicator_of_notMem hx, this]
  refine ⟨W, fun j ↦ ?_, fun j ↦ ?_, key 1 one_ne_zero ENNReal.one_ne_top,
    key 2 two_ne_zero ENNReal.ofNat_ne_top⟩
  · rw [hW]
    exact hc j
  · rw [hW]
    refine (tsupport_mul_subset_left (f := fun x ↦ (χ j x : ℂ))).trans ?_
    exact (tsupport_comp_subset Complex.ofReal_zero (χ j)).trans (hχ j).2.2.1

/-- Plancherel's theorem for the inverse Fourier integral. -/
theorem eLpNorm_fourierInv_two_eq {v : E n → ℂ} (hv : Integrable v) (hv2 : MemLp v 2) :
    eLpNorm (𝓕⁻ v) 2 volume = eLpNorm v 2 volume := by
  have h := Measure.measurePreserving_neg (volume : Measure (E n))
  rw [Real.fourierInv_eq_fourier_comp_neg]
  refine (MeasureTheory.Integrable.eLpNorm_fourier_two_eq (h.integrable_comp_of_integrable hv)
    (hv2.comp_measurePreserving h)).trans ?_
  exact eLpNorm_comp_measurePreserving hv2.aestronglyMeasurable h

/-- The inverse Fourier integral of an integrable function is continuous. -/
theorem continuous_fourierInv_of_integrable {v : E n → ℂ} (hv : Integrable v) :
    Continuous (𝓕⁻ v) := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  exact ((Measure.measurePreserving_neg (volume : Measure (E n))).integrable_comp_of_integrable
    hv).continuous_fourier

/-- The inverse Fourier integral is bounded by the `L¹` norm. -/
theorem norm_fourierInv_le_integral_norm (v : E n → ℂ) (x : E n) :
    ‖𝓕⁻ v x‖ ≤ ∫ ξ, ‖v ξ‖ := by
  rw [Real.fourierInv_eq_fourier_neg]
  exact Real.norm_fourier_le_integral_norm v (-x)

/-- For `r ≥ 2`, the `L^r` integral of a bounded function is controlled by its `L²` norm. -/
theorem lintegral_rpow_le_of_norm_le (hr : 2 ≤ r) (hr' : r ≠ ∞) {v : E n → ℂ}
    (hv : AEStronglyMeasurable v volume) {M : ℝ} (hM : ∀ x, ‖v x‖ ≤ M) :
    ∫⁻ x, ‖v x‖ₑ ^ r.toReal ≤
      ENNReal.ofReal M ^ (r.toReal - 2) * eLpNorm v 2 volume ^ (2 : ℝ) := by
  have ht : 2 ≤ r.toReal := by
    have := ENNReal.toReal_mono hr' hr
    simpa using this
  have h2 : eLpNorm v 2 volume ^ (2 : ℝ) = ∫⁻ x, ‖v x‖ₑ ^ (2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hv,
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul]
    norm_num
  rw [h2, ← lintegral_const_mul'' _ (hv.eNorm.pow_const _)]
  refine lintegral_mono fun x ↦ ?_
  have hx : ‖v x‖ₑ ≤ ENNReal.ofReal M := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hM x)
  calc ‖v x‖ₑ ^ r.toReal = ‖v x‖ₑ ^ (r.toReal - 2) * ‖v x‖ₑ ^ (2 : ℝ) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_two, sub_add_cancel]
    _ ≤ _ := mul_le_mul_left (ENNReal.rpow_le_rpow hx (by linarith)) _

/-- A bounded function of `L²` belongs to `L^r` for `r ≥ 2`. -/
theorem memLp_of_norm_le_of_memLp_two (hr : 2 ≤ r) (hr' : r ≠ ∞) {v : E n → ℂ}
    (hv : MemLp v 2) {M : ℝ} (hM : ∀ x, ‖v x‖ ≤ M) : MemLp v r := by
  have hr0 : r ≠ 0 := (zero_lt_two.trans_le hr).ne'
  have ht : 2 ≤ r.toReal := by
    have := ENNReal.toReal_mono hr' hr
    simpa using this
  refine (memLp_iff_eLpNorm_of_ne_zero hr0).2 ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr' hv.aestronglyMeasurable]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
  refine (lintegral_rpow_le_of_norm_le hr hr' hv.aestronglyMeasurable hM).trans_lt
    (ENNReal.mul_lt_top ?_ ?_)
  · exact ENNReal.rpow_lt_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top
  · exact ENNReal.rpow_lt_top_of_nonneg zero_le_two hv.eLpNorm_ne_top

/-- If `d_j → 0` in `L¹` and in `L²`, then `𝓕⁻ d_j → 0` in `L^r` for `r ≥ 2`. -/
theorem tendsto_eLpNorm_fourierInv (hr : 2 ≤ r) (hr' : r ≠ ∞) {d : ℕ → E n → ℂ}
    (hd : ∀ j, Integrable (d j)) (hd2 : ∀ j, MemLp (d j) 2)
    (h1 : Tendsto (fun j ↦ eLpNorm (d j) 1 volume) atTop (𝓝 0))
    (h2 : Tendsto (fun j ↦ eLpNorm (d j) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun j ↦ eLpNorm (𝓕⁻ (d j)) r volume) atTop (𝓝 0) := by
  have hr0 : r ≠ 0 := (zero_lt_two.trans_le hr).ne'
  have ht : 2 ≤ r.toReal := by
    have := ENNReal.toReal_mono hr' hr
    simpa using this
  have hm (j : ℕ) : AEStronglyMeasurable (𝓕⁻ (d j)) volume :=
    (continuous_fourierInv_of_integrable (hd j)).aestronglyMeasurable
  have hsup : ∀ᶠ j in atTop, ∀ x, ‖𝓕⁻ (d j) x‖ ≤ 1 := by
    filter_upwards [h1.eventually_le_const zero_lt_one] with j hj x
    refine (norm_fourierInv_le_integral_norm _ x).trans ?_
    rw [integral_norm_eq_lintegral_eNorm (hd j).aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_eNorm (hd j).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hj)
  have h3 : Tendsto (fun j ↦ ∫⁻ x, ‖𝓕⁻ (d j) x‖ₑ ^ r.toReal) atTop (𝓝 0) := by
    have h4 : Tendsto (fun j ↦ eLpNorm (d j) 2 volume ^ (2 : ℝ)) atTop (𝓝 0) := by
      have := (ENNReal.continuous_rpow_const (y := 2)).tendsto _ |>.comp h2
      simpa [Function.comp_def] using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hsup] with j hj
    refine (lintegral_rpow_le_of_norm_le hr hr' (hm j) hj).trans_eq ?_
    rw [ENNReal.ofReal_one, ENNReal.one_rpow, one_mul,
      eLpNorm_fourierInv_two_eq (hd j) (hd2 j)]
  have h5 := (ENNReal.continuous_rpow_const (y := 1 / r.toReal)).tendsto _ |>.comp h3
  rw [ENNReal.zero_rpow_of_pos (by have : 0 < r.toReal := by linarith
                                   positivity)] at h5
  refine h5.congr fun j ↦ ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr' (hm j), Function.comp_apply]

/-- A property of functions that holds for the test functions and passes to joint limits in `L^r`
and `L²` holds for the integrable functions of `L^r ∩ L²`. -/
theorem of_forall_schwartz_of_tendsto (hr : 1 ≤ r) (hr' : r ≠ ∞) (Q : (E n → ℂ) → Prop)
    (hS : ∀ g : 𝓢(E n, ℂ), Q g)
    (hcl : ∀ (G : ℕ → E n → ℂ) (g : E n → ℂ), (∀ j, Q (G j)) → (∀ j, MemLp (G j) r) →
      (∀ j, MemLp (G j) 2) → MemLp g r → MemLp g 2 →
      Tendsto (fun j ↦ eLpNorm (G j - g) r volume) atTop (𝓝 0) →
      Tendsto (fun j ↦ eLpNorm (G j - g) 2 volume) atTop (𝓝 0) → Q g)
    {g : E n → ℂ} (hg1 : Integrable g) (hgr : MemLp g r) (hg2 : MemLp g 2) : Q g := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  -- functions with compact support first, by mollification
  have step (g : E n → ℂ) (hgc : HasCompactSupport g) (hg1 : Integrable g) (hgr : MemLp g r)
      (hg2 : MemLp g 2) : Q g := by
    let φ : ContDiffBump (0 : E n) := ⟨1, 2, one_pos, one_lt_two⟩
    set k : E n → ℂ := fun x ↦ (φ.normed volume x : ℂ) with hk
    have hki : Integrable k := φ.integrable_normed.ofReal
    have hk1 : ∫ x, k x = 1 := by
      simp only [hk]
      rw [integral_complex_ofReal, φ.integral_normed, Complex.ofReal_one]
    set ε : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1)
    have hε (j : ℕ) : 0 < ε j := by positivity
    have hεt : Tendsto ε atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall hε⟩
    set κ : ℕ → E n → ℂ := fun j y ↦
      (ε j ^ Module.finrank ℝ (E n))⁻¹ • k ((ε j)⁻¹ • y)
    have hκc (j : ℕ) : HasCompactSupport (κ j) :=
      ((φ.hasCompactSupport_normed.comp_left Complex.ofReal_zero).comp_smul
        (inv_ne_zero (hε j).ne')).smul_left (f := fun _ ↦ (ε j ^ Module.finrank ℝ (E n))⁻¹)
    have hκd (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (κ j) :=
      ((Complex.ofRealCLM.contDiff.comp φ.contDiff_normed).comp
        (contDiff_const_smul _)).const_smul _
    set G : ℕ → E n → ℂ := fun j ↦ κ j ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] g
    have hGc (j : ℕ) : HasCompactSupport (G j) := (hκc j).convolution _ hgc
    have hGd (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (G j) := by
      have : G j = κ j ⋆[ContinuousLinearMap.lsmul ℝ ℂ, volume] g := rfl
      rw [this]
      exact (hκc j).contDiff_convolution_left _ (hκd j) hg1.locallyIntegrable
    have hGS (j : ℕ) : ((hGc j).toSchwartzMap (hGd j) : E n → ℂ) = G j :=
      funext ((hGc j).toSchwartzMap_toFun (hGd j))
    have hQ (j : ℕ) : Q (G j) := hGS j ▸ hS _
    have hGm (s : ℝ≥0∞) (hs : s ≠ 0) (j : ℕ) : MemLp (G j) s :=
      hGS j ▸ ((hGc j).toSchwartzMap (hGd j)).memLp s hs
    have hlim (s : ℝ≥0∞) [Fact (1 ≤ s)] (hs : s ≠ ∞) (hgs : MemLp g s) :
        Tendsto (fun j ↦ eLpNorm (G j - g) s volume) atTop (𝓝 0) := by
      have := (TauCeti.tendsto_eLpNorm_convolution_comp_inv_smul_sub (μ := volume) (𝕜 := ℂ)
        hs hki hgs).comp hεt
      simpa only [hk1, one_smul, Function.comp_def] using this
    have : Fact (1 ≤ r) := ⟨hr⟩
    exact hcl G g hQ (hGm r hr0) (hGm 2 two_ne_zero) hgr hg2 (hlim r hr' hgr)
      (hlim 2 ENNReal.ofNat_ne_top hg2)
  -- then all functions, by truncation
  set B : ℕ → Set (E n) := fun j ↦ Metric.closedBall 0 j
  have hB (j : ℕ) : MeasurableSet (B j) := measurableSet_closedBall
  have hc (j : ℕ) : HasCompactSupport ((B j).indicator g) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : E n) j)
      fun x hx ↦ indicator_of_notMem hx _
  have hQ (j : ℕ) : Q ((B j).indicator g) :=
    step _ (hc j) (hg1.indicator (hB j)) (hgr.indicator (hB j).nullMeasurableSet)
      (hg2.indicator (hB j).nullMeasurableSet)
  have hlim (s : ℝ≥0∞) (hs : s ≠ 0) (hs' : s ≠ ∞) (hgs : MemLp g s) :
      Tendsto (fun j ↦ eLpNorm ((B j).indicator g - g) s volume) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_zero_of_dominated hs hs' hgs
      (fun j ↦ (hgs.aestronglyMeasurable.indicator (hB j)).sub hgs.aestronglyMeasurable)
      (fun j ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · by_cases hx : x ∈ B j <;> simp [hx]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ‖x‖] with j hj
      have hx : x ∈ B j := mem_closedBall_zero_iff.2 hj
      simp [hx]
  exact hcl _ g hQ (fun j ↦ hgr.indicator (hB j).nullMeasurableSet)
    (fun j ↦ hg2.indicator (hB j).nullMeasurableSet) hgr hg2 (hlim r hr0 hr' hgr)
    (hlim 2 two_ne_zero ENNReal.ofNat_ne_top hg2)

end StableSampling.Section5
