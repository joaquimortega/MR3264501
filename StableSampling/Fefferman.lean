/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.Kakeya
public import StableSampling.Fefferman.Approx
public import StableSampling.Fefferman.Strips

/-!
# Fefferman's theorem

If the dilations of `K` at its boundary points converge to half-spaces, with enough directions, the
indicator function of `K` is not a multiplier of `𝓕L^p`, `p ≠ 2`, not even on the test functions
that vanish near the boundary of `K`.
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

variable {n : ℕ} {p q : ℝ≥0∞} {K U : Set (E n)}

/-! ### The final argument -/

/-- The square function of the indicator functions of a family of sets. -/
def sqfun {N : ℕ} (A : Fin N → Set (E n)) (y : E n) : ℝ := √(∑ k, ‖chi (A k) y‖ ^ 2)

/-- The duality between the inverse Fourier transform and an indicator function. -/
theorem integral_fourierInv_mul_chi {Φ : E n → ℂ} (hΦ : Integrable Φ) {B : Set (E n)}
    (hB : Integrable (chi B)) :
    ∫ x, 𝓕⁻ Φ x * chi B x = ∫ ξ, Φ ξ * star (𝓕 (chi B) ξ) := by
  have h := hΦ.integral_bilin_fourierInv_eq hB (ContinuousLinearMap.mul ℂ ℂ)
  simp only [ContinuousLinearMap.mul_apply'] at h
  rw [h]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only []
  congr 1
  rw [Real.fourierInv_eq, Real.fourier_eq, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have h1 : (starRingEnd ℂ) (chi B x) = chi B x := by
    by_cases hx : x ∈ B <;> simp [chi, hx]
  simp only [Circle.smul_def, smul_eq_mul, map_mul, h1, ← Circle.coe_inv_eq_conj,
    AddChar.map_neg_eq_inv, inv_inv]

theorem integrable_chi {A : Set (E n)} (hA : MeasurableSet A) (hb : Bornology.IsBounded A) :
    Integrable (chi A) :=
  integrable_indicator_one hA hb.measure_lt_top.ne

/-- The inequality that Meyer's lemma and duality give for the pairings of indicator functions. -/
theorem enorm_sum_pairing_le {N : ℕ} (hp : 1 < p) (hp' : p ≠ ∞) [ENNReal.HolderConjugate p q]
    (hU : IsOpen U) {C : ℝ≥0}
    (hC : ∀ F : 𝓢(E n, ℂ), HasCompactSupport F → tsupport F ⊆ U →
      Disjoint (tsupport F) (frontier K) →
        eLpNorm (𝓕⁻ (K.indicator F)) p volume ≤ C * eLpNorm (𝓕⁻ (F : E n → ℂ)) p volume)
    {x v : Fin N → E n} (hx : ∀ k, x k ∈ U) (hv : ∀ k, HasHalfSpaceBlowup K (x k) (v k))
    (hv0 : ∀ k, v k ≠ 0) {A B : Fin N → Set (E n)} (hA : ∀ k, MeasurableSet (A k))
    (hAb : ∀ k, Bornology.IsBounded (A k)) (hB : ∀ k, MeasurableSet (B k))
    (hBb : ∀ k, Bornology.IsBounded (B k)) :
    ‖∑ k, ∫ ξ in halfSpace (v k), 𝓕 (chi (A k)) ξ * star (𝓕 (chi (B k)) ξ)‖ₑ ≤
      C * eLpNorm (sqfun A) p volume * eLpNorm (sqfun B) q volume := by
  have hAi : ∀ k, Integrable (chi (A k)) := fun k ↦ integrable_chi (hA k) (hAb k)
  have hBi : ∀ k, Integrable (chi (B k)) := fun k ↦ integrable_chi (hB k) (hBb k)
  have hchi2 : ∀ (S : Set (E n)), MeasurableSet S → Bornology.IsBounded S →
      MemLp (chi S) 2 volume := fun S hS hSb ↦
    memLp_indicator_const 2 hS.nullMeasurableSet 1 (Or.inr hSb.measure_lt_top.ne)
  have happ : ∀ k, ∃ G : ℕ → 𝓢(E n, ℂ), (∀ j, HasCompactSupport (G j)) ∧
      (∀ j, ∀ ξ ∈ tsupport (G j), ⟪ξ, v k⟫ ≠ 0) ∧
      Tendsto (fun j ↦ eLpNorm (chi (A k) - 𝓕⁻ (G j : E n → ℂ)) p volume) atTop (𝓝 0) ∧
      (∃ D : ℝ, ∀ j ξ, ‖G j ξ‖ ≤ D * ‖𝓕 (chi (A k)) ξ‖) ∧
      ∀ ξ, ⟪ξ, v k⟫ ≠ 0 → Tendsto (fun j ↦ G j ξ) atTop (𝓝 (𝓕 (chi (A k)) ξ)) := by
    intro k
    refine exists_approx_away_hyperplane hp hp' (hv0 k)
      (memLp_indicator_const ∞ (hA k).nullMeasurableSet 1 (Or.inr (hAb k).measure_lt_top.ne)) ?_
    exact HasCompactSupport.intro (hAb k).isCompact_closure fun y hy ↦
      indicator_of_notMem (fun h ↦ hy (subset_closure h)) _
  choose G hGc hGs hGlim hGb hGpt using happ
  choose D hD using hGb
  set u : ℕ → Fin N → E n → ℂ := fun j k ↦ 𝓕⁻ ((halfSpace (v k)).indicator (G k j))
  have hHi : ∀ j k, Integrable ((halfSpace (v k)).indicator (G k j)) := fun j k ↦
    (G k j).integrable.indicator (measurableSet_halfSpace _)
  have hcont : ∀ F : E n → ℂ, Integrable F → Continuous (𝓕⁻ F) := by
    intro F hF
    rw [Real.fourierInv_eq_fourier_comp_neg]
    have := (Measure.measurePreserving_neg (volume : Measure (E n))).integrable_comp_of_integrable
      hF
    exact this.continuous_fourier
  set I : ℕ → ℂ := fun j ↦ ∑ k, ∫ y, u j k y * chi (B k) y with hI
  have hlim : Tendsto I atTop (𝓝 (∑ k, ∫ ξ in halfSpace (v k),
      𝓕 (chi (A k)) ξ * star (𝓕 (chi (B k)) ξ))) := by
    refine tendsto_finsetSum _ fun k _ ↦ ?_
    have h1 : ∀ j, ∫ y, u j k y * chi (B k) y =
        ∫ ξ in halfSpace (v k), G k j ξ * star (𝓕 (chi (B k)) ξ) := by
      intro j
      rw [integral_fourierInv_mul_chi (hHi j k) (hBi k),
        ← integral_indicator (measurableSet_halfSpace _)]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      exact (indicator_mul_left (halfSpace (v k)) (G k j)
        (fun ξ ↦ star (𝓕 (chi (B k)) ξ))).symm
    simp_rw [h1]
    have hF2 : MemLp (𝓕 (chi (A k))) 2 volume :=
      (hAi k).memLp_fourier_two (hchi2 _ (hA k) (hAb k))
    have hF3 : MemLp (𝓕 (chi (B k))) 2 volume :=
      (hBi k).memLp_fourier_two (hchi2 _ (hB k) (hBb k))
    refine tendsto_integral_of_dominated_convergence
      (fun ξ ↦ D k * (‖𝓕 (chi (A k)) ξ‖ * ‖𝓕 (chi (B k)) ξ‖))
      (fun j ↦ ((G k j).continuous.aestronglyMeasurable.mul hF3.star.aestronglyMeasurable).restrict)
      (((hF2.norm.integrable_mul hF3.norm).const_mul _).restrict)
      (fun j ↦ Eventually.of_forall fun ξ ↦ ?_) ?_
    · rw [norm_mul, norm_star, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hD k j ξ) (norm_nonneg _)
    · have h2 : ∀ᵐ ξ : E n, ⟪ξ, v k⟫ ≠ 0 := by
        have h3 : (ℝ ∙ v k)ᗮ ≠ ⊤ := by
          intro hc
          have : v k ∈ (ℝ ∙ v k)ᗮ := hc ▸ Submodule.mem_top
          exact hv0 k (inner_self_eq_zero.1
            (Submodule.mem_orthogonal_singleton_iff_inner_right.1 this))
        refine measure_eq_zero_iff_ae_notMem.1
          (Measure.addHaar_submodule volume _ h3) |>.mono fun ξ hξ h0 ↦ hξ ?_
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.2 h0
      filter_upwards [ae_restrict_of_ae h2] with ξ hξ
      exact (hGpt k ξ hξ).mul_const _
  set err : ℕ → ℝ≥0∞ := fun j ↦ ∑ k, eLpNorm (chi (A k) - 𝓕⁻ (G k j : E n → ℂ)) p volume
  have herr : Tendsto err atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun k _ ↦ hGlim k
    simpa using this
  have hsq : ∀ f : Fin N → E n → ℂ, (∀ k, AEStronglyMeasurable (f k) volume) →
      AEStronglyMeasurable (fun y ↦ √(∑ k, ‖f k y‖ ^ 2)) volume := by
    intro f hf
    refine Real.continuous_sqrt.comp_aestronglyMeasurable ?_
    exact Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
      (continuous_pow 2).comp_aestronglyMeasurable (hf k).norm
  have hbound : ∀ j, ‖I j‖ₑ ≤
      C * (eLpNorm (sqfun A) p volume + err j) * eLpNorm (sqfun B) q volume := by
    intro j
    set Su : E n → ℝ := fun y ↦ √(∑ k, ‖u j k y‖ ^ 2)
    have hum : ∀ k, AEStronglyMeasurable (u j k) volume := fun k ↦
      (hcont _ (hHi j k)).aestronglyMeasurable
    have hSum : AEStronglyMeasurable Su volume := hsq _ hum
    have hSBm : AEStronglyMeasurable (sqfun B) volume := hsq _ fun k ↦ (hBi k).aestronglyMeasurable
    have hint : ∀ k, Integrable fun y ↦ u j k y * chi (B k) y := by
      intro k
      refine (hBi k).bdd_mul (c := ∫ ξ, ‖(halfSpace (v k)).indicator (G k j) ξ‖) (hum k)
        (Eventually.of_forall fun y ↦ ?_)
      simp only [u, Real.fourierInv_eq]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      simp only [Circle.norm_smul]
    have h1 : ‖I j‖ₑ ≤ ∫⁻ y, ‖Su y‖ₑ * ‖sqfun B y‖ₑ := by
      rw [hI]
      simp only []
      rw [← integral_finsetSum _ fun k _ ↦ hint k]
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
      rw [Real.eNorm_of_nonneg (show 0 ≤ Su y from Real.sqrt_nonneg _),
        Real.eNorm_of_nonneg (show 0 ≤ sqfun B y from Real.sqrt_nonneg _),
        ← ENNReal.ofReal_mul (show 0 ≤ Su y from Real.sqrt_nonneg _), ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ((norm_sum_le _ _).trans ?_)
      simp_rw [norm_mul]
      exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    have h2 : ∫⁻ y, ‖Su y‖ₑ * ‖sqfun B y‖ₑ ≤
        eLpNorm Su p volume * eLpNorm (sqfun B) q volume := by
      have h3 := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := 1) hSum hSBm
      rw [eLpNorm_one_eq_lintegral_eNorm (hSum.smul hSBm)] at h3
      simpa only [Pi.smul_apply', smul_eq_mul, eNorm_mul] using h3
    have h4 : eLpNorm Su p volume ≤
        C * eLpNorm (fun y ↦ √(∑ k, ‖𝓕⁻ (G k j : E n → ℂ) y‖ ^ 2)) p volume :=
      eLpNorm_halfSpace_le (zero_lt_one.trans hp).ne' hp' hU hC hx hv (fun k ↦ G k j)
        (fun k ↦ hGc k j) (fun k ↦ hGs k j)
    have h5 : eLpNorm (fun y ↦ √(∑ k, ‖𝓕⁻ (G k j : E n → ℂ) y‖ ^ 2)) p volume ≤
        eLpNorm (sqfun A) p volume + err j := by
      have hd : ∀ k, AEStronglyMeasurable (chi (A k) - 𝓕⁻ (G k j : E n → ℂ)) volume := fun k ↦
        (hAi k).aestronglyMeasurable.sub (hcont _ (G k j).integrable).aestronglyMeasurable
      set g : E n → ℝ := fun y ↦ ∑ k, ‖(chi (A k) - 𝓕⁻ (G k j : E n → ℂ)) y‖
      have h6 : eLpNorm g p volume ≤ err j := by
        have : g = ∑ k, fun y ↦ ‖(chi (A k) - 𝓕⁻ (G k j : E n → ℂ)) y‖ := by
          funext y
          rw [Finset.sum_apply]
        rw [this]
        refine (eLpNorm_sum_le hp.le).trans_eq ?_
        exact Finset.sum_congr rfl fun k _ ↦ eLpNorm_norm _ (hd k)
      refine le_trans ?_ ((eLpNorm_add_le hp.le).trans (add_le_add le_rfl h6))
      refine eLpNorm_mono_real (hsq _ fun k ↦
        (hcont _ (G k j).integrable).aestronglyMeasurable) fun y ↦ ?_
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply]
      have hn : ∀ a : Fin N → ℝ, √(∑ k, a k ^ 2) = ‖WithLp.toLp 2 a‖ := fun a ↦ by
        simp [EuclideanSpace.norm_eq]
      set a : Fin N → ℝ := fun k ↦ ‖chi (A k) y‖
      set b : Fin N → ℝ := fun k ↦ ‖(chi (A k) - 𝓕⁻ (G k j : E n → ℂ)) y‖
      have h7 : √(∑ k, ‖𝓕⁻ (G k j : E n → ℂ) y‖ ^ 2) ≤ √(∑ k, (a k + b k) ^ 2) := by
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ ?_)
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        simp only [a, b, Pi.sub_apply]
        exact norm_le_norm_add_norm_sub _ _
      have h8 : √(∑ k, b k ^ 2) ≤ ∑ k, b k := by
        refine (Real.sqrt_le_left (Finset.sum_nonneg fun k _ ↦ norm_nonneg _)).2 ?_
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ norm_nonneg _
      refine h7.trans ?_
      have h9 : √(∑ k, (a k + b k) ^ 2) ≤ √(∑ k, a k ^ 2) + √(∑ k, b k ^ 2) := by
        rw [hn a, hn b, hn fun k ↦ a k + b k]
        exact norm_add_le (WithLp.toLp 2 a) (WithLp.toLp 2 b)
      exact h9.trans (add_le_add le_rfl h8)
    refine h1.trans (h2.trans ?_)
    gcongr
    exact h4.trans (by gcongr)
  by_cases hBt : eLpNorm (sqfun B) q volume = ∞
  · by_cases hA0 : (C : ℝ≥0∞) * eLpNorm (sqfun A) p volume = 0
    · have hBf : eLpNorm (sqfun B) q volume ≠ ∞ := by
        have hmem : MemLp (fun y ↦ ∑ k, ‖chi (B k) y‖) q volume := by
          refine memLp_finsetSum _ fun k _ ↦ MemLp.norm ?_
          exact memLp_indicator_const q (hB k).nullMeasurableSet 1
            (Or.inr (hBb k).measure_lt_top.ne)
        refine ((eLpNorm_mono_real (hsq _ fun k ↦ (hBi k).aestronglyMeasurable)
          fun y ↦ ?_).trans_lt hmem.eLpNorm_lt_top).ne
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        refine (Real.sqrt_le_left (Finset.sum_nonneg fun k _ ↦ norm_nonneg _)).2 ?_
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ norm_nonneg _
      exact absurd hBt hBf
    · rw [hBt, ENNReal.mul_top hA0]
      exact le_top
  have h1 : Tendsto (fun j ↦ (C : ℝ≥0∞) * (eLpNorm (sqfun A) p volume + err j) *
      eLpNorm (sqfun B) q volume) atTop
      (𝓝 (C * eLpNorm (sqfun A) p volume * eLpNorm (sqfun B) q volume)) := by
    have h2 := (tendsto_const_nhds (x := eLpNorm (sqfun A) p volume)).add herr
    rw [add_zero] at h2
    exact ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.coe_ne_top))
      (Or.inr hBt)
  exact le_of_tendsto_of_tendsto' hlim.eNorm h1 hbound

/-- The square function of disjoint sets of total measure at most one. -/
theorem eLpNorm_sqfun_disjoint_le {N : ℕ} {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ∞)
    {A : Fin N → Set (E n)} (hA : ∀ k, MeasurableSet (A k))
    (hd : Pairwise fun k l ↦ Disjoint (A k) (A l))
    (hv : volume (⋃ k, A k) ≤ 1) : eLpNorm (sqfun A) r volume ≤ 1 := by
  have hsm : AEStronglyMeasurable (sqfun A) volume := by
    refine (Real.continuous_sqrt.measurable.comp ?_).aestronglyMeasurable
    exact Finset.measurable_fun_sum _ fun k _ ↦
      ((measurable_const.indicator (hA k)).norm.pow_const 2)
  have hm : MeasurableSet (⋃ k, A k) := .iUnion hA
  refine (eLpNorm_mono_real hsm (g := (⋃ k, A k).indicator fun _ ↦ (1 : ℝ)) fun y ↦ ?_).trans ?_
  · rw [Real.norm_of_nonneg (show 0 ≤ sqfun A y from Real.sqrt_nonneg _), sqfun]
    by_cases hy : y ∈ ⋃ k, A k
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hy
      rw [indicator_of_mem hy, Finset.sum_eq_single k]
      · simp [chi, hk]
      · intro l _ hl
        have : y ∉ A l := fun h ↦ (hd hl).le_bot ⟨h, hk⟩
        simp [chi, this]
      · simp
    · rw [indicator_of_notMem hy, Finset.sum_eq_zero, Real.sqrt_zero]
      intro k _
      have : y ∉ A k := fun h ↦ hy (mem_iUnion.2 ⟨k, h⟩)
      simp [chi, this]
  · rw [eLpNorm_indicator_const hm.nullMeasurableSet hr hr', eNorm_one, one_mul]
    exact ENNReal.rpow_le_one hv (by positivity)

/-- The square function of sets whose union is small, in `L^r`, `r < 2`. -/
theorem eLpNorm_sqfun_small_le {N : ℕ} {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr : r < 2)
    {A : Fin N → Set (E n)} (hA : ∀ k, MeasurableSet (A k)) (hs : ∑ k, volume (A k) = 1)
    {δ : ℝ≥0∞} (hv : volume (⋃ k, A k) ≤ δ) :
    eLpNorm (sqfun A) r volume ≤ δ ^ (1 / r.toReal - 1 / 2) := by
  have hsm : Measurable (sqfun A) := by
    refine Real.continuous_sqrt.measurable.comp ?_
    exact Finset.measurable_fun_sum _ fun k _ ↦
      ((measurable_const.indicator (hA k)).norm.pow_const 2)
  have hm : MeasurableSet (⋃ k, A k) := .iUnion hA
  have hsupp : (⋃ k, A k).indicator (sqfun A) = sqfun A := by
    refine indicator_eq_self.2 fun y hy ↦ ?_
    by_contra h
    refine hy ?_
    rw [sqfun, Finset.sum_eq_zero, Real.sqrt_zero]
    intro k _
    have : y ∉ A k := fun h' ↦ h (mem_iUnion.2 ⟨k, h'⟩)
    simp [chi, this]
  have h2 : eLpNorm (sqfun A) 2 volume ≤ 1 := by
    have h3 : ∀ y, ‖sqfun A y‖ₑ ^ (2 : ℝ≥0∞).toReal =
        ∑ k, (A k).indicator (fun _ ↦ (1 : ℝ≥0∞)) y := by
      intro y
      rw [ENNReal.toReal_ofNat, ENNReal.rpow_two,
        Real.eNorm_of_nonneg (show 0 ≤ sqfun A y from Real.sqrt_nonneg _),
        ← ENNReal.ofReal_pow (show 0 ≤ sqfun A y from Real.sqrt_nonneg _), sqfun,
        Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg _),
        ENNReal.ofReal_sum_of_nonneg fun k _ ↦ sq_nonneg _]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hy : y ∈ A k <;> simp [chi, hy]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hsm.aestronglyMeasurable]
    simp_rw [h3]
    rw [lintegral_finsetSum _ fun k _ ↦ measurable_const.indicator (hA k)]
    simp_rw [lintegral_indicator_const (hA _), one_mul]
    rw [hs, ENNReal.one_rpow]
  have hr2 : r.toReal < 2 := by
    simpa using (ENNReal.toReal_lt_toReal (hr.trans ENNReal.ofNat_lt_top).ne
      ENNReal.ofNat_ne_top).2 hr
  calc eLpNorm (sqfun A) r volume
      = eLpNorm (sqfun A) r (volume.restrict (⋃ k, A k)) := by
        conv_lhs => rw [← hsupp]
        exact eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet
    _ ≤ eLpNorm (sqfun A) 2 (volume.restrict (⋃ k, A k)) *
        (volume.restrict (⋃ k, A k)) univ ^ (1 / r.toReal - 1 / (2 : ℝ≥0∞).toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ hr.le hsm.aestronglyMeasurable
    _ ≤ 1 * δ ^ (1 / r.toReal - 1 / 2) := by
        rw [ENNReal.toReal_ofNat, Measure.restrict_apply_univ]
        have h4 : 0 ≤ 1 / r.toReal - 1 / 2 := by
          have := ENNReal.toReal_pos hr0 (hr.trans ENNReal.ofNat_lt_top).ne
          rw [sub_nonneg]
          exact one_div_le_one_div_of_le this hr2.le
        gcongr
        exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans h2
    _ = _ := one_mul _

/-- **Fefferman's theorem**. -/
theorem not_isRestrictedMultiplier (hp : 1 < p) (hp' : p ≠ ∞) (hp2 : p ≠ 2) (hU : IsOpen U)
    {i j : Fin n} (hij : i ≠ j)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∃ x ∈ U,
      HasHalfSpaceBlowup K x (EuclideanSpace.single i 1 + s • EuclideanSpace.single j 1)) :
    ¬ IsRestrictedMultiplier p K U := by
  rintro ⟨C, hC⟩
  obtain ⟨c, hc0, hc⟩ := exists_pairing_strip
  set q := ENNReal.conjExponent p with hq
  have hpq : ENNReal.HolderConjugate p q := ENNReal.HolderConjugate.conjExponent hp.le
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hq0 : q ≠ 0 := ENNReal.HolderConjugate.ne_zero q p
  have hqt : q ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp.ne'
  -- the exponent that is smaller than two
  set r : ℝ≥0∞ := if p < 2 then p else q with hr
  have hr2 : r < 2 := by
    rw [hr]
    split_ifs with h2
    · exact h2
    have h3 : 2 < p := lt_of_le_of_ne (not_lt.1 h2) hp2.symm
    have h4 : 1 < p - 1 := by
      refine lt_tsub_iff_right.2 ?_
      rwa [one_add_one_eq_two]
    rw [hq, ENNReal.conjExponent, ← one_add_one_eq_two]
    exact ENNReal.add_lt_add_left ENNReal.one_ne_top (ENNReal.inv_lt_one.2 h4)
  have hr0 : r ≠ 0 := by rw [hr]; split_ifs <;> assumption
  set θ : ℝ := 1 / r.toReal - 1 / 2 with hθ
  have hθ0 : 0 < θ := by
    have h1 := ENNReal.toReal_pos hr0 (hr2.trans ENNReal.ofNat_lt_top).ne
    have h2 : r.toReal < 2 := by
      simpa using (ENNReal.toReal_lt_toReal (hr2.trans ENNReal.ofNat_lt_top).ne
        ENNReal.ofNat_ne_top).2 hr2
    rw [hθ, sub_pos]
    exact one_div_lt_one_div_of_lt h1 h2
  have key : ∀ ε : ℝ, 0 < ε → ‖c‖ₑ ≤ C * ENNReal.ofReal ε ^ θ := by
    intro ε hε
    obtain ⟨N, hN, s, b, hs, hsmall, hdisj⟩ := exists_kakeya hε
    set δ : ℝ := 1 / N with hδ
    have hδ0 : 0 < δ := by positivity
    set v : Fin N → E n := fun k ↦
      EuclideanSpace.single i 1 + s k • EuclideanSpace.single j 1
    have hv0 : ∀ k, v k ≠ 0 := by
      intro k hk
      have := congrArg (fun y : E n ↦ y i) hk
      simp [v, hij] at this
    choose x hx hv using fun k ↦ h (s k) (hs k)
    set S : ℝ → Fin N → Set (E n) := fun a k ↦ strip i j a (s k) (b k) δ
    have hSm : ∀ a k, MeasurableSet (S a k) := fun a k ↦ measurableSet_strip _ _ _ _ _ _
    set T : ℝ → Fin N → Set (ℝ × ℝ) := fun a k ↦
      {z | z.1 ∈ Icc a (a + 1) ∧ z.2 - (s k * z.1 + b k) ∈ Ico 0 δ}
    have hTm : ∀ a k, MeasurableSet (T a k) := fun a k ↦
      (measurable_fst measurableSet_Icc).inter
        ((measurable_snd.sub ((measurable_fst.const_mul _).add_const _)) measurableSet_Ico)
    have hST : ∀ a k, S a k =
        {x : E n | (x i, x j) ∈ T a k ∧ ∀ l, l ≠ i → l ≠ j → x l ∈ Icc (0 : ℝ) 1} := by
      intro a k
      ext y
      exact and_assoc.symm
    have hSv : ∀ a k, volume (S a k) = ENNReal.ofReal δ := by
      intro a k
      rw [hST, volume_planar_prod_cube hij (hTm a k), Measure.volume_eq_prod,
        Measure.prod_apply (hTm a k)]
      have : ∀ t : ℝ, volume (Prod.mk t ⁻¹' T a k) =
          (Icc a (a + 1)).indicator (fun _ ↦ ENNReal.ofReal δ) t := by
        intro t
        by_cases ht : t ∈ Icc a (a + 1)
        · have : Prod.mk t ⁻¹' T a k = Ico (s k * t + b k) (s k * t + b k + δ) := by
            ext y
            simp only [T, mem_preimage, mem_ofPred_eq, ht, true_and, mem_Ico, sub_nonneg,
              sub_lt_iff_lt_add']
          rw [this, indicator_of_mem ht, Real.volume_Ico, add_sub_cancel_left]
        · have : Prod.mk t ⁻¹' T a k = ∅ :=
            eq_empty_of_forall_notMem fun y hy ↦ ht hy.1
          rw [this, indicator_of_notMem ht, measure_empty]
      simp_rw [this]
      rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, add_sub_cancel_left,
        ENNReal.ofReal_one, mul_one]
    have hSb : ∀ a k, Bornology.IsBounded (S a k) := by
      intro a k
      set R : ℝ := |a| + 1 + (|s k| * (|a| + 1) + |b k| + δ) + 1
      refine (Metric.isBounded_closedBall (x := (0 : E n)) (r := √(∑ _l : Fin n, R ^ 2))).subset
        fun y hy ↦ ?_
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun l _ ↦ ?_)
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      obtain ⟨h1, h2, h3⟩ := hy
      have hyi : |y i| ≤ |a| + 1 := by
        rw [abs_le]
        constructor <;> linarith [h1.1, h1.2, le_abs_self a, neg_abs_le a]
      have hsy : |s k * y i| ≤ |s k| * (|a| + 1) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hyi (abs_nonneg _)
      have h0 : 0 ≤ |s k| * (|a| + 1) := by positivity
      rw [Real.norm_eq_abs]
      by_cases hli : l = i
      · subst hli
        linarith [abs_nonneg (b k)]
      by_cases hlj : l = j
      · subst hlj
        have h4 : |y l| ≤ |s k| * (|a| + 1) + |b k| + δ := by
          rw [abs_le]
          rw [abs_le] at hsy
          constructor <;> linarith [h2.1, h2.2, hsy.1, hsy.2, le_abs_self (b k), neg_abs_le (b k)]
        linarith [abs_nonneg a]
      · have h4 := h3 l hli hlj
        have h5 : |y l| ≤ 1 := abs_le.2 ⟨by linarith [h4.1], h4.2⟩
        linarith [abs_nonneg a, abs_nonneg (b k)]
    have hsum : ∀ a, ∑ k, volume (S a k) = 1 := by
      intro a
      simp_rw [hSv]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hδ,
        mul_one_div_cancel (by positivity), ENNReal.ofReal_one]
    have hPd : Pairwise fun k l ↦ Disjoint (S 2 k) (S 2 l) := by
      intro k l hkl
      refine disjoint_left.2 fun y hk hl ↦ hkl ?_
      refine hdisj (y i) ?_ (y j) k l hk.2.1 hl.2.1
      have := hk.1
      norm_num at this ⊢
      exact this
    have hPv : volume (⋃ k, S 2 k) ≤ 1 :=
      (measure_iUnion_fintype_le _ _).trans (hsum 2).le
    have hEv : volume (⋃ k, S 0 k) ≤ ENNReal.ofReal ε := by
      set Tu : Set (ℝ × ℝ) := {z | z.1 ∈ Icc (0 : ℝ) 1 ∧
        ∃ k, z.2 - (s k * z.1 + b k) ∈ Ico (0 : ℝ) δ}
      have hTu : Tu = ⋃ k, T 0 k := by
        ext z
        simp only [Tu, T, mem_ofPred_eq, mem_iUnion, zero_add, exists_and_left]
      have : (⋃ k, S 0 k) =
          {x : E n | (x i, x j) ∈ Tu ∧ ∀ l, l ≠ i → l ≠ j → x l ∈ Icc (0 : ℝ) 1} := by
        ext y
        simp only [hST, hTu, mem_iUnion, mem_ofPred_eq, exists_and_right]
      rw [this, volume_planar_prod_cube hij (hTu ▸ .iUnion (hTm 0))]
      exact hsmall
    have hval : ∑ k, ∫ ξ in halfSpace (v k),
        𝓕 (chi (S 2 k)) ξ * star (𝓕 (chi (S 0 k)) ξ) = c := by
      have : ∀ k, ∫ ξ in halfSpace (v k),
          𝓕 (chi (S 2 k)) ξ * star (𝓕 (chi (S 0 k)) ξ) = c * δ := fun k ↦
        hc n i j hij (s k) (b k) δ hδ0
      simp_rw [this]
      have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hδ]
      push_cast
      field_simp
    have hval' : ∑ k, ∫ ξ in halfSpace (v k),
        𝓕 (chi (S 0 k)) ξ * star (𝓕 (chi (S 2 k)) ξ) = star c := by
      rw [← hval, star_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.star_def, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      simp only [map_mul, Complex.conj_conj, mul_comm]
    have hsmallr : eLpNorm (sqfun (S 0)) r volume ≤ ENNReal.ofReal ε ^ θ :=
      eLpNorm_sqfun_small_le hr0 hr2 (hSm 0) (hsum 0) hEv
    by_cases h2 : p < 2
    · have hrp : r = p := by rw [hr, ite_eq_left h2]
      have h3 := enorm_sum_pairing_le (q := q) hp hp' hU hC hx hv hv0 (hSm 0) (hSb 0) (hSm 2)
        (hSb 2)
      rw [hval', Complex.star_def, RCLike.eNorm_conj] at h3
      rw [hrp] at hsmallr
      refine h3.trans ?_
      refine le_trans (mul_le_mul' (mul_le_mul' le_rfl hsmallr)
        (eLpNorm_sqfun_disjoint_le hq0 hqt (hSm 2) hPd hPv)) (by rw [mul_one])
    · have hrq : r = q := by rw [hr, ite_eq_right h2]
      have h3 := enorm_sum_pairing_le (q := q) hp hp' hU hC hx hv hv0 (hSm 2) (hSb 2) (hSm 0)
        (hSb 0)
      rw [hval] at h3
      rw [hrq] at hsmallr
      refine h3.trans ?_
      refine le_trans (mul_le_mul' (mul_le_mul' le_rfl
        (eLpNorm_sqfun_disjoint_le hp0 hp' (hSm 2) hPd hPv)) hsmallr) (by rw [mul_one])
  have hlim : Tendsto (fun k : ℕ ↦ (C : ℝ≥0∞) * ENNReal.ofReal (1 / ((k : ℝ) + 1)) ^ θ)
      atTop (𝓝 0) := by
    have h1 := (ENNReal.tendsto_ofReal
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).ennrpow_const θ
    rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hθ0] at h1
    have h2 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) h1 (Or.inr ENNReal.coe_ne_top)
    rwa [mul_zero] at h2
  have h0 : ‖c‖ₑ ≤ 0 := ge_of_tendsto' hlim fun k ↦ key _ (by positivity)
  exact hc0 (eNorm_eq_zero.1 (nonpos_iff_eq_zero.1 h0))

theorem IsMultiplier.isRestrictedMultiplier (h : IsMultiplier p (chi K)) (U : Set (E n)) :
    IsRestrictedMultiplier p K U := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun F _ _ _ ↦ ?_⟩
  have h1 : 𝓕 ((𝓕⁻ F : 𝓢(E n, ℂ)) : E n → ℂ) = F := by
    rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
  have h2 : (fun ξ ↦ chi K ξ * F ξ) = K.indicator F := by
    funext ξ
    by_cases hξ : ξ ∈ K <;> simp [chi, hξ]
  have h3 := hC (𝓕⁻ F)
  rw [h1, h2, SchwartzMap.fourierInv_coe] at h3
  exact h3

/-! ### `C¹` domains -/

/-- The blow-up at a boundary point where the boundary is of class `C¹` with inner normal `v`. -/
theorem hasHalfSpaceBlowup_of_defining {x v : E n} {ρ : E n → ℝ} (hρ : DifferentiableAt ℝ ρ x)
    (h0 : ρ x = 0) {c : ℝ} (hc : 0 < c) (hv : ∀ ξ, fderiv ℝ ρ x ξ = -c * ⟪ξ, v⟫)
    (hcont : ∀ᶠ y in 𝓝 x, ContinuousAt ρ y) (hK : ∀ᶠ y in 𝓝 x, y ∈ K ↔ ρ y ≤ 0) :
    HasHalfSpaceBlowup K x v := by
  intro C hC
  have hic : Continuous fun ξ : E n ↦ ⟪ξ, v⟫ := continuous_id.inner continuous_const
  obtain ⟨R, hR0, hR⟩ := hC.isBounded.exists_pos_norm_le
  have hgood : ∀ᶠ y in 𝓝 x, ContinuousAt ρ y ∧ ∀ᶠ z in 𝓝 y, z ∈ K ↔ ρ z ≤ 0 :=
    hcont.and hK.eventually_nhds
  have htend : ∀ᶠ r : ℝ in atTop, ∀ ξ ∈ C, ContinuousAt ρ (x + r⁻¹ • ξ) ∧
      ∀ᶠ z in 𝓝 (x + r⁻¹ • ξ), z ∈ K ↔ ρ z ≤ 0 := by
    have : ∀ᶠ t : ℝ in 𝓝 0, ∀ ξ ∈ C, ContinuousAt ρ (x + t • ξ) ∧
        ∀ᶠ z in 𝓝 (x + t • ξ), z ∈ K ↔ ρ z ≤ 0 := by
      apply hC.eventually_forall_of_forall_eventually
      intro ξ _
      have h1 : ContinuousAt (fun z : ℝ × E n ↦ x + z.1 • z.2) (0, ξ) := by fun_prop
      have h2 : Tendsto (fun z : ℝ × E n ↦ x + z.1 • z.2) (𝓝 (0, ξ)) (𝓝 x) := by
        simpa using h1.tendsto
      exact h2.eventually hgood
    exact tendsto_inv_atTop_zero.eventually this
  have happ : ∀ δ > 0, ∀ᶠ r : ℝ in atTop, 0 < r ∧ ∀ ξ ∈ C,
      |ρ (x + r⁻¹ • ξ) + c * (r⁻¹ * ⟪ξ, v⟫)| ≤ c * δ / 2 * r⁻¹ := by
    intro δ hδ
    have h1 := hρ.hasFDerivAt.isLittleO
    have h2 := h1.def (c := c * δ / (2 * R)) (by positivity)
    obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 h2
    filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (R / η)] with r hr hrη
    refine ⟨hr, fun ξ hξ ↦ ?_⟩
    have hn : ‖r⁻¹ • ξ‖ ≤ r⁻¹ * R := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
      exact mul_le_mul_of_nonneg_left (hR ξ hξ) (inv_nonneg.2 hr.le)
    have hlt : r⁻¹ * R < η := by
      rw [inv_mul_lt_iff₀ hr]
      rwa [div_lt_iff₀ hη] at hrη
    have h3 := hη' (y := x + r⁻¹ • ξ) (by rw [dist_self_add_left]; exact hn.trans_lt hlt)
    rw [add_sub_cancel_left, h0, sub_zero, hv, real_inner_smul_left, Real.norm_eq_abs] at h3
    rw [neg_mul, sub_neg_eq_add] at h3
    refine h3.trans ((mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq ?_)
    field_simp
  have hmin : ∀ g : E n → ℝ, Continuous g → (∀ ξ ∈ C, 0 < g ξ) → ∃ δ > 0, ∀ ξ ∈ C, δ ≤ g ξ := by
    intro g hg hpos
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    obtain ⟨z, hz, hz'⟩ := hC.exists_isMinOn hne hg.continuousOn
    exact ⟨g z, hpos z hz, fun ξ hξ ↦ hz' hξ⟩
  constructor
  · intro hpos
    obtain ⟨δ, hδ, hδ'⟩ := hmin _ hic hpos
    filter_upwards [htend, happ δ hδ] with r h1 ⟨hr, h2⟩ ξ hξ
    have h3 : ρ (x + r⁻¹ • ξ) < 0 := by
      have h4 := (abs_le.1 (h2 ξ hξ)).2
      have h5 : c * (r⁻¹ * δ) ≤ c * (r⁻¹ * ⟪ξ, v⟫) := by
        have := hδ' ξ hξ
        gcongr
      have : 0 < c * δ * r⁻¹ := by positivity
      linarith
    obtain ⟨hca, hiff⟩ := h1 ξ hξ
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hiff, hca.eventually_lt_const h3] with z hz hz'
    exact hz.2 hz'.le
  · intro hneg
    obtain ⟨δ, hδ, hδ'⟩ := hmin (fun ξ ↦ -⟪ξ, v⟫) hic.neg fun ξ hξ ↦ neg_pos.2 (hneg ξ hξ)
    filter_upwards [htend, happ δ hδ] with r h1 ⟨hr, h2⟩ ξ hξ
    have h3 : 0 < ρ (x + r⁻¹ • ξ) := by
      have h4 := (abs_le.1 (h2 ξ hξ)).1
      have h5 : c * (r⁻¹ * δ) ≤ c * (r⁻¹ * -⟪ξ, v⟫) := by
        have := hδ' ξ hξ
        gcongr
      have : 0 < c * δ * r⁻¹ := by positivity
      rw [mul_neg, mul_neg] at h5
      linarith
    obtain ⟨hca, hiff⟩ := h1 ξ hξ
    rw [mem_closure_iff_frequently, not_frequently]
    filter_upwards [hiff, hca.eventually_const_lt h3] with z hz hz'
    exact fun hzK ↦ (hz.1 hzK).not_gt hz'

/-- Every direction is the inner normal at some point of a `C¹` domain. -/
theorem IsC1Domain.exists_hasHalfSpaceBlowup (hK : IsC1Domain K) {v : E n} (hv : v ≠ 0) :
    ∃ x ∈ K, HasHalfSpaceBlowup K x v := by
  have hic : Continuous fun y : E n ↦ ⟪y, v⟫ := continuous_id.inner continuous_const
  obtain ⟨x, hx, hmin⟩ := hK.isCompact.exists_isMinOn hK.nonempty hic.continuousOn
  refine ⟨x, hx, ?_⟩
  have hfr : x ∈ frontier K := by
    refine ⟨subset_closure hx, fun hint ↦ ?_⟩
    have h1 : Tendsto (fun t : ℝ ↦ x - t • v) (𝓝[>] 0) (𝓝 x) := by
      have : Continuous fun t : ℝ ↦ x - t • v := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ht0⟩ := ((h1.eventually (mem_interior_iff_mem_nhds.1 hint)).and
      self_mem_nhdsWithin).exists
    have h2 : ⟪x, v⟫ ≤ ⟪x - t • v, v⟫ := hmin ht
    rw [inner_sub_left, real_inner_smul_left] at h2
    have : 0 < t * ⟪v, v⟫ := mul_pos ht0 (real_inner_self_pos.2 hv)
    linarith
  obtain ⟨ρ, hρ, hdρ, hiff⟩ := hK.exists_defining x hfr
  have hd : DifferentiableAt ℝ ρ x := hρ.differentiableAt one_ne_zero
  have hcont : ∀ᶠ y in 𝓝 x, ContinuousAt ρ y :=
    (hρ.eventually (by simp)).mono fun y hy ↦ hy.continuousAt
  have h0 : ρ x = 0 := by
    refine le_antisymm (hiff.self_of_nhds.1 hx) (not_lt.1 fun hlt ↦ hfr.2 ?_)
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hiff, hρ.continuousAt.eventually_lt_const hlt] with z hz hz'
    exact hz.2 hz'.le
  -- the derivative is nonpositive only in the directions of the half-space
  have hdir : ∀ ξ, fderiv ℝ ρ x ξ < 0 → 0 ≤ ⟪ξ, v⟫ := by
    intro ξ hξ
    have hline : HasDerivAt (fun t : ℝ ↦ ρ (x + t • ξ)) (fderiv ℝ ρ x ξ) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ x + t • ξ) ξ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add x
      have h2 : HasFDerivAt ρ (fderiv ℝ ρ x) (x + (0 : ℝ) • ξ) := by
        simpa using hd.hasFDerivAt
      exact h2.comp_hasDerivAt 0 h1
    have h1 : Tendsto (fun t : ℝ ↦ x + t • ξ) (𝓝[>] 0) (𝓝 x) := by
      have : Continuous fun t : ℝ ↦ x + t • ξ := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ρ (x + t • ξ) < 0 := by
      have h3 := hline.tendsto_slope_zero_right
      filter_upwards [h3.eventually_lt_const hξ, self_mem_nhdsWithin] with t ht ht0
      rw [zero_add, zero_smul, add_zero, h0, sub_zero, smul_eq_mul] at ht
      exact neg_of_mul_neg_right ht (inv_nonneg.2 (le_of_lt ht0))
    obtain ⟨t, ⟨ht, htK⟩, ht0⟩ :=
      ((h2.and (h1.eventually hiff)).and self_mem_nhdsWithin).exists
    have h4 : ⟪x, v⟫ ≤ ⟪x + t • ξ, v⟫ := hmin (htK.2 ht.le)
    rw [inner_add_left, real_inner_smul_left] at h4
    exact nonneg_of_mul_nonneg_right (by linarith) ht0
  set w : E n := (InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ ρ x) with hw
  have hwξ : ∀ ξ, fderiv ℝ ρ x ξ = ⟪w, ξ⟫ := fun ξ ↦ by
    rw [hw, InnerProductSpace.toDual_symm_apply]
  have hw0 : w ≠ 0 := by
    intro hc
    exact hdρ (by ext ξ; rw [hwξ, hc, inner_zero_left]; rfl)
  have hww : 0 < ⟪w, w⟫ := real_inner_self_pos.2 hw0
  have horth : ∀ ξ, ⟪w, ξ⟫ = 0 → 0 ≤ ⟪ξ, v⟫ := by
    intro ξ hξ
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ ⟪ξ - t • w, v⟫ := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      refine hdir _ ?_
      rw [hwξ, inner_sub_right, real_inner_smul_right, hξ, zero_sub, neg_lt_zero]
      exact mul_pos ht hww
    have h2 : Tendsto (fun t : ℝ ↦ ⟪ξ - t • w, v⟫) (𝓝[>] 0) (𝓝 ⟪ξ, v⟫) := by
      have : Continuous fun t : ℝ ↦ ⟪ξ - t • w, v⟫ :=
        (continuous_const.sub (continuous_id.smul continuous_const)).inner continuous_const
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto h2 h1
  set a : ℝ := ⟪w, v⟫ / ⟪w, w⟫ with ha
  have hva : v = a • w := by
    set u := v - a • w with hu
    have hwu : ⟪w, u⟫ = 0 := by
      rw [hu, inner_sub_right, real_inner_smul_right, ha, div_mul_cancel₀ _ hww.ne', sub_self]
    have h1 := horth u hwu
    have h2 := horth (-u) (by rw [inner_neg_right, hwu, neg_zero])
    rw [inner_neg_left] at h2
    have h3 : ⟪u, v⟫ = 0 := le_antisymm (by linarith) h1
    have h4 : ⟪u, u⟫ = 0 := by
      nth_rw 2 [hu]
      rw [inner_sub_right, real_inner_smul_right, h3, real_inner_comm, hwu, mul_zero, sub_zero]
    exact sub_eq_zero.1 (inner_self_eq_zero.1 h4)
  have ha0 : a < 0 := by
    have h1 := hdir (-w) (by rw [hwξ, inner_neg_right, neg_lt_zero]; exact hww)
    rw [inner_neg_left, hva, real_inner_smul_right] at h1
    have h2 : a ≤ 0 := nonpos_of_mul_nonpos_left (by linarith) hww
    refine lt_of_le_of_ne h2 fun h3 ↦ hv ?_
    rw [hva, h3, zero_smul]
  refine hasHalfSpaceBlowup_of_defining hd h0 (c := -a⁻¹) (neg_pos.2 (inv_lt_zero.2 ha0))
    (fun ξ ↦ ?_) hcont hiff
  rw [hwξ, neg_neg, real_inner_comm v ξ]
  conv_rhs => rw [hva]
  rw [real_inner_smul_left, inv_mul_cancel_left₀ ha0.ne]

theorem isC1Domain_closedBall (x : E n) {r : ℝ} (hr : 0 < r) :
    IsC1Domain (Metric.closedBall x r) := by
  refine ⟨isCompact_closedBall _ _, ⟨x, Metric.mem_closedBall_self hr.le⟩, fun y hy ↦ ?_⟩
  rw [frontier_closedBall x hr.ne', mem_sphere_iff_norm] at hy
  refine ⟨fun z ↦ ‖z - x‖ ^ 2 - r ^ 2, ?_, ?_, Eventually.of_forall fun z ↦ ?_⟩
  · exact (((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const).contDiffAt
  · have h1 : HasFDerivAt (fun z : E n ↦ ‖z - x‖ ^ 2 - r ^ 2)
        (2 • (innerSL ℝ (y - x)).comp (ContinuousLinearMap.id ℝ (E n))) y :=
      (((hasFDerivAt_id y).sub_const x).norm_sq).sub_const _
    rw [h1.fderiv]
    intro hc
    have h2 := DFunLike.congr_fun hc (y - x)
    simp only [ContinuousLinearMap.comp_id, smul_apply, innerSL_apply_apply, zero_apply,
      real_inner_self_eq_norm_sq, hy, nsmul_eq_mul, Nat.cast_ofNat] at h2
    have : 0 < 2 * r ^ 2 := by positivity
    linarith
  · rw [mem_closedBall_iff_norm, sub_nonpos, pow_le_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero]

/-- Fefferman's theorem for `C¹` domains; the ball is a particular case. -/
theorem IsC1Domain.not_isMultiplier (hK : IsC1Domain K) (hn : 2 ≤ n) (hp : 1 < p) (hp' : p ≠ ∞)
    (hp2 : p ≠ 2) : ¬ IsMultiplier p (chi K) := by
  intro h
  set i : Fin n := ⟨0, by omega⟩
  set j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  refine not_isRestrictedMultiplier hp hp' hp2 isOpen_univ hij (fun s _ ↦ ?_)
    (h.isRestrictedMultiplier univ)
  have hv : (EuclideanSpace.single i 1 + s • EuclideanSpace.single j 1 : E n) ≠ 0 := by
    intro hc
    have := congrArg (fun y : E n ↦ y i) hc
    simp [hij] at this
  obtain ⟨x, -, hx⟩ := hK.exists_hasHalfSpaceBlowup hv
  exact ⟨x, mem_univ x, hx⟩

end StableSampling
