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

/-! ### Square functions -/

section SquareFunction

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [Fintype ι]

/-- The square function `(∑ |f_k|²)^{1/2}` of a finite family of functions. -/
private def sqsum (f : ι → α → ℂ) (y : α) : ℝ := √(∑ k, ‖f k y‖ ^ 2)

/-- The square function of measurable functions is measurable. -/
private theorem aestronglyMeasurable_sqsum {f : ι → α → ℂ}
    (hf : ∀ k, AEStronglyMeasurable (f k) μ) : AEStronglyMeasurable (sqsum f) μ :=
  Real.continuous_sqrt.comp_aestronglyMeasurable <|
    Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
      (continuous_pow 2).comp_aestronglyMeasurable (hf k).norm

omit [MeasurableSpace α] in
/-- The square function is at most the sum of the moduli. -/
private theorem sqsum_le_sum (f : ι → α → ℂ) (y : α) : sqsum f y ≤ ∑ k, ‖f k y‖ :=
  (Real.sqrt_le_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).2 <|
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _

/-- The square function of functions in `L^r` has a finite `L^r` norm. -/
private theorem eLpNorm_sqsum_ne_top {r : ℝ≥0∞} {f : ι → α → ℂ} (hf : ∀ k, MemLp (f k) r μ) :
    eLpNorm (sqsum f) r μ ≠ ∞ := by
  have h : MemLp (fun y ↦ ∑ k, ‖f k y‖) r μ := memLp_finsetSum _ fun k _ ↦ (hf k).norm
  refine ((eLpNorm_mono_real (aestronglyMeasurable_sqsum fun k ↦ (hf k).aestronglyMeasurable)
    fun y ↦ ?_).trans_lt h.eLpNorm_lt_top).ne
  rw [sqsum, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact sqsum_le_sum f y

/-- Cauchy–Schwarz in the index and Hölder in the variable, for a sum of pairings. -/
private theorem enorm_sum_integral_mul_le {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    {u w : ι → α → ℂ} (hu : ∀ k, AEStronglyMeasurable (u k) μ)
    (hw : ∀ k, AEStronglyMeasurable (w k) μ) (hint : ∀ k, Integrable (fun y ↦ u k y * w k y) μ) :
    ‖∑ k, ∫ y, u k y * w k y ∂μ‖ₑ ≤ eLpNorm (sqsum u) p μ * eLpNorm (sqsum w) q μ := by
  have hum := aestronglyMeasurable_sqsum hu
  have hwm := aestronglyMeasurable_sqsum hw
  have h1 : ‖∑ k, ∫ y, u k y * w k y ∂μ‖ₑ ≤ ∫⁻ y, ‖sqsum u y‖ₑ * ‖sqsum w y‖ₑ ∂μ := by
    rw [← integral_finsetSum _ fun k _ ↦ hint k]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
    have h0 : ∀ f : ι → α → ℂ, 0 ≤ sqsum f y := fun f ↦ Real.sqrt_nonneg _
    rw [Real.eNorm_of_nonneg (h0 u), Real.eNorm_of_nonneg (h0 w),
      ← ENNReal.ofReal_mul (h0 u), ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((norm_sum_le _ _).trans ?_)
    simp_rw [norm_mul]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have h2 := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := 1) hum hwm
  rw [eLpNorm_one_eq_lintegral_eNorm (hum.smul hwm)] at h2
  refine h1.trans ?_
  simpa only [Pi.smul_apply', smul_eq_mul, eNorm_mul] using h2

/-- The triangle inequality for square functions, with a crude bound for the error. -/
private theorem eLpNorm_sqsum_le_add {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : ι → α → ℂ}
    (hf : ∀ k, AEStronglyMeasurable (f k) μ) (hg : ∀ k, AEStronglyMeasurable (g k) μ) :
    eLpNorm (sqsum g) p μ ≤ eLpNorm (sqsum f) p μ + ∑ k, eLpNorm (f k - g k) p μ := by
  have hd : ∀ k, AEStronglyMeasurable (f k - g k) μ := fun k ↦ (hf k).sub (hg k)
  set e : α → ℝ := fun y ↦ ∑ k, ‖(f k - g k) y‖
  have he : eLpNorm e p μ ≤ ∑ k, eLpNorm (f k - g k) p μ := by
    have : e = ∑ k, fun y ↦ ‖(f k - g k) y‖ := by
      funext y
      rw [Finset.sum_apply]
    rw [this]
    exact (eLpNorm_sum_le hp).trans_eq (Finset.sum_congr rfl fun k _ ↦ eLpNorm_norm _ (hd k))
  refine le_trans ?_ ((eLpNorm_add_le hp).trans (add_le_add le_rfl he))
  refine eLpNorm_mono_real (aestronglyMeasurable_sqsum hg) fun y ↦ ?_
  have hn : ∀ a : ι → ℝ, √(∑ k, a k ^ 2) = ‖WithLp.toLp 2 a‖ := fun a ↦ by
    simp [EuclideanSpace.norm_eq]
  set a : ι → ℝ := fun k ↦ ‖f k y‖
  set b : ι → ℝ := fun k ↦ ‖(f k - g k) y‖
  have h1 : sqsum g y ≤ √(∑ k, (a k + b k) ^ 2) := by
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ ?_)
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_add_norm_sub _ _) 2
  have h2 : √(∑ k, (a k + b k) ^ 2) ≤ sqsum f y + √(∑ k, b k ^ 2) := by
    rw [sqsum, hn a, hn b, hn fun k ↦ a k + b k]
    exact norm_add_le (WithLp.toLp 2 a) (WithLp.toLp 2 b)
  rw [sqsum, Real.norm_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply]
  exact h1.trans (h2.trans (add_le_add le_rfl (sqsum_le_sum (fun k ↦ f k - g k) y)))

end SquareFunction

/-! ### Meyer's lemma and duality -/

/-- The square function of the indicator functions of a family of sets. -/
private def sqfun {N : ℕ} (A : Fin N → Set (E n)) : E n → ℝ := sqsum fun k ↦ chi (A k)

/-- The duality between the inverse Fourier transform and an indicator function. -/
private theorem integral_fourierInv_mul_chi {Φ : E n → ℂ} (hΦ : Integrable Φ) {B : Set (E n)}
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

/-- Almost every frequency is off the hyperplane `vᗮ`. -/
private theorem ae_inner_ne_zero {v : E n} (hv : v ≠ 0) : ∀ᵐ ξ : E n, ⟪ξ, v⟫ ≠ 0 := by
  have h : (ℝ ∙ v)ᗮ ≠ ⊤ := by
    intro hc
    have : v ∈ (ℝ ∙ v)ᗮ := hc ▸ Submodule.mem_top
    exact hv (inner_self_eq_zero.1 (Submodule.mem_orthogonal_singleton_iff_inner_right.1 this))
  refine measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_submodule volume _ h) |>.mono
    fun ξ hξ h0 ↦ hξ ?_
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.2 h0

/-- The pairing of the half-space multiplier of `1_A` with `1_B` is the limit of the pairings for
test functions that approximate `𝓕 1_A`. -/
private theorem tendsto_integral_halfSpace {v : E n} (hv : v ≠ 0) {A B : Set (E n)}
    (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) {G : ℕ → 𝓢(E n, ℂ)} {D : ℝ}
    (hD : ∀ j ξ, ‖G j ξ‖ ≤ D * ‖𝓕 (chi A) ξ‖)
    (hG : ∀ ξ, ⟪ξ, v⟫ ≠ 0 → Tendsto (fun j ↦ G j ξ) atTop (𝓝 (𝓕 (chi A) ξ))) :
    Tendsto (fun j ↦ ∫ y, 𝓕⁻ ((halfSpace v).indicator (G j)) y * chi B y) atTop
      (𝓝 (∫ ξ in halfSpace v, 𝓕 (chi A) ξ * star (𝓕 (chi B) ξ))) := by
  have hAi : Integrable (chi A) := integrable_indicator_one hA hAb.measure_lt_top.ne
  have hBi : Integrable (chi B) := integrable_indicator_one hB hBb.measure_lt_top.ne
  have h1 : ∀ j, ∫ y, 𝓕⁻ ((halfSpace v).indicator (G j)) y * chi B y =
      ∫ ξ in halfSpace v, G j ξ * star (𝓕 (chi B) ξ) := by
    intro j
    rw [integral_fourierInv_mul_chi ((G j).integrable.indicator (measurableSet_halfSpace _)) hBi,
      ← integral_indicator (measurableSet_halfSpace _)]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    exact (indicator_mul_left (halfSpace v) (G j) (fun ξ ↦ star (𝓕 (chi B) ξ))).symm
  simp_rw [h1]
  have hF2 : MemLp (𝓕 (chi A)) 2 volume := hAi.memLp_fourier_two
    (memLp_indicator_const 2 hA.nullMeasurableSet 1 (Or.inr hAb.measure_lt_top.ne))
  have hF3 : MemLp (𝓕 (chi B)) 2 volume := hBi.memLp_fourier_two
    (memLp_indicator_const 2 hB.nullMeasurableSet 1 (Or.inr hBb.measure_lt_top.ne))
  refine tendsto_integral_of_dominated_convergence
    (fun ξ ↦ D * (‖𝓕 (chi A) ξ‖ * ‖𝓕 (chi B) ξ‖))
    (fun j ↦ ((G j).continuous.aestronglyMeasurable.mul hF3.star.aestronglyMeasurable).restrict)
    (((hF2.norm.integrable_mul hF3.norm).const_mul _).restrict)
    (fun j ↦ Eventually.of_forall fun ξ ↦ ?_) ?_
  · rw [norm_mul, norm_star, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hD j ξ) (norm_nonneg _)
  · filter_upwards [ae_restrict_of_ae (ae_inner_ne_zero hv)] with ξ hξ
    exact (hG ξ hξ).mul_const _

/-- The inequality that Meyer's lemma and duality give for the pairings of indicator functions. -/
private theorem enorm_sum_pairing_le {N : ℕ} (hp : 1 < p) (hp' : p ≠ ∞)
    [ENNReal.HolderConjugate p q] (hU : IsOpen U) {C : ℝ≥0}
    (hC : ∀ F : 𝓢(E n, ℂ), HasCompactSupport F → tsupport F ⊆ U →
      Disjoint (tsupport F) (frontier K) →
        eLpNorm (𝓕⁻ (K.indicator F)) p volume ≤ C * eLpNorm (𝓕⁻ (F : E n → ℂ)) p volume)
    {x v : Fin N → E n} (hx : ∀ k, x k ∈ U) (hv : ∀ k, HasHalfSpaceBlowup K (x k) (v k))
    (hv0 : ∀ k, v k ≠ 0) {A B : Fin N → Set (E n)} (hA : ∀ k, MeasurableSet (A k))
    (hAb : ∀ k, Bornology.IsBounded (A k)) (hB : ∀ k, MeasurableSet (B k))
    (hBb : ∀ k, Bornology.IsBounded (B k)) :
    ‖∑ k, ∫ ξ in halfSpace (v k), 𝓕 (chi (A k)) ξ * star (𝓕 (chi (B k)) ξ)‖ₑ ≤
      C * eLpNorm (sqfun A) p volume * eLpNorm (sqfun B) q volume := by
  have hAi : ∀ k, Integrable (chi (A k)) := fun k ↦
    integrable_indicator_one (hA k) (hAb k).measure_lt_top.ne
  have hBi : ∀ k, Integrable (chi (B k)) := fun k ↦
    integrable_indicator_one (hB k) (hBb k).measure_lt_top.ne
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
  have hum : ∀ j k, AEStronglyMeasurable (u j k) volume := fun j k ↦
    (hHi j k).continuous_fourierInv.aestronglyMeasurable
  have hGm : ∀ j k, AEStronglyMeasurable (𝓕⁻ (G k j : E n → ℂ)) volume := fun j k ↦
    (G k j).integrable.continuous_fourierInv.aestronglyMeasurable
  have hlim := tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun k _ ↦
    tendsto_integral_halfSpace (hv0 k) (hA k) (hAb k) (hB k) (hBb k) (hD k) (hGpt k)
  set err : ℕ → ℝ≥0∞ := fun j ↦ ∑ k, eLpNorm (chi (A k) - 𝓕⁻ (G k j : E n → ℂ)) p volume
  have herr : Tendsto err atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun k _ ↦ hGlim k
    simpa using this
  have hbound : ∀ j, ‖∑ k, ∫ y, u j k y * chi (B k) y‖ₑ ≤
      C * (eLpNorm (sqfun A) p volume + err j) * eLpNorm (sqfun B) q volume := by
    intro j
    have hint : ∀ k, Integrable fun y ↦ u j k y * chi (B k) y := by
      intro k
      refine (hBi k).bdd_mul (c := ∫ ξ, ‖(halfSpace (v k)).indicator (G k j) ξ‖) (hum j k)
        (Eventually.of_forall fun y ↦ ?_)
      exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
    refine (enorm_sum_integral_mul_le (p := p) (q := q) (hum j)
      (fun k ↦ (hBi k).aestronglyMeasurable) hint).trans (mul_le_mul' ?_ le_rfl)
    refine (eLpNorm_halfSpace_le (zero_lt_one.trans hp).ne' hp' hU hC hx hv (fun k ↦ G k j)
      (fun k ↦ hGc k j) (fun k ↦ hGs k j)).trans (mul_le_mul' le_rfl ?_)
    exact eLpNorm_sqsum_le_add hp.le (fun k ↦ (hAi k).aestronglyMeasurable) (hGm j)
  have hBt : eLpNorm (sqfun B) q volume ≠ ∞ := eLpNorm_sqsum_ne_top fun k ↦
    memLp_indicator_const q (hB k).nullMeasurableSet 1 (Or.inr (hBb k).measure_lt_top.ne)
  have h1 : Tendsto (fun j ↦ (C : ℝ≥0∞) * (eLpNorm (sqfun A) p volume + err j) *
      eLpNorm (sqfun B) q volume) atTop
      (𝓝 (C * eLpNorm (sqfun A) p volume * eLpNorm (sqfun B) q volume)) := by
    have h2 := (tendsto_const_nhds (x := eLpNorm (sqfun A) p volume)).add herr
    rw [add_zero] at h2
    exact ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.coe_ne_top))
      (Or.inr hBt)
  exact le_of_tendsto_of_tendsto' hlim.eNorm h1 hbound

/-! ### The square functions of the strips -/

/-- The square function of the indicator functions of measurable sets is measurable. -/
private theorem aestronglyMeasurable_sqfun {N : ℕ} {A : Fin N → Set (E n)}
    (hA : ∀ k, MeasurableSet (A k)) : AEStronglyMeasurable (sqfun A) volume :=
  aestronglyMeasurable_sqsum fun k ↦
    (measurable_const.indicator (hA k)).aestronglyMeasurable

/-- The square function of a family of sets vanishes outside their union. -/
private theorem sqfun_eq_zero {N : ℕ} {A : Fin N → Set (E n)} {y : E n} (hy : y ∉ ⋃ k, A k) :
    sqfun A y = 0 := by
  rw [sqfun, sqsum, Finset.sum_eq_zero, Real.sqrt_zero]
  intro k _
  have : y ∉ A k := fun h ↦ hy (mem_iUnion.2 ⟨k, h⟩)
  simp [chi, this]

/-- The square function of disjoint sets of total measure at most one. -/
private theorem eLpNorm_sqfun_disjoint_le {N : ℕ} {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ∞)
    {A : Fin N → Set (E n)} (hA : ∀ k, MeasurableSet (A k))
    (hd : Pairwise fun k l ↦ Disjoint (A k) (A l))
    (hv : volume (⋃ k, A k) ≤ 1) : eLpNorm (sqfun A) r volume ≤ 1 := by
  have hm : MeasurableSet (⋃ k, A k) := .iUnion hA
  refine (eLpNorm_mono_real (aestronglyMeasurable_sqfun hA)
    (g := (⋃ k, A k).indicator fun _ ↦ (1 : ℝ)) fun y ↦ ?_).trans ?_
  · rw [Real.norm_of_nonneg (show 0 ≤ sqfun A y from Real.sqrt_nonneg _)]
    by_cases hy : y ∈ ⋃ k, A k
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hy
      rw [indicator_of_mem hy, sqfun, sqsum, Finset.sum_eq_single k]
      · simp [chi, hk]
      · intro l _ hl
        have : y ∉ A l := fun h ↦ (hd hl).le_bot ⟨h, hk⟩
        simp [chi, this]
      · simp
    · rw [indicator_of_notMem hy, sqfun_eq_zero hy]
  · rw [eLpNorm_indicator_const hm.nullMeasurableSet hr hr', eNorm_one, one_mul]
    exact ENNReal.rpow_le_one hv (by positivity)

/-- The `L^2` norm of the square function of sets whose measures add up to one. -/
private theorem eLpNorm_sqfun_two {N : ℕ} {A : Fin N → Set (E n)} (hA : ∀ k, MeasurableSet (A k))
    (hs : ∑ k, volume (A k) = 1) : eLpNorm (sqfun A) 2 volume = 1 := by
  have h : ∀ y, ‖sqfun A y‖ₑ ^ (2 : ℝ≥0∞).toReal =
      ∑ k, (A k).indicator (fun _ ↦ (1 : ℝ≥0∞)) y := by
    intro y
    have h0 : 0 ≤ sqfun A y := Real.sqrt_nonneg _
    rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, Real.eNorm_of_nonneg h0,
      ← ENNReal.ofReal_pow h0, sqfun, sqsum,
      Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg _),
      ENNReal.ofReal_sum_of_nonneg fun k _ ↦ sq_nonneg _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hy : y ∈ A k <;> simp [chi, hy]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (aestronglyMeasurable_sqfun hA)]
  simp_rw [h]
  rw [lintegral_finsetSum _ fun k _ ↦ measurable_const.indicator (hA k)]
  simp_rw [lintegral_indicator_const (hA _), one_mul]
  rw [hs, ENNReal.one_rpow]

/-- The square function of sets whose union is small, in `L^r`, `r < 2`. -/
private theorem eLpNorm_sqfun_small_le {N : ℕ} {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr : r < 2)
    {A : Fin N → Set (E n)} (hA : ∀ k, MeasurableSet (A k)) (hs : ∑ k, volume (A k) = 1)
    {δ : ℝ≥0∞} (hv : volume (⋃ k, A k) ≤ δ) :
    eLpNorm (sqfun A) r volume ≤ δ ^ (1 / r.toReal - 1 / 2) := by
  have hsm := aestronglyMeasurable_sqfun hA
  have hm : MeasurableSet (⋃ k, A k) := .iUnion hA
  have hsupp : (⋃ k, A k).indicator (sqfun A) = sqfun A :=
    indicator_eq_self.2 fun y hy ↦ by_contra fun h ↦ hy (sqfun_eq_zero h)
  have hr2 : r.toReal < 2 := by
    simpa using (ENNReal.toReal_lt_toReal (hr.trans ENNReal.ofNat_lt_top).ne
      ENNReal.ofNat_ne_top).2 hr
  calc eLpNorm (sqfun A) r volume
      = eLpNorm (sqfun A) r (volume.restrict (⋃ k, A k)) := by
        conv_lhs => rw [← hsupp]
        exact eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet
    _ ≤ eLpNorm (sqfun A) 2 (volume.restrict (⋃ k, A k)) *
        (volume.restrict (⋃ k, A k)) univ ^ (1 / r.toReal - 1 / (2 : ℝ≥0∞).toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ hr.le hsm.restrict
    _ ≤ 1 * δ ^ (1 / r.toReal - 1 / 2) := by
        rw [ENNReal.toReal_ofNat, Measure.restrict_apply_univ]
        have h4 : 0 ≤ 1 / r.toReal - 1 / 2 := by
          have := ENNReal.toReal_pos hr0 (hr.trans ENNReal.ofNat_lt_top).ne
          rw [sub_nonneg]
          exact one_div_le_one_div_of_le this hr2.le
        gcongr
        exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
          (eLpNorm_sqfun_two hA hs).le
    _ = _ := one_mul _

/-! ### The final argument -/

/-- The smaller of an exponent and its conjugate is less than two, unless the exponent is two. -/
private theorem conjExponent_lt_two (hp : 2 < p) : ENNReal.conjExponent p < 2 := by
  have h : 1 < p - 1 := by
    refine lt_tsub_iff_right.2 ?_
    rwa [one_add_one_eq_two]
  rw [ENNReal.conjExponent, ← one_add_one_eq_two]
  exact ENNReal.add_lt_add_left ENNReal.one_ne_top (ENNReal.inv_lt_one.2 h)

/-- The strips given by the Besicovitch–Kakeya construction: there are `N` of them of width `1/N`,
their parts over `[2, 3]` are disjoint and their parts over `[0, 1]` cover a small set. -/
private theorem exists_kakeya_strips {i j : Fin n} (hij : i ≠ j) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ s b : Fin N → ℝ, ∃ δ : ℝ, 0 < δ ∧ (N : ℝ) * δ = 1 ∧ (∀ k, s k ∈ Icc (0 : ℝ) 1) ∧
      (Pairwise fun k l ↦
        Disjoint (strip i j 2 (s k) (b k) δ) (strip i j 2 (s l) (b l) δ)) ∧
      volume (⋃ k, strip i j 0 (s k) (b k) δ) ≤ ENNReal.ofReal ε := by
  obtain ⟨N, hN, s, b, hs, hsmall, hdisj⟩ := exists_kakeya hε
  set δ : ℝ := 1 / N
  refine ⟨N, s, b, δ, by positivity, mul_one_div_cancel (by positivity), hs, ?_, ?_⟩
  · intro k l hkl
    refine disjoint_left.2 fun y hk hl ↦ hkl ?_
    refine hdisj (y i) ?_ (y j) k l hk.2.1 hl.2.1
    have := hk.1
    norm_num at this ⊢
    exact this
  · set T : Set (ℝ × ℝ) := {z | z.1 ∈ Icc (0 : ℝ) 1 ∧
      ∃ k, z.2 - (s k * z.1 + b k) ∈ Ico (0 : ℝ) δ}
    have hT : MeasurableSet T := by
      have : T = ⋃ k, {z : ℝ × ℝ | z.1 ∈ Icc (0 : ℝ) 1 ∧
          z.2 - (s k * z.1 + b k) ∈ Ico (0 : ℝ) δ} := by
        ext z
        simp only [T, mem_ofPred_eq, mem_iUnion, exists_and_left]
      rw [this]
      exact .iUnion fun k ↦ (measurable_fst measurableSet_Icc).inter
        ((measurable_snd.sub ((measurable_fst.const_mul _).add_const _)) measurableSet_Ico)
    have : (⋃ k, strip i j 0 (s k) (b k) δ) =
        {x : E n | (x i, x j) ∈ T ∧ ∀ l, l ≠ i → l ≠ j → x l ∈ Icc (0 : ℝ) 1} := by
      ext y
      simp only [strip, T, mem_iUnion, mem_ofPred_eq, zero_add]
      exact ⟨fun ⟨k, h1, h2, h3⟩ ↦ ⟨⟨h1, k, h2⟩, h3⟩,
        fun ⟨⟨h1, k, h2⟩, h3⟩ ↦ ⟨k, h1, h2, h3⟩⟩
    rw [this, volume_planar_prod_cube hij hT]
    exact hsmall

/-- The constant of the pairing along a strip is bounded by the constant of the multiplier times a
power of the measure of the Besicovitch–Kakeya set. -/
private theorem enorm_le_mul_rpow (hp : 1 < p) (hp' : p ≠ ∞) [ENNReal.HolderConjugate p q]
    {r : ℝ≥0∞} (hr : r = if p < 2 then p else q) (hr0 : r ≠ 0) (hr2 : r < 2) (hU : IsOpen U)
    {i j : Fin n} (hij : i ≠ j)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∃ x ∈ U,
      HasHalfSpaceBlowup K x (EuclideanSpace.single i 1 + s • EuclideanSpace.single j 1))
    {C : ℝ≥0}
    (hC : ∀ F : 𝓢(E n, ℂ), HasCompactSupport F → tsupport F ⊆ U →
      Disjoint (tsupport F) (frontier K) →
        eLpNorm (𝓕⁻ (K.indicator F)) p volume ≤ C * eLpNorm (𝓕⁻ (F : E n → ℂ)) p volume)
    {c : ℂ} (hc : ∀ s b δ : ℝ, 0 < δ →
      ∫ ξ in halfSpace (EuclideanSpace.single i 1 + s • EuclideanSpace.single j 1 : E n),
        𝓕 (chi (strip i j 2 s b δ)) ξ * star (𝓕 (chi (strip i j 0 s b δ)) ξ) = c * δ)
    {ε : ℝ} (hε : 0 < ε) :
    ‖c‖ₑ ≤ C * ENNReal.ofReal ε ^ (1 / r.toReal - 1 / 2) := by
  obtain ⟨N, s, b, δ, hδ0, hNδ, hs, hPd, hEv⟩ := exists_kakeya_strips hij hε
  set v : Fin N → E n := fun k ↦ EuclideanSpace.single i 1 + s k • EuclideanSpace.single j 1
  have hv0 : ∀ k, v k ≠ 0 := by
    intro k hk
    have := congrArg (fun y : E n ↦ y i) hk
    simp [v, hij] at this
  choose x hx hv using fun k ↦ h (s k) (hs k)
  set S : ℝ → Fin N → Set (E n) := fun a k ↦ strip i j a (s k) (b k) δ
  have hSm : ∀ a k, MeasurableSet (S a k) := fun a k ↦ measurableSet_strip _ _ _ _ _ _
  have hSb : ∀ a k, Bornology.IsBounded (S a k) := fun a k ↦ isBounded_strip _ _ _ _ _ _
  have hsum : ∀ a, ∑ k, volume (S a k) = 1 := by
    intro a
    simp_rw [S, volume_strip hij]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hNδ, ENNReal.ofReal_one]
  have hPv : volume (⋃ k, S 2 k) ≤ 1 := (measure_iUnion_fintype_le _ _).trans (hsum 2).le
  have hval : ∑ k, ∫ ξ in halfSpace (v k),
      𝓕 (chi (S 2 k)) ξ * star (𝓕 (chi (S 0 k)) ξ) = c := by
    have : ∀ k, ∫ ξ in halfSpace (v k),
        𝓕 (chi (S 2 k)) ξ * star (𝓕 (chi (S 0 k)) ξ) = c * δ := fun k ↦
      hc (s k) (b k) δ hδ0
    simp_rw [this]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, hNδ, Complex.ofReal_one, mul_one]
  have hsmallr : eLpNorm (sqfun (S 0)) r volume ≤ ENNReal.ofReal ε ^ (1 / r.toReal - 1 / 2) :=
    eLpNorm_sqfun_small_le hr0 hr2 (hSm 0) (hsum 0) hEv
  have hq0 : q ≠ 0 := ENNReal.HolderConjugate.ne_zero q p
  have hqt : q ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp.ne'
  by_cases h2 : p < 2
  · have hrp : r = p := by rw [hr, ite_eq_left h2]
    have hval' : ∑ k, ∫ ξ in halfSpace (v k),
        𝓕 (chi (S 0 k)) ξ * star (𝓕 (chi (S 2 k)) ξ) = star c := by
      rw [← hval, star_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.star_def, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      simp only [map_mul, Complex.conj_conj, mul_comm]
    have h3 := enorm_sum_pairing_le (q := q) hp hp' hU hC hx hv hv0 (hSm 0) (hSb 0) (hSm 2)
      (hSb 2)
    rw [hval', Complex.star_def, RCLike.eNorm_conj] at h3
    rw [hrp] at hsmallr ⊢
    refine h3.trans ?_
    refine le_trans (mul_le_mul' (mul_le_mul' le_rfl hsmallr)
      (eLpNorm_sqfun_disjoint_le hq0 hqt (hSm 2) hPd hPv)) (by rw [mul_one])
  · have hrq : r = q := by rw [hr, ite_eq_right h2]
    have h3 := enorm_sum_pairing_le (q := q) hp hp' hU hC hx hv hv0 (hSm 2) (hSb 2) (hSm 0)
      (hSb 0)
    rw [hval] at h3
    rw [hrq] at hsmallr ⊢
    refine h3.trans ?_
    refine le_trans (mul_le_mul' (mul_le_mul' le_rfl (eLpNorm_sqfun_disjoint_le
      (zero_lt_one.trans hp).ne' hp' (hSm 2) hPd hPv)) hsmallr) (by rw [mul_one])

/-- **Fefferman's theorem**. -/
theorem not_isRestrictedMultiplier (hp : 1 < p) (hp' : p ≠ ∞) (hp2 : p ≠ 2) (hU : IsOpen U)
    {i j : Fin n} (hij : i ≠ j)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∃ x ∈ U,
      HasHalfSpaceBlowup K x (EuclideanSpace.single i 1 + s • EuclideanSpace.single j 1)) :
    ¬ IsRestrictedMultiplier p K U := by
  rintro ⟨C, hC⟩
  obtain ⟨c, hc0, hc⟩ := exists_pairing_strip
  set q := ENNReal.conjExponent p
  have hpq : ENNReal.HolderConjugate p q := ENNReal.HolderConjugate.conjExponent hp.le
  -- the exponent that is smaller than two
  set r : ℝ≥0∞ := if p < 2 then p else q with hr
  have hr2 : r < 2 := by
    rw [hr]
    split_ifs with h2
    · exact h2
    exact conjExponent_lt_two (lt_of_le_of_ne (not_lt.1 h2) hp2.symm)
  have hr0 : r ≠ 0 := by
    rw [hr]
    split_ifs
    exacts [(zero_lt_one.trans hp).ne', ENNReal.HolderConjugate.ne_zero q p]
  set θ : ℝ := 1 / r.toReal - 1 / 2 with hθ
  have hθ0 : 0 < θ := by
    have h1 := ENNReal.toReal_pos hr0 (hr2.trans ENNReal.ofNat_lt_top).ne
    have h2 : r.toReal < 2 := by
      simpa using (ENNReal.toReal_lt_toReal (hr2.trans ENNReal.ofNat_lt_top).ne
        ENNReal.ofNat_ne_top).2 hr2
    rw [hθ, sub_pos]
    exact one_div_lt_one_div_of_lt h1 h2
  have key : ∀ ε : ℝ, 0 < ε → ‖c‖ₑ ≤ C * ENNReal.ofReal ε ^ θ := fun ε hε ↦
    enorm_le_mul_rpow (q := q) hp hp' hr hr0 hr2 hU hij h hC (hc n i j hij) hε
  have hlim : Tendsto (fun k : ℕ ↦ (C : ℝ≥0∞) * ENNReal.ofReal (1 / ((k : ℝ) + 1)) ^ θ)
      atTop (𝓝 0) := by
    have h1 := (ENNReal.tendsto_ofReal
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).ennrpow_const θ
    rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hθ0] at h1
    have h2 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) h1 (Or.inr ENNReal.coe_ne_top)
    rwa [mul_zero] at h2
  have h0 : ‖c‖ₑ ≤ 0 := ge_of_tendsto' hlim fun k ↦ key _ (by positivity)
  exact hc0 (eNorm_eq_zero.1 (nonpos_iff_eq_zero.1 h0))

/-- A Fourier multiplier of `L^p` satisfies the restricted inequality on every open set. -/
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
  constructor
  · intro hpos
    obtain ⟨δ, hδ, hδ'⟩ := hC.exists_forall_le' hic.continuousOn hpos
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
    obtain ⟨δ, hδ, hδ'⟩ := hC.exists_forall_le' (f := fun ξ ↦ -⟪ξ, v⟫) hic.neg.continuousOn
      (a := 0) fun ξ hξ ↦ neg_pos.2 (hneg ξ hξ)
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

/-- If `⟪·, v⟫` is nonnegative wherever `⟪w, ·⟫` is negative, then `v` is a negative multiple
of `w`. -/
private theorem exists_neg_smul_of_inner_neg {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {v w : F} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : ∀ ξ, ⟪w, ξ⟫ < 0 → 0 ≤ ⟪ξ, v⟫) : ∃ a < (0 : ℝ), v = a • w := by
  have hww : 0 < ⟪w, w⟫ := real_inner_self_pos.2 hw
  have horth : ∀ ξ, ⟪w, ξ⟫ = 0 → 0 ≤ ⟪ξ, v⟫ := by
    intro ξ hξ
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ ⟪ξ - t • w, v⟫ := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      refine h _ ?_
      rw [inner_sub_right, real_inner_smul_right, hξ, zero_sub, neg_lt_zero]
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
  have h1 := h (-w) (by rw [inner_neg_right, neg_lt_zero]; exact hww)
  rw [inner_neg_left, hva, real_inner_smul_right] at h1
  have h2 : a ≤ 0 := nonpos_of_mul_nonpos_left (by linarith) hww
  refine ⟨a, lt_of_le_of_ne h2 fun h3 ↦ hv ?_, hva⟩
  rw [hva, h3, zero_smul]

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
  obtain ⟨a, ha0, hva⟩ := exists_neg_smul_of_inner_neg hv hw0 fun ξ hξ ↦
    hdir ξ (by rwa [hwξ])
  refine hasHalfSpaceBlowup_of_defining hd h0 (c := -a⁻¹) (neg_pos.2 (inv_lt_zero.2 ha0))
    (fun ξ ↦ ?_) hcont hiff
  rw [hwξ, neg_neg, real_inner_comm v ξ]
  conv_rhs => rw [hva]
  rw [real_inner_smul_left, inv_mul_cancel_left₀ ha0.ne]

/-- Closed balls are `C¹` domains. -/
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
