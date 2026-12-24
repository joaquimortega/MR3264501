/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.Basic
public import StableSampling.VectorValued
public import TauCeti.Analysis.Fourier.ChangeOfVariables
public import TauCeti.Analysis.Fourier.Continuous
public import TauCeti.Analysis.Fourier.LpSpace
public import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Meyer's lemma

The half-space multipliers are bounded in the vector-valued sense if `χ_K` is a multiplier and the
dilations of `K` converge to the half-spaces.
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

variable {n : ℕ} {p : ℝ≥0∞} {K U : Set (E n)}

/-- The open half-space `{ξ | 0 < ⟪ξ, v⟫}`. -/
def halfSpace (v : E n) : Set (E n) := {ξ | 0 < ⟪ξ, v⟫}

/-- Open half-spaces are measurable. -/
theorem measurableSet_halfSpace (v : E n) : MeasurableSet (halfSpace v) :=
  (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet

/-! ### Dilations -/

/-- The inverse Fourier transform of a dilated and translated function. -/
theorem fourierInv_comp_smul_sub (f : E n → ℂ) {r : ℝ} (hr : 0 < r) (x y : E n) :
    𝓕⁻ (fun ζ ↦ f (r • (ζ - x))) y =
      ((r ^ n)⁻¹ : ℝ) • ((Real.fourierChar ⟪x, y⟫ : ℂ) * 𝓕⁻ f (r⁻¹ • y)) := by
  rw [TauCeti.fourierInv_comp_sub_const (fun u ↦ f (r • u)), TauCeti.fourierInv_comp_smul,
    finrank_euclideanSpace_fin, abs_of_pos (pow_pos hr n), Circle.smul_def, smul_eq_mul,
    mul_smul_comm]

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
private theorem eventually_dilate {x v : E n} (hx : x ∈ U) (hU : IsOpen U)
    (hv : HasHalfSpaceBlowup K x v)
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

/-- Where `G` avoids the hyperplane `vᗮ` and its dilation is on the matching side of `∂K`,
cutting the dilate of `G` to `K` is the same as cutting `G` to the half-space. -/
private theorem indicator_dilate_eq {x v : E n} {r : ℝ} (hr : r ≠ 0) {G D : E n → ℂ}
    (hD : ∀ ζ, D ζ = G (r • (ζ - x)))
    (hside : ∀ ξ ∈ tsupport G, (0 < ⟪ξ, v⟫ → x + r⁻¹ • ξ ∈ interior K) ∧
      (¬ 0 < ⟪ξ, v⟫ → x + r⁻¹ • ξ ∉ closure K)) :
    K.indicator D = fun ζ ↦ (halfSpace v).indicator G (r • (ζ - x)) := by
  funext ζ
  by_cases h0 : G (r • (ζ - x)) = 0
  · have a : K.indicator D ζ = 0 := indicator_apply_eq_zero.2 fun _ ↦ by rw [hD]; exact h0
    have b : (halfSpace v).indicator G (r • (ζ - x)) = 0 := indicator_apply_eq_zero.2 fun _ ↦ h0
    rw [a, b]
  have hζ : x + r⁻¹ • r • (ζ - x) = ζ := by
    rw [inv_smul_smul₀ hr, add_sub_cancel]
  obtain ⟨h1, h2⟩ := hside _ (subset_tsupport G h0)
  rw [hζ] at h1 h2
  by_cases hs : 0 < ⟪r • (ζ - x), v⟫
  · have hK : ζ ∈ K := interior_subset (h1 hs)
    have hH : r • (ζ - x) ∈ halfSpace v := hs
    rw [indicator_of_mem hK, indicator_of_mem hH, hD]
  · have hK : ζ ∉ K := fun hc ↦ h2 hs (subset_closure hc)
    have hH : r • (ζ - x) ∉ halfSpace v := hs
    rw [indicator_of_notMem hK, indicator_of_notMem hH]

/-- A linear combination of the dilated test functions is a test function in `U` that vanishes
near `∂K`. -/
private theorem testFunction_sum_dilate {ι : Type*} [Fintype ι] {x v : ι → E n} {r : ℝ}
    (hr : r ≠ 0) {G D : ι → 𝓢(E n, ℂ)} (hG : ∀ i, HasCompactSupport (G i))
    (hD : ∀ i ζ, D i ζ = G i (r • (ζ - x i)))
    (hr' : ∀ i, ∀ ξ ∈ tsupport (G i), x i + r⁻¹ • ξ ∈ U ∧
      (0 < ⟪ξ, v i⟫ → x i + r⁻¹ • ξ ∈ interior K) ∧
      (¬ 0 < ⟪ξ, v i⟫ → x i + r⁻¹ • ξ ∉ closure K)) (w : ι → ℂ) :
    HasCompactSupport (∑ i, w i • D i : 𝓢(E n, ℂ)) ∧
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
    simp only [inv_smul_smul₀ hr, add_sub_cancel]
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

/-- The inverse Fourier transform of a finite linear combination of integrable functions. -/
private theorem fourierInv_sum_mul {ι : Type*} [Fintype ι] (w : ι → ℂ) {f : ι → E n → ℂ}
    (hf : ∀ i, Integrable (f i)) (y : E n) :
    𝓕⁻ (fun ζ ↦ ∑ i, w i * f i ζ) y = ∑ i, w i * 𝓕⁻ (f i) y := by
  simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul, Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp only []; ring)
  · intro i _
    have := (Real.fourierIntegral_convergent_iff (μ := volume) (-y)).2 ((hf i).const_mul (w i))
    simpa only [Circle.smul_def, smul_eq_mul, inner_neg_right, neg_neg] using this

/-- The vector-valued inequality for the dilated test functions: the restricted multiplier
inequality for all their linear combinations gives the one for square functions. -/
private theorem eLpNorm_sqrt_sum_indicator_le {ι : Type*} [Fintype ι] (hp : p ≠ 0) (hp' : p ≠ ∞)
    {C : ℝ≥0} (hC : ∀ F : 𝓢(E n, ℂ), HasCompactSupport F → tsupport F ⊆ U →
      Disjoint (tsupport F) (frontier K) →
        eLpNorm (𝓕⁻ (K.indicator F)) p volume ≤ C * eLpNorm (𝓕⁻ (F : E n → ℂ)) p volume)
    {D : ι → 𝓢(E n, ℂ)} (hKD : ∀ i, Integrable (K.indicator (D i)))
    (hF : ∀ w : ι → ℂ, HasCompactSupport (∑ i, w i • D i : 𝓢(E n, ℂ)) ∧
      tsupport (∑ i, w i • D i : 𝓢(E n, ℂ)) ⊆ U ∧
      Disjoint (tsupport (∑ i, w i • D i : 𝓢(E n, ℂ))) (frontier K)) :
    eLpNorm (fun y ↦ √(∑ i, ‖𝓕⁻ (K.indicator (D i)) y‖ ^ 2)) p volume ≤
      C * eLpNorm (fun y ↦ √(∑ i, ‖𝓕⁻ (D i : E n → ℂ) y‖ ^ 2)) p volume := by
  have hDint : ∀ i, Integrable (D i : E n → ℂ) := fun i ↦ (D i).integrable
  refine eLpNorm_sqrt_sum_sq_le hp hp'
    (fun i ↦ (hDint i).continuous_fourierInv.aestronglyMeasurable)
    (fun i ↦ (hKD i).continuous_fourierInv.aestronglyMeasurable) fun w ↦ ?_
  have := hC _ (hF w).1 (hF w).2.1 (hF w).2.2
  have e1 : ((∑ i, w i • D i : 𝓢(E n, ℂ)) : E n → ℂ) = fun ζ ↦ ∑ i, w i * D i ζ := by
    funext ζ
    simp [sum_apply, smul_apply]
  have e2 : K.indicator (∑ i, w i • D i : 𝓢(E n, ℂ)) =
      fun ζ ↦ ∑ i, w i * K.indicator (D i) ζ := by
    funext ζ
    by_cases hζ : ζ ∈ K <;> simp [e1, hζ]
  have e3 : 𝓕⁻ ((∑ i, w i • D i : 𝓢(E n, ℂ)) : E n → ℂ) =
      fun y ↦ ∑ i, w i * 𝓕⁻ (D i : E n → ℂ) y := by
    funext y
    rw [e1]
    exact fourierInv_sum_mul w hDint y
  have e4 : 𝓕⁻ (K.indicator (∑ i, w i • D i : 𝓢(E n, ℂ))) =
      fun y ↦ ∑ i, w i * 𝓕⁻ (K.indicator (D i)) y := by
    funext y
    rw [e2]
    exact fourierInv_sum_mul w hKD y
  rwa [e3, e4] at this

/-- Dilating by `r` and translating the frequency data multiplies the `L^p` norm of the square
function by a factor that depends only on `r`: the translations give unimodular factors. -/
private theorem eLpNorm_sqrt_sum_dilate {ι : Type*} [Fintype ι] (p : ℝ≥0∞) {r : ℝ} (hr : 0 < r)
    (x : ι → E n) (f : ι → E n → ℂ) :
    eLpNorm (fun y ↦ √(∑ i, ‖𝓕⁻ (fun ζ ↦ f i (r • (ζ - x i))) y‖ ^ 2)) p volume =
      ‖(r ^ n)⁻¹‖ₑ * ENNReal.ofReal (|r| ^ ((n : ℝ) / p.toReal)) *
        eLpNorm (fun y ↦ √(∑ i, ‖𝓕⁻ (f i) y‖ ^ 2)) p volume := by
  have h : (fun y ↦ √(∑ i, ‖𝓕⁻ (fun ζ ↦ f i (r • (ζ - x i))) y‖ ^ 2)) =
      (r ^ n)⁻¹ • fun y ↦ √(∑ i, ‖𝓕⁻ (f i) (r⁻¹ • y)‖ ^ 2) := by
    funext y
    have : ∀ i, ‖𝓕⁻ (fun ζ ↦ f i (r • (ζ - x i))) y‖ ^ 2 =
        ((r ^ n)⁻¹) ^ 2 * ‖𝓕⁻ (f i) (r⁻¹ • y)‖ ^ 2 := by
      intro i
      rw [fourierInv_comp_smul_sub _ hr, norm_smul, norm_mul, Circle.norm_coe, one_mul,
        mul_pow, Real.norm_of_nonneg (by positivity)]
    simp_rw [this]
    rw [← Finset.mul_sum, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
      Pi.smul_apply, smul_eq_mul]
  rw [h, eLpNorm_const_smul,
    Measure.eLpNorm_comp_inv_smul volume (fun y ↦ √(∑ i, ‖𝓕⁻ (f i) y‖ ^ 2)) hr.ne',
    finrank_euclideanSpace_fin, mul_assoc]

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
  have hDG : ∀ i, (D i : E n → ℂ) = fun ζ ↦ G i (r • (ζ - x i)) := fun i ↦ funext (hD i)
  have hKD : ∀ i, K.indicator (D i) =
      fun ζ ↦ (halfSpace (v i)).indicator (G i) (r • (ζ - x i)) := fun i ↦
    indicator_dilate_eq hr.ne' (hD i) fun ξ hξ ↦ (hr' i ξ hξ).2
  have hKDint : ∀ i, Integrable (K.indicator (D i)) := fun i ↦ by
    rw [hKD i]
    exact (((G i).integrable.indicator (measurableSet_halfSpace _)).comp_smul
      hr.ne').comp_sub_right (x i)
  have key := eLpNorm_sqrt_sum_indicator_le hp hp' hC hKDint
    (testFunction_sum_dilate hr.ne' hG hD hr')
  simp only [hKD] at key
  simp only [hDG] at key
  rw [eLpNorm_sqrt_sum_dilate p hr x (fun i ↦ (halfSpace (v i)).indicator (G i)),
    eLpNorm_sqrt_sum_dilate p hr x (fun i ↦ (G i : E n → ℂ)), mul_left_comm] at key
  refine (ENNReal.mul_le_mul_iff_right (mul_ne_zero ?_ ?_) (ENNReal.mul_ne_top eNorm_ne_top
    ENNReal.ofReal_ne_top)).1 key
  · simpa using (pow_pos hr n).ne'
  · exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (abs_pos.2 hr.ne') _)).ne'

end StableSampling
