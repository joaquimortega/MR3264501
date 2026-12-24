/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.MainTheorem
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Rectangle
public import TauCeti.Analysis.Fourier.L1Inversion

/-!
# The cube, the theorem of Shannon and the ball

The indicator function of a cube is a multiplier (M. Riesz). So Theorem 3.1 gives the theorem of the
introduction and the remark on the disc after Lemma 2.5.
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

variable {n : ℕ} {p : ℝ≥0∞}

/-- The cube `[-1/2, 1/2]ⁿ`. -/
def cube (n : ℕ) : Set (E n) := {x | ∀ i, |x i| ≤ 1 / 2}

/-- Hyperplanes orthogonal to the coordinate axes are null sets. -/
private theorem ae_apply_ne (i : Fin n) (c : ℝ) : ∀ᵐ x : E n, x i ≠ c :=
  (PiLp.volume_preserving_ofLp (Fin n)).quasiMeasurePreserving.ae
    (Measure.ae_eval_ne (μ := fun _ : Fin n ↦ (volume : Measure ℝ)) i c)

/-- The cube is closed. -/
private theorem isClosed_cube : IsClosed (cube n) := by
  simp only [cube, ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_le (PiLp.continuous_apply 2 _ i).abs continuous_const

/-- The cube of side `1` in `ℝⁿ` lies in the closed ball of radius `√n`. -/
private theorem cube_subset_closedBall : cube n ⊆ Metric.closedBall 0 (Real.sqrt n) := by
  intro x hx
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  have : ∀ i, ‖x i‖ ^ 2 ≤ 1 := fun i ↦ by
    have h1 : ‖x i‖ ≤ 1 := (hx i).trans (by norm_num)
    exact pow_le_one₀ (norm_nonneg _) h1
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ this i

/-- The cube is compact. -/
private theorem isCompact_cube : IsCompact (cube n) :=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_cube cube_subset_closedBall

/-- The cube is convex. -/
private theorem convex_cube : Convex ℝ (cube n) := by
  intro x hx y hy a b ha hb hab i
  have h1 := abs_le.1 (hx i)
  have h2 := abs_le.1 (hy i)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have := convex_Icc (-(1 / 2) : ℝ) (1 / 2) h1 h2 ha hb hab
  exact abs_le.2 this

/-- The interior of the closed cube is the open cube. -/
private theorem interior_cube : interior (cube n) = {x | ∀ i, |x i| < 1 / 2} := by
  refine Subset.antisymm (fun x hx i ↦ ?_) (interior_maximal (fun x hx i ↦ (hx i).le) ?_)
  · refine lt_of_le_of_ne (interior_subset hx i) fun h ↦ ?_
    set v : E n := EuclideanSpace.single i (x i) with hv
    have hc : Continuous fun t : ℝ ↦ x + t • v := by fun_prop
    have hev : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ cube n := by
      refine hc.continuousAt.preimage_mem_nhds ?_
      simpa using mem_interior_iff_mem_nhds.1 hx
    obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have h1 := ht i
    have h2 : (x + t • v) i = (1 + t) * x i := by
      simp [hv]
      ring
    rw [h2, abs_mul, h, abs_of_pos (by have := mem_Ioi.1 ht0; linarith : (0 : ℝ) < 1 + t)] at h1
    have := mem_Ioi.1 ht0
    linarith
  · simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt (PiLp.continuous_apply 2 _ i).abs continuous_const

/-- A corner of a box is an epigraph in the diagonal direction. For signs `σᵢ` on a nonempty set
`I` of coordinates, the region `σᵢ xᵢ ≤ 1/2`, `i ∈ I`, lies above the graph of
`A y = max_{i ∈ I} √|I| (σᵢ yᵢ - 1/2)` over the hyperplane orthogonal to
`ν = -|I|^{-1/2} ∑_{i ∈ I} σᵢ eᵢ`, and the graph is the part of the region where one of the
inequalities is an equality. -/
private theorem exists_epigraph_corner {I : Finset (Fin n)} (hIne : I.Nonempty) {σ : Fin n → ℝ}
    (hσsq : ∀ i ∈ I, σ i ^ 2 = 1) :
    ∃ ν : E n, ‖ν‖ = 1 ∧ ∃ A : (ℝ ∙ ν)ᗮ → ℝ, Continuous A ∧
      (∀ x : E n, A ((ℝ ∙ ν)ᗮ.orthogonalProjectionOnto x) ≤ ⟪ν, x⟫ ↔
        ∀ i ∈ I, σ i * x i ≤ 1 / 2) ∧
      ∀ x : E n, A ((ℝ ∙ ν)ᗮ.orthogonalProjectionOnto x) = ⟪ν, x⟫ ↔
        (∀ i ∈ I, σ i * x i ≤ 1 / 2) ∧ ∃ i ∈ I, 1 / 2 ≤ σ i * x i := by
  set r : ℝ := Real.sqrt I.card
  have hr0 : 0 < r := Real.sqrt_pos.2 (by exact_mod_cast hIne.card_pos)
  have hr2 : r ^ 2 = I.card := Real.sq_sqrt (Nat.cast_nonneg _)
  set ν : E n := WithLp.toLp 2 fun i ↦ if i ∈ I then -(σ i / r) else 0 with hν
  have hνi : ∀ i ∈ I, ν i = -(σ i / r) := fun i hi ↦ by simp [hν, hi]
  have hνn : ‖ν‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    have : ∀ i, ‖ν i‖ ^ 2 = if i ∈ I then (r ^ 2)⁻¹ else 0 := by
      intro i
      by_cases hi : i ∈ I
      · rw [hνi i hi, ite_eq_left hi, Real.norm_eq_abs, sq_abs, neg_sq, div_pow, hσsq i hi,
          one_div]
      · simp [hν, hi]
    simp only [this, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [← hr2, mul_inv_cancel₀ (pow_ne_zero _ hr0.ne')]
  set A : (ℝ ∙ ν)ᗮ → ℝ := fun y ↦ I.sup' hIne fun i ↦ r * (σ i * (y : E n) i - 1 / 2) with hA
  have hAc : Continuous A :=
    Continuous.finset_sup'_apply hIne fun i _ ↦
      continuous_const.mul ((continuous_const.mul
        ((PiLp.continuous_apply 2 _ i).comp continuous_subtypeVal)).sub continuous_const)
  have hkey : ∀ x : E n, ∀ i ∈ I,
      r * (σ i * ((ℝ ∙ ν)ᗮ.orthogonalProjectionOnto x : E n) i - 1 / 2) =
        r * (σ i * x i - 1 / 2) + ⟪ν, x⟫ := by
    intro x i hi
    have hp : ((ℝ ∙ ν)ᗮ.orthogonalProjectionOnto x : E n) = x - ⟪ν, x⟫ • ν := by
      rw [← Submodule.starProjection_apply, Submodule.starProjection_orthogonal_val,
        Submodule.starProjection_unit_singleton ℝ hνn]
    rw [hp]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hνi i hi]
    have h1 := hσsq i hi
    have h2 := hr0.ne'
    field_simp
    linear_combination (2 * ⟪ν, x⟫) * h1
  have hle : ∀ x : E n, A ((ℝ ∙ ν)ᗮ.orthogonalProjectionOnto x) ≤ ⟪ν, x⟫ ↔
      ∀ i ∈ I, σ i * x i ≤ 1 / 2 := by
    intro x
    rw [hA, Finset.sup'_le_iff]
    refine forall₂_congr fun i hi ↦ ?_
    rw [hkey x i hi, add_le_iff_nonpos_left]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_nonpos_of_nonneg_of_nonpos hr0.le (by linarith)⟩
  refine ⟨ν, hνn, A, hAc, hle, fun x ↦ ?_⟩
  rw [le_antisymm_iff, hle]
  refine and_congr_right fun _ ↦ ?_
  rw [hA, Finset.le_sup'_iff]
  refine exists_congr fun i ↦ and_congr_right fun hi ↦ ?_
  rw [hkey x i hi, le_add_iff_nonneg_left, mul_nonneg_iff_of_pos_left hr0, sub_nonneg]

/-- The cube is a regular compact set in the sense of Definition 2.1. -/
theorem isRegularCompact_cube : IsRegularCompact (cube n) := by
  refine ⟨isCompact_cube, convex_cube.isConnected ⟨0, fun i ↦ by simp⟩, fun x₀ hx₀ ↦ ?_⟩
  rw [isClosed_cube.frontier_eq, interior_cube] at hx₀
  obtain ⟨hx₀K, hx₀i⟩ := hx₀
  set I : Finset (Fin n) := {i | |x₀ i| = 1 / 2} with hI
  have hmemI : ∀ i, i ∈ I ↔ |x₀ i| = 1 / 2 := fun i ↦ by simp [hI]
  have hIne : I.Nonempty := by
    simp only [mem_ofPred_eq, not_forall, not_lt] at hx₀i
    obtain ⟨i, hi⟩ := hx₀i
    exact ⟨i, (hmemI i).2 (le_antisymm (hx₀K i) hi)⟩
  set σ : Fin n → ℝ := fun i ↦ 2 * x₀ i with hσ
  have hσsq : ∀ i ∈ I, σ i ^ 2 = 1 := by
    intro i hi
    have := sq_abs (x₀ i)
    rw [(hmemI i).1 hi] at this
    simp only [hσ]
    linear_combination (-4 : ℝ) * this
  obtain ⟨ν, hνn, A, hAc, hle, heq⟩ := exists_epigraph_corner hIne hσsq
  set V : Set (E n) := {x | (∀ i ∉ I, |x i| < 1 / 2) ∧ ∀ i ∈ I, 0 < σ i * x i} with hV
  have hVo : IsOpen V := by
    simp only [hV, ofPred_and, ofPred_forall]
    refine IsOpen.inter (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun _ ↦ ?_)
      (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun _ ↦ ?_)
    · exact isOpen_lt (PiLp.continuous_apply 2 _ i).abs continuous_const
    · exact isOpen_lt continuous_const (continuous_const.mul (PiLp.continuous_apply 2 _ i))
  have hx₀V : x₀ ∈ V := by
    refine ⟨fun i hi ↦ lt_of_le_of_ne (hx₀K i) fun h ↦ hi ((hmemI i).2 h), fun i hi ↦ ?_⟩
    have h1 := hσsq i hi
    have h2 : σ i * x₀ i = σ i ^ 2 / 2 := by
      simp only [hσ]
      ring
    rw [h2, h1]
    norm_num
  have habs : ∀ x ∈ V, ∀ i ∈ I, |x i| = σ i * x i := by
    intro x hx i hi
    have h1 : |σ i| = 1 := by
      rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, hσsq i hi, one_pow]
    rw [← abs_of_pos (hx.2 i hi), abs_mul, h1, one_mul]
  have hK : ∀ x ∈ V, x ∈ cube n ↔ ∀ i ∈ I, σ i * x i ≤ 1 / 2 := by
    intro x hx
    refine ⟨fun h i hi ↦ habs x hx i hi ▸ h i, fun h i ↦ ?_⟩
    by_cases hi : i ∈ I
    · exact (habs x hx i hi).le.trans (h i hi)
    · exact (hx.1 i hi).le
  refine ⟨V, hVo.mem_nhds hx₀V, ν, hνn, A, hAc, fun x hx ↦ (hK x hx).trans (hle x).symm,
    fun x hx ↦ ?_⟩
  rw [isClosed_cube.frontier_eq, interior_cube]
  rw [heq x, Set.mem_sdiff, hK x hx]
  refine and_congr_right fun _ ↦ ?_
  simp only [mem_ofPred_eq, not_forall, not_lt]
  constructor
  · rintro ⟨i, hi⟩
    have hiI : i ∈ I := by
      by_contra h
      exact absurd (hx.1 i h) (not_lt.2 hi)
    exact ⟨i, hiI, habs x hx i hiI ▸ hi⟩
  · rintro ⟨i, hiI, hi⟩
    exact ⟨i, (habs x hx i hiI).symm ▸ hi⟩

/-- The cube is a fundamental domain of the lattice `ℤⁿ`. -/
theorem isFundDomain_cube : IsFundDomain (cube n) := by
  refine ⟨.of_forall fun x ↦ ⟨fun i ↦ round (x i), fun i ↦ ?_⟩, fun k hk ↦ ?_⟩
  · simpa [latticePt] using abs_sub_round (x i)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
  refine measure_mono_null (t := {x : E n | x i = k i / 2}) ?_
    (by simpa [ae_iff] using ae_apply_ne (n := n) i (k i / 2))
  rintro x ⟨h1, h2⟩
  have h3 := abs_le.1 (h1 i)
  have h4 := abs_le.1 (h2 i)
  simp only [latticePt, PiLp.sub_apply] at h4
  have h5 : (k i : ℝ) ≤ 1 := by linarith
  have h6 : (-1 : ℝ) ≤ k i := by linarith
  have h7 : k i ≤ 1 := by exact_mod_cast h5
  have h8 : -1 ≤ k i := by exact_mod_cast h6
  have h9 : k i = 1 ∨ k i = -1 := by
    have h10 : k i ≠ 0 := hi
    lia
  change x i = k i / 2
  rcases h9 with h | h <;> rw [h] at h4 ⊢ <;> push_cast at h4 ⊢ <;> linarith

/-- The Hilbert transform is a bounded Fourier multiplier of `L^p`, `1 < p < ∞`. -/
private theorem exists_hilbert_bound (hp : 1 < p) (hp' : p ≠ ∞) :
    ∃ C : ℝ≥0, TauCeti.FourierMultiplierBound p
      (fun ξ : ℝ ↦ TauCeti.rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ ℂ) C := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨C, hC⟩ := TauCeti.exists_eLpNorm_rieszTransform_le (E := ℝ) (F := ℂ) hp hp'
  have hr : AEStronglyMeasurable (TauCeti.rieszSymbol (1 : ℝ)) volume :=
    (TauCeti.measurable_rieszSymbol _).aestronglyMeasurable
  have hrb : ∀ ξ : ℝ, ‖TauCeti.rieszSymbol (1 : ℝ) ξ‖ ≤ 1 := fun ξ ↦
    (TauCeti.norm_rieszSymbol_le _ _).trans_eq norm_one
  have hm : AEStronglyMeasurable
      (fun ξ : ℝ ↦ TauCeti.rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ ℂ) volume :=
    hr.smul_const _
  have hb : ∀ᵐ ξ : ℝ, ‖TauCeti.rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ ℂ‖ ≤ 1 :=
    .of_forall fun ξ ↦ by simpa [norm_smul] using hrb ξ
  refine ⟨C, TauCeti.FourierMultiplierBound.of_eLpNorm_le (zero_lt_one.trans hp).ne'
    (TauCeti.isFourierSymbol_iff.mpr ⟨⟨1, hb⟩, fun x ↦
      (ContinuousLinearMap.apply ℂ ℂ x).continuous.comp_aestronglyMeasurable hm⟩) ?_⟩
  intro a ha hap
  refine TauCeti.eLpNorm_fourierInv_clm_apply_le_of_forall_schwartzMap hp' hm hb ?_ ha hap
  intro s
  set u : 𝓢(ℝ, ℂ) := 𝓕⁻ s with hu
  set g : ℝ → ℂ := fun ξ ↦ TauCeti.rieszSymbol (1 : ℝ) ξ * s ξ with hg
  have hg1 : Integrable g := s.integrable.bdd_mul hr (.of_forall hrb)
  have hg2 : MemLp g 2 volume :=
    (s.memLp 2 two_ne_zero volume).mono (hr.mul s.continuous.aestronglyMeasurable)
      (.of_forall fun ξ ↦ by
        rw [hg, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hrb ξ))
  have hFu : 𝓕 u = s := by rw [hu, FourierTransform.fourier_fourierInv_eq]
  have hF : 𝓕 (TauCeti.rieszTransform ℂ (1 : ℝ) (u.toLp 2)) = hg2.toLp g := by
    rw [TauCeti.fourier_rieszTransform, SchwartzMap.toLp_fourier_eq, hFu]
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (TauCeti.rieszSymbolLp (1 : ℝ)) (s.toLp 2),
      TauCeti.coeFn_rieszSymbolLp (1 : ℝ), s.coeFn_toLp (p := 2) two_ne_zero volume, hg2.coeFn_toLp]
      with ξ h1 h2 h3 h4
    rw [h1, h4, Pi.smul_apply', h2, h3, smul_eq_mul]
  have hR : TauCeti.rieszTransform ℂ (1 : ℝ) (u.toLp 2) =ᵐ[volume] 𝓕⁻ g := by
    have : TauCeti.rieszTransform ℂ (1 : ℝ) (u.toLp 2) = 𝓕⁻ (hg2.toLp g) := by
      rw [← hF, FourierTransform.fourierInv_fourier_eq]
    rw [this]
    exact hg1.coeFn_fourierInv_toLp hg2
  have h1 : (fun ξ ↦ (TauCeti.rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ ℂ) (s ξ)) = g := by
    funext ξ
    simp [hg]
  have h2 : 𝓕⁻ (s : ℝ → ℂ) = u := by rw [hu, SchwartzMap.fourierInv_coe]
  rw [h1, h2, ← eLpNorm_congr_ae hR]
  refine (hC 1 (u.toLp 2)).trans_eq ?_
  rw [nnNorm_one, ENNReal.coe_one, mul_one]
  exact congrArg _ (eLpNorm_congr_ae (u.coeFn_toLp (p := 2) two_ne_zero volume))

/-- **M. Riesz**: the indicator function of the cube is an `L^p` multiplier, `1 < p < ∞`. -/
theorem isMultiplier_cube (hp : 1 < p) (hp' : p ≠ ∞) : IsMultiplier p (chi (cube n)) := by
  obtain ⟨C, hC⟩ := exists_hilbert_bound hp hp'
  have h := hC.rectangleProjection_of_hilbert (d := Fin n) hp.le (fun _ ↦ -(1 / 2))
    (fun _ ↦ 1 / 2)
  refine isMultiplier_of_fourierMultiplierBound (h.congr ?_)
  have hae : ∀ᵐ ξ : E n, ∀ i, ξ i ≠ -(1 / 2) ∧ ξ i ≠ 1 / 2 :=
    ae_all_iff.2 fun i ↦ (ae_apply_ne i _).and (ae_apply_ne i _)
  filter_upwards [hae] with ξ hξ
  have hiff : (∀ i, -(1 / 2) < ξ i ∧ ξ i < 1 / 2) ↔ ξ ∈ cube n := by
    refine forall_congr' fun i ↦ ?_
    rw [abs_le]
    exact ⟨fun h ↦ ⟨h.1.le, h.2.le⟩,
      fun h ↦ ⟨lt_of_le_of_ne h.1 (hξ i).1.symm, lt_of_le_of_ne h.2 (hξ i).2⟩⟩
  rw [TauCeti.rectangleProjectionSymbol_apply]
  by_cases h : ξ ∈ cube n
  · rw [ite_eq_left (hiff.2 h), chi, indicator_of_mem h, Pi.one_apply, one_smul]
  · rw [ite_eq_right (mt hiff.1 h), chi, indicator_of_notMem h]
    exact (zero_smul ℂ _).symm

/-- **The theorem of Shannon** (Introduction): for the cube and `1 < p < ∞`, the restriction to
`ℤⁿ` is an isomorphism of `PW p` onto `ℓ^p`. -/
theorem isRestrictionIso_cube (hp : 1 < p) (hp' : p ≠ ∞) :
    IsRestrictionIso p (cube n) (lattice n) :=
  (isMultiplier_iff_isRestrictionIso hp hp' isRegularCompact_cube.isCompact
    isRegularCompact_cube.isLocalEpigraph isFundDomain_cube).1 (isMultiplier_cube hp hp')

/-- The remark after Lemma 2.5: the ball of radius `1/2` (radius `π` in the paper). -/
theorem isSampling_closedBall (hp : 1 < p) (hp' : p ≠ ∞) :
    IsSampling p (Metric.closedBall (0 : E n) (1 / 2)) (lattice n) := by
  have hsub : Metric.closedBall (0 : E n) (1 / 2) ⊆ cube n := fun x hx i ↦
    (PiLp.norm_apply_le x i).trans (mem_closedBall_zero_iff.1 hx)
  obtain ⟨C, hC⟩ := (isRestrictionIso_cube (n := n) hp hp').2.1
  exact ⟨C, fun f hf ↦ hC f (PW_mono_set hsub hf)⟩

/-- For `p = ∞` there is aliasing. -/
theorem not_isSampling_top : ¬ IsSampling ∞ (cube 1) (lattice 1) := by
  rintro ⟨C, hC⟩
  set f : E 1 → ℂ := fun x ↦ (Real.sin (Real.pi * x 0) : ℂ) with hf
  set v : E 1 := EuclideanSpace.single 0 (1 / 2) with hv
  have hfc : Continuous f :=
    Complex.continuous_ofReal.comp (Real.continuous_sin.comp
      (continuous_const.mul (PiLp.continuous_apply 2 _ 0)))
  have hvK : v ∈ cube 1 ∧ -v ∈ cube 1 := by
    have : ∀ i : Fin 1, |v i| ≤ 1 / 2 := fun i ↦ by
      rw [Subsingleton.elim i 0]
      norm_num [hv]
    exact ⟨this, fun i ↦ by simpa using this i⟩
  have hfv : ∀ x : E 1, f x = Complex.I / 2 *
      ((Real.fourierChar ⟪x, -v⟫ : ℂ) - Real.fourierChar ⟪x, v⟫) := by
    intro x
    have h1 : ⟪x, v⟫ = x 0 / 2 := by
      simp [hv, EuclideanSpace.inner_single_right]
      ring
    simp only [hf, inner_neg_right, h1, Real.fourierChar_apply, Complex.ofReal_sin, Complex.sin]
    push_cast
    ring_nf
  have hmem : f ∈ PW ∞ (cube 1) := by
    refine ⟨hfc, memLp_top_of_bound hfc.aestronglyMeasurable 1 (.of_forall fun x ↦ ?_),
      fun φ _ hd ↦ ?_⟩
    · rw [hf, Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_sin_le_one _
    have hint : Integrable (𝓕 (φ : E 1 → ℂ)) := by
      rw [← SchwartzMap.fourier_coe]
      exact (𝓕 φ).integrable
    have hi : ∀ w : E 1, Integrable fun x ↦ (Real.fourierChar ⟪x, w⟫ : ℂ) * 𝓕 (φ : E 1 → ℂ) x := by
      intro w
      refine hint.bdd_mul (c := 1) (Continuous.aestronglyMeasurable ?_)
        (.of_forall fun x ↦ by simp)
      exact continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
        (continuous_id.inner continuous_const))
    have hval : ∀ w ∈ cube 1,
        ∫ x, (Real.fourierChar ⟪x, w⟫ : ℂ) * 𝓕 (φ : E 1 → ℂ) x = 0 := by
      intro w hw
      have h1 : 𝓕⁻ (𝓕 (φ : E 1 → ℂ)) = (φ : E 1 → ℂ) := by
        rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
          FourierTransform.fourierInv_fourier_eq]
      have h2 := congrFun h1 w
      rw [Real.fourierInv_eq] at h2
      simp only [Circle.smul_def, smul_eq_mul] at h2
      rw [h2]
      exact image_eq_zero_of_notMem_tsupport fun h ↦ Set.disjoint_left.1 hd h hw
    simp_rw [hfv, mul_assoc, sub_mul]
    rw [integral_const_mul, integral_sub (hi _) (hi _), hval _ hvK.2, hval _ hvK.1, sub_zero,
      mul_zero]
  have hs : sampleNorm ∞ (lattice 1) f = 0 := by
    have : (fun x : lattice 1 ↦ f x) = 0 := by
      funext ⟨x, k, hk⟩
      have : x 0 = k 0 := by simp [← hk, latticePt]
      simp only [hf, this, Pi.zero_apply]
      rw [mul_comm, Real.sin_int_mul_pi, Complex.ofReal_zero]
    rw [sampleNorm, this, eLpNorm_zero]
  have h0 := hC f hmem
  rw [hs, mul_zero, nonpos_iff_eq_zero, eLpNorm_eq_zero_iff ENNReal.top_ne_zero] at h0
  replace h0 := (hfc.ae_eq_iff_eq volume continuous_const).1 h0
  have h1 := congrFun h0 v
  have h2 : v 0 = 1 / 2 := by simp [hv]
  have h3 : f v = 1 := by
    simp only [hf, h2]
    rw [mul_one_div, Real.sin_pi_div_two, Complex.ofReal_one]
  exact one_ne_zero (h3.symm.trans h1)

/-- The indicator function of the cube belongs to every `L^q`. -/
private theorem memLp_chi_cube (q : ℝ≥0∞) : MemLp (chi (cube n)) q volume :=
  memLp_indicator_const q isClosed_cube.measurableSet.nullMeasurableSet 1
    (Or.inr isCompact_cube.measure_lt_top.ne)

/-- The indicator function of the cube is integrable. -/
private theorem integrable_chi_cube : Integrable (chi (cube n)) :=
  memLp_one_iff_integrable.1 (memLp_chi_cube 1)

/-- The inverse Fourier transform of the indicator function of the cube is continuous. -/
private theorem continuous_fourierInv_chi_cube : Continuous (𝓕⁻ (chi (cube n))) := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  exact ((Measure.measurePreserving_neg volume).integrable_comp_of_integrable
    integrable_chi_cube).continuous_fourier

/-- The sinc kernel `𝓕⁻ 1_cube` is a function of the Paley–Wiener space of the cube. -/
private theorem fourierInv_chi_cube_mem_PW : 𝓕⁻ (chi (cube n)) ∈ PW 2 (cube n) :=
  ⟨continuous_fourierInv_chi_cube,
    (Lp.memLp (𝓕⁻ ((memLp_chi_cube 2).toLp _) : Lp ℂ 2 (volume : Measure (E n)))).ae_eq
      (integrable_chi_cube.coeFn_fourierInv_toLp (memLp_chi_cube 2)),
    hasSpectrumIn_fourierInv integrable_chi_cube
      (.of_forall fun _ hξ ↦ indicator_of_notMem hξ _)⟩

/-- The samples of the sinc kernel on `ℤⁿ` are those of the unit mass at the origin. -/
private theorem fourierInv_chi_cube_latticePt (k : Fin n → ℤ) :
    𝓕⁻ (chi (cube n)) (latticePt k) = if k = 0 then 1 else 0 := by
  rw [← setIntegral_fourierChar_of_isFundDomain isCompact_cube isFundDomain_cube k,
    Real.fourierInv_eq, ← integral_indicator isClosed_cube.measurableSet]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  by_cases hξ : ξ ∈ cube n
  · simp [chi, hξ, Circle.smul_def, real_inner_comm]
  · simp [chi, hξ]

/-- The sinc kernel on the line is not integrable: its Fourier transform `1_{[-1/2, 1/2]}` is not
almost everywhere equal to a continuous function. -/
private theorem not_integrable_fourierInv_chi_cube : ¬ Integrable (𝓕⁻ (chi (cube 1))) := by
  intro hgint
  set c : E 1 → ℂ := 𝓕 (𝓕⁻ (chi (cube 1)))
  have hcc : Continuous c := hgint.continuous_fourier
  have hcae : c =ᵐ[volume] chi (cube 1) := integrable_chi_cube.fourier_fourierInv_ae_eq hgint
  set v : E 1 := EuclideanSpace.single 0 (1 / 2) with hv
  have hv0 : ∀ t : ℝ, (t • v) 0 = t / 2 := fun t ↦ by
    simp [hv]
    ring
  have hU : EqOn c (fun _ ↦ 1) {x : E 1 | |x 0| < 1 / 2} := by
    have hUo : IsOpen {x : E 1 | |x 0| < 1 / 2} :=
      isOpen_lt (PiLp.continuous_apply 2 _ 0).abs continuous_const
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hUo hcc.continuousOn continuousOn_const
    filter_upwards [ae_restrict_of_ae hcae, ae_restrict_mem hUo.measurableSet] with x hx hxU
    have : x ∈ cube 1 := fun i ↦ by
      rw [Subsingleton.elim i 0]
      exact le_of_lt hxU
    rw [hx, chi, indicator_of_mem this, Pi.one_apply]
  have hW : EqOn c (fun _ ↦ 0) {x : E 1 | 1 / 2 < x 0} := by
    have hWo : IsOpen {x : E 1 | 1 / 2 < x 0} :=
      isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hWo hcc.continuousOn continuousOn_const
    filter_upwards [ae_restrict_of_ae hcae, ae_restrict_mem hWo.measurableSet] with x hx hxW
    have : x ∉ cube 1 := fun hxK ↦ not_lt.2 ((le_abs_self _).trans (hxK 0)) hxW
    rw [hx, chi, indicator_of_notMem this]
  have htend : Tendsto (fun t : ℝ ↦ c (t • v)) (𝓝 1) (𝓝 (c v)) := by
    have hcv : Continuous fun t : ℝ ↦ t • v := continuous_id.smul continuous_const
    have := (hcc.comp hcv).tendsto 1
    simpa [Function.comp_def] using this
  have h1 : c v = 1 := by
    refine tendsto_nhds_unique (htend.mono_left (nhdsWithin_le_nhds (s := Iio 1))) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)]
      with t ht ht0
    refine (hU ?_).symm
    change |(t • v) 0| < 1 / 2
    rw [hv0, abs_of_pos (div_pos ht0 two_pos)]
    have := mem_Iio.1 ht
    linarith
  have h2 : c v = 0 := by
    refine tendsto_nhds_unique (htend.mono_left (nhdsWithin_le_nhds (s := Ioi 1))) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine (hW ?_).symm
    change 1 / 2 < (t • v) 0
    rw [hv0]
    have := mem_Ioi.1 ht
    linarith
  rw [h1] at h2
  exact one_ne_zero h2

/-- For `p = 1` the lattice is not a set of interpolation. -/
theorem not_isInterpolating_one : ¬ IsInterpolating 1 (cube 1) (lattice 1) := by
  intro h
  have h0 : (0 : E 1) ∈ lattice 1 := ⟨0, latticePt_zero⟩
  set a : lattice 1 → ℂ := Set.indicator {⟨0, h0⟩} fun _ ↦ 1 with ha
  have haL : MemLp a 1 Measure.count :=
    memLp_indicator_const 1 (measurableSet_singleton _) 1
      (Or.inr (Measure.count_apply_lt_top.2 (finite_singleton _)).ne)
  obtain ⟨f, hf, hfa⟩ := h a haL
  have hf2 : f ∈ PW 2 (cube 1) := PW_mono_exponent le_rfl one_le_two isCompact_cube hf
  -- `f` and the sinc kernel have the same samples, so they are equal.
  have hfg : f = 𝓕⁻ (chi (cube 1)) := by
    have hd : f - 𝓕⁻ (chi (cube 1)) ∈ PW 2 (cube 1) :=
      PW_sub one_le_two hf2 fourierInv_chi_cube_mem_PW
    have hs : sampleNorm 2 (lattice 1) (f - 𝓕⁻ (chi (cube 1))) = 0 := by
      have : (fun x : lattice 1 ↦ (f - 𝓕⁻ (chi (cube 1))) x) = 0 := by
        funext ⟨x, k, hk⟩
        subst hk
        rw [Pi.sub_apply, hfa ⟨_, k, rfl⟩, fourierInv_chi_cube_latticePt, Pi.zero_apply,
          sub_eq_zero, ha]
        have : latticePt k = 0 ↔ k = 0 :=
          ⟨fun h ↦ latticePt_injective (h.trans latticePt_zero.symm),
            fun h ↦ by rw [h, latticePt_zero]⟩
        simp [Set.indicator_apply, Subtype.ext_iff, this]
      rw [sampleNorm, this, eLpNorm_zero]
    rw [sampleNorm_two_eq isCompact_cube isFundDomain_cube hd,
      eLpNorm_eq_zero_iff two_ne_zero] at hs
    exact sub_eq_zero.1 ((hd.1.ae_eq_iff_eq volume continuous_const).1 hs)
  exact not_integrable_fourierInv_chi_cube (hfg ▸ memLp_one_iff_integrable.1 hf.2.1)

end StableSampling
