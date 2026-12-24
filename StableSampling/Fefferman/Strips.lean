/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.Fefferman.Meyer

/-!
# Strips

The volume of the strips, their Fourier transforms, and the pairing of two parts of a strip through
a half-space multiplier.
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

variable {n : ℕ}

/-! ### Strips -/

/-- The strip of slope `s` over `[a, a + 1]` in the coordinates `i` (the variable) and `j`, times a
cube. -/
def strip (i j : Fin n) (a s b δ : ℝ) : Set (E n) :=
  {x | x i ∈ Icc a (a + 1) ∧ x j - (s * x i + b) ∈ Ico 0 δ ∧ ∀ l, l ≠ i → l ≠ j → x l ∈ Icc 0 1}

/-- The volume of a planar set times a cube. -/
theorem volume_planar_prod_cube {i j : Fin n} (hij : i ≠ j) {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) :
    volume {x : E n | (x i, x j) ∈ S ∧ ∀ l, l ≠ i → l ≠ j → x l ∈ Icc (0 : ℝ) 1} = volume S := by
  let P : Fin n → Prop := fun l ↦ l = i ∨ l = j
  let e : Fin 2 ≃ {l // P l} := Equiv.ofBijective
    ![⟨i, Or.inl rfl⟩, ⟨j, Or.inr rfl⟩] (by
      refine ⟨fun a b h ↦ ?_, fun ⟨l, hl⟩ ↦ ?_⟩
      · fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
      · rcases hl with rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩])
  have h1 : MeasurePreserving (fun f : {l // P l} → ℝ ↦
      (f ⟨i, Or.inl rfl⟩, f ⟨j, Or.inr rfl⟩)) volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) e).symm
  have h2 := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) P
  have h3 := PiLp.volume_preserving_ofLp (Fin n)
  have h4 := ((h1.prod (MeasurePreserving.id volume)).comp h2).comp h3
  have hQ : MeasurableSet (univ.pi fun _ : {l // ¬ P l} ↦ Icc (0 : ℝ) 1) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have : {x : E n | (x i, x j) ∈ S ∧ ∀ l, l ≠ i → l ≠ j → x l ∈ Icc (0 : ℝ) 1} =
      ((Prod.map (fun f : {l // P l} → ℝ ↦ (f ⟨i, Or.inl rfl⟩, f ⟨j, Or.inr rfl⟩)) id ∘
        MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) P) ∘ WithLp.ofLp) ⁻¹'
          (S ×ˢ univ.pi fun _ : {l // ¬ P l} ↦ Icc (0 : ℝ) 1) := by
    ext x
    refine and_congr Iff.rfl ⟨fun h l _ ↦ ?_, fun h l hi hj ↦ ?_⟩
    · exact h l (fun hc ↦ l.prop (Or.inl hc)) (fun hc ↦ l.prop (Or.inr hc))
    · exact h ⟨l, not_or.2 ⟨hi, hj⟩⟩ trivial
  rw [this]
  refine (h4.measure_preimage (hS.prod hQ).nullMeasurableSet).trans ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, volume_pi_pi]
  simp

/-- The shear `y ↦ y + c y_m e_k`. -/
private def shear (k m : Fin n) (c : ℝ) (y : E n) : E n := y + (c * y m) • EuclideanSpace.single k 1

/-- Only the coordinate `k` is changed by the shear. -/
private theorem shear_apply (k m l : Fin n) (c : ℝ) (y : E n) :
    shear k m c y l = if l = k then y l + c * y m else y l := by
  by_cases h : l = k <;> simp [shear, h]

/-- A shear preserves the Lebesgue measure. -/
private theorem measurePreserving_shear {k m : Fin n} (h : k ≠ m) (c : ℝ) :
    MeasurePreserving (shear k m c) volume volume := by
  have h1 := Real.volume_preserving_transvectionStruct ⟨k, m, h, c⟩
  have h2 := ((PiLp.volume_preserving_toLp (Fin n)).comp h1).comp
    (PiLp.volume_preserving_ofLp (Fin n))
  convert h2 using 1
  funext y
  ext l
  simp only [shear_apply, Function.comp_apply, Matrix.TransvectionStruct.toMatrix_mk,
    Matrix.mulVecLin_apply, Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.single_mulVec, Pi.add_apply, Function.update_apply, Pi.zero_apply]
  split_ifs <;> simp

/-- The shear as a measurable equivalence. -/
private def shearEquiv {k m : Fin n} (h : k ≠ m) (c : ℝ) : E n ≃ᵐ E n where
  toFun := shear k m c
  invFun := shear k m (-c)
  left_inv y := by
    ext l
    simp only [shear_apply, ite_eq_right h.symm]
    split_ifs <;> ring
  right_inv y := by
    ext l
    simp only [shear_apply, ite_eq_right h.symm]
    split_ifs <;> ring
  measurable_toFun := by
    change Measurable (shear k m c)
    unfold shear; fun_prop
  measurable_invFun := by
    change Measurable (shear k m (-c))
    unfold shear; fun_prop

/-- The integral is invariant under the change of variables by a shear. -/
private theorem integral_comp_shear {k m : Fin n} (h : k ≠ m) (c : ℝ) (F : E n → ℂ) :
    ∫ y, F (shear k m c y) = ∫ y, F y :=
  (measurePreserving_shear h c).integral_comp (shearEquiv h c).measurableEmbedding F

/-- Fubini in `ℝⁿ` for a product of functions of one coordinate each. -/
private theorem integral_prod_coord (f : Fin n → ℝ → ℂ) :
    ∫ y : E n, ∏ l, f l (y l) = ∏ l, ∫ t, f l t := by
  rw [← integral_fintype_prod_volume_eq_prod]
  exact (PiLp.volume_preserving_ofLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding fun z ↦ ∏ l, f l (z l)

/-- The Fourier transform of the indicator function of a set of the line. -/
private def lineF (I : Set ℝ) : ℝ → ℂ := 𝓕 (I.indicator 1 : ℝ → ℂ)

/-- The sides of the box that the strip is the image of. -/
private def stripSide (i j : Fin n) (a δ : ℝ) (l : Fin n) : Set ℝ :=
  if l = i then Icc a (a + 1) else if l = j then Ico 0 δ else Icc 0 1

/-- The sides of the box are measurable. -/
private theorem measurableSet_stripSide (i j : Fin n) (a δ : ℝ) (l : Fin n) :
    MeasurableSet (stripSide i j a δ l) := by
  unfold stripSide
  split_ifs
  exacts [measurableSet_Icc, measurableSet_Ico, measurableSet_Icc]

/-- Strips are measurable. -/
theorem measurableSet_strip (i j : Fin n) (a s b δ : ℝ) : MeasurableSet (strip i j a s b δ) := by
  have h : ∀ l : Fin n, Measurable fun x : E n ↦ x l := fun l ↦ by fun_prop
  change MeasurableSet ({x : E n | x i ∈ Icc a (a + 1)} ∩
    ({x : E n | x j - (s * x i + b) ∈ Ico 0 δ} ∩
      {x : E n | ∀ l, l ≠ i → l ≠ j → x l ∈ Icc (0 : ℝ) 1}))
  refine (h i measurableSet_Icc).inter (MeasurableSet.inter ?_ ?_)
  · exact ((h j).sub (((h i).const_mul s).add_const b)) measurableSet_Ico
  · have : {x : E n | ∀ l, l ≠ i → l ≠ j → x l ∈ Icc (0 : ℝ) 1} =
        ⋂ l, ⋂ (_ : l ≠ i), ⋂ (_ : l ≠ j), (fun x : E n ↦ x l) ⁻¹' Icc 0 1 := by
      ext x; simp only [mem_iInter, mem_preimage, mem_ofPred_eq]
    rw [this]
    exact .iInter fun l ↦ .iInter fun _ ↦ .iInter fun _ ↦ h l measurableSet_Icc

/-- A strip of width `δ` has volume `δ`. -/
theorem volume_strip {i j : Fin n} (hij : i ≠ j) (a s b δ : ℝ) :
    volume (strip i j a s b δ) = ENNReal.ofReal δ := by
  set T : Set (ℝ × ℝ) := {z | z.1 ∈ Icc a (a + 1) ∧ z.2 - (s * z.1 + b) ∈ Ico 0 δ}
  have hT : MeasurableSet T :=
    (measurable_fst measurableSet_Icc).inter
      ((measurable_snd.sub ((measurable_fst.const_mul _).add_const _)) measurableSet_Ico)
  have h : strip i j a s b δ =
      {x : E n | (x i, x j) ∈ T ∧ ∀ l, l ≠ i → l ≠ j → x l ∈ Icc (0 : ℝ) 1} := by
    ext y
    exact and_assoc.symm
  have hsec : ∀ t : ℝ, volume (Prod.mk t ⁻¹' T) =
      (Icc a (a + 1)).indicator (fun _ ↦ ENNReal.ofReal δ) t := by
    intro t
    by_cases ht : t ∈ Icc a (a + 1)
    · have : Prod.mk t ⁻¹' T = Ico (s * t + b) (s * t + b + δ) := by
        ext y
        simp only [T, mem_preimage, mem_ofPred_eq, ht, true_and, mem_Ico, sub_nonneg,
          sub_lt_iff_lt_add']
      rw [this, indicator_of_mem ht, Real.volume_Ico, add_sub_cancel_left]
    · have : Prod.mk t ⁻¹' T = ∅ := eq_empty_of_forall_notMem fun y hy ↦ ht hy.1
      rw [this, indicator_of_notMem ht, measure_empty]
  rw [h, volume_planar_prod_cube hij hT, Measure.volume_eq_prod, Measure.prod_apply hT]
  simp_rw [hsec]
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, add_sub_cancel_left,
    ENNReal.ofReal_one, mul_one]

/-- Strips are bounded. -/
theorem isBounded_strip (i j : Fin n) (a s b δ : ℝ) :
    Bornology.IsBounded (strip i j a s b δ) := by
  set R : ℝ := |a| + 1 + (|s| * (|a| + 1) + |b| + |δ|) + 1
  refine (Metric.isBounded_closedBall (x := (0 : E n)) (r := √(∑ _l : Fin n, R ^ 2))).subset
    fun y hy ↦ ?_
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun l _ ↦ ?_)
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  obtain ⟨h1, h2, h3⟩ := hy
  have hyi : |y i| ≤ |a| + 1 := by
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, le_abs_self a, neg_abs_le a]
  have hsy : |s * y i| ≤ |s| * (|a| + 1) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hyi (abs_nonneg _)
  have h0 : 0 ≤ |s| * (|a| + 1) := by positivity
  rw [Real.norm_eq_abs]
  by_cases hli : l = i
  · subst hli
    linarith [abs_nonneg b, abs_nonneg δ]
  by_cases hlj : l = j
  · subst hlj
    have h4 : |y l| ≤ |s| * (|a| + 1) + |b| + |δ| := by
      rw [abs_le]
      rw [abs_le] at hsy
      constructor <;>
        linarith [h2.1, h2.2, hsy.1, hsy.2, le_abs_self b, neg_abs_le b, le_abs_self δ,
          abs_nonneg δ]
    linarith [abs_nonneg a]
  · have h4 := h3 l hli hlj
    have h5 : |y l| ≤ 1 := abs_le.2 ⟨by linarith [h4.1], h4.2⟩
    linarith [abs_nonneg a, abs_nonneg b, abs_nonneg δ]

/-- The Fourier transform of the indicator function of a strip is a product of one-dimensional
transforms, in the sheared frequency variables, times a unimodular factor. -/
private theorem fourier_chi_strip {i j : Fin n} (hij : i ≠ j) (a s b δ : ℝ) (ξ : E n) :
    𝓕 (chi (strip i j a s b δ)) ξ = (Real.fourierChar (-(b * ξ j)) : ℂ) *
      ∏ l, lineF (stripSide i j a δ l) (shear i j s ξ l) := by
  set T : E n → E n := fun y ↦ shear j i s y + b • EuclideanSpace.single j 1 with hT
  have hsub : ∀ F : E n → ℂ, ∫ x, F x = ∫ y, F (T y) := by
    intro F
    rw [← integral_add_right_eq_self F (b • EuclideanSpace.single j 1),
      ← integral_comp_shear hij.symm s]
  have hTi : ∀ y : E n, T y i = y i := fun y ↦ by
    simp [hT, shear_apply, hij]
  have hTj : ∀ y : E n, T y j = y j + s * y i + b := fun y ↦ by
    simp [hT, shear_apply]
  have hTl : ∀ (y : E n) l, l ≠ j → T y l = y l := fun y l hl ↦ by
    simp [hT, shear_apply, hl]
  have hmem : ∀ y : E n, T y ∈ strip i j a s b δ ↔ ∀ l, y l ∈ stripSide i j a δ l := by
    intro y
    have h0 : T y j - (s * y i + b) = y j := by rw [hTj]; ring
    simp only [strip, mem_ofPred_eq, hTi, h0]
    constructor
    · rintro ⟨h1, h2, h3⟩ l
      unfold stripSide
      split_ifs with hi hj
      · rwa [hi]
      · rwa [hj]
      · rw [← hTl y l hj]; exact h3 l hi hj
    · intro h
      refine ⟨by simpa [stripSide] using h i, by simpa [stripSide, hij.symm] using h j,
        fun l hi hj ↦ ?_⟩
      rw [hTl y l hj]
      simpa [stripSide, hi, hj] using h l
  have hinner : ∀ y : E n, ⟪T y, ξ⟫ = (∑ l, shear i j s ξ l * y l) + b * ξ j := by
    intro y
    have h1 : ∑ l, shear i j s ξ l * y l = ⟪y, shear i j s ξ⟫ := by
      simp [PiLp.inner_apply]
    rw [h1]
    simp only [hT, shear, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      map_one, one_mul, conj_trivial]
    ring
  have hpt : ∀ y : E n, Real.fourierChar (-⟪T y, ξ⟫) • chi (strip i j a s b δ) (T y) =
      (Real.fourierChar (-(b * ξ j)) : ℂ) *
        ∏ l, (Real.fourierChar (-(y l * shear i j s ξ l)) : ℂ) *
          (stripSide i j a δ l).indicator 1 (y l) := by
    intro y
    have h1 : chi (strip i j a s b δ) (T y) =
        ∏ l, (stripSide i j a δ l).indicator (1 : ℝ → ℂ) (y l) := by
      by_cases h : ∀ l, y l ∈ stripSide i j a δ l
      · rw [chi, indicator_of_mem ((hmem y).2 h), Finset.prod_eq_one fun l _ ↦ by
          rw [indicator_of_mem (h l), Pi.one_apply]]
        rfl
      · rw [chi, indicator_of_notMem (mt (hmem y).1 h)]
        obtain ⟨l, hl⟩ := not_forall.1 h
        exact (Finset.prod_eq_zero (Finset.mem_univ l) (indicator_of_notMem hl _)).symm
    have h2 : (Real.fourierChar (-⟪T y, ξ⟫) : ℂ) = (Real.fourierChar (-(b * ξ j)) : ℂ) *
        ∏ l, (Real.fourierChar (-(y l * shear i j s ξ l)) : ℂ) := by
      have : -⟪T y, ξ⟫ = -(b * ξ j) + ∑ l, -(y l * shear i j s ξ l) := by
        rw [hinner, Finset.sum_neg_distrib]
        simp_rw [mul_comm (y _)]
        ring
      have hs : ∀ f : Fin n → ℝ, Real.fourierChar (∑ l, f l) = ∏ l, Real.fourierChar (f l) :=
        fun f ↦ map_prod Real.fourierChar.toMonoidHom (fun l ↦ Multiplicative.ofAdd (f l)) _
      rw [this, AddChar.map_add_eq_mul, hs, Circle.coe_mul]
      exact congrArg _ (map_prod Circle.coeHom _ _)
    rw [Circle.smul_def, smul_eq_mul, h1, h2, Finset.prod_mul_distrib, mul_assoc]
  rw [Real.fourier_eq, hsub]
  simp_rw [hpt]
  rw [integral_const_mul, integral_prod_coord fun l t ↦
    (Real.fourierChar (-(t * shear i j s ξ l)) : ℂ) * (stripSide i j a δ l).indicator 1 t]
  congr 1
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [lineF, Real.fourier_real_eq]
  rfl

/-! ### The pairing constant -/

/-- The indicator function of a set of finite measure is integrable. -/
theorem integrable_indicator_one {α : Type*} [MeasurableSpace α] {μ : Measure α} {I : Set α}
    (hI : MeasurableSet I) (hI' : μ I ≠ ∞) : Integrable (I.indicator (1 : α → ℂ)) μ :=
  (integrable_indicator_iff hI).2 (integrableOn_const (C := (1 : ℂ)) hI')

/-- The transform of the indicator function of a set of finite measure is in `L²`. -/
private theorem memLp_two_lineF {I : Set ℝ} (hI : MeasurableSet I) (hI' : volume I ≠ ∞) :
    MemLp (lineF I) 2 volume :=
  (integrable_indicator_one hI hI').memLp_fourier_two
    (memLp_indicator_const 2 hI.nullMeasurableSet 1 (Or.inr hI'))

/-- Plancherel for the indicator function of a set of the line. -/
private theorem integral_lineF_mul_star {I : Set ℝ} (hI : MeasurableSet I) (hI' : volume I ≠ ∞) :
    ∫ t, lineF I t * star (lineF I t) = (volume.real I : ℂ) := by
  have h2 : MemLp (I.indicator (1 : ℝ → ℂ)) 2 volume :=
    memLp_indicator_const 2 hI.nullMeasurableSet 1 (Or.inr hI')
  have h := (integrable_indicator_one hI hI').integral_norm_fourier_sq_eq h2
  have h3 : ∀ t, ‖I.indicator (1 : ℝ → ℂ) t‖ ^ 2 = I.indicator 1 t := by
    intro t
    by_cases ht : t ∈ I <;> simp [ht]
  simp_rw [h3, integral_indicator_one hI] at h
  rw [← h, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [lineF, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

/-- The transform of the indicator function of an interval, as an integral of characters. -/
private theorem lineF_Icc (a b t : ℝ) :
    lineF (Icc a b) t = ∫ u in Icc a b, (Real.fourierChar (-(u * t)) : ℂ) := by
  rw [lineF, Real.fourier_real_eq, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  by_cases hu : u ∈ Icc a b <;> simp [hu, Circle.smul_def]

/-- The product of the transforms of two intervals is the integral of the characters of the
differences of their points. -/
private theorem lineF_Icc_mul_star (a b c d t : ℝ) :
    lineF (Icc a b) t * star (lineF (Icc c d) t) =
      ∫ z, (Real.fourierChar (-(t * (z.1 - z.2))) : ℂ)
        ∂(volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)) := by
  have h : star (lineF (Icc c d) t) = ∫ u in Icc c d, (Real.fourierChar (u * t) : ℂ) := by
    rw [lineF_Icc, Complex.star_def, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    simp only [← Circle.coe_inv_eq_conj, AddChar.map_neg_eq_inv, inv_inv]
  rw [h, lineF_Icc, ← integral_prod_mul]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp only []
  rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
  congr 3
  ring

/-- Abel summation: damping factors that tend to one do not change the limit of the integral. -/
private theorem tendsto_integral_Ioi_exp_mul {F : ℝ → ℂ} (hF : IntegrableOn F (Ioi 0))
    {w : ℕ → ℝ} (hw0 : ∀ k, 0 ≤ w k) (hw : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ t in Ioi (0 : ℝ), (Real.exp (-(2 * Real.pi * w k * t)) : ℂ) * F t) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), F t)) := by
  refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖F t‖)
    (fun k ↦ (Continuous.aestronglyMeasurable (by fun_prop)).mul hF.1) hF.norm
    (fun k ↦ ?_) (Eventually.of_forall fun t ↦ ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
    have : 0 ≤ 2 * Real.pi * w k * t :=
      mul_nonneg (mul_nonneg Real.two_pi_pos.le (hw0 k)) (le_of_lt ht)
    linarith
  · have h1 : Continuous fun x : ℝ ↦ (Real.exp (-(2 * Real.pi * x * t)) : ℂ) := by fun_prop
    have h2 : Tendsto (fun k ↦ (Real.exp (-(2 * Real.pi * w k * t)) : ℂ)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (h1.tendsto 0).comp hw
    simpa using h2.mul_const (F t)

/-- The damped integral over the half-line of a superposition of characters. -/
private theorem integral_Ioi_exp_mul_integral_fourierChar {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {τ : α → ℝ} (hτ : Measurable τ) {η : ℝ} (hη : 0 < η) :
    Integrable (fun z ↦ (2 * Real.pi * ((η : ℂ) + τ z * Complex.I))⁻¹) μ ∧
      ∫ t in Ioi (0 : ℝ), (Real.exp (-(2 * Real.pi * η * t)) : ℂ) *
          ∫ z, (Real.fourierChar (-(t * τ z)) : ℂ) ∂μ =
        ∫ z, (2 * Real.pi * ((η : ℂ) + τ z * Complex.I))⁻¹ ∂μ := by
  set c : α → ℂ := fun z ↦ -(2 * Real.pi * ((η : ℂ) + τ z * Complex.I)) with hc
  have hcre : ∀ z, (c z).re = -(2 * Real.pi * η) := fun z ↦ by simp [hc]
  have hneg : -(2 * Real.pi * η) < 0 := neg_lt_zero.2 (mul_pos Real.two_pi_pos hη)
  have hpt : ∀ (t : ℝ) z, (Real.exp (-(2 * Real.pi * η * t)) : ℂ) *
      (Real.fourierChar (-(t * τ z)) : ℂ) = Complex.exp (c z * t) := by
    intro t z
    rw [Real.fourierChar_apply, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    simp only [hc]
    push_cast
    ring
  have hint : Integrable (fun y : ℝ × α ↦ Complex.exp (c y.2 * y.1))
      ((volume.restrict (Ioi 0)).prod μ) := by
    have h1 : Integrable (fun y : ℝ × α ↦ Real.exp (-(2 * Real.pi * η) * y.1) * 1)
        ((volume.restrict (Ioi 0)).prod μ) := by
      refine Integrable.mul_prod (f := fun t : ℝ ↦ Real.exp (-(2 * Real.pi * η) * t))
        (g := fun _ : α ↦ (1 : ℝ)) ?_ (integrable_const _)
      exact exp_neg_integrableOn_Ioi 0 (mul_pos Real.two_pi_pos hη)
    refine h1.mono' (by fun_prop) (Eventually.of_forall fun y ↦ ?_)
    rw [Complex.norm_exp, mul_one, Complex.re_mul_ofReal, hcre]
  have hz : ∀ z, ∫ t in Ioi (0 : ℝ), Complex.exp (c z * t) =
      (2 * Real.pi * ((η : ℂ) + τ z * Complex.I))⁻¹ := by
    intro z
    rw [integral_exp_mul_complex_Ioi ((hcre z).trans_lt hneg), Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, hc, neg_div_neg_eq, one_div]
  refine ⟨hint.integral_prod_right.congr (Eventually.of_forall hz), ?_⟩
  simp only [← integral_const_mul, hpt]
  rw [integral_integral_swap hint]
  exact integral_congr_ae (Eventually.of_forall hz)

/-- The imaginary part of the kernel of the previous lemma is negative, uniformly in the
damping. -/
private theorem im_inv_two_pi_mul_le {η τ : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hτ1 : 1 ≤ τ)
    (hτ3 : τ ≤ 3) :
    ((2 * Real.pi * ((η : ℂ) + τ * Complex.I))⁻¹).im ≤ -(1 / (20 * Real.pi)) := by
  have hpi := Real.pi_pos
  have h0 : η ^ 2 + τ ^ 2 ≠ 0 := by positivity
  have hn : Complex.normSq (2 * Real.pi * ((η : ℂ) + τ * Complex.I)) =
      (2 * Real.pi) ^ 2 * (η ^ 2 + τ ^ 2) := by
    simp [Complex.normSq_apply]
    ring
  have hi : (2 * Real.pi * ((η : ℂ) + τ * Complex.I)).im = 2 * Real.pi * τ := by simp
  have hv : ((2 * Real.pi * ((η : ℂ) + τ * Complex.I))⁻¹).im =
      -(τ / (2 * Real.pi * (η ^ 2 + τ ^ 2))) := by
    rw [Complex.inv_im, hn, hi]
    field_simp
  rw [hv, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hwk : η ^ 2 ≤ 1 := pow_le_one₀ hη0 hη1
  have : η ^ 2 + τ ^ 2 ≤ 10 * τ := by nlinarith only [hwk, hτ1, hτ3]
  nlinarith

/-- The pairing of the Fourier transforms of `[2, 3]` and `[0, 1]` on the positive half-line. -/
private theorem integral_Ioi_lineF_ne_zero :
    ∫ t in Ioi (0 : ℝ), lineF (Icc 2 (2 + 1)) t * star (lineF (Icc 0 (0 + 1)) t) ≠ 0 := by
  set F : ℝ → ℂ := fun t ↦ lineF (Icc 2 (2 + 1)) t * star (lineF (Icc 0 (0 + 1)) t) with hF
  set μ : Measure (ℝ × ℝ) :=
    (volume.restrict (Icc 2 (2 + 1))).prod (volume.restrict (Icc 0 (0 + 1))) with hμ
  have hμ1 : μ.real univ = 1 := by
    rw [hμ, ← univ_prod_univ, measureReal_prod_prod]
    simp
  have hFi : IntegrableOn F (Ioi 0) := by
    have h1 := memLp_two_lineF (I := Icc 2 (2 + 1)) measurableSet_Icc (by simp)
    have h2 := memLp_two_lineF (I := Icc 0 (0 + 1)) measurableSet_Icc (by simp)
    exact (h1.integrable_mul h2.star).integrableOn
  set w : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hw0 : ∀ k, 0 < w k := fun k ↦ by positivity
  have hw1 : ∀ k, w k ≤ 1 := fun k ↦ (div_le_one (by positivity)).2 (by simp)
  have hlim := tendsto_integral_Ioi_exp_mul hFi (fun k ↦ (hw0 k).le)
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hJim : ∀ k, (∫ t in Ioi (0 : ℝ), (Real.exp (-(2 * Real.pi * w k * t)) : ℂ) * F t).im ≤
      -(1 / (20 * Real.pi)) := by
    intro k
    obtain ⟨hci, hJ⟩ := integral_Ioi_exp_mul_integral_fourierChar (μ := μ)
      (τ := fun z : ℝ × ℝ ↦ z.1 - z.2) (by fun_prop) (hw0 k)
    simp only [hF, lineF_Icc_mul_star, ← hμ]
    rw [hJ, ← RCLike.im_to_complex, ← integral_im hci]
    have hbound : ∀ᵐ z ∂μ, ((2 * Real.pi * ((w k : ℂ) + (z.1 - z.2 : ℝ) * Complex.I))⁻¹).im ≤
        -(1 / (20 * Real.pi)) := by
      have h1 : ∀ᵐ z ∂μ, z ∈ Icc (2 : ℝ) (2 + 1) ×ˢ Icc (0 : ℝ) (0 + 1) := by
        rw [hμ, Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
      filter_upwards [h1] with z hz
      obtain ⟨⟨h2, h3⟩, h4, h5⟩ := hz
      exact im_inv_two_pi_mul_le (hw0 k).le (hw1 k) (by linarith) (by linarith)
    refine (integral_mono_ae hci.im (integrable_const _) hbound).trans_eq ?_
    rw [integral_const, hμ1, one_smul]
  intro h0
  have h1 := le_of_tendsto' ((Complex.continuous_im.tendsto _).comp hlim) hJim
  rw [h0, Complex.zero_im] at h1
  have : 0 < 1 / (20 * Real.pi) := by
    have := Real.pi_pos
    positivity
  linarith

/-- The half-space multiplier along a strip: the pairing of the indicator functions of the two parts
of the strip. -/
theorem exists_pairing_strip :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (n : ℕ) (i j : Fin n), i ≠ j → ∀ s b δ : ℝ, 0 < δ →
      ∫ ξ in halfSpace (EuclideanSpace.single i 1 + s • EuclideanSpace.single j 1 : E n),
        𝓕 (chi (strip i j 2 s b δ)) ξ * star (𝓕 (chi (strip i j 0 s b δ)) ξ) = c * δ := by
  refine ⟨_, integral_Ioi_lineF_ne_zero, fun n i j hij s b δ hδ ↦ ?_⟩
  set H : Fin n → ℝ → ℂ := fun l t ↦
    lineF (stripSide i j 2 δ l) t * star (lineF (stripSide i j 0 δ l) t) with hH
  set H' : Fin n → ℝ → ℂ := fun l ↦ if l = i then (Ioi 0).indicator (H l) else H l with hH'
  have hpt : ∀ ξ : E n,
      (halfSpace (EuclideanSpace.single i 1 + s • EuclideanSpace.single j 1 : E n)).indicator
        (fun ξ ↦ 𝓕 (chi (strip i j 2 s b δ)) ξ * star (𝓕 (chi (strip i j 0 s b δ)) ξ)) ξ =
      ∏ l, H' l (shear i j s ξ l) := by
    intro ξ
    have h1 : 𝓕 (chi (strip i j 2 s b δ)) ξ * star (𝓕 (chi (strip i j 0 s b δ)) ξ) =
        ∏ l, H l (shear i j s ξ l) := by
      have hc : (Real.fourierChar (-(b * ξ j)) : ℂ) *
          star (Real.fourierChar (-(b * ξ j)) : ℂ) = 1 := by
        rw [Complex.star_def, Complex.mul_conj', Circle.norm_coe]
        simp
      rw [fourier_chi_strip hij, fourier_chi_strip hij, star_mul', star_prod,
        mul_mul_mul_comm, hc, one_mul, ← Finset.prod_mul_distrib]
    have h2 : ξ ∈ halfSpace (EuclideanSpace.single i 1 + s • EuclideanSpace.single j 1 : E n) ↔
        0 < shear i j s ξ i := by
      simp [halfSpace, shear_apply, inner_add_right, real_inner_smul_right,
        EuclideanSpace.inner_single_right]
    by_cases h : 0 < shear i j s ξ i
    · rw [indicator_of_mem (h2.2 h), h1]
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      by_cases hl : l = i
      · subst hl
        simp [hH', h]
      · simp [hH', hl]
    · rw [indicator_of_notMem (mt h2.1 h)]
      refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
      simp [hH', h]
  rw [← integral_indicator (measurableSet_halfSpace _)]
  simp_rw [hpt]
  rw [integral_comp_shear hij s (fun ζ ↦ ∏ l, H' l (ζ l)), integral_prod_coord,
    Finset.prod_eq_mul i j hij (fun l _ hl ↦ ?_) (by simp) (by simp)]
  · congr 1
    · simp only [hH', ite_eq_left]
      rw [integral_indicator measurableSet_Ioi]
      simp [hH, stripSide]
    · have h1 : H' j = fun t ↦ lineF (Ico 0 δ) t * star (lineF (Ico 0 δ) t) := by
        funext t
        simp [hH', hH, stripSide, hij.symm]
      rw [h1, integral_lineF_mul_star measurableSet_Ico (by simp),
        Real.volume_real_Ico_of_le hδ.le, sub_zero]
  · have h1 : H' l = fun t ↦ lineF (Icc 0 1) t * star (lineF (Icc 0 1) t) := by
      funext t
      simp [hH', hH, stripSide, hl.1, hl.2]
    rw [h1, integral_lineF_mul_star measurableSet_Icc (by simp)]
    simp

end StableSampling
