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

variable {n : ℕ} {p q : ℝ≥0∞} {K U : Set (E n)}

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
def shear (k m : Fin n) (c : ℝ) (y : E n) : E n := y + (c * y m) • EuclideanSpace.single k 1

theorem shear_apply (k m l : Fin n) (c : ℝ) (y : E n) :
    shear k m c y l = if l = k then y l + c * y m else y l := by
  by_cases h : l = k <;> simp [shear, h]

theorem measurePreserving_shear {k m : Fin n} (h : k ≠ m) (c : ℝ) :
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
def shearEquiv {k m : Fin n} (h : k ≠ m) (c : ℝ) : E n ≃ᵐ E n where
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

theorem integral_comp_shear {k m : Fin n} (h : k ≠ m) (c : ℝ) (F : E n → ℂ) :
    ∫ y, F (shear k m c y) = ∫ y, F y :=
  (measurePreserving_shear h c).integral_comp (shearEquiv h c).measurableEmbedding F

theorem integral_prod_coord (f : Fin n → ℝ → ℂ) :
    ∫ y : E n, ∏ l, f l (y l) = ∏ l, ∫ t, f l t := by
  rw [← integral_fintype_prod_volume_eq_prod]
  exact (PiLp.volume_preserving_ofLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding fun z ↦ ∏ l, f l (z l)

/-- The Fourier transform of the indicator function of a set of the line. -/
def lineF (I : Set ℝ) : ℝ → ℂ := 𝓕 (I.indicator 1 : ℝ → ℂ)

/-- The sides of the box that the strip is the image of. -/
def stripSide (i j : Fin n) (a δ : ℝ) (l : Fin n) : Set ℝ :=
  if l = i then Icc a (a + 1) else if l = j then Ico 0 δ else Icc 0 1

theorem measurableSet_stripSide (i j : Fin n) (a δ : ℝ) (l : Fin n) :
    MeasurableSet (stripSide i j a δ l) := by
  unfold stripSide
  split_ifs
  exacts [measurableSet_Icc, measurableSet_Ico, measurableSet_Icc]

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

theorem fourier_chi_strip {i j : Fin n} (hij : i ≠ j) (a s b δ : ℝ) (ξ : E n) :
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

theorem integrable_indicator_one {α : Type*} [MeasurableSpace α] {μ : Measure α} {I : Set α}
    (hI : MeasurableSet I) (hI' : μ I ≠ ∞) : Integrable (I.indicator (1 : α → ℂ)) μ :=
  (integrable_indicator_iff hI).2 (integrableOn_const (C := (1 : ℂ)) hI')

theorem memLp_two_lineF {I : Set ℝ} (hI : MeasurableSet I) (hI' : volume I ≠ ∞) :
    MemLp (lineF I) 2 volume :=
  (integrable_indicator_one hI hI').memLp_fourier_two 
    (memLp_indicator_const 2 hI.nullMeasurableSet 1 (Or.inr hI'))

theorem integral_lineF_mul_star {I : Set ℝ} (hI : MeasurableSet I) (hI' : volume I ≠ ∞) :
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

/-- The pairing of the Fourier transforms of `[2, 3]` and `[0, 1]` on the positive half-line. -/
theorem integral_Ioi_lineF_ne_zero :
    ∫ t in Ioi (0 : ℝ), lineF (Icc 2 (2 + 1)) t * star (lineF (Icc 0 (0 + 1)) t) ≠ 0 := by
  set F : ℝ → ℂ := fun t ↦ lineF (Icc 2 (2 + 1)) t * star (lineF (Icc 0 (0 + 1)) t) with hF
  set μ : Measure (ℝ × ℝ) :=
    (volume.restrict (Icc 2 (2 + 1))).prod (volume.restrict (Icc 0 (0 + 1))) with hμ
  have hfin : IsFiniteMeasure μ := by rw [hμ]; infer_instance
  have hμ1 : μ.real univ = 1 := by
    rw [hμ, ← univ_prod_univ, measureReal_prod_prod]
    simp
  have hFi : Integrable F (volume.restrict (Ioi 0)) := by
    have h1 := memLp_two_lineF (I := Icc 2 (2 + 1)) measurableSet_Icc (by simp)
    have h2 := memLp_two_lineF (I := Icc 0 (0 + 1)) measurableSet_Icc (by simp)
    exact (h1.integrable_mul h2.star).integrableOn
  have hFeq : ∀ t, F t = ∫ z, (Real.fourierChar (-(t * (z.1 - z.2))) : ℂ) ∂μ := by
    intro t
    have h1 : ∀ a : ℝ, lineF (Icc a (a + 1)) t =
        ∫ u in Icc a (a + 1), (Real.fourierChar (-(u * t)) : ℂ) := by
      intro a
      rw [lineF, Real.fourier_real_eq, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      by_cases hu : u ∈ Icc a (a + 1) <;> simp [hu, Circle.smul_def]
    have h2 : star (lineF (Icc 0 (0 + 1)) t) =
        ∫ u in Icc (0 : ℝ) (0 + 1), (Real.fourierChar (u * t) : ℂ) := by
      rw [h1, Complex.star_def, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      simp only [← Circle.coe_inv_eq_conj, AddChar.map_neg_eq_inv, inv_inv]
    rw [hF]
    simp only []
    rw [h2, h1, hμ, ← integral_prod_mul]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only []
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
    congr 3
    ring
  set w : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) with hw
  have hw0 : ∀ k, 0 < w k := fun k ↦ by positivity
  have hw1 : ∀ k, w k ≤ 1 := fun k ↦ by
    rw [hw]
    exact (div_le_one (by positivity)).2 (by simp)
  set J : ℕ → ℂ := fun k ↦ ∫ t in Ioi (0 : ℝ), (Real.exp (-(2 * Real.pi * w k * t)) : ℂ) * F t
  have hlim : Tendsto J atTop (𝓝 (∫ t in Ioi (0 : ℝ), F t)) := by
    refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖F t‖)
      (fun k ↦ (Continuous.aestronglyMeasurable (by fun_prop)).mul hFi.1) hFi.norm
      (fun k ↦ ?_) (Eventually.of_forall fun t ↦ ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
      have : 0 ≤ 2 * Real.pi * w k * t := by
        have := hw0 k
        have : 0 < t := ht
        positivity
      linarith
    · have h1 : Tendsto (fun k ↦ (Real.exp (-(2 * Real.pi * w k * t)) : ℂ)) atTop (𝓝 1) := by
        have h2 : Tendsto w atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
        have h3 : Continuous fun x : ℝ ↦ (Real.exp (-(2 * Real.pi * x * t)) : ℂ) := by fun_prop
        have := (h3.tendsto 0).comp h2
        simpa [Function.comp_def] using this
      simpa using h1.mul_const (F t)
  have hJim : ∀ k, (J k).im ≤ -(1 / (20 * Real.pi)) := by
    intro k
    set c : ℝ × ℝ → ℂ := fun z ↦ -(2 * Real.pi * ((w k : ℂ) + (z.1 - z.2 : ℝ) * Complex.I))
      with hc
    have hcre : ∀ z, (c z).re < 0 := by
      intro z
      have : (c z).re = -(2 * Real.pi * w k) := by simp [hc]
      rw [this, neg_lt_zero]
      have := hw0 k
      positivity
    have hpt : ∀ t z, (Real.exp (-(2 * Real.pi * w k * t)) : ℂ) *
        (Real.fourierChar (-(t * (z.1 - z.2))) : ℂ) = Complex.exp (c z * t) := by
      intro t z
      rw [Real.fourierChar_apply, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      simp only [hc]
      push_cast
      ring
    have hint : Integrable (fun y : ℝ × (ℝ × ℝ) ↦ Complex.exp (c y.2 * y.1))
        ((volume.restrict (Ioi 0)).prod μ) := by
      have h1 : Integrable (fun y : ℝ × (ℝ × ℝ) ↦ Real.exp (-(2 * Real.pi * w k) * y.1) * 1)
          ((volume.restrict (Ioi 0)).prod μ) := by
        refine Integrable.mul_prod (f := fun t : ℝ ↦ Real.exp (-(2 * Real.pi * w k) * t))
          (g := fun _ : ℝ × ℝ ↦ (1 : ℝ)) ?_ (integrable_const _)
        have := hw0 k
        exact exp_neg_integrableOn_Ioi 0 (by positivity : (0 : ℝ) < 2 * Real.pi * w k)
      refine h1.mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (Eventually.of_forall fun y ↦ ?_)
      rw [Complex.norm_exp, mul_one]
      refine (Real.exp_le_exp.2 (le_of_eq ?_))
      simp [hc]
    have hJk : J k = ∫ z, -(c z)⁻¹ ∂μ := by
      have h1 : J k = ∫ t in Ioi (0 : ℝ), ∫ z, Complex.exp (c z * t) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        simp only [hFeq, ← integral_const_mul, hpt]
      rw [h1, integral_integral_swap hint]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      simp only []
      rw [integral_exp_mul_complex_Ioi (hcre z), Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        neg_div, one_div]
    have hci : Integrable (fun z ↦ -(c z)⁻¹) μ := by
      have : Integrable (fun z ↦ ∫ t in Ioi (0 : ℝ), Complex.exp (c z * t)) μ :=
        hint.integral_prod_right
      refine this.congr (Eventually.of_forall fun z ↦ ?_)
      simp only []
      rw [integral_exp_mul_complex_Ioi (hcre z), Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        neg_div, one_div]
    have him : (J k).im = ∫ z, (-(c z)⁻¹).im ∂μ := by
      rw [hJk]
      exact (integral_im hci).symm
    have hbound : ∀ᵐ z ∂μ, (-(c z)⁻¹).im ≤ -(1 / (20 * Real.pi)) := by
      have h1 : ∀ᵐ z ∂μ, z ∈ Icc (2 : ℝ) (2 + 1) ×ˢ Icc (0 : ℝ) (0 + 1) := by
        rw [hμ, Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
      filter_upwards [h1] with z hz
      obtain ⟨⟨h2, h3⟩, h4, h5⟩ := hz
      set τ := z.1 - z.2 with hτ
      have hτ1 : 1 ≤ τ := by linarith
      have hτ3 : τ ≤ 3 := by linarith
      have hpi := Real.pi_pos
      have hn : Complex.normSq (c z) = (2 * Real.pi) ^ 2 * (w k ^ 2 + τ ^ 2) := by
        simp [hc, Complex.normSq_apply, ← hτ]
        ring
      have hi : (c z).im = -(2 * Real.pi * τ) := by simp [hc, ← hτ]
      have hv : (-(c z)⁻¹).im = -(τ / (2 * Real.pi * (w k ^ 2 + τ ^ 2))) := by
        rw [Complex.neg_im, Complex.inv_im, hn, hi]
        have : w k ^ 2 + τ ^ 2 ≠ 0 := by positivity
        field_simp
      rw [hv, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hwk : w k ^ 2 ≤ 1 := pow_le_one₀ (hw0 k).le (hw1 k)
      have : w k ^ 2 + τ ^ 2 ≤ 10 * τ := by nlinarith only [hwk, hτ1, hτ3]
      nlinarith
    rw [him]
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
