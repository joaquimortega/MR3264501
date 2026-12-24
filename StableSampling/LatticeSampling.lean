/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.Synthesis
public import TauCeti.Analysis.Fourier.Torus.UnitCube
public import TauCeti.Analysis.Fourier.Torus.FourierCoeff
public import TauCeti.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.MeasureTheory.Function.LpSeminorm.DiscreteCount

/-!
# Sampling and interpolation on the lattice (Lemmas 2.5 and 2.6)

Conditions on a compact set `K` for the restriction `f ↦ f|ℤⁿ` on `E_K^p` to be bounded below
(sampling) or onto `ℓ^p` (interpolating), in terms of the overlaps and the covering properties of
the translates `K + k`.
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise
open scoped ComplexConjugate TauCeti.UnitAddTorus.Haar

@[expose] public noncomputable section

namespace StableSampling

variable {n : ℕ} {p : ℝ≥0∞} {K : Set (E n)}

/-! ### Lattice points -/

/-- The coordinates of the lattice point `k` are the integers `k i`. -/
private theorem latticePt_apply (k : Fin n → ℤ) (i : Fin n) : latticePt k i = k i := rfl

/-- A ball contains only finitely many lattice points. -/
private theorem finite_setOf_norm_latticePt_le (M : ℝ) :
    {k : Fin n → ℤ | ‖latticePt k‖ ≤ M}.Finite := by
  refine (Set.Finite.pi fun _ : Fin n ↦ Set.finite_Icc (-⌈M⌉) ⌈M⌉).subset fun k hk i _ ↦ ?_
  have h : |(k i : ℝ)| ≤ M := by
    have := PiLp.norm_apply_le (latticePt k) i
    rw [latticePt_apply, Real.norm_eq_abs] at this
    exact this.trans hk
  have h' : |k i| ≤ ⌈M⌉ := by exact_mod_cast h.trans (Int.le_ceil M)
  exact abs_le.1 h'

/-- A nonzero lattice point has norm at least `1`. -/
private theorem one_le_norm_latticePt {k : Fin n → ℤ} (hk : k ≠ 0) : 1 ≤ ‖latticePt k‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
  refine le_trans ?_ (PiLp.norm_apply_le (latticePt k) i)
  rw [latticePt_apply, Real.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hi

/-- The character of a lattice frequency is `1` at the lattice points. -/
private theorem fourierChar_latticePt_inner (k m : Fin n → ℤ) :
    Real.fourierChar ⟪latticePt k, latticePt m⟫ = 1 := by
  have h : ⟪latticePt k, latticePt m⟫ = ((∑ i, m i * k i : ℤ) : ℝ) := by
    simp [PiLp.inner_apply, latticePt_apply]
  rw [h, Real.fourierChar_apply']
  refine Circle.ext ?_
  rw [Circle.coe_exp, Circle.coe_one]
  convert Complex.exp_int_mul_two_pi_mul_I (∑ i, m i * k i) using 2
  push_cast
  ring

/-- The phase of a lattice frequency is `ℤⁿ`-periodic. -/
private theorem fourierChar_inner_add_latticePt (k l : Fin n → ℤ) (u : E n) :
    Real.fourierChar ⟪latticePt k, u + latticePt l⟫ = Real.fourierChar ⟪latticePt k, u⟫ := by
  rw [inner_add_right, AddChar.map_add_eq_mul, fourierChar_latticePt_inner, mul_one]

/-- Multiplication by a character preserves integrability. -/
private theorem integrable_fourierChar_mul {w : E n → ℂ} (hw : Integrable w) (v : E n) :
    Integrable fun ξ ↦ (Real.fourierChar ⟪v, ξ⟫ : ℂ) * w ξ := by
  refine hw.bdd_mul (c := 1) (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun ξ ↦ ?_)
  · exact continuous_subtypeVal.comp (Real.continuous_fourierChar.comp (by fun_prop))
  · simp

/-! ### The unit cube and the torus -/

/-- The half-open unit cube. -/
private def unitCube (n : ℕ) : Set (E n) := {u | ∀ i, u i ∈ Ico (0 : ℝ) 1}

/-- The half-open unit cube is measurable. -/
private theorem measurableSet_unitCube : MeasurableSet (unitCube n) := by
  have : unitCube n = ⋂ i, (fun u : E n ↦ u i) ⁻¹' Ico 0 1 := by
    ext u; simp [unitCube]
  rw [this]
  exact MeasurableSet.iInter fun i ↦ measurableSet_Ico.preimage (by fun_prop)

/-- The unit cube is contained in the closed ball of radius `n`. -/
private theorem norm_le_of_mem_unitCube {u : E n} (hu : u ∈ unitCube n) : ‖u‖ ≤ n := by
  have h1 : ‖u‖ ^ 2 ≤ n := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i, u i ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact pow_le_one₀ (hu i).1 (hu i).2.le
      _ = n := by simp
  have h2 : (n : ℝ) ≤ n ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
  exact le_of_sq_le_sq (h1.trans h2) (Nat.cast_nonneg n)

/-- Subtracting the integer parts of the coordinates gives a point of the unit cube. -/
private theorem sub_floor_mem_unitCube (u : E n) : u - latticePt (fun i ↦ ⌊u i⌋) ∈ unitCube n := by
  intro i
  simp only [PiLp.sub_apply, latticePt_apply, mem_Ico]
  exact ⟨sub_nonneg.2 (Int.floor_le _), by linarith [Int.lt_floor_add_one (u i)]⟩

/-- The unit cube is bounded. -/
private theorem isBounded_unitCube : Bornology.IsBounded (unitCube n) :=
  Metric.isBounded_closedBall.subset fun _ hu ↦
    mem_closedBall_zero_iff.2 (norm_le_of_mem_unitCube hu)

/-- Only finitely many lattice translates of a bounded set `B` meet a bounded set `S`. -/
private theorem exists_finset_translate {S B : Set (E n)} (hS : Bornology.IsBounded S)
    (hB : Bornology.IsBounded B) :
    ∃ T : Finset (Fin n → ℤ), ∀ l ∉ T, ∀ u ∈ B, u + latticePt l ∉ S := by
  obtain ⟨R, hR⟩ := hS.exists_norm_le
  obtain ⟨R', hR'⟩ := hB.exists_norm_le
  refine ⟨(finite_setOf_norm_latticePt_le (n := n) (R + R')).toFinset, fun l hl u hu h ↦ hl ?_⟩
  rw [Set.Finite.mem_toFinset, mem_ofPred_eq]
  calc ‖latticePt l‖ = ‖(u + latticePt l) - u‖ := by rw [add_sub_cancel_left]
    _ ≤ ‖u + latticePt l‖ + ‖u‖ := norm_sub_le _ _
    _ ≤ R + R' := add_le_add (hR _ h) (hR' _ hu)

/-- Unfolding the integral over the translates of the unit cube. -/
private theorem integral_eq_setIntegral_unitCube_sum {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {g : E n → X} (hg : Integrable g) (T : Finset (Fin n → ℤ))
    (hT : ∀ l ∉ T, ∀ u ∈ unitCube n, g (u + latticePt l) = 0) :
    ∫ x, g x = ∫ u in unitCube n, ∑ l ∈ T, g (u + latticePt l) := by
  set cell : (Fin n → ℤ) → Set (E n) := fun l ↦ (fun x ↦ x - latticePt l) ⁻¹' unitCube n with hcell
  have hmeas : ∀ l, MeasurableSet (cell l) := fun l ↦
    measurableSet_unitCube.preimage (by fun_prop)
  have hfloor : ∀ l x, x ∈ cell l → ∀ i, ⌊x i⌋ = l i := by
    intro l x hx i
    have := hx i
    simp only [PiLp.sub_apply, latticePt_apply, mem_Ico] at this
    exact Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
  have hdisj : Pairwise (Function.onFun Disjoint cell) := by
    intro l l' hll'
    refine Set.disjoint_left.2 fun x hx hx' ↦ hll' (funext fun i ↦ ?_)
    rw [← hfloor l x hx i, ← hfloor l' x hx' i]
  have hunion : ⋃ l, cell l = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨fun i ↦ ⌊x i⌋, sub_floor_mem_unitCube x⟩
  have htr : ∀ l, ∫ x in cell l, g x = ∫ u in unitCube n, g (u + latticePt l) := by
    intro l
    have h := (measurePreserving_add_right (volume : Measure (E n))
      (latticePt l)).setIntegral_preimage_emb (measurableEmbedding_addRight _) g (cell l)
    have hpre : (fun x ↦ x + latticePt l) ⁻¹' cell l = unitCube n := by
      ext u; simp [hcell]
    rw [hpre] at h
    exact h.symm
  have hint : ∀ l, IntegrableOn (fun u ↦ g (u + latticePt l)) (unitCube n) := fun l ↦
    (hg.comp_add_right (latticePt l)).integrableOn
  rw [← setIntegral_univ, ← hunion, integral_iUnion hmeas hdisj hg.integrableOn,
    integral_finsetSum T fun l _ ↦ hint l, tsum_eq_sum (s := T)]
  · exact Finset.sum_congr rfl fun l _ ↦ htr l
  · intro l hl
    rw [htr l]
    exact setIntegral_eq_zero_of_forall_eq_zero (hT l hl)

/-- The point of the unit cube which represents a point of the torus. -/
private def rep (z : UnitAddTorus (Fin n)) : E n :=
  WithLp.toLp 2 ((UnitAddTorus.measurableEquivPiIoc 0 z : _) : Fin n → ℝ)

/-- `rep` sends the Haar measure of the torus to the Lebesgue measure of the unit cube. -/
private theorem measurePreserving_rep :
    MeasurePreserving (rep (n := n)) volume (volume.restrict (unitCube n)) := by
  set Qc : Set (E n) := WithLp.ofLp ⁻¹' (univ.pi fun _ : Fin n ↦ Icc (0 : ℝ) 1)
  have hae : unitCube n =ᵐ[volume] Qc := by
    have h := (PiLp.volume_preserving_ofLp (Fin n)).quasiMeasurePreserving.preimage_ae_eq
      (Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : Fin n ↦ (volume : Measure ℝ))
        (f := fun _ ↦ 0) (g := fun _ ↦ 1))
    rw [← pi_univ_Icc] at h
    have hc : unitCube n = WithLp.ofLp ⁻¹' (univ.pi fun _ : Fin n ↦ Ico (0 : ℝ) 1) := by
      ext u; simp only [unitCube, mem_ofPred_eq, mem_preimage, mem_univ_pi]
    rw [hc]
    exact h
  have hQm : MeasurableSet Qc :=
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage (by fun_prop)
  rw [Measure.restrict_congr_set hae]
  have h1 := (PiLp.volume_preserving_toLp (Fin n)).restrict_preimage hQm
  exact h1.comp TauCeti.UnitAddTorus.measurePreserving_coe_measurableEquivPiIoc

/-- The point `rep z` reduces to `z` modulo `ℤⁿ`. -/
private theorem coe_rep (z : UnitAddTorus (Fin n)) (i : Fin n) :
    ((rep z i : ℝ) : UnitAddCircle) = z i :=
  congrFun ((UnitAddTorus.measurableEquivPiIoc (0 : Fin n → ℝ)).symm_apply_apply z) i

/-- `rep` is a measurable embedding. -/
private theorem measurableEmbedding_rep : MeasurableEmbedding (rep (n := n)) :=
  (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding.comp
    TauCeti.UnitAddTorus.measurableEmbedding_coe_measurableEquivPiIoc

/-- The torus monomial of index `k` is the character `ξ ↦ e^{2πi⟪k, ξ⟫}` read in the unit cube. -/
private theorem mFourier_eq_fourierChar (k : Fin n → ℤ) (z : UnitAddTorus (Fin n)) :
    UnitAddTorus.mFourier k z = (Real.fourierChar ⟪latticePt k, rep z⟫ : ℂ) := by
  have h : ⟪latticePt k, rep z⟫ = ∑ i, (k i : ℝ) * rep z i := by
    simp [PiLp.inner_apply, latticePt_apply, mul_comm]
  rw [h, Real.fourierChar_apply]
  have h2 : ∀ i, AddCircle.fourier (k i) (z i)
      = Complex.exp (2 * Real.pi * Complex.I * k i * rep z i) := by
    intro i
    rw [← coe_rep z i, AddCircle.fourier_coe_apply]
    simp
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, h2]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The Fourier coefficients of a function on the torus are integrals over the unit cube. -/
private theorem mFourierCoeff_comp_rep (g : E n → ℂ) (m : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff (fun z ↦ g (rep z)) m
      = ∫ u in unitCube n, (Real.fourierChar ⟪latticePt (-m), u⟫ : ℂ) * g u := by
  rw [← (measurePreserving_rep (n := n)).integral_comp measurableEmbedding_rep]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [smul_eq_mul, mFourier_eq_fourierChar]

/-- Orthogonality of the characters on the unit cube. -/
private theorem setIntegral_unitCube_fourierChar (k : Fin n → ℤ) :
    ∫ u in unitCube n, (Real.fourierChar ⟪latticePt k, u⟫ : ℂ) = if k = 0 then 1 else 0 := by
  have h := mFourierCoeff_comp_rep (fun _ : E n ↦ (1 : ℂ)) (-k)
  rw [neg_neg] at h
  simp only [mul_one] at h
  rw [← h, TauCeti.UnitAddTorus.mFourierCoeff_const]
  simp [Pi.single_apply]

/-- A function whose periodization is one has the Fourier coefficients of the unit cube. -/
private theorem integral_fourierChar_mul_of_sum_eq_one {w : E n → ℂ} (hw : Integrable w)
    (T : Finset (Fin n → ℤ)) (hT : ∀ l ∉ T, ∀ u ∈ unitCube n, w (u + latticePt l) = 0)
    (hsum : ∀ᵐ u, u ∈ unitCube n → ∑ l ∈ T, w (u + latticePt l) = 1) (k : Fin n → ℤ) :
    ∫ ξ, (Real.fourierChar ⟪latticePt k, ξ⟫ : ℂ) * w ξ = if k = 0 then 1 else 0 := by
  rw [integral_eq_setIntegral_unitCube_sum (integrable_fourierChar_mul hw _) T
      fun l hl u hu ↦ by rw [hT l hl u hu, mul_zero],
    ← setIntegral_unitCube_fourierChar k]
  refine setIntegral_congr_ae measurableSet_unitCube ?_
  filter_upwards [hsum] with u hu huc
  simp only [fourierChar_inner_add_latticePt]
  rw [← Finset.mul_sum, hu huc, mul_one]

/-- If `K` hardly overlaps its translates, almost every point lies in at most one of them. -/
private theorem ae_add_latticePt_mem_unique
    (hov : ∀ k : Fin n → ℤ, k ≠ 0 → volume {x | x ∈ K ∧ x - latticePt k ∈ K} = 0) :
    ∀ᵐ u : E n, ∀ l l' : Fin n → ℤ, u + latticePt l ∈ K → u + latticePt l' ∈ K → l = l' := by
  refine ae_all_iff.2 fun l ↦ ae_all_iff.2 fun l' ↦ ?_
  by_cases h : l = l'
  · exact ae_of_all _ fun _ _ _ ↦ h
  have h1 := (measurePreserving_add_right (volume : Measure (E n))
    (latticePt l)).quasiMeasurePreserving.preimage_null (hov (l - l') (sub_ne_zero.2 h))
  refine measure_eq_zero_iff_ae_notMem.1 h1 |>.mono fun u hu hl hl' ↦ (hu ⟨hl, ?_⟩).elim
  have : u + latticePt l - latticePt (l - l') = u + latticePt l' := by
    rw [latticePt_sub]; abel
  rwa [this]

/-! ### Plancherel and Parseval -/

/-- Plancherel for the inverse Fourier integral of a function of `L¹ ∩ L²`. -/
private theorem fourierInv_memLp_two {F : E n → ℂ} (hF : Integrable F)
    (hF2 : MemLp F 2 volume) :
    MemLp (𝓕⁻ F) 2 volume ∧ eLpNorm (𝓕⁻ F) 2 volume = eLpNorm F 2 volume := by
  have h : 𝓕⁻ F = 𝓕 F ∘ Neg.neg := funext (Real.fourierInv_eq_fourier_neg F)
  have hn := Measure.measurePreserving_neg (volume : Measure (E n))
  have h2 := hF.memLp_fourier_two hF2
  rw [h]
  exact ⟨h2.comp_measurePreserving hn,
    (eLpNorm_comp_measurePreserving h2.aestronglyMeasurable hn).trans (hF.eLpNorm_fourier_two_eq
      hF2)⟩

/-- The value of `𝓕⁻ F` at a lattice point as an integral against a lattice character. -/
private theorem fourierInv_latticePt (F : E n → ℂ) (k : Fin n → ℤ) :
    𝓕⁻ F (latticePt k) = ∫ ξ, (Real.fourierChar ⟪latticePt k, ξ⟫ : ℂ) * F ξ := by
  rw [Real.fourierInv_eq]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp only [real_inner_comm ξ, Circle.smul_def, smul_eq_mul]

/-- The samples of `𝓕⁻ (F (· + k) - F)` vanish. -/
private theorem integral_fourierChar_mul_add_latticePt (F : E n → ℂ) (k m : Fin n → ℤ) :
    ∫ ξ, (Real.fourierChar ⟪latticePt m, ξ⟫ : ℂ) * F (ξ + latticePt k)
      = ∫ ξ, (Real.fourierChar ⟪latticePt m, ξ⟫ : ℂ) * F ξ := by
  rw [← integral_add_right_eq_self
    (fun ξ ↦ (Real.fourierChar ⟪latticePt m, ξ⟫ : ℂ) * F ξ) (latticePt k)]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp only [fourierChar_inner_add_latticePt]

/-- Parseval on the torus, for a function whose support hardly overlaps its translates. -/
private theorem hasSum_sq_norm_fourierInv_latticePt (hK : IsCompact K)
    (hov : ∀ k : Fin n → ℤ, k ≠ 0 → volume {x | x ∈ K ∧ x - latticePt k ∈ K} = 0)
    {F : E n → ℂ} (hF : Integrable F) (hF2 : MemLp F 2 volume) (hFK : ∀ ξ ∉ K, F ξ = 0) :
    HasSum (fun k : Fin n → ℤ ↦ ‖𝓕⁻ F (latticePt k)‖ ^ 2) (∫ ξ, ‖F ξ‖ ^ 2) := by
  obtain ⟨T, hT⟩ := exists_finset_translate (n := n) hK.isBounded isBounded_unitCube
  have hT0 : ∀ l ∉ T, ∀ u ∈ unitCube n, F (u + latticePt l) = 0 := fun l hl u hu ↦
    hFK _ (hT l hl u hu)
  set P : E n → ℂ := fun u ↦ ∑ l ∈ T, F (u + latticePt l) with hP
  have hPmem : MemLp P 2 (volume.restrict (unitCube n)) :=
    (memLp_finsetSum T fun l _ ↦ hF2.comp_measurePreserving
      (measurePreserving_add_right volume (latticePt l))).restrict _
  have hGmem : MemLp (fun z ↦ P (rep z)) 2 volume :=
    hPmem.comp_measurePreserving measurePreserving_rep
  have hcoeff : ∀ m, UnitAddTorus.mFourierCoeff (fun z ↦ P (rep z)) m
      = 𝓕⁻ F (latticePt (-m)) := by
    intro m
    rw [mFourierCoeff_comp_rep, fourierInv_latticePt,
      integral_eq_setIntegral_unitCube_sum (integrable_fourierChar_mul hF _) T
        fun l hl u hu ↦ by rw [hT0 l hl u hu, mul_zero]]
    refine setIntegral_congr_fun measurableSet_unitCube fun u _ ↦ ?_
    simp only [fourierChar_inner_add_latticePt, hP, Finset.mul_sum]
  have hnorm : ∫ z, ‖P (rep z)‖ ^ 2 = ∫ ξ, ‖F ξ‖ ^ 2 := by
    have hFsq : Integrable fun ξ ↦ ‖F ξ‖ ^ 2 := hF2.integrable_norm_pow two_ne_zero
    rw [(measurePreserving_rep (n := n)).integral_comp measurableEmbedding_rep
        (fun u ↦ ‖P u‖ ^ 2),
      integral_eq_setIntegral_unitCube_sum hFsq T fun l hl u hu ↦ by simp [hT0 l hl u hu]]
    refine setIntegral_congr_ae measurableSet_unitCube ?_
    filter_upwards [ae_add_latticePt_mem_unique hov] with u hu _
    have hmem : ∀ l, F (u + latticePt l) ≠ 0 → u + latticePt l ∈ K := fun l h ↦
      not_not.1 fun h' ↦ h (hFK _ h')
    by_cases hex : ∃ l ∈ T, F (u + latticePt l) ≠ 0
    · obtain ⟨l, hl, h0⟩ := hex
      have hz : ∀ l' ∈ T, l' ≠ l → F (u + latticePt l') = 0 := fun l' _ hne ↦
        not_not.1 fun h' ↦ hne (hu l' l (hmem _ h') (hmem _ h0))
      simp only [hP]
      rw [Finset.sum_eq_single_of_mem l hl hz,
        Finset.sum_eq_single_of_mem l hl fun l' hl' hne ↦ by simp [hz l' hl' hne]]
    · push Not at hex
      simp only [hP]
      rw [Finset.sum_eq_zero hex, Finset.sum_eq_zero fun l hl ↦ by simp [hex l hl]]
      simp
  have h : HasSum (fun m ↦ ‖UnitAddTorus.mFourierCoeff (fun z ↦ P (rep z)) m‖ ^ 2)
      (∫ z, ‖P (rep z)‖ ^ 2) := by
    have h := UnitAddTorus.hasSum_sq_mFourierCoeff (hGmem.toLp _)
    rw [TauCeti.UnitAddTorus.mFourierCoeff_congr_ae hGmem.coeFn_toLp] at h
    convert h using 1
    exact integral_congr_ae (by filter_upwards [hGmem.coeFn_toLp] with z hz; rw [hz])
  rw [hnorm] at h
  simp only [hcoeff] at h
  exact (Equiv.neg (Fin n → ℤ)).hasSum_iff.1 h

/-- If `K` hardly overlaps its translates and `F ∈ L¹ ∩ L²` vanishes off `K`, then the `ℓ²` norm of
the samples of `𝓕⁻ F` on `ℤⁿ` is the `L²` norm of `𝓕⁻ F`. -/
private theorem sampleNorm_two_fourierInv (hK : IsCompact K)
    (hov : ∀ k : Fin n → ℤ, k ≠ 0 → volume {x | x ∈ K ∧ x - latticePt k ∈ K} = 0)
    {F : E n → ℂ} (hF : Integrable F) (hF2 : MemLp F 2 volume) (hFK : ∀ ξ ∉ K, F ξ = 0) :
    sampleNorm 2 (lattice n) (𝓕⁻ F) = eLpNorm (𝓕⁻ F) 2 volume := by
  have hsq : ∀ x : ℂ, ‖x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖x‖ ^ 2) := by
    intro x
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    norm_cast
  rw [(fourierInv_memLp_two hF hF2).2, sampleNorm_lattice,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (by exact .of_discrete),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hF2.aestronglyMeasurable]
  congr 1
  have h := hasSum_sq_norm_fourierInv_latticePt hK hov hF hF2 hFK
  simp only [ENNReal.toReal_ofNat, hsq, lintegral_count]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) h.summable, h.tsum_eq,
    ofReal_integral_eq_lintegral_ofReal (hF2.integrable_norm_pow two_ne_zero)
      (ae_of_all _ fun _ ↦ by positivity)]

/-! ### Translates of Schwartz functions -/

/-- The pairing of `𝓕 f` with a translate of `φ` off the spectrum vanishes. -/
private theorem integral_mul_fourier_fourierChar_eq_zero (hp : 1 ≤ p) {f : E n → ℂ}
    (hf : f ∈ PW p K) (φ : 𝓢(E n, ℂ)) (j : Fin n → ℤ)
    (h : ∀ ξ, ξ - latticePt j ∈ tsupport φ → ξ ∉ K) :
    ∫ y, f y * (𝓕 (φ : E n → ℂ) y * Real.fourierChar (-⟪y, latticePt j⟫)) = 0 := by
  have hmod : ∀ y, 𝓕 (φ : E n → ℂ) y * Real.fourierChar (-⟪y, latticePt j⟫)
      = 𝓕 (φ.compSubConstCLM ℂ (latticePt j) : E n → ℂ) y := fun y ↦ by
    rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe,
      SchwartzMap.fourier_compSubConstCLM_apply, Circle.smul_def, smul_eq_mul,
      real_inner_comm, mul_comm]
  simp only [hmod]
  have hsupp : tsupport (φ.compSubConstCLM ℂ (latticePt j))
      ⊆ (fun ξ ↦ ξ - latticePt j) ⁻¹' tsupport φ := by
    refine closure_minimal (fun ξ hξ ↦ ?_)
      ((isClosed_tsupport _).preimage (continuous_sub_right _))
    rw [Function.mem_support, SchwartzMap.compSubConstCLM_apply] at hξ
    exact subset_tsupport _ hξ
  exact hf.2.2.integral_eq_zero hp hf.2.1 _
    (Set.disjoint_left.2 fun ξ hξ ↦ h ξ (hsupp hξ))

/-! ### The lemmas of the paper -/

/-- Aliasing: if `K ∩ (K + k)` has interior points, a function of `E_K^p` vanishes on `ℤⁿ`. -/
theorem exists_aliasing (hp : p ≠ 0) {k : Fin n → ℤ} (hk : k ≠ 0)
    (h : (interior {x | x ∈ K ∧ x - latticePt k ∈ K}).Nonempty) :
    ∃ f ∈ PW p K, f ≠ 0 ∧ ∀ x ∈ lattice n, f x = 0 := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  set ρ : ℝ := min r (1 / 2) 
  have hρ0 : 0 < ρ := lt_min hr one_half_pos
  let b : ContDiffBump c := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
  set F : E n → ℂ := fun ξ ↦ (b ξ : ℂ) with hF
  have hFc : HasCompactSupport F := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hFs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F := Complex.ofRealCLM.contDiff.comp b.contDiff
  set φ : 𝓢(E n, ℂ) := hFc.toSchwartzMap hFs with hφ
  set ψ : 𝓢(E n, ℂ) := φ.compSubConstCLM ℂ (-latticePt k) - φ with hψ
  have hψa : ∀ ξ, ψ ξ = F (ξ + latticePt k) - F ξ := by
    intro ξ
    simp [hψ, hφ, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]
  have hFK : ∀ ξ, F ξ ≠ 0 → ξ ∈ Metric.closedBall c (ρ / 2) := by
    intro ξ hξ
    have hb : ξ ∈ Function.support b := fun h0 ↦ hξ (by simp [hF, h0])
    rw [b.support_eq] at hb
    exact Metric.ball_subset_closedBall hb
  have hsub : Metric.closedBall c (ρ / 2) ⊆ {x | x ∈ K ∧ x - latticePt k ∈ K} := by
    refine (Metric.closedBall_subset_ball ?_).trans (hball.trans interior_subset)
    exact (half_lt_self hρ0).trans_le (min_le_left _ _)
  have htψ : tsupport ψ ⊆ K := by
    have hcl : tsupport ψ ⊆
        (fun ξ ↦ ξ + latticePt k) ⁻¹' Metric.closedBall c (ρ / 2) ∪
          Metric.closedBall c (ρ / 2) := by
      refine closure_minimal (fun ξ hξ ↦ ?_)
        ((Metric.isClosed_closedBall.preimage (by fun_prop)).union Metric.isClosed_closedBall)
      rw [Function.mem_support, hψa] at hξ
      by_cases h0 : F ξ = 0
      · rw [h0, sub_zero] at hξ
        exact Or.inl (hFK _ hξ)
      · exact Or.inr (hFK _ h0)
    refine hcl.trans (union_subset (fun ξ hξ ↦ ?_) fun ξ hξ ↦ (hsub hξ).1)
    simpa using (hsub hξ).2
  refine ⟨𝓕⁻ (ψ : E n → ℂ), fourierInv_mem_PW ψ htψ hp, fun h0 ↦ ?_, ?_⟩
  · have h1 : 𝓕⁻ ψ = (0 : 𝓢(E n, ℂ)) :=
      SchwartzMap.ext fun x ↦ by rw [SchwartzMap.fourierInv_coe, h0]; rfl
    have h2 : ψ = 0 := by
      have := congrArg (SchwartzMap.fourierTransformCLM ℂ) h1
      rwa [SchwartzMap.fourierTransformCLM_apply, FourierTransform.fourier_fourierInv_eq,
        map_zero] at this
    have h3 := hψa c
    rw [h2] at h3
    have hFc1 : F c = 1 := by
      simp [hF, b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
    have hFck : F (c + latticePt k) = 0 := by
      by_contra hne
      have h4 := Metric.mem_closedBall.1 (hFK _ hne)
      rw [dist_self_add_left] at h4
      have h5 : ρ ≤ 1 / 2 := min_le_right _ _
      linarith [one_le_norm_latticePt hk]
    rw [hFc1, hFck] at h3
    simp at h3
  · rintro x ⟨m, rfl⟩
    have hFi : Integrable F := φ.integrable
    rw [fourierInv_latticePt]
    simp only [hψa, mul_sub]
    rw [integral_sub (integrable_fourierChar_mul (hFi.comp_add_right _) _)
      (integrable_fourierChar_mul hFi _), integral_fourierChar_mul_add_latticePt, sub_self]

/-- **Lemma 2.5 (a)**: if `∂K` is a null set and `ℤⁿ` is sampling for `E_K^p`, then `K` and `K + k`
overlap in a null set for every `k ≠ 0`. -/
theorem volume_inter_eq_zero_of_isSampling (hp : 1 ≤ p) (hK : IsCompact K)
    (hb : volume (frontier K) = 0) (h : IsSampling p K (lattice n)) {k : Fin n → ℤ} (hk : k ≠ 0) :
    volume {x | x ∈ K ∧ x - latticePt k ∈ K} = 0 := by
  by_contra hne
  set S : Set (E n) := {x | x ∈ K ∧ x - latticePt k ∈ K}
  have hSc : IsClosed S :=
    hK.isClosed.inter (hK.isClosed.preimage (continuous_sub_right (latticePt k)))
  have hint : (interior S).Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro he
    have h1 : S ⊆ frontier S := by
      rw [hSc.frontier_eq, he, sdiff_empty]
    have h2 : frontier S ⊆ frontier K ∪ (fun x ↦ x - latticePt k) ⁻¹' frontier K := by
      refine (frontier_inter_subset K ((fun x ↦ x - latticePt k) ⁻¹' K)).trans ?_
      have h3 := (continuous_sub_right (latticePt k)).frontier_preimage_subset K
      exact union_subset (inter_subset_left.trans subset_union_left)
        (inter_subset_right.trans (h3.trans subset_union_right))
    have h4 : volume ((fun x ↦ x - latticePt k) ⁻¹' frontier K) = 0 := by
      simp only [sub_eq_add_neg]
      rw [measure_preimage_add_right]
      exact hb
    exact hne (measure_mono_null (h1.trans h2) (measure_union_null hb h4))
  obtain ⟨f, hf, hf0, hfl⟩ := exists_aliasing (zero_lt_one.trans_le hp).ne' hk hint
  obtain ⟨C, hC⟩ := h
  have hs : sampleNorm p (lattice n) f = 0 := by
    have : (fun x : lattice n ↦ f x) = 0 := funext fun x ↦ hfl x x.property
    rw [sampleNorm, this, eLpNorm_zero]
  have h0 := hC f hf
  rw [hs, mul_zero, nonpos_iff_eq_zero,
    eLpNorm_eq_zero_iff (zero_lt_one.trans_le hp).ne'] at h0
  exact hf0 ((hf.1.ae_eq_iff_eq volume continuous_const).1 h0)

/-- **Lemma 2.5 (b)**: if `K` is disjoint from its translates `K + k`, `k ≠ 0`, then `ℤⁿ` is
sampling for `E_K^p`. -/
theorem isSampling_of_disjoint (hp : 1 ≤ p) (hK : IsCompact K)
    (h : ∀ k : Fin n → ℤ, k ≠ 0 → ∀ x ∈ K, x - latticePt k ∉ K) :
    IsSampling p K (lattice n) := by
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_ball 0
  obtain ⟨T, hT⟩ := exists_finset_translate (n := n) hK.isBounded
    (Metric.isBounded_ball (x := 0) (r := R))
  set U : Set (E n) := Metric.ball 0 R ∩ ⋂ k ∈ T.erase 0, ((fun x ↦ x + latticePt k) ⁻¹' K)ᶜ
  have hUo : IsOpen U :=
    Metric.isOpen_ball.inter (isOpen_biInter_finset fun k _ ↦
      (hK.isClosed.preimage
        (by fun_prop : Continuous fun x : E n ↦ x + latticePt k)).isOpen_compl)
  have hUK : ∀ k : Fin n → ℤ, k ≠ 0 → ∀ x ∈ U, x + latticePt k ∉ K := by
    intro k hk x hx
    by_cases hkT : k ∈ T
    · exact mem_iInter₂.1 hx.2 k (Finset.mem_erase.2 ⟨hk, hkT⟩)
    · exact hT k hkT x hx.1
  have hKU : K ⊆ U := by
    refine fun x hx ↦ ⟨hKR hx, mem_iInter₂.2 fun k hk hxk ↦ ?_⟩
    refine h (-k) (neg_ne_zero.2 (Finset.mem_erase.1 hk).1) x hx ?_
    rwa [latticePt_neg, sub_neg_eq_add]
  obtain ⟨θ, -, hθU, hθ1⟩ := exists_reproducing hK hUo hKU
  obtain ⟨C, hC⟩ := exists_eLpNorm_synth_le (n := n) hp θ
  obtain ⟨C', hC'⟩ := exists_sampleNorm_le hp hK (isSeparatedFor_lattice (n := n))
  refine ⟨C, fun f hf ↦ ?_⟩
  set a : (Fin n → ℤ) → ℂ := fun k ↦ f (latticePt k) with ha
  have hamem : MemLp a p Measure.count := by
    refine (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).2 ?_
    rw [ha, ← sampleNorm_lattice]
    exact (hC' f hf).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.2.1.eLpNorm_lt_top)
  have hsynth : f = synth θ a := by
    funext x
    set θx : 𝓢(E n, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.neg ℝ) (θ.compSubConstCLM ℂ (-x)) with hθx
    have hθxa : ∀ y, θx y = θ (x - y) := by
      intro y
      simp [hθx, SchwartzMap.compSubConstCLM_apply, sub_eq_add_neg, add_comm]
    set φ : 𝓢(E n, ℂ) := 𝓕⁻ θx with hφ
    have hFφ : 𝓕 (φ : E n → ℂ) = fun y ↦ θ (x - y) := by
      rw [← SchwartzMap.fourier_coe, hφ, FourierTransform.fourier_fourierInv_eq]
      exact funext hθxa
    have hφa : ∀ ξ, φ ξ = (Real.fourierChar ⟪x, ξ⟫ : ℂ) * 𝓕 (θ : E n → ℂ) ξ := by
      intro ξ
      rw [hφ, SchwartzMap.fourierInv_coe, Real.fourierInv_eq, Real.fourier_eq,
        ← integral_sub_left_eq_self (fun v ↦ Real.fourierChar ⟪v, ξ⟫ • θx v) volume x,
        ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      simp only [hθxa, sub_sub_cancel, Circle.smul_def, smul_eq_mul]
      rw [inner_sub_left, sub_eq_add_neg, AddChar.map_add_eq_mul, Circle.coe_mul, mul_assoc]
    have hzero : ∀ j : Fin n → ℤ, j ≠ 0 →
        ∫ y, f y * (𝓕 (φ : E n → ℂ) y * Real.fourierChar (-⟪y, latticePt j⟫)) = 0 := by
      intro j hj
      refine integral_mul_fourier_fourierChar_eq_zero hp hf φ j fun ξ hξ hξK ↦ ?_
      have hsupp : tsupport φ ⊆ tsupport (𝓕 (θ : E n → ℂ)) := by
        refine closure_minimal (fun η hη ↦ ?_) (isClosed_tsupport _)
        rw [Function.mem_support, hφa] at hη
        exact subset_tsupport _ (right_ne_zero_of_mul hη)
      have := hUK j hj _ (hθU (hsupp hξ))
      rw [sub_add_cancel] at this
      exact this hξK
    have hP := integral_mul_fourier_eq_tsum hp hK hf φ
    rw [tsum_eq_single 0 hzero] at hP
    simp only [hFφ, latticePt_zero, inner_zero_right, neg_zero, AddChar.map_zero_eq_one,
      Circle.coe_one, mul_one] at hP
    rw [eq_integral_of_mem_PW hp hf θ hθ1 x, ← hP]
    rfl
  rw [sampleNorm_lattice]
  calc eLpNorm f p volume = eLpNorm (synth θ a) p volume := by rw [← hsynth]
    _ ≤ C * eLpNorm a p Measure.count := hC a hamem

/-- For every compact `K`, `ℤⁿ` is sampling for `E_K^2` if and only if `K` and `K + k` overlap in a
null set for every `k ≠ 0` (condition (2.6)). -/
theorem isSampling_two_iff (hK : IsCompact K) :
    IsSampling 2 K (lattice n) ↔
      ∀ k : Fin n → ℤ, k ≠ 0 → volume {x | x ∈ K ∧ x - latticePt k ∈ K} = 0 := by
  refine ⟨fun h k hk ↦ ?_, fun hov ↦ ⟨1, fun f hf ↦ ?_⟩⟩
  swap
  · obtain ⟨F, hF2, hF, hFK, rfl⟩ := exists_eq_fourierInv_of_mem_PW one_le_two le_rfl hK hf
    rw [sampleNorm_two_fourierInv hK hov hF hF2 hFK, ENNReal.coe_one, one_mul]
  by_contra hne
  set S : Set (E n) := {x | x ∈ K ∧ x - latticePt k ∈ K}
  have hSm : MeasurableSet S :=
    (hK.isClosed.inter (hK.isClosed.preimage (continuous_sub_right (latticePt k)))).measurableSet
  obtain ⟨x, -, hx⟩ := exists_mem_forall_mem_nhdsWithin_pos_measure hne
  set S' : Set (E n) := S ∩ Metric.ball x (1 / 3)
  have hS'm : MeasurableSet S' := hSm.inter measurableSet_ball
  have hS'pos : volume S' ≠ 0 :=
    (hx S' (inter_mem_nhdsWithin S (Metric.ball_mem_nhds x (by norm_num)))).ne'
  have hS'fin : volume S' ≠ ∞ :=
    ((measure_mono (show S' ⊆ K from fun _ h ↦ h.1.1)).trans_lt hK.measure_lt_top).ne
  set G : E n → ℂ := S'.indicator 1 with hG
  have hGi : Integrable G := (integrable_indicator_iff hS'm).2 (integrableOn_const hS'fin)
  have hG2 : MemLp G 2 volume := memLp_indicator_const 2 hS'm.nullMeasurableSet 1 (Or.inr hS'fin)
  set F : E n → ℂ := fun ξ ↦ G ξ - G (ξ + latticePt k) with hF
  have hFi : Integrable F := hGi.sub (hGi.comp_add_right _)
  have hF2 : MemLp F 2 volume :=
    hG2.sub (hG2.comp_measurePreserving (measurePreserving_add_right volume (latticePt k)))
  have hFK : ∀ ξ ∉ K, F ξ = 0 := by
    intro ξ hξ
    have h1 : ξ ∉ S' := fun h ↦ hξ h.1.1
    have h2 : ξ + latticePt k ∉ S' := fun h ↦ hξ (by simpa using h.1.2)
    simp [hF, hG, h1, h2]
  have hPW : 𝓕⁻ F ∈ PW 2 K :=
    ⟨hFi.continuous_fourierInv, (fourierInv_memLp_two hFi hF2).1,
      hasSpectrumIn_fourierInv hFi (ae_of_all _ hFK)⟩
  have hsample : sampleNorm 2 (lattice n) (𝓕⁻ F) = 0 := by
    have : (fun y : lattice n ↦ 𝓕⁻ F y) = 0 := by
      funext ⟨y, m, hm⟩
      subst hm
      rw [Pi.zero_apply, fourierInv_latticePt]
      simp only [hF, mul_sub]
      rw [integral_sub (integrable_fourierChar_mul hGi _)
        (integrable_fourierChar_mul (hGi.comp_add_right _) _),
        integral_fourierChar_mul_add_latticePt, sub_self]
    rw [sampleNorm, this, eLpNorm_zero]
  obtain ⟨C, hC⟩ := h
  have h0 := hC _ hPW
  rw [hsample, mul_zero, nonpos_iff_eq_zero, (fourierInv_memLp_two hFi hF2).2,
    eLpNorm_eq_zero_iff two_ne_zero] at h0
  refine hS'pos (measure_mono_null (fun ξ hξ ↦ ?_) (ae_iff.1 h0))
  have h2 : ξ + latticePt k ∉ S' := by
    intro h
    have h3 := Metric.mem_ball.1 h.2
    have h4 := Metric.mem_ball.1 hξ.2
    have h5 := dist_triangle_right (ξ + latticePt k) ξ x
    rw [dist_self_add_left] at h5
    linarith [one_le_norm_latticePt hk]
  simp [hF, hG, hξ, h2]

/-- If `K` is a compact fundamental domain, then `‖f|ℤⁿ‖_2 = ‖f‖_2` for every `f ∈ E_K^2`. -/
theorem sampleNorm_two_eq (hK : IsCompact K) (hf : IsFundDomain K) {f : E n → ℂ}
    (h : f ∈ PW 2 K) : sampleNorm 2 (lattice n) f = eLpNorm f 2 volume := by
  obtain ⟨F, hF2, hF, hFK, rfl⟩ := exists_eq_fourierInv_of_mem_PW one_le_two le_rfl hK h
  exact sampleNorm_two_fourierInv hK hf.2 hF hF2 hFK

/-- The integrals of the characters of `ℤⁿ` over a compact fundamental domain are those over the
unit cube: `1` for the trivial character and `0` for the others. -/
theorem setIntegral_fourierChar_of_isFundDomain (hK : IsCompact K) (hf : IsFundDomain K)
    (k : Fin n → ℤ) :
    ∫ ξ in K, (Real.fourierChar ⟪latticePt k, ξ⟫ : ℂ) = if k = 0 then 1 else 0 := by
  obtain ⟨T, hT⟩ := exists_finset_translate (n := n) hK.isBounded isBounded_unitCube
  have hKm := hK.isClosed.measurableSet
  set w : E n → ℂ := K.indicator 1 with hw
  have hwi : Integrable w :=
    (integrable_indicator_iff hKm).2 (integrableOn_const hK.measure_lt_top.ne)
  have hT0 : ∀ l ∉ T, ∀ u ∈ unitCube n, w (u + latticePt l) = 0 := fun l hl u hu ↦
    indicator_of_notMem (hT l hl u hu) _
  have hsum : ∀ᵐ u : E n, u ∈ unitCube n → ∑ l ∈ T, w (u + latticePt l) = 1 := by
    filter_upwards [hf.1, ae_add_latticePt_mem_unique hf.2] with u hex huniq huc
    obtain ⟨m, hm⟩ := hex
    have hm' : u + latticePt (-m) ∈ K := by rwa [latticePt_neg, ← sub_eq_add_neg]
    have hmT : -m ∈ T := not_not.1 fun h ↦ hT _ h u huc hm'
    rw [Finset.sum_eq_single_of_mem (-m) hmT, hw, indicator_of_mem hm', Pi.one_apply]
    exact fun l _ hne ↦ indicator_of_notMem (fun h ↦ hne (huniq l (-m) h hm')) _
  rw [← integral_fourierChar_mul_of_sum_eq_one hwi T hT0 hsum k, ← integral_indicator hKm]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  by_cases h : ξ ∈ K <;> simp [hw, h]

/-- **Lemma 2.6 (a)**, for every compact set: if `ℤⁿ` is interpolating for `E_K^p`, the translates
`K + k` cover the space. -/
theorem exists_sub_mem_of_isInterpolating (hp : 1 ≤ p) (hK : IsCompact K)
    (h : IsInterpolating p K (lattice n)) (x : E n) : ∃ k : Fin n → ℤ, x - latticePt k ∈ K := by
  by_contra hx
  push Not at hx
  obtain ⟨T, hT⟩ := exists_finset_translate (n := n) hK.isBounded
    (Metric.isBounded_ball (x := x) (r := 1))
  set V : Set (E n) := Metric.ball x 1 ∩ ⋂ k ∈ T, ((fun y ↦ y + latticePt k) ⁻¹' K)ᶜ
  have hVo : IsOpen V :=
    Metric.isOpen_ball.inter (isOpen_biInter_finset fun k _ ↦
      (hK.isClosed.preimage
        (by fun_prop : Continuous fun y : E n ↦ y + latticePt k)).isOpen_compl)
  have hxV : x ∈ V := by
    refine ⟨Metric.mem_ball_self one_pos, mem_iInter₂.2 fun k _ hk ↦ hx (-k) ?_⟩
    rwa [latticePt_neg, sub_neg_eq_add]
  have hVK : ∀ k : Fin n → ℤ, ∀ y ∈ V, y - latticePt k ∉ K := by
    intro k y hy
    rw [sub_eq_add_neg, ← latticePt_neg]
    by_cases hkT : -k ∈ T
    · exact mem_iInter₂.1 hy.2 _ hkT
    · exact hT _ hkT y hy.1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hVo x hxV
  let b : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hbc : HasCompactSupport fun y ↦ (b y : ℂ) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hbs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun y ↦ (b y : ℂ) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  set φ : 𝓢(E n, ℂ) := hbc.toSchwartzMap hbs
  have hφa : ∀ y, φ y = (b y : ℂ) := fun _ ↦ rfl
  have hφs : tsupport φ ⊆ V := by
    change tsupport (Complex.ofReal ∘ b) ⊆ V
    refine (tsupport_comp_subset Complex.ofReal_zero b).trans ?_
    rw [b.tsupport_eq]
    exact (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  set a : (Fin n → ℤ) → ℂ := fun k ↦ conj (𝓕 (φ : E n → ℂ) (latticePt k)) with ha
  have hsumnorm : Summable fun k : Fin n → ℤ ↦ ‖𝓕 (φ : E n → ℂ) (latticePt k)‖ := by
    have h1 := summable_norm_latticePt (𝓕 φ) 0
    simpa only [zero_add, SchwartzMap.fourier_coe] using h1
  have ha1 : Memℓp a 1 := by
    refine memℓp_gen (hsumnorm.congr fun k ↦ ?_)
    simp [ha]
  have hamem : MemLp a p Measure.count :=
    memLp_count_iff.2 ⟨ha1.of_exponent_ge hp, (countable_range a).isSeparable⟩
  obtain ⟨f, hf, hfa⟩ := isInterpolating_lattice_iff.1 h a hamem
  have hP := integral_mul_fourier_eq_tsum hp hK hf φ
  have hzero : ∀ j : Fin n → ℤ,
      ∫ y, f y * (𝓕 (φ : E n → ℂ) y * Real.fourierChar (-⟪y, latticePt j⟫)) = 0 := by
    intro j
    refine integral_mul_fourier_fourierChar_eq_zero hp hf φ j fun ξ hξ hξK ↦ ?_
    have h1 := hVK (-j) _ (hφs hξ)
    rw [latticePt_neg, sub_neg_eq_add, sub_add_cancel] at h1
    exact h1 hξK
  simp only [hzero, tsum_zero] at hP
  have hterm : ∀ k, f (latticePt k) * 𝓕 (φ : E n → ℂ) (latticePt k)
      = ((‖𝓕 (φ : E n → ℂ) (latticePt k)‖ ^ 2 : ℝ) : ℂ) := by
    intro k
    rw [hfa, ha, Complex.conj_mul']
    push_cast
    rfl
  simp only [hterm] at hP
  have hsumsq : Summable fun k : Fin n → ℤ ↦ ‖𝓕 (φ : E n → ℂ) (latticePt k)‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (hsumnorm.mul_left (∑' k, ‖𝓕 (φ : E n → ℂ) (latticePt k)‖))
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hsumnorm.le_tsum k fun _ _ ↦ norm_nonneg _)
      (norm_nonneg _)
  rw [← Complex.ofReal_tsum, Complex.ofReal_eq_zero] at hP
  have hsq0 := (hasSum_zero_iff_of_nonneg fun k : Fin n → ℤ ↦
    sq_nonneg ‖𝓕 (φ : E n → ℂ) (latticePt k)‖).1 (hP ▸ hsumsq.hasSum)
  have hF0 : ∀ k : Fin n → ℤ, 𝓕 (φ : E n → ℂ) (latticePt k) = 0 := fun k ↦ by
    simpa using congrFun hsq0 k
  have hPo := tsum_latticePt_eq φ x
  simp only [hF0, zero_mul, tsum_zero] at hPo
  have hsum : Summable fun k : Fin n → ℤ ↦ b (x + latticePt k) := by
    refine (summable_norm_latticePt φ x).congr fun k ↦ ?_
    rw [hφa, Complex.norm_real, Real.norm_of_nonneg b.nonneg]
  simp only [hφa] at hPo
  rw [← Complex.ofReal_tsum, Complex.ofReal_eq_zero] at hPo
  have h1 := hsum.le_tsum 0 fun _ _ ↦ b.nonneg
  rw [hPo, latticePt_zero, add_zero,
    b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)] at h1
  exact not_le.2 one_pos h1

/-- First part of the proof of Lemma 2.6 (b): if the translates of `interior K` cover the space,
there is a smooth `ψ ≥ 0`, supported in a compact subset of `interior K`, such that every point has
a lattice translate where `ψ` is positive. -/
private theorem exists_contDiff_pos_translate
    (h : ∀ x : E n, ∃ k : Fin n → ℤ, x - latticePt k ∈ interior K) :
    ∃ (ψ : E n → ℝ) (L : Set (E n)), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ (∀ y, 0 ≤ ψ y) ∧
      IsCompact L ∧ L ⊆ interior K ∧ (∀ y ∉ L, ψ y = 0) ∧
      ∀ u, ∃ m : Fin n → ℤ, 0 < ψ (u + latticePt m) := by
  choose kx hkx using h
  have hrx : ∀ x, ∃ r > 0, Metric.ball (x - latticePt (kx x)) r ⊆ interior K := fun x ↦
    Metric.isOpen_iff.1 isOpen_interior _ (hkx x)
  choose r hr hrK using hrx
  let b : (x : E n) → ContDiffBump (x - latticePt (kx x)) := fun x ↦
    ⟨r x / 4, r x / 2, div_pos (hr x) four_pos, by linarith [hr x]⟩
  obtain ⟨t, -, ht⟩ := (isCompact_closedBall (0 : E n) n).elim_nhds_subcover
    (fun x ↦ Metric.ball x (r x / 4))
    fun x _ ↦ Metric.ball_mem_nhds x (div_pos (hr x) four_pos)
  set ψ : E n → ℝ := fun y ↦ ∑ x ∈ t, b x y
  have hψ0 : ∀ y, 0 ≤ ψ y := fun y ↦ Finset.sum_nonneg fun x _ ↦ (b x).nonneg
  have hψs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ :=
    ContDiff.sum fun x _ ↦ (b x).contDiff
  set L : Set (E n) := ⋃ x ∈ t, Metric.closedBall (x - latticePt (kx x)) (r x / 2)
  have hLc : IsCompact L := t.isCompact_biUnion fun x _ ↦ isCompact_closedBall _ _
  have hLK : L ⊆ interior K := iUnion₂_subset fun x _ ↦
    (Metric.closedBall_subset_ball (half_lt_self (hr x))).trans (hrK x)
  have hψL : ∀ y ∉ L, ψ y = 0 := by
    intro y hy
    refine Finset.sum_eq_zero fun x hx ↦ (b x).zero_of_le_dist ?_
    by_contra hlt
    exact hy (mem_biUnion hx (Metric.mem_closedBall.2 (not_le.1 hlt).le))
  have hψpos : ∀ u : E n, ∃ m : Fin n → ℤ, 0 < ψ (u + latticePt m) := by
    intro u
    set m : Fin n → ℤ := fun i ↦ ⌊u i⌋
    have hmQ : u - latticePt m ∈ Metric.closedBall (0 : E n) n :=
      mem_closedBall_zero_iff.2 (norm_le_of_mem_unitCube (sub_floor_mem_unitCube u))
    obtain ⟨x, hx, hux⟩ := mem_iUnion₂.1 (ht hmQ)
    refine ⟨-m - kx x, one_pos.trans_le ?_⟩
    have h1 : b x (u + latticePt (-m - kx x)) = 1 := by
      refine (b x).one_of_mem_closedBall (Metric.mem_closedBall.2 ?_)
      have : u + latticePt (-m - kx x) = (u - latticePt m) - latticePt (kx x) := by
        rw [latticePt_sub, latticePt_neg]; abel
      rw [this, dist_sub_right]
      exact (Metric.mem_ball.1 hux).le
    rw [← h1]
    exact Finset.single_le_sum (f := fun x' ↦ b x' (u + latticePt (-m - kx x)))
      (fun x' _ ↦ (b x').nonneg) hx
  exact ⟨ψ, L, hψs, hψ0, hLc, hLK, hψL, hψpos⟩

/-- Division by the periodization: `ψ` as above gives a smooth function which vanishes off the same
compact set and whose lattice translates add up to one. -/
private theorem exists_contDiff_tsum_translate_eq_one {ψ : E n → ℝ} {L : Set (E n)}
    (hψs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψ0 : ∀ y, 0 ≤ ψ y) (hLc : IsCompact L)
    (hψL : ∀ y ∉ L, ψ y = 0) (hψpos : ∀ u, ∃ m : Fin n → ℤ, 0 < ψ (u + latticePt m)) :
    ∃ w : E n → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w ∧ (∀ y ∉ L, w y = 0) ∧
      ∀ u, ∑' m : Fin n → ℤ, w (u + latticePt m) = 1 := by
  have hloc : ∀ u₀ : E n, ∃ T : Finset (Fin n → ℤ), ∀ u ∈ Metric.ball u₀ 1, ∀ m ∉ T,
      ψ (u + latticePt m) = 0 := by
    intro u₀
    obtain ⟨T, hT⟩ := exists_finset_translate (n := n) hLc.isBounded
      (Metric.isBounded_ball (x := u₀) (r := 1))
    exact ⟨T, fun u hu m hm ↦ hψL _ (hT m hm u hu)⟩
  set P : E n → ℝ := fun u ↦ ∑' m : Fin n → ℤ, ψ (u + latticePt m) with hP
  have hPsum : ∀ u, Summable fun m : Fin n → ℤ ↦ ψ (u + latticePt m) := by
    intro u
    obtain ⟨T, hT⟩ := hloc u
    exact summable_of_ne_finset_zero (s := T)
      fun m hm ↦ hT u (Metric.mem_ball_self one_pos) m hm
  have hPs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) P := by
    refine contDiff_iff_contDiffAt.2 fun u₀ ↦ ?_
    obtain ⟨T, hT⟩ := hloc u₀
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun u ↦ ∑ m ∈ T, ψ (u + latticePt m) :=
      ContDiff.sum fun m _ ↦ hψs.comp (contDiff_id.add contDiff_const)
    refine h1.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds u₀ one_pos] with u hu
    exact tsum_eq_sum fun m hm ↦ hT u hu m hm
  have hPpos : ∀ u, 0 < P u := by
    intro u
    obtain ⟨m, hm⟩ := hψpos u
    exact (hPsum u).tsum_pos (fun _ ↦ hψ0 _) m hm
  have hPper : ∀ u (l : Fin n → ℤ), P (u + latticePt l) = P u := by
    intro u l
    simp only [hP, add_assoc, ← latticePt_add]
    exact (Equiv.addLeft l).tsum_eq fun m ↦ ψ (u + latticePt m)
  refine ⟨fun u ↦ ψ u / P u, hψs.div hPs fun u ↦ (hPpos u).ne',
    fun y hy ↦ by simp [hψL y hy], fun u ↦ ?_⟩
  simp only [hPper, tsum_div_const]
  exact div_self (hPpos u).ne'

/-- The cardinal function of the lattice: if the translates of `interior K` cover the space, there
is a Schwartz function with spectrum in `K` which is `1` at `0` and `0` at the other points of
`ℤⁿ`. -/
private theorem exists_schwartz_cardinal
    (h : ∀ x : E n, ∃ k : Fin n → ℤ, x - latticePt k ∈ interior K) :
    ∃ θ : 𝓢(E n, ℂ), tsupport (𝓕 (θ : E n → ℂ)) ⊆ K ∧
      ∀ j : Fin n → ℤ, θ (latticePt j) = if j = 0 then 1 else 0 := by
  obtain ⟨ψ, L, hψs, hψ0, hLc, hLK, hψL, hψpos⟩ := exists_contDiff_pos_translate h
  obtain ⟨v, hvs, hvL, hv1⟩ :=
    exists_contDiff_tsum_translate_eq_one hψs hψ0 hLc hψL hψpos
  set w : E n → ℂ := fun u ↦ (v u : ℂ) with hw
  have hws : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w := Complex.ofRealCLM.contDiff.comp hvs
  have hwL : ∀ y ∉ L, w y = 0 := fun y hy ↦ by simp [hw, hvL y hy]
  have hwc : HasCompactSupport w := HasCompactSupport.intro hLc hwL
  have hwK : tsupport w ⊆ K :=
    (closure_minimal (show Function.support w ⊆ L from
      fun y hy ↦ by_contra fun h ↦ hy (hwL y h)) hLc.isClosed).trans
      (hLK.trans interior_subset)
  set φ : 𝓢(E n, ℂ) := hwc.toSchwartzMap hws
  set θ : 𝓢(E n, ℂ) := 𝓕⁻ φ with hθ
  have hFθ : 𝓕 (θ : E n → ℂ) = w := by
    rw [← SchwartzMap.fourier_coe, hθ, FourierTransform.fourier_fourierInv_eq]
    rfl
  obtain ⟨T, hT⟩ := exists_finset_translate (n := n) hLc.isBounded isBounded_unitCube
  have hθj : ∀ j : Fin n → ℤ, θ (latticePt j) = if j = 0 then 1 else 0 := by
    intro j
    have hwi : Integrable w := φ.integrable
    have h1 : θ (latticePt j) = 𝓕⁻ w (latticePt j) := by
      rw [hθ, SchwartzMap.fourierInv_coe]
      rfl
    rw [h1, fourierInv_latticePt]
    refine integral_fourierChar_mul_of_sum_eq_one hwi T
      (fun l hl u hu ↦ hwL _ (hT l hl u hu)) (ae_of_all _ fun u hu ↦ ?_) j
    have h2 : ∑ l ∈ T, v (u + latticePt l) = 1 :=
      (tsum_eq_sum fun l hl ↦ hvL _ (hT l hl u hu)).symm.trans (hv1 u)
    simp only [hw]
    rw [← Complex.ofReal_sum, h2, Complex.ofReal_one]
  exact ⟨θ, by rw [hFθ]; exact hwK, hθj⟩

/-- **Lemma 2.6 (b)**: if the translates `interior K + k`, `k ∈ ℤⁿ`, cover the space, then `ℤⁿ` is
interpolating for `E_K^p`. -/
theorem isInterpolating_of_interior (hp : 1 ≤ p)
    (h : ∀ x : E n, ∃ k : Fin n → ℤ, x - latticePt k ∈ interior K) :
    IsInterpolating p K (lattice n) := by
  obtain ⟨θ, hθK, hθj⟩ := exists_schwartz_cardinal h
  refine isInterpolating_lattice_iff.2 fun a ha ↦
    ⟨synth θ a, synth_mem_PW hp θ hθK ha, fun j ↦ ?_⟩
  rw [synth, tsum_eq_single j]
  · rw [sub_self, ← latticePt_zero, hθj]
    simp
  · intro m hm
    rw [← latticePt_sub, hθj, ite_eq_right (sub_ne_zero.2 hm.symm), mul_zero]

/-- If `S^p` is an isomorphism, `K` is a fundamental domain (p. 346). -/
theorem isFundDomain_of_isRestrictionIso (hp : 1 ≤ p) (hK : IsCompact K)
    (hb : volume (frontier K) = 0) (h : IsRestrictionIso p K (lattice n)) : IsFundDomain K :=
  ⟨ae_of_all _ fun x ↦ exists_sub_mem_of_isInterpolating hp hK h.2.2 x,
    fun _ hk ↦ volume_inter_eq_zero_of_isSampling hp hK hb h.2.1 hk⟩

end StableSampling
