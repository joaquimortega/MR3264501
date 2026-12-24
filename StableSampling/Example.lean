/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.MainTheorem
public import StableSampling.Fefferman

/-!
# A fundamental domain without stable sampling (Section 4)

The square with a disc added below and removed above, divided by `2π`.
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

/-- The set `K = (Q ∪ D₁) \\ D₂` of Section 4, where `D₂` has to be the open disc. -/
def exampleSet : Set (E 2) :=
  ({x | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1} ∪ Metric.closedBall !₂[1 / 2, 0] (1 / 2)) \
    Metric.ball !₂[1 / 2, 1] (1 / 2)

/-- The height `h(t) = √(1/4 - (t - 1/2)²)` of the half circles. -/
private def height (t : ℝ) : ℝ := √(1 / 4 - (t - 1 / 2) ^ 2)

private theorem continuous_height : Continuous height := by
  unfold height
  fun_prop

private theorem height_nonneg (t : ℝ) : 0 ≤ height t := Real.sqrt_nonneg _

private theorem height_le (t : ℝ) : height t ≤ 1 / 2 := by
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  nlinarith [sq_nonneg (t - 1 / 2)]

private theorem continuous_coord (i : Fin 2) : Continuous fun x : E 2 ↦ x i :=
  PiLp.continuous_apply 2 _ i

private theorem dist_sq_two (x : E 2) (a b : ℝ) :
    dist x !₂[a, b] ^ 2 = (x 0 - a) ^ 2 + (x 1 - b) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

private theorem mem_closedBall_half (x : E 2) (b : ℝ) :
    x ∈ Metric.closedBall !₂[1 / 2, b] (1 / 2) ↔
      (x 0 - 1 / 2) ^ 2 + (x 1 - b) ^ 2 ≤ 1 / 4 := by
  rw [Metric.mem_closedBall, ← pow_le_pow_iff_left₀ dist_nonneg (by norm_num) two_ne_zero,
    dist_sq_two]
  norm_num

private theorem mem_ball_half (x : E 2) (b : ℝ) :
    x ∈ Metric.ball !₂[1 / 2, b] (1 / 2) ↔
      (x 0 - 1 / 2) ^ 2 + (x 1 - b) ^ 2 < 1 / 4 := by
  rw [Metric.mem_ball, ← pow_lt_pow_iff_left₀ dist_nonneg (by norm_num) two_ne_zero,
    dist_sq_two]
  norm_num

/-- The description of the set as the region between two graphs. -/
private theorem mem_exampleSet (x : E 2) :
    x ∈ exampleSet ↔ x 0 ∈ Icc (0 : ℝ) 1 ∧ -height (x 0) ≤ x 1 ∧ x 1 ≤ 1 - height (x 0) := by
  have := height_le (x 0)
  have hnn := height_nonneg (x 0)
  simp only [exampleSet, Set.mem_sdiff, mem_union, mem_ofPred_eq, mem_closedBall_half,
    mem_ball_half, sub_zero]
  have hsq (h : x 0 ∈ Icc (0 : ℝ) 1) : height (x 0) ^ 2 = 1 / 4 - (x 0 - 1 / 2) ^ 2 :=
    Real.sq_sqrt (by nlinarith [h.1, h.2])
  constructor
  · rintro ⟨h1, h2⟩
    have h0 : x 0 ∈ Icc (0 : ℝ) 1 := by
      rcases h1 with h1 | h1
      · exact h1.1
      · constructor <;> nlinarith [sq_nonneg (x 1)]
    have hs := hsq h0
    have hx1 : -height (x 0) ≤ x 1 ∧ x 1 ≤ 1 := by
      rcases h1 with h1 | h1
      · exact ⟨by linarith [h1.2.1], h1.2.2⟩
      · have := abs_le_of_sq_le_sq' (a := x 1) (b := height (x 0)) (by linarith) hnn
        exact ⟨this.1, by linarith [this.2]⟩
    refine ⟨h0, hx1.1, ?_⟩
    have : height (x 0) ^ 2 ≤ (1 - x 1) ^ 2 := by
      have := not_lt.1 h2
      nlinarith
    have := (pow_le_pow_iff_left₀ hnn (by linarith [hx1.2]) two_ne_zero).1 this
    linarith
  · rintro ⟨h0, h1, h2⟩
    have hs := hsq h0
    constructor
    · rcases le_or_gt 0 (x 1) with h | h
      · exact Or.inl ⟨h0, h, by linarith⟩
      · right
        have : x 1 ^ 2 ≤ height (x 0) ^ 2 := sq_le_sq' h1 (by linarith)
        linarith
    · have : height (x 0) ^ 2 ≤ (1 - x 1) ^ 2 := pow_le_pow_left₀ hnn (by linarith) 2
      nlinarith

private theorem isClosed_exampleSet : IsClosed exampleSet := by
  have h : exampleSet = {x : E 2 | 0 ≤ x 0} ∩ {x | x 0 ≤ 1} ∩ {x | -height (x 0) ≤ x 1} ∩
      {x | x 1 ≤ 1 - height (x 0)} := by
    ext x
    simp only [mem_exampleSet, mem_Icc, mem_inter_iff, mem_ofPred_eq, and_assoc]
  have hh : Continuous fun x : E 2 ↦ height (x 0) := continuous_height.comp (continuous_coord 0)
  rw [h]
  exact (((isClosed_le continuous_const (continuous_coord 0)).inter
    (isClosed_le (continuous_coord 0) continuous_const)).inter
    (isClosed_le hh.neg (continuous_coord 1))).inter
    (isClosed_le (continuous_coord 1) (continuous_const.sub hh))

theorem isCompact_exampleSet : IsCompact exampleSet := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_exampleSet
    ((Metric.isBounded_closedBall (x := (0 : E 2)) (r := 2)).subset fun x hx ↦ ?_)
  obtain ⟨h0, h1, h2⟩ := (mem_exampleSet x).1 hx
  have := height_le (x 0)
  have := height_nonneg (x 0)
  rw [mem_closedBall_zero_iff, ← pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_two two_ne_zero,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  nlinarith [h0.1, h0.2]

/-- The two vertical lines and the two graphs that bound the set. -/
private def bdry : Set (E 2) :=
  {x | x 0 = 0 ∨ x 0 = 1 ∨ x 1 = -height (x 0) ∨ x 1 = 1 - height (x 0)}

private theorem volume_bdry : volume bdry = 0 := by
  set N : Set (ℝ × ℝ) := {y | y.1 = 0 ∨ y.1 = 1 ∨ y.2 = -height y.1 ∨ y.2 = 1 - height y.1}
    with hN
  have hh : Continuous fun y : ℝ × ℝ ↦ height y.1 := continuous_height.comp continuous_fst
  have hNm : MeasurableSet N :=
    ((isClosed_eq continuous_fst continuous_const).union
      ((isClosed_eq continuous_fst continuous_const).union
        ((isClosed_eq continuous_snd hh.neg).union
          (isClosed_eq continuous_snd (continuous_const.sub hh))))).measurableSet
  have he : MeasurePreserving
      (fun x : E 2 ↦ MeasurableEquiv.finTwoArrow (WithLp.ofLp x)) volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have h : bdry = (fun x : E 2 ↦ MeasurableEquiv.finTwoArrow (WithLp.ofLp x)) ⁻¹' N := rfl
  rw [h, he.measure_preimage hNm.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.measure_prod_null hNm]
  have h01 : ∀ᵐ t : ℝ, t ∉ ({0, 1} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.1 ((toFinite _).measure_zero _)
  filter_upwards [h01] with t ht
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at ht
  have : Prod.mk t ⁻¹' N = {-height t, 1 - height t} := by
    ext u
    simp [hN, ht.1, ht.2]
  rw [this]
  exact (toFinite _).measure_zero _

theorem isFundDomain_exampleSet : IsFundDomain exampleSet := by
  refine ⟨Eventually.of_forall fun x ↦ ?_, fun k hk ↦ measure_mono_null ?_ volume_bdry⟩
  · set t : ℝ := x 0 - ⌊x 0⌋ with ht
    refine ⟨![⌊x 0⌋, ⌊x 1 + height t⌋], (mem_exampleSet _).2 ?_⟩
    have h0 : (x - latticePt ![⌊x 0⌋, ⌊x 1 + height t⌋]) 0 = t := by simp [latticePt, ht]
    have h1 : (x - latticePt ![⌊x 0⌋, ⌊x 1 + height t⌋]) 1 = x 1 - ⌊x 1 + height t⌋ := by
      simp [latticePt]
    rw [h0, h1]
    have := Int.floor_le (x 0)
    have := Int.lt_floor_add_one (x 0)
    have := Int.floor_le (x 1 + height t)
    have := Int.lt_floor_add_one (x 1 + height t)
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro x ⟨hx, hxk⟩
    obtain ⟨⟨a0, a1⟩, a2, a3⟩ := (mem_exampleSet x).1 hx
    obtain ⟨⟨b0, b1⟩, b2, b3⟩ := (mem_exampleSet _).1 hxk
    have e (i : Fin 2) : (x - latticePt k) i = x i - k i := by simp [latticePt]
    simp only [e] at b0 b1 b2 b3
    change x 0 = 0 ∨ x 0 = 1 ∨ x 1 = -height (x 0) ∨ x 1 = 1 - height (x 0)
    have hcases (m : ℤ) (hm : m ≠ 0) : (m : ℝ) ≤ -1 ∨ 1 ≤ (m : ℝ) := by
      rcases Int.lt_or_lt_of_ne hm with h | h
      · exact Or.inl (by exact_mod_cast Int.le_sub_one_of_lt h)
      · exact Or.inr (by exact_mod_cast h)
    by_cases h0 : k 0 = 0
    · have h1 : k 1 ≠ 0 := fun h1 ↦ hk <| funext fun i ↦ by fin_cases i <;> assumption
      rw [h0, Int.cast_zero, sub_zero] at b2 b3
      refine Or.inr (Or.inr ?_)
      rcases hcases _ h1 with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rcases hcases _ h0 with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))

private theorem frontier_exampleSet_subset : frontier exampleSet ⊆ bdry := by
  intro x hx
  rw [isClosed_exampleSet.frontier_eq] at hx
  obtain ⟨hxK, hxi⟩ := hx
  by_contra hb
  simp only [bdry, mem_ofPred_eq, not_or] at hb
  obtain ⟨⟨a0, a1⟩, a2, a3⟩ := (mem_exampleSet x).1 hxK
  have hh : Continuous fun x : E 2 ↦ height (x 0) := continuous_height.comp (continuous_coord 0)
  set W : Set (E 2) := {x | 0 < x 0} ∩ {x | x 0 < 1} ∩ {x | -height (x 0) < x 1} ∩
      {x | x 1 < 1 - height (x 0)}
  have hWo : IsOpen W :=
    (((isOpen_lt continuous_const (continuous_coord 0)).inter
    (isOpen_lt (continuous_coord 0) continuous_const)).inter
    (isOpen_lt hh.neg (continuous_coord 1))).inter
    (isOpen_lt (continuous_coord 1) (continuous_const.sub hh))
  have hWK : W ⊆ exampleSet := by
    rintro y ⟨⟨⟨b0, b1⟩, b2⟩, b3⟩
    exact (mem_exampleSet y).2 ⟨⟨le_of_lt b0, le_of_lt b1⟩, le_of_lt b2, le_of_lt b3⟩
  exact hxi (interior_maximal hWK hWo
    ⟨⟨⟨lt_of_le_of_ne a0 (Ne.symm hb.1), lt_of_le_of_ne a1 hb.2.1⟩,
      lt_of_le_of_ne a2 (Ne.symm hb.2.2.1)⟩, lt_of_le_of_ne a3 hb.2.2.2⟩)

theorem volume_frontier_exampleSet : volume (frontier exampleSet) = 0 :=
  measure_mono_null frontier_exampleSet_subset volume_bdry

/-! ### The cusp -/

/-- The cusp `(0, 1)`. -/
private def cusp : E 2 := !₂[0, 1]

private theorem cusp_mem : cusp ∈ exampleSet := by
  refine (mem_exampleSet _).2 ?_
  have : height 0 = 0 := by norm_num [height]
  simp [cusp, this]

private theorem cusp_mem_frontier : cusp ∈ frontier exampleSet := by
  rw [isClosed_exampleSet.frontier_eq]
  refine ⟨cusp_mem, fun h ↦ ?_⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 isOpen_interior _ h
  have hm : !₂[-(δ / 2), 1] ∈ Metric.ball cusp δ := by
    rw [Metric.mem_ball, ← pow_lt_pow_iff_left₀ dist_nonneg hδ.le two_ne_zero, cusp,
      dist_sq_two]
    simp
    nlinarith
  have := ((mem_exampleSet _).1 (interior_subset (hsub hm))).1.1
  simp at this
  linarith

/-- The only direction in which one can go from the cusp into the set is downwards. -/
private theorem eq_of_add_smul_cusp_mem {ν : E 2} (hν : ‖ν‖ = 1) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t : ℝ, 0 ≤ t → t < δ → cusp + t • ν ∈ exampleSet) : ν 0 = 0 ∧ ν 1 = -1 := by
  have hn : ν 0 ^ 2 + ν 1 ^ 2 = 1 := by
    rw [← Fin.sum_univ_two fun i ↦ ν i ^ 2, ← EuclideanSpace.real_norm_sq_eq, hν, one_pow]
  have key (t : ℝ) (ht : 0 ≤ t) (htδ : t < δ) :
      0 ≤ t * ν 0 ∧ t * ν 0 ≤ 1 ∧ height (t * ν 0) ≤ -(t * ν 1) := by
    obtain ⟨⟨a0, a1⟩, -, a3⟩ := (mem_exampleSet _).1 (h t ht htδ)
    have e0 : (cusp + t • ν) 0 = t * ν 0 := by simp [cusp]
    have e1 : (cusp + t • ν) 1 = 1 + t * ν 1 := by simp [cusp]
    rw [e0] at a0 a1 a3
    rw [e1] at a3
    exact ⟨a0, a1, by linarith⟩
  have h0 : 0 ≤ ν 0 := by
    have := (key (δ / 2) (by positivity) (by linarith)).1
    exact nonneg_of_mul_nonneg_right this (by positivity)
  have h00 : ν 0 = 0 := by
    by_contra hne
    have : 0 < ν 0 := lt_of_le_of_ne h0 (Ne.symm hne)
    set t := min (min (δ / 2) (ν 0 / 4)) (1 / 2)
    have ht : 0 < t := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
    have htδ : t ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have htν : t ≤ ν 0 / 4 := (min_le_left _ _).trans (min_le_right _ _)
    have ht2 : t ≤ 1 / 2 := min_le_right _ _
    obtain ⟨a0, a1, a2⟩ := key t ht.le (by linarith)
    have : ν 0 ≤ 1 := by nlinarith [sq_nonneg (ν 1)]
    have hsq : height (t * ν 0) ^ 2 = t * ν 0 * (1 - t * ν 0) := by
      rw [height, Real.sq_sqrt (by nlinarith)]
      ring
    have h2 := pow_le_pow_left₀ (height_nonneg _) a2 2
    rw [hsq] at h2
    have h3 : ν 0 * (1 - t * ν 0) ≤ t * ν 1 ^ 2 := by
      refine le_of_mul_le_mul_left ?_ ht
      linarith
    have : t * ν 0 ≤ 1 / 2 := by nlinarith
    have : t * ν 1 ^ 2 ≤ t := mul_le_of_le_one_right ht.le (by nlinarith [sq_nonneg (ν 0)])
    nlinarith
  refine ⟨h00, ?_⟩
  have h1 := (height_nonneg _).trans (key (δ / 2) (by positivity) (by linarith)).2.2
  have h1' : ν 1 ≤ 0 := by nlinarith
  rw [h00] at hn
  nlinarith

/-- The set of the example has a cusp at `(0, 1)`: it does not satisfy Definition 2.1 with
rectangular coordinates. -/
theorem not_isLocalEpigraph_exampleSet : ¬ IsLocalEpigraph exampleSet := by
  intro H
  obtain ⟨V, hV, ν, hν, A, hA, hmem, hfr⟩ := H cusp cusp_mem_frontier
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 hV
  set P := (ℝ ∙ ν)ᗮ.orthogonalProjectionOnto
  have hPν : P ν = 0 := Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero
    (Submodule.mem_span_singleton_self ν)
  have hPadd (t : ℝ) : P (cusp + t • ν) = P cusp := by
    rw [map_add, map_smul, hPν, smul_zero, add_zero]
  have hinner (t : ℝ) : ⟪ν, cusp + t • ν⟫ = ⟪ν, cusp⟫ + t := by
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hν]
    ring
  have hcV : cusp ∈ V := mem_of_mem_nhds hV
  have hcA : A (P cusp) = ⟪ν, cusp⟫ := (hfr _ hcV).1 cusp_mem_frontier
  have hray (t : ℝ) (ht : 0 ≤ t) (htδ : t < δ) : cusp + t • ν ∈ exampleSet := by
    have hV' : cusp + t • ν ∈ V := by
      refine hsub ?_
      rwa [Metric.mem_ball, dist_self_add_left, norm_smul, hν, mul_one, Real.norm_of_nonneg ht]
    rw [hmem _ hV', hPadd, hinner, hcA]
    linarith
  obtain ⟨hν0, hν1⟩ := eq_of_add_smul_cusp_mem hν hδ hray
  have hin (y : E 2) : ⟪ν, y⟫ = -y 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, hν0, hν1]
  set t := δ / 2 with htdef
  have ht : 0 < t := by positivity
  set b : ℝ → E 2 := fun η ↦ !₂[-η, 1 - t] with hb
  have hbc : Continuous b := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_neg
    · exact continuous_const
  have hb0 : b 0 = cusp + t • ν := by
    ext i
    fin_cases i
    · simp [hb, cusp, hν0]
    · simp [hb, cusp, hν1, sub_eq_add_neg]
  have hlim : Tendsto (fun η ↦ A (P (b η))) (𝓝 0) (𝓝 (-1)) := by
    have h := (hA.comp (P.continuous.comp hbc)).tendsto 0
    have h1 : A (P (b 0)) = -1 := by
      rw [hb0, hPadd, hcA, hin]
      simp [cusp]
    simpa only [Function.comp_def, h1] using h
  have hball : ∀ᶠ η in 𝓝 (0 : ℝ), b η ∈ Metric.ball cusp δ := by
    refine hbc.tendsto 0 (Metric.isOpen_ball.mem_nhds ?_)
    rw [hb0, Metric.mem_ball, dist_self_add_left, norm_smul, hν, mul_one,
      Real.norm_of_nonneg ht.le]
    linarith
  have hlt : ∀ᶠ η in 𝓝 (0 : ℝ), A (P (b η)) < -1 + t :=
    hlim.eventually_lt_const (by linarith)
  obtain ⟨η, ⟨h1, h2⟩, hη⟩ := (((hball.and hlt).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hbK : b η ∈ exampleSet := by
    rw [hmem _ (hsub h1), hin]
    simp only [hb, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h2 ⊢
    linarith
  have := ((mem_exampleSet _).1 hbK).1.1
  have e : b η 0 = -η := by simp [hb]
  rw [e] at this
  linarith [mem_Ioi.1 hη]

/-! ### The multiplier -/

/-- The neighbourhood of the lower half circle where the multiplier inequality is tested. -/
private def window : Set (E 2) :=
  {x | 0 < x 0} ∩ {x | x 0 < 1} ∩ {x | -(5 / 8) < x 1} ∩ {x | x 1 < 1 / 4}

private theorem isOpen_window : IsOpen window :=
  (((isOpen_lt continuous_const (continuous_coord 0)).inter
    (isOpen_lt (continuous_coord 0) continuous_const)).inter
    (isOpen_lt continuous_const (continuous_coord 1))).inter
    (isOpen_lt (continuous_coord 1) continuous_const)

private theorem exists_hasHalfSpaceBlowup_window (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ x ∈ window, HasHalfSpaceBlowup exampleSet x
      (EuclideanSpace.single 1 1 + s • EuclideanSpace.single 0 1) := by
  set r : ℝ := √(1 + s ^ 2)
  have hr2 : r ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr1 : 1 ≤ r := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg s])
  have hsr : s < r := by nlinarith
  set x : E 2 := !₂[1 / 2 - s / (2 * r), -(1 / (2 * r))] with hx
  have hx0 : x 0 = 1 / 2 - s / (2 * r) := by simp [hx]
  have hx1 : x 1 = -(1 / (2 * r)) := by simp [hx]
  have hb0 : 0 ≤ s / (2 * r) := div_nonneg hs.1 (by positivity)
  have hb1 : s / (2 * r) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hc0 : 0 < 1 / (2 * r) := by positivity
  have hc1 : 1 / (2 * r) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
  have hxU : x ∈ window := by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> simp only [mem_ofPred_eq, hx0, hx1] <;> linarith
  refine ⟨x, hxU, ?_⟩
  set c : E 2 := !₂[1 / 2, 0] with hc
  set ρ : E 2 → ℝ := fun y ↦ ‖y - c‖ ^ 2 - 1 / 4 with hρ
  have hρd (y : E 2) : HasFDerivAt ρ (2 • (innerSL ℝ (y - c))) y := by
    have h := (((hasFDerivAt_id (𝕜 := ℝ) y).sub_const c).norm_sq).sub_const (1 / 4 : ℝ)
    simpa only [id_eq, ContinuousLinearMap.comp_id] using h
  have hρ' (y : E 2) : ρ y = (y 0 - 1 / 2) ^ 2 + y 1 ^ 2 - 1 / 4 := by
    simp only [hρ]
    rw [← dist_eq_norm, hc, dist_sq_two, sub_zero]
  have hxc : x - c = -(1 / (2 * r)) •
      (EuclideanSpace.single 1 1 + s • EuclideanSpace.single 0 1 : E 2) := by
    ext i
    fin_cases i
    · simp [hx, hc]
      ring
    · simp [hx, hc]
  refine hasHalfSpaceBlowup_of_defining (ρ := ρ) (c := 1 / r) (hρd x).differentiableAt ?_
    (by positivity) (fun ξ ↦ ?_) (Eventually.of_forall fun y ↦ (hρd y).continuousAt) ?_
  · rw [hρ', hx0, hx1]
    field_simp
    linear_combination (-4 : ℝ) * hr2
  · rw [(hρd x).fderiv, smul_apply, innerSL_apply_apply, hxc,
      real_inner_smul_left, real_inner_comm, nsmul_eq_mul]
    push_cast
    ring
  · have : ∀ᶠ y in 𝓝 x, y 1 < 0 :=
      (isOpen_lt (continuous_coord 1) continuous_const).mem_nhds
        (show x 1 < 0 by rw [hx1]; linarith)
    filter_upwards [this] with y hy
    have hD : y ∈ exampleSet ↔ y ∈ Metric.closedBall c (1 / 2) := by
      constructor
      · rintro ⟨h | h, -⟩
        · exact absurd h.2.1 (not_le.2 hy)
        · exact h
      · intro h
        refine ⟨Or.inr h, fun h' ↦ ?_⟩
        rw [mem_ball_half] at h'
        nlinarith [sq_nonneg (y 0 - 1 / 2)]
    rw [hD, hc, mem_closedBall_half, hρ', sub_zero, sub_nonpos]

private theorem not_isRestrictedMultiplier_exampleSet {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞)
    (hp2 : p ≠ 2) : ¬ IsRestrictedMultiplier p exampleSet window :=
  not_isRestrictedMultiplier hp hp' hp2 isOpen_window (i := 1) (j := 0) (by decide)
    exists_hasHalfSpaceBlowup_window

theorem not_isMultiplier_exampleSet {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) (hp2 : p ≠ 2) :
    ¬ IsMultiplier p (chi exampleSet) := fun h ↦
  not_isRestrictedMultiplier_exampleSet hp hp' hp2 (h.isRestrictedMultiplier window)

/-! ### Sampling -/

/-- The vector `e₁ = (0, 1)` of the lattice. -/
private def shift : Fin 2 → ℤ := Pi.single 1 1

private theorem add_shift_mem {y : E 2} (hy : y ∈ window) (hyK : y ∉ exampleSet) :
    y + latticePt shift ∈ exampleSet := by
  obtain ⟨⟨⟨b0, b1⟩, b2⟩, b3⟩ := hy
  simp only [mem_ofPred_eq] at b0 b1 b2 b3
  have hle := height_le (y 0)
  have h0 : y 0 ∈ Icc (0 : ℝ) 1 := ⟨b0.le, b1.le⟩
  have hlt : y 1 < -height (y 0) := by
    by_contra h
    exact hyK ((mem_exampleSet y).2 ⟨h0, not_lt.1 h, by linarith⟩)
  have e0 : (y + latticePt shift) 0 = y 0 := by simp [latticePt, shift]
  have e1 : (y + latticePt shift) 1 = y 1 + 1 := by simp [latticePt, shift]
  refine (mem_exampleSet _).2 ?_
  rw [e0, e1]
  have := height_nonneg (y 0)
  exact ⟨h0, by linarith, by linarith⟩

/-- A test function that vanishes near the boundary can be cut along a closed set. -/
private theorem exists_schwartz_indicator {K : Set (E 2)} (hK : IsClosed K)
    (F : 𝓢(E 2, ℂ)) (hF : HasCompactSupport F) (hd : Disjoint (tsupport F) (frontier K)) :
    ∃ G : 𝓢(E 2, ℂ), (G : E 2 → ℂ) = K.indicator F := by
  have hsupp : HasCompactSupport (K.indicator (F : E 2 → ℂ)) :=
    hF.mono (by rw [Set.support_indicator]; exact inter_subset_right)
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (K.indicator (F : E 2 → ℂ)) := by
    refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
    by_cases hx : x ∈ tsupport F
    · have hxf : x ∉ frontier K := disjoint_left.1 hd hx
      by_cases hxK : x ∈ K
      · have hi : x ∈ interior K := by
          by_contra h
          exact hxf (hK.frontier_eq ▸ ⟨hxK, h⟩)
        refine (F.smooth ⊤).contDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_interior.mem_nhds hi] with y hy
        exact indicator_of_mem (interior_subset hy) _
      · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
        exact indicator_of_notMem hy _
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      simp [hy]
  exact ⟨hsupp.toSchwartzMap hsm, rfl⟩

/-- The translate of a test function, with its inverse Fourier transform on the lattice. -/
private theorem exists_schwartz_translate (F : 𝓢(E 2, ℂ)) (k : Fin 2 → ℤ) :
    ∃ G : 𝓢(E 2, ℂ), (∀ x, G x = F (x - latticePt k)) ∧
      ∀ l : Fin 2 → ℤ, 𝓕⁻ (G : E 2 → ℂ) (latticePt l) = 𝓕⁻ (F : E 2 → ℂ) (latticePt l) := by
  refine ⟨SchwartzMap.compSubConstCLM ℂ (latticePt k) F, fun x ↦ rfl, fun l ↦ ?_⟩
  have h1 : ⟪latticePt k, latticePt l⟫ = ((∑ i, k i * l i : ℤ) : ℝ) := by
    simp [latticePt, PiLp.inner_apply, mul_comm]
  rw [Real.fourierInv_eq, Real.fourierInv_eq,
    ← integral_add_right_eq_self _ (latticePt k)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have h2 : SchwartzMap.compSubConstCLM ℂ (latticePt k) F (x + latticePt k) = F x :=
    congrArg F (add_sub_cancel_right x (latticePt k))
  have h3 : Real.fourierChar (⟪latticePt k, latticePt l⟫) = 1 := by
    rw [h1, Real.fourierChar_apply']
    rw [mul_comm]
    exact Circle.exp_int_mul_two_pi _
  simp only [h2]
  rw [inner_add_left, AddChar.map_add_eq_mul, h3, mul_one]

/-- The cut-off that separates the window from its translate. -/
private theorem exists_cutoff : ∃ χ : 𝓢(E 2, ℂ),
    (∀ x ∈ window, χ x = 1) ∧ ∀ x : E 2, 3 / 8 ≤ x 1 → χ x = 0 := by
  let b : ContDiffBump (0 : E 2) := ⟨3, 4, by norm_num, by norm_num⟩
  set g : E 2 → ℝ := fun x ↦ b x * Real.smoothTransition ((3 / 8 - x 1) * 8) with hg
  have hgs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := by
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : E 2 ↦ x 1 :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).contDiff
    exact b.contDiff.mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub h1).mul contDiff_const))
  have hgc : HasCompactSupport g := b.hasCompactSupport.mul_right
  have hs : HasCompactSupport fun x ↦ (g x : ℂ) := hgc.comp_left Complex.ofReal_zero
  have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x ↦ (g x : ℂ) :=
    Complex.ofRealCLM.contDiff.comp hgs
  refine ⟨hs.toSchwartzMap hc, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨⟨⟨b0, b1⟩, b2⟩, b3⟩ := hx
    simp only [mem_ofPred_eq] at b0 b1 b2 b3
    have hb : b x = 1 := by
      refine b.one_of_mem_closedBall ?_
      rw [mem_closedBall_zero_iff]
      change ‖x‖ ≤ 3
      rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      nlinarith
    have ht : Real.smoothTransition ((3 / 8 - x 1) * 8) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    change (g x : ℂ) = 1
    simp [hg, hb, ht]
  · have ht : Real.smoothTransition ((3 / 8 - x 1) * 8) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    change (g x : ℂ) = 0
    simp [hg, ht]

/-- Stable sampling on the lattice gives the multiplier inequality in the window. -/
private theorem isRestrictedMultiplier_of_isSampling {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h : IsSampling p exampleSet (lattice 2)) : IsRestrictedMultiplier p exampleSet window := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := exists_sampleNorm_le (n := 2) hp (isCompact_closedBall (0 : E 2) 2)
    isSeparatedFor_lattice
  obtain ⟨χ, hχ1, hχ0⟩ := exists_cutoff
  set θ : 𝓢(E 2, ℂ) := 𝓕⁻ χ with hθ
  have hθχ : 𝓕 (θ : E 2 → ℂ) = χ := by
    rw [← SchwartzMap.fourier_coe, hθ, FourierTransform.fourier_fourierInv_eq]
  have hθtop : eLpNorm θ 1 volume ≠ ∞ := (θ.eLpNorm_lt_top 1 volume).ne
  refine ⟨(eLpNorm θ 1 volume).toNNReal * (C * C'), fun F hF hFU hFd ↦ ?_⟩
  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hθtop]
  obtain ⟨Fp, hFp⟩ := exists_schwartz_indicator isClosed_exampleSet F hF hFd
  set Fm : 𝓢(E 2, ℂ) := F - Fp with hFm
  obtain ⟨T, hT, hTk⟩ := exists_schwartz_translate Fm shift
  set G : 𝓢(E 2, ℂ) := Fp + T with hG
  have hFm' (y : E 2) : Fm y = F y - exampleSet.indicator F y := by simp [hFm, hFp]
  -- The part of `F` outside the set has been moved into the set.
  have hmove (x : E 2) (hx : T x ≠ 0) :
      x - latticePt shift ∈ window ∧ x - latticePt shift ∉ exampleSet ∧ x ∈ exampleSet := by
    rw [hT, hFm'] at hx
    have hK : x - latticePt shift ∉ exampleSet := fun hK ↦ hx (by
      rw [indicator_of_mem hK, sub_self])
    rw [indicator_of_notMem hK, sub_zero] at hx
    have hU := hFU (subset_tsupport _ hx)
    refine ⟨hU, hK, ?_⟩
    simpa only [sub_add_cancel] using add_shift_mem hU hK
  have hGK : tsupport G ⊆ exampleSet := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_exampleSet
    by_contra hxK
    have h1 : Fp x = 0 := by rw [hFp, indicator_of_notMem hxK]
    have h2 : T x = 0 := by
      by_contra h2
      exact hxK (hmove x h2).2.2
    exact hx (by simp [hG, h1, h2])
  set f : E 2 → ℂ := 𝓕⁻ (G : E 2 → ℂ) with hf
  have hfPW : f ∈ PW p exampleSet := fourierInv_mem_PW G hGK hp0
  have hFball : 𝓕⁻ (F : E 2 → ℂ) ∈ PW p (Metric.closedBall 0 2) := by
    refine fourierInv_mem_PW F (fun x hx ↦ ?_) hp0
    obtain ⟨⟨⟨b0, b1⟩, b2⟩, b3⟩ := hFU hx
    simp only [mem_ofPred_eq] at b0 b1 b2 b3
    rw [mem_closedBall_zero_iff, ← pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_two two_ne_zero,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith
  -- `f` and `𝓕⁻ F` have the same samples.
  have hadd (A B : 𝓢(E 2, ℂ)) (y : E 2) :
      𝓕⁻ ((A + B : 𝓢(E 2, ℂ)) : E 2 → ℂ) y =
        𝓕⁻ (A : E 2 → ℂ) y + 𝓕⁻ (B : E 2 → ℂ) y := by
    simp only [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_add,
      add_apply]
  have hsample : sampleNorm p (lattice 2) f = sampleNorm p (lattice 2) (𝓕⁻ (F : E 2 → ℂ)) := by
    rw [sampleNorm_lattice, sampleNorm_lattice]
    congr 1
    funext l
    have hsum : F = Fp + Fm := by rw [hFm, add_sub_cancel]
    rw [hf, hG, hadd, hTk, ← hadd, ← hsum]
  -- The part of `F` inside the set is a multiple of `G` by the cut-off.
  have hmul : (fun ξ ↦ G ξ * 𝓕 (θ : E 2 → ℂ) ξ) = exampleSet.indicator F := by
    funext x
    rw [hθχ, ← hFp]
    have h1 : Fp x * χ x = Fp x := by
      by_cases h0 : Fp x = 0
      · rw [h0, zero_mul]
      rw [hFp] at h0
      have hxF : F x ≠ 0 := fun e ↦ h0 (by simp [e])
      rw [hχ1 x (hFU (subset_tsupport _ hxF)), mul_one]
    have h2 : T x * χ x = 0 := by
      by_cases h0 : T x = 0
      · rw [h0, zero_mul]
      have h3 := (hmove x h0).1.1.2
      have e : (x - latticePt shift) 1 = x 1 - 1 := by simp [latticePt, shift]
      simp only [mem_ofPred_eq, e] at h3
      rw [hχ0 x (by linarith), mul_zero]
    rw [hG, add_apply, add_mul, h1, h2, add_zero]
  have hconv : conv f θ = 𝓕⁻ (exampleSet.indicator F) := by
    rw [hf, conv_fourierInv G.integrable, hmul]
  calc eLpNorm (𝓕⁻ (exampleSet.indicator F)) p volume
      ≤ eLpNorm θ 1 volume * eLpNorm f p volume := hconv ▸ eLpNorm_conv_le hp hfPW.2.1 θ
    _ ≤ eLpNorm θ 1 volume * (C * sampleNorm p (lattice 2) f) := by
      gcongr
      exact hC f hfPW
    _ ≤ eLpNorm θ 1 volume * (C * (C' * eLpNorm (𝓕⁻ (F : E 2 → ℂ)) p volume)) := by
      rw [hsample]
      gcongr
      exact hC' _ hFball
    _ = eLpNorm θ 1 volume * (C * C') * eLpNorm (𝓕⁻ (F : E 2 → ℂ)) p volume := by
      simp only [mul_assoc]

/-- **Section 4**: `ℤ²` is not a set of stable sampling for `E_K^p`, for any `p ≠ 2`. -/
theorem not_isSampling_exampleSet {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) (hp2 : p ≠ 2) :
    ¬ IsSampling p exampleSet (lattice 2) := fun h ↦
  not_isRestrictedMultiplier_exampleSet hp hp' hp2 (isRestrictedMultiplier_of_isSampling hp.le h)

end StableSampling
