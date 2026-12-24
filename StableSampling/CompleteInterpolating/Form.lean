/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.CompleteInterpolating.Operator
public import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# The invariant bilinear form

The average over balls of the conjugates of a projection by the translations, in the limit along
an ultrafilter.
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

variable {n : ℕ} {p q : ℝ≥0∞} {K Λ : Set (E n)}

/-- The translation `f ↦ f (· - y)` on `L^p`. -/
def shiftLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (y : E n) :
    Lp ℂ p (volume : Measure (E n)) →ₗᵢ[ℂ] Lp ℂ p (volume : Measure (E n)) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x ↦ x - y) (measurePreserving_sub_right volume y)

/-- A representative of the translate. -/
theorem coeFn_shiftLp [Fact (1 ≤ p)] (y : E n) (f : Lp ℂ p (volume : Measure (E n))) :
    shiftLp p y f =ᵐ[volume] fun x ↦ f (x - y) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume y)

/-- `shiftLp` is the translation of Tau Ceti, by the opposite vector. -/
theorem shiftLp_eq_translateLp [Fact (1 ≤ p)] (y : E n)
    (f : Lp ℂ p (volume : Measure (E n))) :
    shiftLp p y f = (volume : Measure (E n)).translateLp p (-y) f := by
  refine Lp.ext ((coeFn_shiftLp y f).trans ?_)
  filter_upwards [Measure.coeFn_translateLp (mu := (volume : Measure (E n))) (-y) f] with x hx
  rw [hx, Function.comp_apply, sub_eq_add_neg]

/-- Translation is strongly continuous for `p < ∞`. -/
theorem continuous_shiftLp [Fact (1 ≤ p)] (hp' : p ≠ ∞) (f : Lp ℂ p (volume : Measure (E n))) :
    Continuous fun y : E n ↦ shiftLp p y f := by
  simp_rw [shiftLp_eq_translateLp]
  exact (Measure.continuous_translateLp hp' f).comp continuous_neg

/-- Translations compose additively. -/
theorem shiftLp_shiftLp [Fact (1 ≤ p)] (x y : E n) (f : Lp ℂ p (volume : Measure (E n))) :
    shiftLp p x (shiftLp p y f) = shiftLp p (x + y) f := by
  refine Lp.ext ((coeFn_shiftLp x _).trans (Filter.EventuallyEq.trans ?_
    (coeFn_shiftLp (x + y) f).symm))
  filter_upwards [(measurePreserving_sub_right volume x).quasiMeasurePreserving.ae_eq_comp
    (coeFn_shiftLp y f)] with z hz
  simp only [Function.comp_apply] at hz
  rw [hz, sub_sub]

/-- The translation by zero is the identity. -/
theorem shiftLp_zero [Fact (1 ≤ p)] (f : Lp ℂ p (volume : Measure (E n))) :
    shiftLp p 0 f = f := by
  refine Lp.ext ((coeFn_shiftLp 0 f).trans (.of_forall fun x ↦ ?_))
  simp

/-- A bilinear form on `L^p × L^q` that is invariant by the translations. -/
def IsShiftInvariant [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (B : Lp ℂ p (volume : Measure (E n)) →L[ℂ] Lp ℂ q (volume : Measure (E n)) →L[ℂ] ℂ) :
    Prop :=
  ∀ (y : E n) f g, B (shiftLp p y f) (shiftLp q y g) = B f g

/-- The pairing `∫ f g` of `L^p` and `L^q`. -/
def pairingLp (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] :
    Lp ℂ p (volume : Measure (E n)) →L[ℂ] Lp ℂ q (volume : Measure (E n)) →L[ℂ] ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ).lpPairing volume p q

/-- The pairing is the integral of the product. -/
theorem pairingLp_apply [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (f : Lp ℂ p (volume : Measure (E n))) (g : Lp ℂ q (volume : Measure (E n))) :
    pairingLp p q f g = ∫ x, f x * g x :=
  (ContinuousLinearMap.mul ℂ ℂ).lpPairing_eq_integral f g

/-- The pairing is invariant by translations. -/
theorem isShiftInvariant_pairingLp [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] :
    IsShiftInvariant (pairingLp (n := n) p q) := by
  intro y f g
  rw [pairingLp_apply, pairingLp_apply,
    ← integral_sub_right_eq_self (fun x ↦ f x * g x) y]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_shiftLp y f, coeFn_shiftLp y g] with x h1 h2
  rw [h1, h2]

/-- The volume of the part of a ball outside another ball of the same radius. -/
private theorem volume_ball_diff_ball_le (x y : E n) {R : ℝ} (hR : ‖x - y‖ < R) :
    volume.real (Metric.ball x R \ Metric.ball y R) ≤
      (R ^ n - (R - ‖x - y‖) ^ n) * volume.real (Metric.ball (0 : E n) 1) := by
  have hr : 0 < R - ‖x - y‖ := sub_pos.2 hR
  have hsub : Metric.ball x (R - ‖x - y‖) ⊆ Metric.ball y R := by
    refine Metric.ball_subset_ball' ?_
    rw [dist_eq_norm]
    linarith
  have hsub' : Metric.ball x (R - ‖x - y‖) ⊆ Metric.ball x R :=
    Metric.ball_subset_ball (by linarith [norm_nonneg (x - y)])
  have hvol (z : E n) {r : ℝ} (hr : 0 < r) :
      volume.real (Metric.ball z r) = r ^ n * volume.real (Metric.ball (0 : E n) 1) := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos _ _ hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin, ← measureReal_def]
  refine (measureReal_mono (sdiff_le_sdiff_left hsub) (measure_ne_top_of_subset
    Set.sdiff_subset measure_ball_lt_top.ne)).trans_eq ?_
  rw [measureReal_sdiff hsub' measurableSet_ball measure_ball_lt_top.ne,
    hvol x ((norm_nonneg _).trans_lt hR), hvol x hr, sub_mul]

/-- The averages of a bounded function on large balls are almost invariant by translation. -/
theorem tendsto_average_ball_comp_add_sub {φ : E n → ℂ} (hφ : Continuous φ) {M : ℝ}
    (hM : ∀ x, ‖φ x‖ ≤ M) (y : E n) :
    Tendsto (fun R : ℝ ↦ (⨍ x in Metric.ball (0 : E n) R, φ (x + y)) -
      ⨍ x in Metric.ball (0 : E n) R, φ x) atTop (𝓝 0) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hlim : Tendsto (fun R : ℝ ↦ 2 * M * (1 - (1 - ‖y‖ / R) ^ n)) atTop (𝓝 0) := by
    have : Tendsto (fun R : ℝ ↦ 2 * M * (1 - (1 - ‖y‖ / R) ^ n)) atTop
        (𝓝 (2 * M * (1 - (1 - 0) ^ n))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub
        ((tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)).pow n))
    simpa using this
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop ‖y‖] with R hR
  have hR0 : 0 < R := (norm_nonneg _).trans_lt hR
  set V := volume.real (Metric.ball (0 : E n) 1)
  have hV : 0 < V :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hvol : volume.real (Metric.ball (0 : E n) R) = R ^ n * V := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos _ _ hR0, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin, ← measureReal_def]
  have hshift : ∫ x in Metric.ball (0 : E n) R, φ (x + y) =
      ∫ x in Metric.ball y R, φ x := by
    have h := (measurePreserving_add_right volume y).setIntegral_preimage_emb
      (MeasurableEquiv.addRight y).measurableEmbedding φ (Metric.ball y R)
    have hs : (fun x ↦ x + y) ⁻¹' Metric.ball y R = Metric.ball (0 : E n) R := by
      ext x
      simp
    rwa [hs] at h
  have hint (s : Set (E n)) (hs : volume s ≠ ∞) : IntegrableOn φ s :=
    IntegrableOn.of_bound hs.lt_top hφ.aestronglyMeasurable M (.of_forall hM)
  set A := Metric.ball y R
  set B := Metric.ball (0 : E n) R
  have hA : volume A ≠ ∞ := measure_ball_lt_top.ne
  have hB : volume B ≠ ∞ := measure_ball_lt_top.ne
  have hdiff : ‖(∫ x in A, φ x) - ∫ x in B, φ x‖ ≤
      M * volume.real (A \ B) + M * volume.real (B \ A) := by
    rw [← integral_inter_add_sdiff (measurableSet_ball : MeasurableSet B) (hint A hA),
      ← integral_inter_add_sdiff (measurableSet_ball : MeasurableSet A) (hint B hB),
      inter_comm B A, add_sub_add_left_eq_sub]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact norm_setIntegral_le_of_norm_le_const
        (measure_ne_top_of_subset Set.sdiff_subset hA).lt_top fun x _ ↦ hM x
    · exact norm_setIntegral_le_of_norm_le_const
        (measure_ne_top_of_subset Set.sdiff_subset hB).lt_top fun x _ ↦ hM x
  have h1 := volume_ball_diff_ball_le y 0 (R := R) (by rwa [sub_zero])
  have h2 := volume_ball_diff_ball_le 0 y (R := R) (by rwa [zero_sub, norm_neg])
  rw [sub_zero] at h1
  rw [zero_sub, norm_neg] at h2
  rw [setAverage_eq, setAverage_eq, hshift, ← smul_sub, norm_smul, hvol, norm_inv,
    Real.norm_of_nonneg (by positivity)]
  have hpow : (1 - ‖y‖ / R) ^ n = (R - ‖y‖) ^ n / R ^ n := by
    rw [← div_pow, sub_div, div_self hR0.ne']
  rw [inv_mul_le_iff₀ (by positivity), hpow]
  refine hdiff.trans ((add_le_add (mul_le_mul_of_nonneg_left h1 hM0)
    (mul_le_mul_of_nonneg_left h2 hM0)).trans_eq ?_)
  have : R ^ n ≠ 0 := pow_ne_zero _ hR0.ne'
  field_simp
  ring

/-- The average of the conjugates of a projection by the translations, in the limit. -/
theorem exists_average_form [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp' : p ≠ ∞)
    (hq' : q ≠ ∞)
    (T : Lp ℂ p (volume : Measure (E n)) →L[ℂ] Lp ℂ p (volume : Measure (E n))) :
    ∃ B : Lp ℂ p (volume : Measure (E n)) →L[ℂ] Lp ℂ q (volume : Measure (E n)) →L[ℂ] ℂ,
      IsShiftInvariant B ∧
      ∀ f g (c : ℂ), (∀ x : E n, pairingLp p q (T (shiftLp p x f)) (shiftLp q x g) = c) →
        B f g = c := by
  set b : Lp ℂ p (volume : Measure (E n)) → Lp ℂ q (volume : Measure (E n)) → E n → ℂ :=
    fun f g x ↦ pairingLp p q (T (shiftLp p x f)) (shiftLp q x g) with hb
  set M : ℝ := ‖pairingLp (n := n) p q‖ * ‖T‖
  have : 0 ≤ M := by positivity
  have hbM (f g) (x : E n) : ‖b f g x‖ ≤ M * ‖f‖ * ‖g‖ := by
    refine ((pairingLp p q).le_opNorm₂ _ _).trans ?_
    rw [(shiftLp q x).norm_map]
    have h1 : ‖T (shiftLp p x f)‖ ≤ ‖T‖ * ‖f‖ := by
      refine (T.le_opNorm _).trans_eq ?_
      rw [(shiftLp p x).norm_map]
    calc _ ≤ ‖pairingLp (n := n) p q‖ * (‖T‖ * ‖f‖) * ‖g‖ := by gcongr
      _ = M * ‖f‖ * ‖g‖ := by
        simp only [M]
        ring
  have hbc (f g) : Continuous (b f g) :=
    ((pairingLp p q).continuous.comp (T.continuous.comp (continuous_shiftLp hp' f))).clm_apply
      (continuous_shiftLp hq' g)
  have hint (f g) (R : ℝ) : IntegrableOn (b f g) (Metric.ball (0 : E n) R) :=
    IntegrableOn.of_bound measure_ball_lt_top (hbc f g).aestronglyMeasurable _
      (.of_forall (hbM f g))
  set A : ℝ → Lp ℂ p (volume : Measure (E n)) → Lp ℂ q (volume : Measure (E n)) → ℂ :=
    fun R f g ↦ ⨍ x in Metric.ball (0 : E n) R, b f g x with hA
  have hAM (R : ℝ) (f g) : ‖A R f g‖ ≤ M * ‖f‖ * ‖g‖ := by
    have h0 : 0 ≤ M * ‖f‖ * ‖g‖ := by positivity
    simp only [hA, setAverage_eq, norm_smul, norm_inv, Real.norm_of_nonneg measureReal_nonneg]
    refine (mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const measure_ball_lt_top
      fun x _ ↦ hbM f g x) (by positivity)).trans ?_
    rw [mul_left_comm]
    exact mul_le_of_le_one_right h0 inv_mul_le_one
  set U : Ultrafilter ℝ := Ultrafilter.of atTop
  have hU : (U : Filter ℝ) ≤ atTop := Ultrafilter.of_le _
  have hlim (f g) : ∃ L : ℂ, Tendsto (fun R ↦ A R f g) U (𝓝 L) := by
    obtain ⟨L, -, hL⟩ := (isCompact_closedBall (0 : ℂ) (M * ‖f‖ * ‖g‖)).ultrafilter_le_nhds
      (U.map fun R ↦ A R f g) (by
        rw [Ultrafilter.coe_map]
        refine tendsto_principal.2 (.of_forall fun R ↦ ?_)
        rw [mem_closedBall_zero_iff]
        exact hAM R f g)
    exact ⟨L, by rwa [Ultrafilter.coe_map] at hL⟩
  choose L hL using hlim
  have hbadd₁ (f f' g) (x : E n) : b (f + f') g x = b f g x + b f' g x := by
    simp only [hb, map_add, add_apply]
  have hbadd₂ (f g g') (x : E n) : b f (g + g') x = b f g x + b f g' x := by
    simp only [hb, map_add]
  have hbsmul₁ (c : ℂ) (f g) (x : E n) : b (c • f) g x = c • b f g x := by
    simp only [hb, map_smul, smul_apply]
  have hbsmul₂ (c : ℂ) (f g) (x : E n) : b f (c • g) x = c • b f g x := by
    simp only [hb, map_smul]
  have hadd₁ (f f' g) : L (f + f') g = L f g + L f' g := by
    refine tendsto_nhds_unique (hL _ _) (((hL f g).add (hL f' g)).congr fun R ↦ ?_)
    simp only [hA, setAverage_eq, hbadd₁]
    rw [integral_add (hint f g R) (hint f' g R), smul_add]
  have hadd₂ (f g g') : L f (g + g') = L f g + L f g' := by
    refine tendsto_nhds_unique (hL _ _) (((hL f g).add (hL f g')).congr fun R ↦ ?_)
    simp only [hA, setAverage_eq, hbadd₂]
    rw [integral_add (hint f g R) (hint f g' R), smul_add]
  have hsmul₁ (c : ℂ) (f g) : L (c • f) g = c • L f g := by
    refine tendsto_nhds_unique (hL _ _) (((hL f g).const_smul c).congr fun R ↦ ?_)
    simp only [hA, setAverage_eq, hbsmul₁]
    rw [integral_smul, smul_comm]
  have hsmul₂ (c : ℂ) (f g) : L f (c • g) = c • L f g := by
    refine tendsto_nhds_unique (hL _ _) (((hL f g).const_smul c).congr fun R ↦ ?_)
    simp only [hA, setAverage_eq, hbsmul₂]
    rw [integral_smul, smul_comm]
  have hLM (f g) : ‖L f g‖ ≤ M * ‖f‖ * ‖g‖ :=
    le_of_tendsto (hL f g).norm (.of_forall fun R ↦ hAM R f g)
  let B₀ := LinearMap.mk₂ ℂ L hadd₁ hsmul₁ hadd₂ hsmul₂
  refine ⟨B₀.mkContinuous₂ M hLM, fun y f g ↦ ?_, fun f g c hc ↦ ?_⟩
  · change L (shiftLp p y f) (shiftLp q y g) = L f g
    have hby (x : E n) : b (shiftLp p y f) (shiftLp q y g) x = b f g (x + y) := by
      simp only [hb, shiftLp_shiftLp]
    have h0 := (tendsto_average_ball_comp_add_sub (hbc f g) (hbM f g) y).mono_left hU
    have h1 : Tendsto (fun R ↦ A R (shiftLp p y f) (shiftLp q y g)) U (𝓝 (L f g)) := by
      have := h0.add (hL f g)
      rw [zero_add] at this
      refine this.congr fun R ↦ ?_
      simp only [hA, hby, sub_add_cancel]
    exact tendsto_nhds_unique (hL _ _) h1
  · change L f g = c
    refine tendsto_nhds_unique (hL f g) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hU (eventually_gt_atTop 0)] with R hR
    have h1 : b f g = fun _ ↦ c := funext hc
    have h2 : volume.real (Metric.ball (0 : E n) R) ≠ 0 :=
      (ENNReal.toReal_pos (Metric.measure_ball_pos volume _ hR).ne' measure_ball_lt_top.ne).ne'
    simp only [hA, h1, setAverage_eq, setIntegral_const, inv_smul_smul₀ h2]

end StableSampling
