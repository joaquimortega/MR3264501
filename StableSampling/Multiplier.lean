/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.Synthesis
public import TauCeti.Analysis.Fourier.Multiplier.Duality
public import TauCeti.Analysis.Fourier.Multiplier.Density
public import TauCeti.Analysis.Fourier.Multiplier.Extension
public import TauCeti.Analysis.Fourier.Multiplier.AffineChangeOfVariables

/-!
# Multipliers of `𝓕L^p` and of periodic functions (Lemma 3.1)
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

variable {n : ℕ} {p q : ℝ≥0∞} {m : E n → ℂ}

/-- The multiplier inequality extends from the Schwartz class to all functions of `L^p` that are
inverse Fourier transforms of integrable functions. -/
theorem IsMultiplier.exists_fourierMultiplierBound (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hm : AEStronglyMeasurable m volume) {B : ℝ} (hB : ∀ᵐ ξ, ‖m ξ‖ ≤ B) (h : IsMultiplier p m) :
    ∃ C : ℝ≥0, TauCeti.FourierMultiplierBound p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ ℂ) C := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨C, hC⟩ := h
  have hm' : AEStronglyMeasurable (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ ℂ) volume :=
    hm.smul_const _
  have hB' : ∀ᵐ ξ, ‖m ξ • ContinuousLinearMap.id ℂ ℂ‖ ≤ B := by
    filter_upwards [hB] with ξ hξ
    simpa [norm_smul] using hξ
  refine ⟨C, TauCeti.FourierMultiplierBound.of_eLpNorm_le (zero_lt_one.trans_le hp).ne'
    (TauCeti.isFourierSymbol_iff.mpr ⟨⟨B, hB'⟩, fun x ↦
      (ContinuousLinearMap.apply ℂ ℂ x).continuous.comp_aestronglyMeasurable hm'⟩) ?_⟩
  intro a ha hap
  refine TauCeti.eLpNorm_fourierInv_clm_apply_le_of_forall_schwartzMap hp' hm' hB' ?_ ha hap
  intro s
  have hF : 𝓕 ((𝓕⁻ s : 𝓢(E n, ℂ)) : E n → ℂ) = s := by
    rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
  have := hC (𝓕⁻ s)
  rw [hF, SchwartzMap.fourierInv_coe] at this
  simpa using this

theorem isMultiplier_of_fourierMultiplierBound {C : ℝ≥0}
    (h : TauCeti.FourierMultiplierBound p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ ℂ) C) :
    IsMultiplier p m := by
  refine ⟨C, fun f ↦ ?_⟩
  have ha : Integrable (𝓕 (f : E n → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 f).integrable
  have hinv : 𝓕⁻ (𝓕 (f : E n → ℂ)) = (f : E n → ℂ) := by
    rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
      FourierTransform.fourierInv_fourier_eq]
  rcases eq_or_ne p 0 with rfl | hp0
  · have hint : Integrable fun ξ ↦ m ξ * 𝓕 (f : E n → ℂ) ξ := by
      simpa using h.isFourierSymbol.integrable_apply ha
    have hcont : Continuous (𝓕⁻ fun ξ ↦ m ξ * 𝓕 (f : E n → ℂ) ξ) := by
      rw [Real.fourierInv_eq_fourier_comp_neg]
      exact ((Measure.measurePreserving_neg volume).integrable_comp_of_integrable
        hint).continuous_fourier
    rw [eLpNorm_exponent_zero hcont.aestronglyMeasurable]
    exact bot_le
  have hfp : MemLp (𝓕⁻ (𝓕 (f : E n → ℂ))) p volume := by
    rw [hinv]
    exact f.memLp p hp0 volume
  have := (h.memLp_and_eLpNorm_le ha hfp).2
  rw [hinv] at this
  simpa using this

/-- A multiplier of `𝓕L^p` is a multiplier of `𝓕L^q`, `1/p + 1/q = 1` (p. 346). -/
theorem IsMultiplier.conjExponent (hp' : p ≠ ∞) (hpq : p.HolderConjugate q)
    (hm : AEStronglyMeasurable m volume) {B : ℝ} (hB : ∀ᵐ ξ, ‖m ξ‖ ≤ B) (h : IsMultiplier p m) :
    IsMultiplier q m := by
  have hp : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have : Fact (1 ≤ p) := ⟨hp⟩
  have : q.HolderConjugate p := hpq.symm
  obtain ⟨C, hC⟩ := h.exists_fourierMultiplierBound hp hp' hm hB
  have hm' : AEStronglyMeasurable (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ ℂ) volume :=
    hm.smul_const _
  have hB' : ∀ᵐ ξ, ‖m ξ • ContinuousLinearMap.id ℂ ℂ‖ ≤ B := by
    filter_upwards [hB] with ξ hξ
    simpa [norm_smul] using hξ
  refine ⟨C, fun f ↦ ?_⟩
  set L : ℂ →L[ℂ] StrongDual ℂ ℂ := ContinuousLinearMap.lsmul ℂ ℂ with hL
  have hLapp : ∀ c : ℂ, L c = c • ContinuousLinearMap.id ℂ ℂ := fun c ↦ by
    ext
    simp [hL]
  have hLn : ∀ c : ℂ, ‖L c‖ = ‖c‖ := fun c ↦ by simp [hLapp, norm_smul]
  set g : 𝓢(E n, StrongDual ℂ ℂ) := SchwartzMap.postcompCLM L
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := E n)).toContinuousLinearEquiv f)
  have hgx : (g : E n → StrongDual ℂ ℂ) = fun x ↦ L (f (-x)) := rfl
  set H : E n → ℂ := fun η ↦ m η * 𝓕 (f : E n → ℂ) η with hH
  have hHint : Integrable H := by
    have hf : Integrable (𝓕 (f : E n → ℂ)) := by
      rw [← SchwartzMap.fourier_coe]
      exact (𝓕 f).integrable
    exact hf.bdd_mul hm hB
  have hFg : ∀ ξ, 𝓕 (g : E n → StrongDual ℂ ℂ) ξ = L (𝓕 (f : E n → ℂ) (-ξ)) := by
    intro ξ
    have hfn : Integrable (fun x ↦ f (-x)) :=
      (Measure.measurePreserving_neg volume).integrable_comp_of_integrable f.integrable
    rw [← Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_comp_neg, hgx,
      Real.fourier_eq, Real.fourier_eq, ← L.integral_comp_comm]
    · exact integral_congr_ae (.of_forall fun x ↦ by
        simp only [Circle.smul_def, ← map_smul, smul_eq_mul])
    · exact (Real.fourierIntegral_convergent_iff ξ).2 hfn
  have hfun : (fun ξ ↦ ContinuousLinearMap.precomp ℂ (m (-ξ) • ContinuousLinearMap.id ℂ ℂ)
      (𝓕 (g : E n → StrongDual ℂ ℂ) ξ)) = fun ξ ↦ L (H (-ξ)) := by
    funext ξ
    ext
    simp [hFg, hLapp, hH, mul_comm]
  have hHn : Integrable (fun ξ ↦ H (-ξ)) :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hHint
  have hinv : 𝓕⁻ (fun ξ ↦ L (H (-ξ))) = fun x ↦ L (𝓕⁻ H (-x)) := by
    funext x
    rw [L.fourierInv_comp hHn, Real.fourierInv_eq_fourier_comp_neg,
      Real.fourierInv_eq_fourier_neg, neg_neg]
    simp only [neg_neg]
  have hdual := TauCeti.eLpNorm_fourierInv_precomp_fourier_le (q := q) (p := p) hp' hm' hB'
    (C := (C : ℝ≥0∞)) (fun v hv hvp ↦ (hC.memLp_and_eLpNorm_le hv hvp).2) g
  rw [hfun, hinv] at hdual
  have hcont : Continuous (𝓕⁻ H) := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    exact ((Measure.measurePreserving_neg volume).integrable_comp_of_integrable
      hHint).continuous_fourier
  have h1 : eLpNorm (fun x ↦ L (𝓕⁻ H (-x))) q volume = eLpNorm (𝓕⁻ H) q volume := by
    refine (eLpNorm_congr_norm_ae (f := fun x ↦ L (𝓕⁻ H (-x))) (g := 𝓕⁻ H ∘ Neg.neg)
      (L.continuous.comp (hcont.comp continuous_neg)).aestronglyMeasurable
      (hcont.comp continuous_neg).aestronglyMeasurable (.of_forall fun x ↦ hLn _)).trans ?_
    exact eLpNorm_comp_measurePreserving hcont.aestronglyMeasurable
      (Measure.measurePreserving_neg volume)
  have h2 : eLpNorm (g : E n → StrongDual ℂ ℂ) q volume = eLpNorm f q volume := by
    refine (eLpNorm_congr_norm_ae (g := (f : E n → ℂ) ∘ Neg.neg)
      g.continuous.aestronglyMeasurable (f.continuous.comp continuous_neg).aestronglyMeasurable
      (.of_forall fun x ↦ by simp [hgx, hLn])).trans ?_
    exact eLpNorm_comp_measurePreserving f.continuous.aestronglyMeasurable
      (Measure.measurePreserving_neg volume)
  rw [h1, h2] at hdual
  exact hdual

/-- The trigonometric polynomial with coefficients `c`. -/
def trigPoly (c : (Fin n → ℤ) →₀ ℂ) (ξ : E n) : ℂ :=
  c.sum fun k a ↦ a * Real.fourierChar (-⟪latticePt k, ξ⟫)

/-- `m` maps `𝓕ℓ^p` into `𝓕L^p`, as a bounded operator. For `p > 2` the product of `m` and an
element of `𝓕ℓ^p` has no meaning in general, so the inequality is for trigonometric polynomials. -/
def IsPeriodicMultiplier (p : ℝ≥0∞) (m : E n → ℂ) : Prop :=
  ∃ C : ℝ≥0, ∀ c : (Fin n → ℤ) →₀ ℂ,
    eLpNorm (𝓕⁻ fun ξ ↦ m ξ * trigPoly c ξ) p volume ≤ C * eLpNorm c p Measure.count

/-- The inequality of a periodic multiplier for absolutely convergent Fourier series. -/
theorem IsPeriodicMultiplier.exists_le_of_summable
    (hm : AEStronglyMeasurable m volume) {B : ℝ} (hB : ∀ᵐ ξ, ‖m ξ‖ ≤ B) (hc : HasCompactSupport m)
    (h : IsPeriodicMultiplier p m) :
    ∃ C : ℝ≥0, ∀ c : (Fin n → ℤ) → ℂ, Summable (fun k ↦ ‖c k‖) →
      eLpNorm (𝓕⁻ fun ξ ↦ m ξ * ∑' k, c k * Real.fourierChar (-⟪latticePt k, ξ⟫)) p volume ≤
        C * eLpNorm c p Measure.count := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun c hcs ↦ ?_⟩
  have hmint : Integrable m := by
    have h1 : IntegrableOn m (tsupport m) volume :=
      IntegrableOn.of_bound hc.measure_lt_top hm.restrict B (ae_restrict_of_ae hB)
    exact h1.integrable_of_forall_notMem_eq_zero fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  obtain ⟨s, hs⟩ := Filter.exists_seq_tendsto (atTop : Filter (Finset (Fin n → ℤ)))
  set e : (Fin n → ℤ) → E n → ℂ := fun k ξ ↦ Real.fourierChar (-⟪latticePt k, ξ⟫) with he
  have hen : ∀ k ξ, ‖e k ξ‖ = 1 := fun k ξ ↦ by simp [he]
  have hec : ∀ k, Continuous (e k) := fun k ↦
    continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
      (continuous_const.inner continuous_id).neg)
  set cN : ℕ → (Fin n → ℤ) →₀ ℂ := fun N ↦ Finsupp.indicator (s N) fun k _ ↦ c k with hcN
  have htrig : ∀ N ξ, trigPoly (cN N) ξ = ∑ k ∈ s N, c k * e k ξ := by
    intro N ξ
    rw [trigPoly, Finsupp.sum_of_support_subset (cN N) (Finsupp.support_indicator_subset _ _) _
      (by simp)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [hcN, Finsupp.indicator_of_mem hk, he]
  set S : E n → ℂ := fun ξ ↦ ∑' k, c k * e k ξ
  have hsum : ∀ ξ, Summable fun k ↦ c k * e k ξ := fun ξ ↦
    Summable.of_norm (by simpa [hen] using hcs)
  have hScont : Continuous S :=
    continuous_tsum (fun k ↦ continuous_const.mul (hec k)) hcs fun k ξ ↦ by simp [hen]
  have hSint : Integrable fun ξ ↦ m ξ * S ξ := by
    refine hmint.mul_bdd (c := ∑' k, ‖c k‖) hScont.aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
    exact (norm_tsum_le_tsum_norm (by simpa [hen] using hcs)).trans_eq (by simp [hen])
  have hNint : ∀ N, Integrable fun ξ ↦ m ξ * trigPoly (cN N) ξ := by
    intro N
    simp only [htrig]
    refine hmint.mul_bdd (c := ∑ k ∈ s N, ‖c k‖)
      (continuous_finsetSum _ fun k _ ↦ continuous_const.mul (hec k)).aestronglyMeasurable
      (.of_forall fun ξ ↦ ?_)
    exact (norm_sum_le _ _).trans_eq (by simp [hen])
  have hcont : ∀ F : E n → ℂ, Integrable F → Continuous (𝓕⁻ F) := fun F hF ↦ by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    exact ((Measure.measurePreserving_neg volume).integrable_comp_of_integrable
      hF).continuous_fourier
  have hlim : ∀ x, Tendsto (fun N ↦ 𝓕⁻ (fun ξ ↦ m ξ * trigPoly (cN N) ξ) x) atTop
      (𝓝 (𝓕⁻ (fun ξ ↦ m ξ * S ξ) x)) := by
    intro x
    simp only [Real.fourierInv_eq]
    refine tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖m ξ‖ * ∑' k, ‖c k‖)
      (fun N ↦ ?_) (hmint.norm.mul_const _) (fun N ↦ .of_forall fun ξ ↦ ?_)
      (.of_forall fun ξ ↦ ?_)
    · exact ((Real.fourierIntegral_convergent_iff (-x)).2 (hNint N)).aestronglyMeasurable.congr
        (.of_forall fun ξ ↦ by simp [inner_neg_right])
    · rw [Circle.norm_smul, norm_mul, htrig]
      gcongr
      exact (norm_sum_le _ _).trans ((by simp [hen] : _ ≤ ∑ k ∈ s N, ‖c k‖).trans
        (hcs.sum_le_tsum _ fun _ _ ↦ norm_nonneg _))
    · simp only [htrig]
      exact (((hsum ξ).hasSum.comp hs).const_mul (m ξ)).const_smul _
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun N ↦ (hcont _ (hNint N)).aestronglyMeasurable) _
    (hcont _ hSint).aestronglyMeasurable (.of_forall hlim)).trans ?_
  refine liminf_le_of_frequently_le' (Frequently.of_forall fun N ↦ ?_)
  refine (hC (cN N)).trans ?_
  gcongr
  have : (cN N : (Fin n → ℤ) → ℂ) = (s N : Set (Fin n → ℤ)).indicator c := by
    funext k
    by_cases hk : k ∈ s N <;> simp [hcN, Finsupp.indicator_apply, hk]
  rw [this]
  exact eLpNorm_indicator_le _ (s N).measurableSet.nullMeasurableSet

/-- Lemma 3.1, (a) ⇒ (b). -/
private theorem IsMultiplier.isPeriodicMultiplier (hp : 1 ≤ p) (hc : HasCompactSupport m)
    (h : IsMultiplier p m) : IsPeriodicMultiplier p m := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨θ, -, -, hθ⟩ := exists_reproducing (n := n) (K := tsupport m) hc isOpen_univ
    (subset_univ _)
  obtain ⟨C', hC'⟩ := exists_eLpNorm_synth_le (n := n) hp θ
  have hθ1 : ∀ ξ ∈ tsupport m, 𝓕 (θ : E n → ℂ) ξ = 1 := fun ξ hξ ↦
    hθ.self_of_nhdsSet ξ hξ
  refine ⟨C * C', fun c ↦ ?_⟩
  set u : 𝓢(E n, ℂ) :=
    ∑ k ∈ c.support, c k • SchwartzMap.compSubConstCLM ℂ (latticePt k) θ with hu
  have hux : ∀ x, u x = ∑ k ∈ c.support, c k * θ (x - latticePt k) := fun x ↦ by
    simp [hu]
  have husynth : (u : E n → ℂ) = synth θ c := by
    funext x
    rw [hux, synth, tsum_eq_sum (s := c.support) fun k hk ↦ by
      rw [Finsupp.notMem_support_iff.1 hk, zero_mul]]
  have hFu : ∀ ξ, 𝓕 (u : E n → ℂ) ξ = 𝓕 (θ : E n → ℂ) ξ * trigPoly c ξ := by
    intro ξ
    have htr : ∀ k : Fin n → ℤ, 𝓕 (fun x ↦ θ (x - latticePt k)) ξ =
        Real.fourierChar (-⟪latticePt k, ξ⟫) * 𝓕 (θ : E n → ℂ) ξ := by
      intro k
      have := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
        (innerₗ (E n)) (θ : E n → ℂ) (-latticePt k)) ξ
      simp only [Function.comp_def, ← sub_eq_add_neg, map_neg, LinearMap.neg_apply,
        innerₗ_apply_apply, Circle.smul_def, smul_eq_mul] at this
      exact this
    have hint : ∀ k ∈ c.support, Integrable fun x : E n ↦
        Real.fourierChar (-⟪x, ξ⟫) • (c k * θ (x - latticePt k)) := fun k _ ↦
      (Real.fourierIntegral_convergent_iff ξ).2
        ((θ.integrable.comp_sub_right (latticePt k)).const_mul (c k))
    rw [trigPoly, Finsupp.sum, Finset.mul_sum, Real.fourier_eq]
    simp_rw [hux, Finset.smul_sum]
    rw [integral_finsetSum _ hint]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_left_comm, mul_comm (𝓕 (θ : E n → ℂ) ξ), ← htr, Real.fourier_eq,
      ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x ↦ (mul_smul_comm _ _ _).symm)
  have hmul : (fun ξ ↦ m ξ * 𝓕 (u : E n → ℂ) ξ) = fun ξ ↦ m ξ * trigPoly c ξ := by
    funext ξ
    by_cases hξ : ξ ∈ tsupport m
    · rw [hFu, hθ1 ξ hξ, one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hξ]
  have hcL : MemLp (c : (Fin n → ℤ) → ℂ) p Measure.count := by
    have hsupp : (c.support : Set (Fin n → ℤ)).indicator c = c := by
      funext k
      by_cases hk : k ∈ c.support
      · simp [hk]
      · simp [Finsupp.notMem_support_iff.1 hk]
    have : IsFiniteMeasure (Measure.count.restrict (c.support : Set (Fin n → ℤ))) :=
      ⟨by simp⟩
    rw [← hsupp, memLp_indicator_iff_restrict c.support.measurableSet.nullMeasurableSet]
    exact MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable (∑ k ∈ c.support, ‖c k‖)
      (ae_restrict_of_forall_mem c.support.measurableSet fun k hk ↦
        Finset.single_le_sum (f := fun k ↦ ‖c k‖) (fun _ _ ↦ norm_nonneg _) hk)
  have := hC u
  rw [hmul, husynth] at this
  refine this.trans ?_
  rw [ENNReal.coe_mul, mul_assoc]
  gcongr
  exact hC' c hcL

/-- Lemma 3.1, (b) ⇒ (a), for a piece of the symbol localized near the point `z`. -/
private theorem IsPeriodicMultiplier.exists_le_of_local (hp : 1 ≤ p)
    (hm : AEStronglyMeasurable m volume) {B : ℝ} (hB : ∀ᵐ ξ, ‖m ξ‖ ≤ B) (hc : HasCompactSupport m)
    (h : IsPeriodicMultiplier p m) (z : E n) (χ : 𝓢(E n, ℂ))
    (hχ : Function.support χ ⊆ Metric.closedBall z (1 / 8)) :
    ∃ C : ℝ≥0, ∀ f : 𝓢(E n, ℂ),
      eLpNorm (𝓕⁻ fun ξ ↦ m ξ * (χ ξ * 𝓕 (f : E n → ℂ) ξ)) p volume ≤
        C * eLpNorm f p volume := by
  obtain ⟨P, hP⟩ := h.exists_le_of_summable hm hB hc
  obtain ⟨S, hS⟩ := exists_sampleNorm_le (n := n) hp (isCompact_closedBall z (1 / 8))
    isSeparatedFor_lattice
  set β : ContDiffBump z := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hβc : HasCompactSupport fun ξ ↦ (β ξ : ℂ) :=
    β.hasCompactSupport.comp_left Complex.ofReal_zero
  set χ' : 𝓢(E n, ℂ) :=
    hβc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp β.contDiff)
  have hχ'x : ∀ ξ, χ' ξ = (β ξ : ℂ) := fun _ ↦ rfl
  set θ : 𝓢(E n, ℂ) := 𝓕⁻ χ with hθ
  set θ' : 𝓢(E n, ℂ) := 𝓕⁻ χ' with hθ'
  have hFθ : 𝓕 (θ : E n → ℂ) = χ := by
    rw [← SchwartzMap.fourier_coe, hθ, FourierTransform.fourier_fourierInv_eq]
  have hFθ' : 𝓕 (θ' : E n → ℂ) = χ' := by
    rw [← SchwartzMap.fourier_coe, hθ', FourierTransform.fourier_fourierInv_eq]
  set A : ℝ≥0∞ := eLpNorm θ 1 volume
  set A' : ℝ≥0∞ := eLpNorm θ' 1 volume with hA'
  have htop : A' * (P * (S * A)) ≠ ∞ :=
    ENNReal.mul_ne_top (θ'.memLp 1 one_ne_zero volume).eLpNorm_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (θ.memLp 1 one_ne_zero volume).eLpNorm_ne_top))
  refine ⟨(A' * (P * (S * A))).toNNReal, fun f ↦ ?_⟩
  rw [ENNReal.coe_toNNReal htop]
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hFfi : Integrable (𝓕 (f : E n → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 f).integrable
  have hFf : ContDiff ℝ (⊤ : ℕ∞) (𝓕 (f : E n → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 f).smooth ⊤
  have hFc : HasCompactSupport fun ξ ↦ χ ξ * 𝓕 (f : E n → ℂ) ξ :=
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z (1 / 8))
      hχ).mul_right
  set F : 𝓢(E n, ℂ) := hFc.toSchwartzMap ((χ.smooth ⊤).mul hFf)
  have hFx : ∀ ξ, F ξ = χ ξ * 𝓕 (f : E n → ℂ) ξ := fun _ ↦ rfl
  have hFsupp : ∀ ξ, F ξ ≠ 0 → dist ξ z ≤ 1 / 8 := fun ξ hξ ↦
    hχ (Function.mem_support.2 (left_ne_zero_of_mul (hFx ξ ▸ hξ)))
  set g : 𝓢(E n, ℂ) := 𝓕⁻ F with hg
  have hgconv : (g : E n → ℂ) = conv f θ := by
    have hinv : 𝓕⁻ (𝓕 (f : E n → ℂ)) = (f : E n → ℂ) := by
      rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
        FourierTransform.fourierInv_fourier_eq]
    rw [← hinv, conv_fourierInv hFfi, hFθ, hg, SchwartzMap.fourierInv_coe]
    exact congrArg _ (funext fun ξ ↦ by rw [hFx, mul_comm])
  have hgle : eLpNorm g p volume ≤ A * eLpNorm f p volume := by
    rw [hgconv]
    exact eLpNorm_conv_le hp (f.memLp p hp0 volume) θ
  have hgPW : (g : E n → ℂ) ∈ PW p (Metric.closedBall z (1 / 8)) := by
    have hsub : tsupport F ⊆ Metric.closedBall z (1 / 8) :=
      closure_minimal (fun ξ hξ ↦ hFsupp ξ hξ) Metric.isClosed_closedBall
    have := fourierInv_mem_PW F hsub hp0
    rwa [← SchwartzMap.fourierInv_coe] at this
  set c : (Fin n → ℤ) → ℂ := fun k ↦ g (latticePt k) with hcdef
  have hcsum : Summable fun k ↦ ‖c k‖ := by
    simpa [hcdef] using summable_norm_latticePt g 0
  have hcle : eLpNorm c p Measure.count ≤ S * (A * eLpNorm f p volume) := by
    rw [hcdef, ← sampleNorm_lattice]
    exact (hS _ hgPW).trans (by gcongr)
  set G : E n → ℂ := fun ξ ↦ ∑' k, c k * Real.fourierChar (-⟪latticePt k, ξ⟫) with hG
  have hpois : ∀ ξ, G ξ = ∑' k : Fin n → ℤ, F (ξ + latticePt k) := by
    intro ξ
    rw [tsum_latticePt_eq F ξ, hG, ← (Equiv.neg (Fin n → ℤ)).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    have h1 : 𝓕 (F : E n → ℂ) (latticePt (-k)) = c k := by
      have hgF : (g : E n → ℂ) = 𝓕⁻ (F : E n → ℂ) := by rw [hg, SchwartzMap.fourierInv_coe]
      change _ = g (latticePt k)
      rw [hgF, Real.fourierInv_eq_fourier_neg, latticePt_neg]
    rw [Equiv.neg_apply, h1]
    simp [inner_neg_right, real_inner_comm]
  have hχG : ∀ ξ, χ' ξ * G ξ = F ξ := by
    intro ξ
    by_cases hξ : dist ξ z < 1 / 4
    · have hG0 : G ξ = F ξ := by
        rw [hpois, tsum_eq_single 0]
        · rw [latticePt_zero, add_zero]
        intro k hk
        by_contra hne
        have h1 := hFsupp _ hne
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
        have h2 : (1 : ℝ) ≤ ‖latticePt k‖ := by
          refine le_trans ?_ (PiLp.norm_apply_le (latticePt k) i)
          simp only [latticePt, Real.norm_eq_abs]
          exact_mod_cast Int.one_le_abs hi
        have h3 : ‖latticePt k‖ ≤ dist (ξ + latticePt k) z + dist ξ z := by
          rw [dist_eq_norm, dist_eq_norm]
          refine le_trans (le_of_eq ?_) (norm_sub_le _ _)
          congr 1
          abel
        linarith
      rw [hG0]
      by_cases h0 : F ξ = 0
      · rw [h0, mul_zero]
      rw [hχ'x, β.one_of_mem_closedBall (Metric.mem_closedBall.2 (hFsupp ξ h0)),
        Complex.ofReal_one, one_mul]
    · have h0 : F ξ = 0 := by
        by_contra h0
        exact hξ ((hFsupp ξ h0).trans_lt (by norm_num))
      rw [h0, hχ'x, β.zero_of_le_dist (not_lt.1 hξ), Complex.ofReal_zero, zero_mul]
  have hmint : Integrable m := by
    have h1 : IntegrableOn m (tsupport m) volume :=
      IntegrableOn.of_bound hc.measure_lt_top hm.restrict B (ae_restrict_of_ae hB)
    exact h1.integrable_of_forall_notMem_eq_zero fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hGcont : Continuous G :=
    continuous_tsum (fun k ↦ continuous_const.mul (continuous_subtypeVal.comp
      (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id).neg)))
      hcsum fun k ξ ↦ by simp
  have hmG : Integrable fun ξ ↦ m ξ * G ξ := by
    refine hmint.mul_bdd (c := ∑' k, ‖c k‖) hGcont.aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
    exact (norm_tsum_le_tsum_norm (by simpa using hcsum)).trans_eq (by simp)
  have hmGle : eLpNorm (𝓕⁻ fun ξ ↦ m ξ * G ξ) p volume ≤
      P * (S * (A * eLpNorm f p volume)) := (hP c hcsum).trans (by gcongr)
  have hmGp : MemLp (𝓕⁻ fun ξ ↦ m ξ * G ξ) p volume := by
    refine (memLp_iff_eLpNorm_of_ne_zero hp0).2 (hmGle.trans_lt ?_)
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.mul_lt_top (θ.memLp 1 one_ne_zero volume).eLpNorm_lt_top
        (f.memLp p hp0 volume).eLpNorm_lt_top))
  have hfinal : (𝓕⁻ fun ξ ↦ m ξ * (χ ξ * 𝓕 (f : E n → ℂ) ξ)) =
      conv (𝓕⁻ fun ξ ↦ m ξ * G ξ) θ' := by
    rw [conv_fourierInv hmG, hFθ']
    exact congrArg _ (funext fun ξ ↦ by rw [← hFx, ← hχG]; ring)
  rw [hfinal]
  refine (eLpNorm_conv_le hp hmGp θ').trans ?_
  rw [← hA', mul_assoc A', mul_assoc (P : ℝ≥0∞), mul_assoc (S : ℝ≥0∞)]
  gcongr

/-- Lemma 3.1, (b) ⇒ (a). -/
private theorem IsPeriodicMultiplier.isMultiplier (hp : 1 ≤ p)
    (hm : AEStronglyMeasurable m volume) {B : ℝ} (hB : ∀ᵐ ξ, ‖m ξ‖ ≤ B) (hc : HasCompactSupport m)
    (h : IsPeriodicMultiplier p m) : IsMultiplier p m := by
  obtain ⟨t, -, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded
    (IsCompact.totallyBounded hc) (1 / 16) (by norm_num)
  set M := htf.toFinset.card
  set z : Fin M → E n := fun i ↦ (htf.toFinset.equivFin.symm i : E n)
  set β : (i : Fin M) → ContDiffBump (z i) :=
    fun i ↦ ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  set ρ : Fin M → E n → ℝ := fun i ξ ↦ β i ξ * ∏ j ∈ Finset.univ with j < i, (1 - β j ξ) with hρ
  have hρsupp : ∀ i, Function.support (fun ξ ↦ (ρ i ξ : ℂ)) ⊆ Metric.closedBall (z i) (1 / 8) := by
    intro i ξ hξ
    have h1 : β i ξ ≠ 0 := by
      intro h0
      exact hξ (by simp [hρ, h0])
    have h2 : ξ ∈ Function.support (β i) := h1
    rw [(β i).support_eq] at h2
    exact Metric.ball_subset_closedBall h2
  have hρc : ∀ i, HasCompactSupport fun ξ ↦ (ρ i ξ : ℂ) := fun i ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) (hρsupp i)
  have hρd : ∀ i, ContDiff ℝ (⊤ : ℕ∞) fun ξ ↦ (ρ i ξ : ℂ) := fun i ↦
    Complex.ofRealCLM.contDiff.comp ((β i).contDiff.mul
      (contDiff_prod fun j _ ↦ contDiff_const.sub (β j).contDiff))
  set χ : Fin M → 𝓢(E n, ℂ) := fun i ↦ (hρc i).toSchwartzMap (hρd i)
  have hχx : ∀ i ξ, χ i ξ = (ρ i ξ : ℂ) := fun _ _ ↦ rfl
  have hsum : ∀ ξ, m ξ * ∑ i, χ i ξ = m ξ := by
    intro ξ
    by_cases hξ : ξ ∈ tsupport m
    · obtain ⟨y, hy, hξy⟩ := mem_iUnion₂.1 (hcov hξ)
      set i := htf.toFinset.equivFin ⟨y, htf.mem_toFinset.2 hy⟩ with hi
      have hz : z i = y := by simp [z, hi]
      have h1 : β i ξ = 1 := (β i).one_of_mem_closedBall
        (show dist ξ (z i) ≤ 1 / 16 by rw [hz]; exact (Metric.mem_ball.1 hξy).le)
      have h2 : ∑ i, ρ i ξ = 1 := by
        have := Finset.prod_one_sub_ordered Finset.univ fun j ↦ β j ξ
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h1, sub_self])] at this
        simp only [hρ]
        linarith
      simp only [hχx]
      rw [← Complex.ofReal_sum, h2, Complex.ofReal_one, mul_one]
    · simp [image_eq_zero_of_notMem_tsupport hξ]
  choose C hC using fun i ↦
    h.exists_le_of_local hp hm hB hc (z i) (χ i) (hρsupp i)
  refine ⟨∑ i, C i, fun f ↦ ?_⟩
  have hFfi : Integrable (𝓕 (f : E n → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 f).integrable
  set H : Fin M → E n → ℂ := fun i ξ ↦ m ξ * (χ i ξ * 𝓕 (f : E n → ℂ) ξ) with hH
  have hHint : ∀ i, Integrable (H i) := by
    intro i
    have hb : Integrable fun ξ ↦ χ i ξ * 𝓕 (f : E n → ℂ) ξ :=
      hFfi.bdd_mul (χ i).continuous.aestronglyMeasurable
        (.of_forall fun ξ ↦ (χ i).norm_le_seminorm ℝ ξ)
    exact hb.bdd_mul hm hB
  have hsplit : (𝓕⁻ fun ξ ↦ m ξ * 𝓕 (f : E n → ℂ) ξ) = ∑ i, 𝓕⁻ (H i) := by
    funext x
    have e1 : (fun ξ ↦ m ξ * 𝓕 (f : E n → ℂ) ξ) = fun ξ ↦ ∑ i, H i ξ := by
      funext ξ
      simp only [hH]
      rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc, hsum]
    rw [e1, Finset.sum_apply]
    simp only [Real.fourierInv_eq, Finset.smul_sum]
    refine integral_finsetSum _ fun i _ ↦ ?_
    exact ((Real.fourierIntegral_convergent_iff (-x)).2 (hHint i)).congr
      (.of_forall fun ξ ↦ by simp [inner_neg_right])
  rw [hsplit]
  refine (eLpNorm_sum_le hp).trans ?_
  rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ hC i f

/-- **Lemma 3.1**. -/
theorem isMultiplier_iff_isPeriodicMultiplier (hp : 1 ≤ p)
    (hm : AEStronglyMeasurable m volume) {B : ℝ} (hB : ∀ᵐ ξ, ‖m ξ‖ ≤ B) (hc : HasCompactSupport m) :
    IsMultiplier p m ↔ IsPeriodicMultiplier p m :=
  ⟨fun h ↦ h.isPeriodicMultiplier hp hc, fun h ↦ h.isMultiplier hp hm hB hc⟩
/-!
## Implementation notes

* (b) ⇒ (a) of Lemma 3.1 uses a smooth partition of unity subordinate to balls of radius `1/8`
  (the paper takes cubes of side one, in the normalization with period `2π`), and the Poisson
  formula is applied to `χ 𝓕f` itself.
* The duality `p ↔ q` goes through `TauCeti.eLpNorm_fourierInv_precomp_fourier_le`.
-/

end StableSampling
