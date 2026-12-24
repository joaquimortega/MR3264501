/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.PlancherelPolya
public import StableSampling.Poisson
public import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# The product with a Schwartz function (Lemma 2.3)

The series `u = ∑ c(k) θ(· - k)` of translates of a Schwartz function `θ` with coefficients in
`ℓ^p(ℤⁿ)`: convergence, the bound `‖u‖_p ≤ C ‖c‖_p`, its Fourier transform, and its membership in
`E_K^p` when the spectrum of `θ` is in `K`.
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

variable {n : ℕ} {p : ℝ≥0∞} {K : Set (E n)}

/-- The function `u(x) = ∑ c(k) θ(x - k)`, whose Fourier transform is `𝓕 θ` times the periodic
distribution with coefficients `c`. -/
def synth (θ : 𝓢(E n, ℂ)) (c : (Fin n → ℤ) → ℂ) (x : E n) : ℂ :=
  ∑' k, c k * θ (x - latticePt k)

/-- The sums `∑_k |θ(x - k)|` are bounded uniformly in `x`. -/
private theorem exists_tsum_enorm_translate_le (θ : 𝓢(E n, ℂ)) :
    ∃ S : ℝ≥0, ∀ x, ∑' k : Fin n → ℤ, ‖θ (x - latticePt k)‖ₑ ≤ S := by
  obtain ⟨S, hS⟩ := exists_tsum_schwartz_le (isSeparatedFor_lattice (n := n))
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) θ)
  refine ⟨S, fun x ↦ ?_⟩
  refine le_of_eq_of_le ?_ (hS x)
  refine Eq.trans ?_ ((Equiv.ofInjective latticePt (latticePt_injective (n := n))).tsum_eq
    fun l : range (latticePt (n := n)) ↦
      ‖SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) θ
        ((l : E n) - x)‖ₑ)
  refine tsum_congr fun k ↦ ?_
  simp [Equiv.ofInjective_apply]

/-- On a ball, the translates of a Schwartz function are dominated by a summable family. -/
private theorem exists_summable_norm_translate_le (θ : 𝓢(E n, ℂ)) (R : ℝ) :
    ∃ u : (Fin n → ℤ) → ℝ, Summable u ∧ ∀ k x, ‖x‖ ≤ R → ‖θ (x - latticePt k)‖ ≤ u k := by
  obtain ⟨u, hu, hle⟩ := ZLattice.exists_summable_forall_norm_poisson_left_le
    (Submodule.span ℤ (range (EuclideanSpace.basisFun (Fin n) ℝ)))
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) θ) R
  refine ⟨u ∘ latticeSpanEquiv n, (latticeSpanEquiv n).summable_iff.2 hu, fun k x hx ↦ ?_⟩
  have h := hle (latticeSpanEquiv n k) (-x) (by simpa using hx)
  rw [Function.comp_apply]
  rw [coe_latticeSpanEquiv] at h
  simpa [sub_eq_add_neg, add_comm] using h

/-- The values of an `ℓ^p` sequence are bounded. -/
private theorem norm_le_of_memLp_count (hp : 1 ≤ p) {c : (Fin n → ℤ) → ℂ}
    (hc : MemLp c p Measure.count) (k : Fin n → ℤ) :
    ‖c k‖ ≤ (eLpNorm c p Measure.count).toReal := by
  have h := ENNReal.toReal_mono hc.eLpNorm_lt_top.ne
    (eNorm_le_eLpNorm_count c k (zero_lt_one.trans_le hp).ne')
  simpa using h

/-- The series defining `synth θ c` converges absolutely when `c ∈ ℓ^p`, `p ≥ 1`. -/
theorem summable_synth (hp : 1 ≤ p) (θ : 𝓢(E n, ℂ)) {c : (Fin n → ℤ) → ℂ}
    (hc : MemLp c p Measure.count) (x : E n) :
    Summable fun k ↦ ‖c k * θ (x - latticePt k)‖ := by
  obtain ⟨u, hu, hle⟩ := exists_summable_norm_translate_le θ ‖x‖
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (hu.mul_left (eLpNorm c p Measure.count).toReal)
  rw [norm_mul]
  exact mul_le_mul (norm_le_of_memLp_count hp hc k) (hle k x le_rfl) (norm_nonneg _)
    ENNReal.toReal_nonneg

/-- For `c ∈ ℓ^p`, `p ≥ 1`, the function `synth θ c` is continuous. -/
theorem continuous_synth (hp : 1 ≤ p) (θ : 𝓢(E n, ℂ)) {c : (Fin n → ℤ) → ℂ}
    (hc : MemLp c p Measure.count) : Continuous (synth θ c) := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  obtain ⟨u, hu, hle⟩ := exists_summable_norm_translate_le θ (‖x₀‖ + 1)
  have h : ContinuousOn (synth θ c) (Metric.ball x₀ 1) := by
    refine continuousOn_tsum (fun k ↦ ?_) (hu.mul_left (eLpNorm c p Measure.count).toReal)
      fun k x hx ↦ ?_
    · exact (continuous_const.mul
        (θ.continuous.comp (continuous_id.sub continuous_const))).continuousOn
    have hx' : ‖x‖ ≤ ‖x₀‖ + 1 := by
      have := norm_le_norm_add_norm_sub' x x₀
      rw [Metric.mem_ball, dist_eq_norm] at hx
      linarith
    rw [norm_mul]
    exact mul_le_mul (norm_le_of_memLp_count hp hc k) (hle k x hx') (norm_nonneg _)
      ENNReal.toReal_nonneg
  exact h.continuousAt (Metric.ball_mem_nhds x₀ one_pos)

/-- **Lemma 2.3**: `‖u‖_p ≤ C ‖c‖_p`. -/
theorem exists_eLpNorm_synth_le (hp : 1 ≤ p) (θ : 𝓢(E n, ℂ)) :
    ∃ C : ℝ≥0, ∀ c : (Fin n → ℤ) → ℂ, MemLp c p Measure.count →
      eLpNorm (synth θ c) p volume ≤ C * eLpNorm c p Measure.count := by
  obtain ⟨S, hS⟩ := exists_tsum_enorm_translate_le θ
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpt (c : (Fin n → ℤ) → ℂ) (x : E n) :
      ‖synth θ c x‖ₑ ≤ ∑' k, ‖c k‖ₑ * ‖θ (x - latticePt k)‖ₑ :=
    eNorm_tsum_le_tsum_eNorm.trans_eq (by simp only [eNorm_mul])
  rcases eq_or_ne p ∞ with rfl | hptop
  · refine ⟨S, fun c hc ↦ ?_⟩
    rw [eLpNorm_exponent_top (continuous_synth hp θ hc).aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun x ↦ ?_)
    refine (hpt c x).trans ?_
    refine (tsum_le_tsum fun k ↦ mul_le_mul' (eNorm_le_eLpNorm_count c k hp0) le_rfl).trans ?_
    rw [ENNReal.tsum_mul_left, mul_comm (S : ℝ≥0∞)]
    exact mul_le_mul' le_rfl (hS x)
  set q := p.toReal with hqdef
  have hq : 1 ≤ q := by simpa using ENNReal.toReal_mono hptop hp
  have hq0 : 0 < q := by positivity
  set B : ℝ≥0∞ := ∫⁻ y, ‖θ y‖ₑ
  have hBtop : B ≠ ∞ := θ.integrable.hasFiniteIntegral.ne
  set A : ℝ≥0∞ := ((S : ℝ≥0∞) ^ (q - 1) * B) ^ q⁻¹ with hA
  have hAtop : A ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hq0.le)
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.coe_ne_top) hBtop)
  refine ⟨A.toNNReal, fun c hc ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hAtop]
  have hθm (k : Fin n → ℤ) : Measurable fun x ↦ ‖θ (x - latticePt k)‖ₑ :=
    (θ.continuous.comp (continuous_id.sub continuous_const)).eNorm.measurable
  have hptq (x : E n) : ‖synth θ c x‖ₑ ^ q ≤
      (S : ℝ≥0∞) ^ (q - 1) * ∑' k, ‖c k‖ₑ ^ q * ‖θ (x - latticePt k)‖ₑ := by
    have h := rpow_lintegral_mul_le (Measure.count : Measure (Fin n → ℤ))
      (g := fun k ↦ ‖c k‖ₑ) (w := fun k ↦ ‖θ (x - latticePt k)‖ₑ)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable hq
    simp only [lintegral_count] at h
    refine (ENNReal.rpow_le_rpow (hpt c x) hq0.le).trans (h.trans ?_)
    exact mul_le_mul' (ENNReal.rpow_le_rpow (hS x) (by linarith)) le_rfl
  have hint : ∫⁻ x, ‖synth θ c x‖ₑ ^ q ≤
      ((S : ℝ≥0∞) ^ (q - 1) * B) * ∑' k, ‖c k‖ₑ ^ q := by
    refine (lintegral_mono hptq).trans_eq ?_
    rw [lintegral_const_mul' _ _
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.coe_ne_top), mul_assoc,
      lintegral_tsum fun k ↦ ((hθm k).const_mul _).aemeasurable]
    congr 1
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [lintegral_const_mul _ (hθm k), mul_comm]
    congr 1
    exact lintegral_sub_right_eq_self (fun y ↦ ‖θ y‖ₑ) (latticePt k)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
      (continuous_synth hp θ hc).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hc.aestronglyMeasurable,
    lintegral_count, ← hqdef, hA, one_div,
    ← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hq0.le)]
  exact ENNReal.rpow_le_rpow hint (inv_nonneg.2 hq0.le)

/-- The pairing of a translate of `θ` with the Fourier transform of `φ`. -/
private theorem integral_translate_mul_fourier (θ φ : 𝓢(E n, ℂ)) (v : E n) :
    ∫ x, θ (x - v) * 𝓕 (φ : E n → ℂ) x =
      ∫ ξ, Real.fourierChar (-⟪v, ξ⟫) * (𝓕 (θ : E n → ℂ) ξ * φ ξ) := by
  have h := SchwartzMap.integral_fourier_mul_eq (SchwartzMap.compSubConstCLM ℂ v θ) φ
  simp only [SchwartzMap.fourier_coe, SchwartzMap.compSubConstCLM_apply] at h
  refine h.symm.trans (integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_))
  have h2 : 𝓕 (SchwartzMap.compSubConstCLM ℂ v θ : E n → ℂ) ξ =
      Real.fourierChar (-⟪v, ξ⟫) * 𝓕 (θ : E n → ℂ) ξ := by
    rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe,
      SchwartzMap.fourier_compSubConstCLM_apply, Circle.smul_def, smul_eq_mul]
  change 𝓕 (SchwartzMap.compSubConstCLM ℂ v θ : E n → ℂ) ξ * φ ξ = _
  rw [h2, mul_assoc]

/-- A sequence of `ℓ^p` times the values at the lattice of the Fourier transform of a Schwartz
function is summable. -/
theorem summable_mul_fourier_latticePt (hp : 1 ≤ p) {c : (Fin n → ℤ) → ℂ}
    (hc : MemLp c p Measure.count) (ψ : 𝓢(E n, ℂ)) :
    Summable fun k ↦ c k * 𝓕 (ψ : E n → ℂ) (latticePt k) := by
  refine Summable.of_norm_bounded
    ((summable_norm_latticePt (𝓕 ψ) 0).mul_left (eLpNorm c p Measure.count).toReal) fun k ↦ ?_
  rw [norm_mul, zero_add, SchwartzMap.fourier_coe]
  exact mul_le_mul_of_nonneg_right (norm_le_of_memLp_count hp hc k) (norm_nonneg _)

/-- **Lemma 2.3**: the Fourier transform of `u` is the product of `𝓕 θ` and
`G = ∑ c(k) e^{-2πi⟪k, ·⟫}`. -/
theorem integral_synth_mul_fourier (hp : 1 ≤ p) (θ : 𝓢(E n, ℂ)) {c : (Fin n → ℤ) → ℂ}
    (hc : MemLp c p Measure.count) (φ : 𝓢(E n, ℂ)) :
    ∫ x, synth θ c x * 𝓕 (φ : E n → ℂ) x =
      ∑' k, c k * ∫ ξ, Real.fourierChar (-⟪latticePt k, ξ⟫) * (𝓕 (θ : E n → ℂ) ξ * φ ξ) := by
  obtain ⟨S, hS⟩ := exists_tsum_enorm_translate_le θ
  set M := eLpNorm c p Measure.count
  have hMtop : M ≠ ∞ := hc.eLpNorm_lt_top.ne
  set g : E n → ℂ := 𝓕 (φ : E n → ℂ) with hg
  have hgφ : g = ⇑(𝓕 φ : 𝓢(E n, ℂ)) := by rw [hg, SchwartzMap.fourier_coe]
  have hgc : Continuous g := hgφ ▸ (𝓕 φ : 𝓢(E n, ℂ)).continuous
  have hgi : Integrable g := hgφ ▸ (𝓕 φ : 𝓢(E n, ℂ)).integrable
  have hGtop : ∫⁻ x, ‖g x‖ₑ ≠ ∞ := hgi.hasFiniteIntegral.ne
  have hθc (k : Fin n → ℤ) : Continuous fun x ↦ θ (x - latticePt k) :=
    θ.continuous.comp (continuous_id.sub continuous_const)
  have hm (k : Fin n → ℤ) : Continuous fun x ↦ c k * θ (x - latticePt k) * g x :=
    (continuous_const.mul (hθc k)).mul hgc
  have hfin : ∑' k, ∫⁻ x, ‖c k * θ (x - latticePt k) * g x‖ₑ ≠ ∞ := by
    rw [← lintegral_tsum fun k ↦ (hm k).eNorm.aemeasurable]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top hMtop (ENNReal.coe_ne_top (r := S))) hGtop) ?_
    rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hMtop ENNReal.coe_ne_top)]
    refine lintegral_mono fun x ↦ ?_
    simp only [eNorm_mul]
    rw [ENNReal.tsum_mul_right]
    refine mul_le_mul' ?_ le_rfl
    refine (tsum_le_tsum fun k ↦
      mul_le_mul' (eNorm_le_eLpNorm_count c k (zero_lt_one.trans_le hp).ne') le_rfl).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl (hS x)
  have h1 : ∫ x, synth θ c x * g x = ∫ x, ∑' k, c k * θ (x - latticePt k) * g x :=
    integral_congr_ae (Eventually.of_forall fun x ↦ tsum_mul_right.symm)
  rw [h1, integral_tsum (fun k ↦ (hm k).aestronglyMeasurable) hfin]
  refine tsum_congr fun k ↦ ?_
  simp only [mul_assoc]
  rw [integral_const_mul, hg, integral_translate_mul_fourier]

/-- If the spectrum of `θ` is in `K` and `c ∈ ℓ^p`, then `synth θ c` belongs to `E_K^p`. -/
theorem synth_mem_PW (hp : 1 ≤ p) (θ : 𝓢(E n, ℂ)) (hθ : tsupport (𝓕 (θ : E n → ℂ)) ⊆ K)
    {c : (Fin n → ℤ) → ℂ} (hc : MemLp c p Measure.count) : synth θ c ∈ PW p K := by
  have hcont := continuous_synth hp θ hc
  refine ⟨hcont, ?_, fun φ _ hdisj ↦ ?_⟩
  · obtain ⟨C, hC⟩ := exists_eLpNorm_synth_le hp θ
    rw [memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne']
    exact (hC c hc).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hc.eLpNorm_lt_top)
  · rw [integral_synth_mul_fourier hp θ hc φ]
    have h0 (ξ : E n) : 𝓕 (θ : E n → ℂ) ξ * φ ξ = 0 := by
      by_cases hξ : ξ ∈ K
      · rw [image_eq_zero_of_notMem_tsupport fun h ↦ Set.disjoint_left.1 hdisj h hξ, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hξ (hθ h), zero_mul]
    simp [h0]

end StableSampling
