/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.PlancherelPolya

/-!
# The interpolation operator of a complete interpolating sequence

The interpolation operator `ℓ^p(Λ) → L^p` is bounded, `Λ` is separated, and there is a bounded
projection of `L^p` onto the functions with spectrum in `K`.
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

variable {n : ℕ} {p : ℝ≥0∞} {K Λ : Set (E n)}

/-- The spectrum only depends on the class of the function. -/
theorem HasSpectrumIn.congr_ae {f g : E n → ℂ} (h : HasSpectrumIn f K) (he : f =ᵐ[volume] g) :
    HasSpectrumIn g K := by
  intro φ hφ hd
  rw [← h φ hφ hd]
  refine integral_congr_ae ?_
  filter_upwards [he] with x hx
  rw [hx]

/-- A value of a function on a countable or uncountable set is bounded by its `ℓ^p` norm. -/
private theorem eNorm_apply_le_eLpNorm_count {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (hp : p ≠ 0) (hp' : p ≠ ∞) (a : α → ℂ) (x : α) :
    ‖a x‖ₑ ≤ eLpNorm a p Measure.count := by
  by_cases ha : AEStronglyMeasurable a Measure.count
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable ha]
    exact le_top
  have h : eLpNorm (({x} : Set α).indicator fun _ ↦ a x) p Measure.count = ‖a x‖ₑ := by
    rw [eLpNorm_indicator_const (measurableSet_singleton x).nullMeasurableSet hp hp',
      Measure.count_singleton,
      ENNReal.one_rpow, mul_one]
  have h' : (({x} : Set α).indicator fun _ ↦ a x) = ({x} : Set α).indicator a := by
    funext y
    by_cases hy : y = x <;> simp [hy]
  rw [← h, h']
  exact eLpNorm_indicator_le _ (measurableSet_singleton x).nullMeasurableSet

/-- The interpolation operator, as a bounded operator from `ℓ^p(Λ)` to `L^p`. -/
theorem IsCompleteInterpolating.exists_interpolationCLM [Fact (1 ≤ p)] (hp' : p ≠ ∞)
    (hK : IsCompact K) (h : IsCompleteInterpolating p K Λ) :
    ∃ S : Lp ℂ p (Measure.count : Measure Λ) →L[ℂ] Lp ℂ p (volume : Measure (E n)),
      ∀ a, ∃ f ∈ PW p K, (∀ x : Λ, f x = a x) ∧ S a =ᵐ[volume] f := by
  have hp : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hex (a : Lp ℂ p (Measure.count : Measure Λ)) :
      ∃ f, f ∈ PW p K ∧ ∀ x : Λ, f x = a x := (h a (Lp.memLp a)).exists
  choose F hF hFa using hex
  have huniq (a : Lp ℂ p (Measure.count : Measure Λ)) (g : E n → ℂ) (hg : g ∈ PW p K)
      (hga : ∀ x : Λ, g x = a x) : g = F a :=
    (h a (Lp.memLp a)).unique ⟨hg, hga⟩ ⟨hF a, hFa a⟩
  have hadd (a b) : F (a + b) = F a + F b := by
    refine (huniq _ _ (PW_add hp (hF a) (hF b)) fun x ↦ ?_).symm
    rw [Measure.ae_count_iff.1 (Lp.coeFn_add a b) x, Pi.add_apply, Pi.add_apply, hFa, hFa]
  have hsmul (c : ℂ) (a) : F (c • a) = c • F a := by
    refine (huniq _ _ (PW_smul c (hF a)) fun x ↦ ?_).symm
    rw [Measure.ae_count_iff.1 (Lp.coeFn_smul c a) x, Pi.smul_apply, Pi.smul_apply, hFa]
  let S : Lp ℂ p (Measure.count : Measure Λ) →ₗ[ℂ] Lp ℂ p (volume : Measure (E n)) :=
    { toFun := fun a ↦ (hF a).2.1.toLp (F a)
      map_add' := fun a b ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (.of_eq (hadd a b))
      map_smul' := fun c a ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (.of_eq (hsmul c a)) }
  have hS (a) : S a =ᵐ[volume] F a := (hF a).2.1.coeFn_toLp
  have hcont : Continuous S := by
    refine S.continuous_of_seq_closed_graph fun u a g hu hg ↦ ?_
    have hgPW : ∃ g' ∈ PW p K, g' =ᵐ[volume] g := by
      refine exists_mem_PW_of_tendsto hp hK (fun j ↦ hF (u j)) (Lp.memLp g) ?_
      refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hg).congr fun j ↦ eLpNorm_congr_ae ?_
      filter_upwards [hS (u j)] with x hx
      rw [Pi.sub_apply, Pi.sub_apply, Function.comp_apply, hx]
    obtain ⟨g', hg', hgg'⟩ := hgPW
    have hga (x : Λ) : g' x = a x := by
      obtain ⟨C, hC⟩ := exists_norm_le_of_mem_PW hp hK
      have h1 : Tendsto (fun j ↦ u j x) atTop (𝓝 (a x)) := by
        rw [tendsto_iff_edist_tendsto_0]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (tendsto_iff_edist_tendsto_0.1 hu) (fun _ ↦ zero_le) fun j ↦ ?_
        rw [Lp.edist_def, eDist_eq_eNorm_sub]
        exact eNorm_apply_le_eLpNorm_count hp0 hp' (⇑(u j) - ⇑a) x
      have h2 : Tendsto (fun j ↦ u j x) atTop (𝓝 (g' x)) := by
        rw [tendsto_iff_edist_tendsto_0]
        have h3 : Tendsto (fun j ↦ (C : ℝ≥0∞) * edist (S (u j)) g) atTop (𝓝 0) := by
          simpa using ENNReal.Tendsto.const_mul (tendsto_iff_edist_tendsto_0.1 hg)
            (Or.inr (ENNReal.coe_ne_top (r := C)))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
          (fun _ ↦ zero_le) fun j ↦ ?_
        rw [← hFa (u j) x, eDist_eq_eNorm_sub, Lp.edist_def]
        refine (hC _ (PW_sub hp (hF (u j)) hg') x).trans_eq ?_
        congr 1
        refine eLpNorm_congr_ae ?_
        filter_upwards [hS (u j), hgg'] with y hy hy'
        rw [Pi.sub_apply, Pi.sub_apply, hy, hy']
      exact tendsto_nhds_unique h2 h1
    have := huniq a g' hg' hga
    exact Lp.ext (hgg'.symm.trans ((Filter.EventuallyEq.of_eq this).trans (hS a).symm))
  exact ⟨⟨S, hcont⟩, fun a ↦ ⟨F a, hF a, hFa a, hS a⟩⟩

/-- A complete interpolating sequence is separated (the body of `isSeparatedFor`). -/
theorem IsCompleteInterpolating.isSeparatedFor_aux (hp : 1 ≤ p) (hp' : p ≠ ∞) (hK : IsCompact K)
    (h : IsCompleteInterpolating p K Λ) : IsSeparatedFor dist Λ := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  obtain ⟨S, hS⟩ := h.exists_interpolationCLM hp' hK
  obtain ⟨C, hC⟩ := exists_norm_sub_le_of_mem_PW hp hK
  set M : ℝ≥0 := C * ‖S‖₊
  refine ⟨((M : ℝ) + 1)⁻¹, by positivity, fun x hx y hy hxy ↦ ?_⟩
  set δ : Λ → ℂ := ({⟨x, hx⟩} : Set Λ).indicator fun _ ↦ 1
  have hcount : (Measure.count : Measure Λ) {⟨x, hx⟩} ≠ ∞ := by
    rw [Measure.count_singleton]
    exact ENNReal.one_ne_top
  have hδ : MemLp δ p Measure.count :=
    memLp_indicator_const p (measurableSet_singleton _) 1 (Or.inr hcount)
  have hδ1 : ‖hδ.toLp δ‖ₑ = 1 := by
    rw [Lp.eNorm_toLp]
    refine (eLpNorm_indicator_const (measurableSet_singleton _).nullMeasurableSet hp0 hp').trans ?_
    rw [Measure.count_singleton, ENNReal.one_rpow, mul_one, eNorm_one]
  obtain ⟨f, hf, hfa, hSf⟩ := hS (hδ.toLp δ)
  have hval (z : Λ) : f z = δ z := by
    rw [hfa z]
    exact Measure.ae_count_iff.1 hδ.coeFn_toLp z
  have h1 : f x = 1 := by
    have := hval ⟨x, hx⟩
    simpa [δ] using this
  have h2 : f y = 0 := by
    have := hval ⟨y, hy⟩
    rw [this]
    simp [δ, Ne.symm hxy]
  have hfS : eLpNorm f p volume ≤ ‖S‖₊ := by
    rw [← eLpNorm_congr_ae hSf, ← Lp.eNorm_def]
    refine (S.le_opENorm _).trans_eq ?_
    rw [hδ1, mul_one]
    rfl
  have h3 := hC f hf x y
  rw [h1, h2, sub_zero, eNorm_one] at h3
  have h4 : (1 : ℝ≥0∞) ≤ (M * ‖x - y‖₊ : ℝ≥0) := by
    refine h3.trans ((mul_le_mul_right hfS _).trans_eq ?_)
    simp only [M, ENNReal.coe_mul, eNorm_eq_nnNorm]
    ring
  have h5 : (1 : ℝ) ≤ M * ‖x - y‖ := by exact_mod_cast h4
  rw [dist_eq_norm, inv_le_iff_one_le_mul₀ (by positivity)]
  nlinarith [norm_nonneg (x - y)]

/-- `f ↦ f y * θ (x - y)` is integrable for `f ∈ L^p`. -/
private theorem integrable_mul_reflect (hp : 1 ≤ p) {f : E n → ℂ} (hf : MemLp f p volume)
    (θ : 𝓢(E n, ℂ)) (x : E n) : Integrable (fun y ↦ f y * θ (x - y)) := by
  have : p.HolderConjugate (1 - p⁻¹)⁻¹ := ENNReal.HolderConjugate.inv_one_sub_inv' hp
  have hq : (1 - p⁻¹)⁻¹ ≠ 0 :=
    (zero_lt_one.trans_le (ENNReal.one_le_inv.2 tsub_le_self)).ne'
  have := hf.integrable_mul
    ((SchwartzMap.reflectTranslateCLM ℂ x θ).memLp (1 - p⁻¹)⁻¹ hq)
  refine this.congr (.of_forall fun y ↦ ?_)
  simp

/-- `conv f θ` belongs to `E^p` with the spectrum of `θ`. -/
theorem conv_mem_PW_tsupport (hp : 1 ≤ p) {f : E n → ℂ} (hf : MemLp f p volume)
    (θ : 𝓢(E n, ℂ)) : conv f θ ∈ PW p (tsupport (𝓕 (θ : E n → ℂ))) := by
  have := conv_mem_PW hp hf (hasSpectrumIn_univ f) θ
  rwa [univ_inter] at this

/-- There is a bounded projection of `L^p` onto the functions with spectrum in `K`. -/
theorem IsCompleteInterpolating.exists_projection [Fact (1 ≤ p)] (hp' : p ≠ ∞)
    (hK : IsCompact K) (h : IsCompleteInterpolating p K Λ) :
    ∃ T : Lp ℂ p (volume : Measure (E n)) →L[ℂ] Lp ℂ p (volume : Measure (E n)),
      (∀ f, HasSpectrumIn (T f : E n → ℂ) K) ∧
        ∀ f : Lp ℂ p (volume : Measure (E n)), HasSpectrumIn (f : E n → ℂ) K → T f = f := by
  have hp : 1 ≤ p := Fact.out
  obtain ⟨S, hS⟩ := h.exists_interpolationCLM hp' hK
  obtain ⟨θ, hθc, -, hθ⟩ := exists_reproducing hK isOpen_univ (subset_univ K)
  obtain ⟨C, hC⟩ := exists_sampleNorm_le hp (p := p) hθc (h.isSeparatedFor_aux hp hp' hK)
  have hbound (f : Lp ℂ p (volume : Measure (E n))) :
      eLpNorm (fun x : Λ ↦ conv f θ x) p Measure.count ≤
        C * (eLpNorm θ 1 volume * ‖f‖ₑ) := by
    refine (hC _ (conv_mem_PW_tsupport hp (Lp.memLp f) θ)).trans (mul_le_mul_right ?_ _)
    rw [Lp.eNorm_def]
    exact eLpNorm_conv_le hp (Lp.memLp f) θ
  have hmem (f : Lp ℂ p (volume : Measure (E n))) :
      MemLp (fun x : Λ ↦ conv f θ x) p Measure.count := by
    have : Continuous (conv f θ) := (conv_mem_PW_tsupport hp (Lp.memLp f) θ).1
    refine (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2
      ((hbound f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.mul_lt_top (θ.eLpNorm_lt_top 1 volume) eNorm_lt_top)))
  have hadd (f g : Lp ℂ p (volume : Measure (E n))) (x : E n) :
      conv (f + g : Lp ℂ p (volume : Measure (E n))) θ x = conv f θ x + conv g θ x := by
    rw [conv, conv, conv, ← integral_add (integrable_mul_reflect hp (Lp.memLp f) θ x)
      (integrable_mul_reflect hp (Lp.memLp g) θ x)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add f g] with y hy
    rw [hy, Pi.add_apply, add_mul]
  have hsmul (c : ℂ) (f : Lp ℂ p (volume : Measure (E n))) (x : E n) :
      conv (c • f : Lp ℂ p (volume : Measure (E n))) θ x = c * conv f θ x := by
    rw [conv, conv, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c f] with y hy
    rw [hy, Pi.smul_apply, smul_eq_mul, mul_assoc]
  let T₁ : Lp ℂ p (volume : Measure (E n)) →ₗ[ℂ] Lp ℂ p (Measure.count : Measure Λ) :=
    { toFun := fun f ↦ (hmem f).toLp _
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (.of_eq (funext fun x ↦ hadd f g x))
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (.of_eq (funext fun x ↦ hsmul c f x)) }
  set N : ℝ≥0 := C * (eLpNorm θ 1 volume).toNNReal
  have hT₁ (f) : ‖T₁ f‖ ≤ N * ‖f‖ := by
    have h1 : ‖T₁ f‖ₑ ≤ (N : ℝ≥0∞) * ‖f‖ₑ := by
      refine (Lp.eNorm_toLp (hmem f)).trans_le ((hbound f).trans_eq ?_)
      rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (θ.eLpNorm_lt_top 1 volume).ne, mul_assoc]
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul N.coe_nonneg] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  let T := S.comp (T₁.mkContinuous N hT₁)
  have hT (f : Lp ℂ p (volume : Measure (E n))) :
      ∃ g ∈ PW p K, (∀ x : Λ, g x = conv f θ x) ∧ T f =ᵐ[volume] g := by
    obtain ⟨g, hg, hga, hSg⟩ := hS (T₁ f)
    refine ⟨g, hg, fun x ↦ ?_, hSg⟩
    rw [hga x]
    exact Measure.ae_count_iff.1 (hmem f).coeFn_toLp x
  refine ⟨T, fun f ↦ ?_, fun f hf ↦ ?_⟩
  · obtain ⟨g, hg, -, hTg⟩ := hT f
    exact hg.2.2.congr_ae hTg.symm
  · obtain ⟨g, hg, hga, hTg⟩ := hT f
    obtain ⟨f₀, hf₀, he⟩ := exists_mem_PW_ae_eq hp hK (Lp.memLp f) hf
    have hconv : conv f θ = f₀ := by
      funext x
      rw [eq_integral_of_mem_PW hp hf₀ θ hθ x]
      refine integral_congr_ae ?_
      filter_upwards [he] with y hy
      rw [hy]
    have hgf : g = f₀ := by
      have hf₀a : MemLp (fun x : Λ ↦ f₀ x) p Measure.count := by
        rw [← hconv]
        exact hmem f
      exact (h _ hf₀a).unique ⟨hg, fun x ↦ by rw [hga x, hconv]⟩ ⟨hf₀, fun _ ↦ rfl⟩
    exact Lp.ext (hTg.trans ((Filter.EventuallyEq.of_eq hgf).trans he))

end StableSampling
