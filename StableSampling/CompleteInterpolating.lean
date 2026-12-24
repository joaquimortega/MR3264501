/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.PlancherelPolya
public import StableSampling.Multiplier
public import StableSampling.Fefferman
public import StableSampling.CompleteInterpolating.Form
public import StableSampling.CompleteInterpolating.Approximation
public import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Complete interpolating sequences (Section 5)

The interpolation operator and the bounded projection onto the spectrum are in
`StableSampling.CompleteInterpolating.Operator`, the invariant bilinear form obtained by averaging
in `StableSampling.CompleteInterpolating.Form`, and the approximation lemmas in
`StableSampling.CompleteInterpolating.Approximation`.
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

variable {n : ℕ} {p q : ℝ≥0∞} {K Λ : Set (E n)}

open Section5

private theorem coeFn_toLp_schwartz [Fact (1 ≤ p)] (g : 𝓢(E n, ℂ)) :
    (g.toLp p volume : Lp ℂ p (volume : Measure (E n))) =ᵐ[volume] g :=
  g.coeFn_toLp (zero_lt_one.trans_le Fact.out).ne' volume

private theorem toLp_schwartz_eq [Fact (1 ≤ p)] (g : 𝓢(E n, ℂ)) (hg : MemLp g p) :
    g.toLp p volume = hg.toLp g :=
  Lp.ext ((coeFn_toLp_schwartz g).trans hg.coeFn_toLp.symm)

/-! ### Commutation with convolutions -/

/-- The reflection `θ (-·)` of a Schwartz function. -/
def reflectSchwartz (θ : 𝓢(E n, ℂ)) : 𝓢(E n, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ (E := E n)).toContinuousLinearEquiv θ

/-- The values of the reflection. -/
theorem coe_reflectSchwartz (θ : 𝓢(E n, ℂ)) :
    (reflectSchwartz θ : E n → ℂ) = fun x ↦ θ (-x) := by
  funext x
  simp [reflectSchwartz, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]

/-- `conv` only depends on the class of the function. -/
theorem conv_congr_ae {f g : E n → ℂ} (h : f =ᵐ[volume] g) (θ : 𝓢(E n, ℂ)) :
    conv f θ = conv g θ := by
  funext x
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

/-- The class of `conv f θ` is an integral of translates of `f`. -/
private theorem eq_integral_shiftLp_of_ae_eq_conv [Fact (1 ≤ p)] (hp' : p ≠ ∞)
    (f F : Lp ℂ p (volume : Measure (E n))) (θ : 𝓢(E n, ℂ)) (hF : F =ᵐ[volume] conv f θ) :
    F = ∫ y, θ y • shiftLp p y f := by
  have h := TauCeti.integral_smul_translateLp_ae_eq_convolution (μ := volume) (𝕜 := ℂ) hp'
    (θ.integrable (μ := volume)) (Lp.memLp f)
  rw [Lp.toLp_coeFn] at h
  simp_rw [shiftLp_eq_translateLp]
  refine Lp.ext (hF.trans (Filter.EventuallyEq.trans (.of_forall fun x ↦ ?_) h.symm))
  rw [conv, convolution_def, ← integral_sub_left_eq_self (fun y ↦ f y * θ (x - y)) volume x]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp [mul_comm]

/-- An invariant form moves a convolution from one variable to the other. -/
private theorem apply_conv_comm [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp' : p ≠ ∞) (hq' : q ≠ ∞)
    {B : Lp ℂ p (volume : Measure (E n)) →L[ℂ] Lp ℂ q (volume : Measure (E n)) →L[ℂ] ℂ}
    (hB : IsShiftInvariant B) (θ : 𝓢(E n, ℂ)) (f F : Lp ℂ p (volume : Measure (E n)))
    (g G : Lp ℂ q (volume : Measure (E n))) (hF : F =ᵐ[volume] conv f θ)
    (hG : G =ᵐ[volume] conv g (reflectSchwartz θ)) : B F g = B f G := by
  have h1 : B F g = ∫ y, θ y * B (shiftLp p y f) g := by
    rw [eq_integral_shiftLp_of_ae_eq_conv hp' f F θ hF]
    have hint : Integrable fun y ↦ θ y • shiftLp p y f := by
      simp_rw [shiftLp_eq_translateLp]
      exact TauCeti.integrable_smul_translateLp (μ := volume) hp' θ.integrable f
    refine ((B.flip g).integral_comp_comm hint).symm.trans (integral_congr_ae (.of_forall
      fun y ↦ ?_))
    simp
  have h2 : B f G = ∫ y, reflectSchwartz θ y * B f (shiftLp q y g) := by
    rw [eq_integral_shiftLp_of_ae_eq_conv hq' g G _ hG]
    have hint : Integrable fun y ↦ reflectSchwartz θ y • shiftLp q y g := by
      simp_rw [shiftLp_eq_translateLp]
      exact TauCeti.integrable_smul_translateLp (μ := volume) hq' (reflectSchwartz θ).integrable g
    refine ((B f).integral_comp_comm hint).symm.trans (integral_congr_ae (.of_forall
      fun y ↦ ?_))
    simp
  rw [h1, h2, ← integral_neg_eq_self (fun y ↦ reflectSchwartz θ y * B f (shiftLp q y g))]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  have h3 : B f (shiftLp q (-y) g) = B (shiftLp p y f) g := by
    rw [← hB y f, shiftLp_shiftLp, add_neg_cancel, shiftLp_zero]
  simp only [coe_reflectSchwartz, neg_neg, h3]

/-- `conv g θ̌` is a Schwartz function, and its frequencies are those of `g` times `𝓕 θ`. -/
private theorem exists_schwartz_conv_reflect (g θ : 𝓢(E n, ℂ)) :
    ∃ g' : 𝓢(E n, ℂ), (g' : E n → ℂ) = conv g (reflectSchwartz θ) ∧
      ∀ ξ, 𝓕⁻ (g' : E n → ℂ) ξ = 𝓕⁻ (g : E n → ℂ) ξ * 𝓕 (θ : E n → ℂ) ξ := by
  set m : E n → ℂ := 𝓕 (reflectSchwartz θ : E n → ℂ) with hm
  have hmg : m.HasTemperateGrowth := by
    rw [hm, ← SchwartzMap.fourier_coe]
    exact (𝓕 (reflectSchwartz θ)).hasTemperateGrowth
  set H : 𝓢(E n, ℂ) := SchwartzMap.smulLeftCLM ℂ m (𝓕 g)
  have hH : (H : E n → ℂ) = fun ξ ↦ 𝓕 (g : E n → ℂ) ξ * m ξ := by
    funext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply hmg, SchwartzMap.fourier_coe, smul_eq_mul, mul_comm]
  have hg : 𝓕⁻ (𝓕 (g : E n → ℂ)) = (g : E n → ℂ) := by
    rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
      FourierTransform.fourierInv_fourier_eq]
  refine ⟨𝓕⁻ H, ?_, fun ξ ↦ ?_⟩
  · have hi : Integrable (𝓕 (g : E n → ℂ)) := by
      rw [← SchwartzMap.fourier_coe]
      exact (𝓕 g).integrable
    have h := conv_fourierInv hi (reflectSchwartz θ)
    rw [hg] at h
    rw [h, SchwartzMap.fourierInv_coe, hH]
  · have h1 : 𝓕⁻ ((𝓕⁻ H : 𝓢(E n, ℂ)) : E n → ℂ) ξ = H (-ξ) := by
      rw [Real.fourierInv_eq_fourier_neg, ← SchwartzMap.fourier_coe,
        FourierTransform.fourier_fourierInv_eq]
    have h2 : m (-ξ) = 𝓕 (θ : E n → ℂ) ξ := by
      have : m = 𝓕⁻ (θ : E n → ℂ) := by
        rw [hm, coe_reflectSchwartz, Real.fourierInv_eq_fourier_comp_neg]
      rw [this, Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [h1, hH]
    simp only [h2]
    rw [Real.fourierInv_eq_fourier_neg (g : E n → ℂ)]

/-- An invariant form vanishing off `K` on one side vanishes on the other side for functions with
compact spectrum off `K`. -/
private theorem apply_eq_zero_of_spectrum [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp' : p ≠ ∞)
    (hq' : q ≠ ∞) (hK : IsCompact K)
    {B : Lp ℂ p (volume : Measure (E n)) →L[ℂ] Lp ℂ q (volume : Measure (E n)) →L[ℂ] ℂ}
    (hB : IsShiftInvariant B)
    (hoff : ∀ f, ∀ g : 𝓢(E n, ℂ), Disjoint (tsupport (𝓕⁻ (g : E n → ℂ))) K →
      B f (g.toLp q volume) = 0)
    {L : Set (E n)} (hL : IsCompact L) (hLK : Disjoint L K)
    (f : Lp ℂ p (volume : Measure (E n))) (hf : HasSpectrumIn (f : E n → ℂ) L)
    (g : 𝓢(E n, ℂ)) : B f (g.toLp q volume) = 0 := by
  have hp : 1 ≤ p := Fact.out
  obtain ⟨θ, -, hθs, hθ⟩ := exists_reproducing hL hK.isClosed.isOpen_compl
    hLK.subset_compl_right
  obtain ⟨f₀, hf₀, he⟩ := exists_mem_PW_ae_eq hp hL (Lp.memLp f) hf
  have hfc : (f : E n → ℂ) =ᵐ[volume] conv f θ := by
    refine he.symm.trans (.of_eq ?_)
    rw [← conv_congr_ae he θ]
    exact funext fun x ↦ eq_integral_of_mem_PW hp hf₀ θ hθ x
  obtain ⟨g', hg', hFg'⟩ := exists_schwartz_conv_reflect g θ
  have hG : (g'.toLp q volume : Lp ℂ q (volume : Measure (E n))) =ᵐ[volume]
      conv (g.toLp q volume : Lp ℂ q (volume : Measure (E n))) (reflectSchwartz θ) := by
    rw [conv_congr_ae (coeFn_toLp_schwartz g), ← hg']
    exact coeFn_toLp_schwartz g'
  rw [apply_conv_comm hp' hq' hB θ f f _ _ hfc hG]
  refine hoff f g' (Set.disjoint_left.2 fun ξ hξ hξK ↦ ?_)
  have : tsupport (𝓕⁻ (g' : E n → ℂ)) ⊆ tsupport (𝓕 (θ : E n → ℂ)) := by
    rw [funext hFg']
    exact tsupport_mul_subset_right
  exact hθs (this hξ) hξK

/-- An invariant form that is the pairing on `E_K^p` is the pairing for the test functions of
the second variable with frequencies in the interior of `K`. -/
private theorem apply_eq_integral_of_interior [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp' : p ≠ ∞) (hq' : q ≠ ∞)
    {B : Lp ℂ p (volume : Measure (E n)) →L[ℂ] Lp ℂ q (volume : Measure (E n)) →L[ℂ] ℂ}
    (hB : IsShiftInvariant B)
    (hon : ∀ (f : Lp ℂ p (volume : Measure (E n))) (g : Lp ℂ q (volume : Measure (E n))),
      HasSpectrumIn (f : E n → ℂ) K → B f g = ∫ x, f x * g x)
    (g : 𝓢(E n, ℂ)) (hgc : HasCompactSupport (𝓕⁻ (g : E n → ℂ)))
    (hgs : tsupport (𝓕⁻ (g : E n → ℂ)) ⊆ interior K)
    (f : Lp ℂ p (volume : Measure (E n))) : B f (g.toLp q volume) = ∫ x, f x * g x := by
  have hp : 1 ≤ p := Fact.out
  obtain ⟨θ, -, hθs, hθ⟩ := exists_reproducing hgc isOpen_interior hgs
  obtain ⟨g', hg', hFg'⟩ := exists_schwartz_conv_reflect g θ
  have hgg : g' = g := by
    have h : 𝓕⁻ g' = 𝓕⁻ g := by
      ext ξ
      rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, hFg']
      by_cases hξ : ξ ∈ tsupport (𝓕⁻ (g : E n → ℂ))
      · rw [hθ.self_of_nhdsSet ξ hξ, mul_one]
      · rw [image_eq_zero_of_notMem_tsupport hξ, zero_mul]
    have := congrArg (fun u : 𝓢(E n, ℂ) ↦ 𝓕 u) h
    simpa only [FourierTransform.fourier_fourierInv_eq] using this
  have hF := conv_mem_PW_tsupport hp (Lp.memLp f) θ
  set F : Lp ℂ p (volume : Measure (E n)) := hF.2.1.toLp (conv f θ)
  have hFc : F =ᵐ[volume] conv f θ := hF.2.1.coeFn_toLp
  have hFK : HasSpectrumIn (F : E n → ℂ) K :=
    (show HasSpectrumIn (conv f θ) K from fun φ hφ hd ↦
      hF.2.2 φ hφ (hd.mono_right (hθs.trans interior_subset))).congr_ae hFc.symm
  have hG : (g.toLp q volume : Lp ℂ q (volume : Measure (E n))) =ᵐ[volume]
      conv (g.toLp q volume : Lp ℂ q (volume : Measure (E n))) (reflectSchwartz θ) := by
    rw [conv_congr_ae (coeFn_toLp_schwartz g), ← hg', hgg]
    exact coeFn_toLp_schwartz g
  rw [← apply_conv_comm hp' hq' hB θ f F _ _ hFc hG, hon F _ hFK, ← pairingLp_apply,
    apply_conv_comm hp' hq' isShiftInvariant_pairingLp θ f F _ _ hFc hG, pairingLp_apply]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toLp_schwartz (p := q) g] with x hx
  rw [hx]

/-! ### From the form to the norm estimates -/

/-- A test function that vanishes near the boundary of `K` splits into a part inside `K` and a
part outside `K`. -/
private theorem exists_split (hK : IsClosed K) (F : 𝓢(E n, ℂ)) (hF : HasCompactSupport F)
    (hd : Disjoint (tsupport F) (frontier K)) :
    ∃ F₁ F₂ : 𝓢(E n, ℂ), F = F₁ + F₂ ∧ (F₁ : E n → ℂ) = K.indicator F ∧
      HasCompactSupport F₁ ∧ tsupport F₁ ⊆ interior K ∧ HasCompactSupport F₂ ∧
      Disjoint (tsupport F₂) K := by
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (K.indicator F) := by
    refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
    by_cases hx : x ∈ tsupport F
    swap
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      simp [hy]
    have hxf := Set.disjoint_left.1 hd hx
    by_cases hxK : x ∈ K
    · have hxi : x ∈ interior K := by
        by_contra h
        exact hxf ⟨subset_closure hxK, h⟩
      refine (F.smooth ⊤).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [mem_interior_iff_mem_nhds.1 hxi] with y hy
      rw [indicator_of_mem hy]
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
      rw [indicator_of_notMem hy]
  have hc : HasCompactSupport (K.indicator F) :=
    hF.mono (by rw [support_indicator]; exact inter_subset_right)
  set F₁ : 𝓢(E n, ℂ) := hc.toSchwartzMap hsm
  have h1 : (F₁ : E n → ℂ) = K.indicator F := funext (hc.toSchwartzMap_toFun hsm)
  have h2 : ((F - F₁ : 𝓢(E n, ℂ)) : E n → ℂ) = Kᶜ.indicator F := by
    rw [indicator_compl, ← h1]
    rfl
  have h1s : tsupport F₁ ⊆ interior K := by
    intro x hx
    rw [h1] at hx
    have hxF : x ∈ tsupport F := by
      refine closure_mono ?_ hx
      rw [support_indicator]
      exact inter_subset_right
    have hxK : x ∈ K := by
      refine closure_minimal ?_ hK hx
      rw [support_indicator]
      exact inter_subset_left
    by_contra h
    exact Set.disjoint_left.1 hd hxF ⟨subset_closure hxK, h⟩
  have h2s : Disjoint (tsupport (F - F₁ : 𝓢(E n, ℂ))) K := by
    refine Set.disjoint_left.2 fun x hx hxK ↦ ?_
    rw [h2] at hx
    have hxF : x ∈ tsupport F := by
      refine closure_mono ?_ hx
      rw [support_indicator]
      exact inter_subset_right
    have hxc : x ∈ closure Kᶜ := by
      refine closure_mono ?_ hx
      rw [support_indicator]
      exact inter_subset_left
    rw [closure_compl] at hxc
    exact Set.disjoint_left.1 hd hxF ⟨subset_closure hxK, hxc⟩
  refine ⟨F₁, F - F₁, (add_sub_cancel F₁ F).symm, h1, by rwa [h1], h1s, ?_, h2s⟩
  rw [h2]
  exact hF.mono (by rw [support_indicator]; exact inter_subset_right)

/-- The bound of a bilinear form, in terms of the extended norms. -/
private theorem eNorm_apply₂_le [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (B : Lp ℂ p (volume : Measure (E n)) →L[ℂ] Lp ℂ q (volume : Measure (E n)) →L[ℂ] ℂ)
    (f : Lp ℂ p (volume : Measure (E n))) (g : Lp ℂ q (volume : Measure (E n))) :
    ‖B f g‖ₑ ≤ ‖B‖₊ * ‖f‖ₑ * ‖g‖ₑ := by
  have h : ‖B f g‖₊ ≤ ‖B‖₊ * ‖f‖₊ * ‖g‖₊ := B.le_opNorm₂ f g
  simp only [eNorm_eq_nnNorm]
  exact_mod_cast h

/-- If `B f` is the pairing with `h ∈ L^p` on the test functions, then `‖h‖_p` is bounded. -/
private theorem eLpNorm_le_of_apply_eq [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp' : p ≠ ∞) (hq' : q ≠ ∞)
    (B : Lp ℂ p (volume : Measure (E n)) →L[ℂ] Lp ℂ q (volume : Measure (E n)) →L[ℂ] ℂ)
    (f : Lp ℂ p (volume : Measure (E n))) {h : E n → ℂ} (hh : MemLp h p)
    (heq : ∀ g : 𝓢(E n, ℂ), B f (g.toLp q volume) = ∫ x, h x * g x) :
    eLpNorm h p volume ≤ ‖B‖₊ * ‖f‖ₑ := by
  have hP : pairingLp p q (hh.toLp h) = B f := by
    refine DFunLike.coe_injective (Continuous.ext_on (SchwartzMap.denseRange_toLpCLM (F := ℂ)
      (E := E n) (μ := volume) (p := q) hq') (pairingLp p q (hh.toLp h)).continuous
      (B f).continuous ?_)
    rintro _ ⟨g, rfl⟩
    change pairingLp p q (hh.toLp h) (g.toLp q volume) = B f (g.toLp q volume)
    rw [heq, pairingLp_apply]
    refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp, coeFn_toLp_schwartz (p := q) g] with x h1 h2
    rw [h1, h2]
  refine hh.eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top (q' := q) hp' fun s hs ↦ ?_
  have h1 : ∫ x, h x * s x = B f (hs.toLp s) := by
    rw [← hP, pairingLp_apply]
    refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp, hs.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  rw [h1]
  refine (eNorm_apply₂_le B _ _).trans_eq ?_
  rw [Lp.eNorm_toLp hs]

/-- The inverse Fourier transform of a function that vanishes off `K` and is a `L¹ ∩ L²`
function has its spectrum in `K`, and it belongs to `L²`. -/
private theorem memLp_two_fourierInv {v : E n → ℂ} (hv : Integrable v) (hv2 : MemLp v 2) :
    MemLp (𝓕⁻ v) 2 := by
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
  rw [eLpNorm_fourierInv_two_eq hv hv2]
  exact hv2.eLpNorm_lt_top

/-- The integral against an `L²` function is continuous for the convergence in `L²`. -/
private theorem tendsto_integral_mul_of_two {h g : E n → ℂ} {G : ℕ → E n → ℂ} (hh : MemLp h 2)
    (hg : MemLp g 2) (hG : ∀ j, MemLp (G j) 2)
    (hlim : Tendsto (fun j ↦ eLpNorm (G j - g) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫ x, h x * G j x) atTop (𝓝 (∫ x, h x * g x)) := by
  rw [tendsto_iff_edist_tendsto_0]
  have h0 : Tendsto (fun j ↦ eLpNorm h 2 volume * eLpNorm (G j - g) 2 volume) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hlim (Or.inr hh.eLpNorm_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
    fun j ↦ ?_
  have i1 : Integrable fun x ↦ h x * G j x := hh.integrable_mul (hG j)
  have i2 : Integrable fun x ↦ h x * g x := hh.integrable_mul hg
  rw [eDist_eq_eNorm_sub, ← integral_sub i1 i2]
  simp_rw [← mul_sub]
  exact TauCeti.enorm_integral_mul_le (p := 2) (q := 2) (u := h) (v := G j - g)

/-- A continuous functional takes at a limit the limit of its values. -/
private theorem apply_eq_of_tendsto {X : Type*} [TopologicalSpace X] {φ : X → ℂ}
    (hφ : Continuous φ) {u : ℕ → X} {a : X} (hu : Tendsto u atTop (𝓝 a)) {c : ℕ → ℂ} {d : ℂ}
    (hc : Tendsto c atTop (𝓝 d)) (h : ∀ j, φ (u j) = c j) : φ a = d :=
  tendsto_nhds_unique (((hφ.tendsto a).comp hu).congr h) hc

/-- The estimate of Theorem 5.1 for `p ≥ 2`. -/
private theorem eLpNorm_fourierInv_indicator_le_of_two_le [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp2 : 2 ≤ p) (hp' : p ≠ ∞) (hq' : q ≠ ∞) (hK : IsCompact K)
    {B : Lp ℂ p (volume : Measure (E n)) →L[ℂ] Lp ℂ q (volume : Measure (E n)) →L[ℂ] ℂ}
    (hB : IsShiftInvariant B)
    (hon : ∀ (f : Lp ℂ p (volume : Measure (E n))) (g : Lp ℂ q (volume : Measure (E n))),
      HasSpectrumIn (f : E n → ℂ) K → B f g = ∫ x, f x * g x)
    (hoff : ∀ f, ∀ g : 𝓢(E n, ℂ), Disjoint (tsupport (𝓕⁻ (g : E n → ℂ))) K →
      B f (g.toLp q volume) = 0)
    (f : 𝓢(E n, ℂ)) :
    eLpNorm (𝓕⁻ (K.indicator (𝓕 (f : E n → ℂ)))) p volume ≤ ‖B‖₊ * eLpNorm f p volume := by
  have hp0 : p ≠ 0 := (zero_lt_two.trans_le hp2).ne'
  set u : 𝓢(E n, ℂ) := 𝓕 f with hu
  rw [show 𝓕 (f : E n → ℂ) = u from (SchwartzMap.fourier_coe f).symm]
  set v₁ := K.indicator (u : E n → ℂ) with hv₁
  set v₂ := Kᶜ.indicator (u : E n → ℂ) with hv₂
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have i1 : Integrable v₁ := u.integrable.indicator hKm
  have i2 : Integrable v₂ := u.integrable.indicator hKm.compl
  have m1 : MemLp v₁ 2 := (u.memLp 2 two_ne_zero).indicator hKm.nullMeasurableSet
  have m2 : MemLp v₂ 2 := (u.memLp 2 two_ne_zero).indicator hKm.compl.nullMeasurableSet
  have hsum : (f : E n → ℂ) = 𝓕⁻ v₁ + 𝓕⁻ v₂ := by
    have h : 𝓕⁻ (u : E n → ℂ) = f := by
      rw [← SchwartzMap.fourierInv_coe, hu, FourierTransform.fourierInv_fourier_eq]
    have h12 : (u : E n → ℂ) - v₁ = v₂ := by
      rw [hv₁, hv₂, indicator_compl]
    rw [← h12, u.integrable.fourierInv_sub i1, h, add_sub_cancel]
  have h1 : MemLp (𝓕⁻ v₁) p :=
    memLp_of_norm_le_of_memLp_two hp2 hp' (memLp_two_fourierInv i1 m1)
      (norm_fourierInv_le_integral_norm v₁)
  have h2 : MemLp (𝓕⁻ v₂) p := by
    have : 𝓕⁻ v₂ = f - 𝓕⁻ v₁ := by
      rw [hsum, add_sub_cancel_left]
    rw [this]
    exact (f.memLp p hp0).sub h1
  obtain ⟨fL, hfLdef⟩ : ∃ fL : Lp ℂ p (volume : Measure (E n)), fL = f.toLp p volume := ⟨_, rfl⟩
  have hfLf : fL =ᵐ[volume] f := hfLdef ▸ coeFn_toLp_schwartz f
  have hfL : ‖fL‖ₑ = eLpNorm f p volume := by
    rw [Lp.eNorm_def]
    exact eLpNorm_congr_ae hfLf
  rw [← hfL]
  refine eLpNorm_le_of_apply_eq hp' hq' B fL h1 fun g ↦ ?_
  have hdec : fL = h1.toLp _ + h2.toLp _ := by
    refine Lp.ext (hfLf.trans ?_)
    filter_upwards [Lp.coeFn_add (h1.toLp _) (h2.toLp _), h1.coeFn_toLp, h2.coeFn_toLp]
      with x e1 e2 e3
    rw [e1, Pi.add_apply, e2, e3, hsum, Pi.add_apply]
  have hon1 : B (h1.toLp _) (g.toLp q volume) = ∫ x, 𝓕⁻ v₁ x * g x := by
    have hs : HasSpectrumIn (𝓕⁻ v₁) K :=
      hasSpectrumIn_fourierInv i1 (.of_forall fun ξ hξ ↦ indicator_of_notMem hξ _)
    rw [hon _ _ (hs.congr_ae h1.coeFn_toLp.symm)]
    refine integral_congr_ae ?_
    filter_upwards [h1.coeFn_toLp, coeFn_toLp_schwartz (p := q) g] with x e1 e2
    rw [e1, e2]
  have hoff2 : B (h2.toLp _) (g.toLp q volume) = 0 := by
    obtain ⟨W, hWc, hWs, hW1, hW2⟩ := exists_schwartz_cutoff_tendsto hK.isClosed.isOpen_compl u
    have hWp (j : ℕ) : MemLp (𝓕⁻ (W j : E n → ℂ)) p := by
      rw [← SchwartzMap.fourierInv_coe]
      exact (𝓕⁻ (W j)).memLp p hp0
    have h0 (j : ℕ) : B ((hWp j).toLp _) (g.toLp q volume) = 0 := by
      refine apply_eq_zero_of_spectrum hp' hq' hK hB hoff (hWc j)
        (Set.subset_compl_iff_disjoint_right.1 (hWs j)) _ ?_ g
      have hs : HasSpectrumIn (𝓕⁻ (W j : E n → ℂ)) (tsupport (W j)) :=
        hasSpectrumIn_fourierInv (W j).integrable
          (.of_forall fun ξ hξ ↦ image_eq_zero_of_notMem_tsupport hξ)
      exact hs.congr_ae (hWp j).coeFn_toLp.symm
    have hlim : Tendsto (fun j ↦ (hWp j).toLp _) atTop (𝓝 (h2.toLp _)) := by
      refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hWp _ h2).2 ?_
      have i (j : ℕ) : Integrable (⇑(W j) - v₂) := (W j).integrable.sub i2
      refine (tendsto_eLpNorm_fourierInv hp2 hp' i
        (fun j ↦ ((W j).memLp 2 two_ne_zero).sub m2) hW1 hW2).congr fun j ↦ ?_
      rw [(W j).integrable.fourierInv_sub i2]
    have h3 := ((B.flip (g.toLp q volume)).continuous.tendsto _).comp hlim
    refine tendsto_nhds_unique h3 (tendsto_const_nhds.congr fun j ↦ ?_)
    exact (h0 j).symm
  rw [hdec, map_add, add_apply, hon1, hoff2, add_zero]

/-- Convergence of Schwartz functions in the `L^p` norm is convergence of their classes. -/
private theorem tendsto_toLp_schwartz [Fact (1 ≤ p)] (G : ℕ → 𝓢(E n, ℂ)) (g : 𝓢(E n, ℂ))
    (h : Tendsto (fun j ↦ eLpNorm (⇑(G j) - ⇑g) p volume) atTop (𝓝 0)) :
    Tendsto (fun j ↦ (G j).toLp p volume) atTop (𝓝 (g.toLp p volume)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hG (j : ℕ) : MemLp (G j) p volume := (G j).memLp p hp0 volume
  have hg : MemLp g p volume := g.memLp p hp0 volume
  have h2 : Tendsto (fun j ↦ (hG j).toLp (G j)) atTop (𝓝 (hg.toLp g)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun j ↦ ⇑(G j)) hG (⇑g) hg).2 h
  rw [toLp_schwartz_eq g hg]
  exact h2.congr fun j ↦ (toLp_schwartz_eq (G j) (hG j)).symm

/-- If `W_j → w` in `L¹` and in `L²`, then `𝓕 W_j → 𝓕 w` in `L^r` for `r ≥ 2`. -/
private theorem tendsto_eLpNorm_fourier_schwartz {r : ℝ≥0∞} (hr : 2 ≤ r) (hr' : r ≠ ∞)
    (W : ℕ → 𝓢(E n, ℂ)) (w : 𝓢(E n, ℂ))
    (h1 : Tendsto (fun j ↦ eLpNorm (⇑(W j) - ⇑w) 1 volume) atTop (𝓝 0))
    (h2 : Tendsto (fun j ↦ eLpNorm (⇑(W j) - ⇑w) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun j ↦ eLpNorm (⇑(𝓕 (W j) : 𝓢(E n, ℂ)) - ⇑(𝓕 w : 𝓢(E n, ℂ))) r volume) atTop
      (𝓝 0) := by
  have hneg := Measure.measurePreserving_neg (volume : Measure (E n))
  set d : ℕ → E n → ℂ := fun j x ↦ (W j - w) (-x)
  have i (j : ℕ) : Integrable (d j) := hneg.integrable_comp_of_integrable (W j - w).integrable
  have m (j : ℕ) : MemLp (d j) 2 :=
    ((W j - w).memLp 2 two_ne_zero).comp_measurePreserving hneg
  have hn (t : ℝ≥0∞) (j : ℕ) : eLpNorm (d j) t volume = eLpNorm (⇑(W j) - ⇑w) t volume :=
    eLpNorm_comp_measurePreserving (W j - w).continuous.aestronglyMeasurable hneg
  refine (tendsto_eLpNorm_fourierInv hr hr' i m (by simpa only [hn] using h1)
    (by simpa only [hn] using h2)).congr fun j ↦ ?_
  have : 𝓕⁻ (d j) = 𝓕 ((W j - w : 𝓢(E n, ℂ)) : E n → ℂ) := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    simp only [d, neg_neg]
  rw [this, ← SchwartzMap.fourier_coe, FourierTransform.fourier_sub]
  rfl

/-- The identity `B f g = ∫ 𝓕⁻(χ_K 𝓕 f) g` when `𝓕⁻ g` is a test function that vanishes near
the boundary of `K`. -/
private theorem apply_fourier_eq [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp' : p ≠ ∞) (hq' : q ≠ ∞) (hK : IsCompact K)
    {B : Lp ℂ p (volume : Measure (E n)) →L[ℂ] Lp ℂ q (volume : Measure (E n)) →L[ℂ] ℂ}
    (hB : IsShiftInvariant B)
    (hon : ∀ (f : Lp ℂ p (volume : Measure (E n))) (g : Lp ℂ q (volume : Measure (E n))),
      HasSpectrumIn (f : E n → ℂ) K → B f g = ∫ x, f x * g x)
    (hoff : ∀ f, ∀ g : 𝓢(E n, ℂ), Disjoint (tsupport (𝓕⁻ (g : E n → ℂ))) K →
      B f (g.toLp q) = 0)
    (f : 𝓢(E n, ℂ)) (fL : Lp ℂ p (volume : Measure (E n))) (hfL : fL =ᵐ[volume] f)
    (W : 𝓢(E n, ℂ)) (hWc : HasCompactSupport W) (hWd : Disjoint (tsupport W) (frontier K)) :
    B fL ((𝓕 W : 𝓢(E n, ℂ)).toLp q volume) =
      ∫ x, 𝓕⁻ (K.indicator ((𝓕 f : 𝓢(E n, ℂ)) : E n → ℂ)) x * (𝓕 W : 𝓢(E n, ℂ)) x := by
  obtain ⟨W₁, W₂, hsplit, h1, h1c, h1s, -, h2s⟩ := exists_split hK.isClosed W hWc hWd
  have hinv (V : 𝓢(E n, ℂ)) : 𝓕⁻ ((𝓕 V : 𝓢(E n, ℂ)) : E n → ℂ) = V := by
    rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
  have e1 : B fL ((𝓕 W₁ : 𝓢(E n, ℂ)).toLp q volume) = ∫ x, f x * (𝓕 W₁ : 𝓢(E n, ℂ)) x := by
    rw [apply_eq_integral_of_interior hp' hq' hB hon (𝓕 W₁) (by rwa [hinv]) (by rwa [hinv])]
    refine integral_congr_ae ?_
    filter_upwards [hfL] with x hx
    rw [hx]
  have e2 : B fL ((𝓕 W₂ : 𝓢(E n, ℂ)).toLp q volume) = 0 := hoff _ _ (by rwa [hinv])
  have e3 : (𝓕 W : 𝓢(E n, ℂ)).toLp q volume =
      (𝓕 W₁ : 𝓢(E n, ℂ)).toLp q volume + (𝓕 W₂ : 𝓢(E n, ℂ)).toLp q volume := by
    rw [hsplit, FourierTransform.fourier_add]
    exact map_add (SchwartzMap.toLpCLM ℂ ℂ q volume) _ _
  rw [e3, map_add, e1, e2, add_zero, ← SchwartzMap.integral_fourier_mul_eq]
  have i1 : Integrable (K.indicator ((𝓕 f : 𝓢(E n, ℂ)) : E n → ℂ)) :=
    (𝓕 f : 𝓢(E n, ℂ)).integrable.indicator hK.isClosed.measurableSet
  have hF := i1.integral_bilin_fourierInv_eq (𝓕 W : 𝓢(E n, ℂ)).integrable
    (ContinuousLinearMap.mul ℂ ℂ)
  simp only [ContinuousLinearMap.mul_apply', hinv] at hF
  rw [hF]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only [h1]
  by_cases hξ : ξ ∈ K <;> simp [hξ]

/-- The identity `B f g = ∫ 𝓕⁻(χ_K 𝓕 f) g` for the test functions `g`, when the boundary of `K`
has measure zero. -/
private theorem apply_schwartz_eq [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hq2 : 2 ≤ q) (hp' : p ≠ ∞) (hq' : q ≠ ∞) (hK : IsCompact K) (hb : volume (frontier K) = 0)
    {B : Lp ℂ p (volume : Measure (E n)) →L[ℂ] Lp ℂ q (volume : Measure (E n)) →L[ℂ] ℂ}
    (hB : IsShiftInvariant B)
    (hon : ∀ (f : Lp ℂ p (volume : Measure (E n))) (g : Lp ℂ q (volume : Measure (E n))),
      HasSpectrumIn (f : E n → ℂ) K → B f g = ∫ x, f x * g x)
    (hoff : ∀ f, ∀ g : 𝓢(E n, ℂ), Disjoint (tsupport (𝓕⁻ (g : E n → ℂ))) K →
      B f (g.toLp q) = 0)
    (f : 𝓢(E n, ℂ)) (fL : Lp ℂ p (volume : Measure (E n))) (hfL : fL =ᵐ[volume] f)
    {h : E n → ℂ} (hh : h = 𝓕⁻ (K.indicator ((𝓕 f : 𝓢(E n, ℂ)) : E n → ℂ))) (h2 : MemLp h 2)
    (g : 𝓢(E n, ℂ)) : B fL (g.toLp q volume) = ∫ x, h x * g x := by
  obtain ⟨w, hw⟩ : ∃ w : 𝓢(E n, ℂ), w = 𝓕⁻ g := ⟨_, rfl⟩
  have hwg : (𝓕 w : 𝓢(E n, ℂ)) = g := by
    rw [hw, FourierTransform.fourier_fourierInv_eq]
  obtain ⟨W, hWc, hWs, hW1, hW2⟩ :=
    exists_schwartz_cutoff_tendsto isClosed_frontier.isOpen_compl w
  have hae : (frontier K)ᶜ.indicator (w : E n → ℂ) =ᵐ[volume] w := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hb] with x hx
    rw [indicator_of_mem (show x ∈ (frontier K)ᶜ from hx)]
  have hd (s : ℝ≥0∞) (j : ℕ) : eLpNorm (⇑(W j) - (frontier K)ᶜ.indicator w) s volume =
      eLpNorm (⇑(W j) - ⇑w) s volume :=
    eLpNorm_congr_ae (Filter.EventuallyEq.sub .rfl hae)
  rw [funext (hd 1)] at hW1
  rw [funext (hd 2)] at hW2
  have hstep (j : ℕ) : B fL ((𝓕 (W j) : 𝓢(E n, ℂ)).toLp q volume) =
      ∫ x, h x * (𝓕 (W j) : 𝓢(E n, ℂ)) x := by
    rw [hh]
    exact apply_fourier_eq hp' hq' hK hB hon hoff f fL hfL (W j) (hWc j)
      (Set.subset_compl_iff_disjoint_right.1 (hWs j))
  have hlim (s : ℝ≥0∞) (hs : 2 ≤ s) (hs' : s ≠ ∞) :
      Tendsto (fun j ↦ eLpNorm (⇑(𝓕 (W j) : 𝓢(E n, ℂ)) - ⇑g) s volume) atTop (𝓝 0) := by
    rw [← hwg]
    exact tendsto_eLpNorm_fourier_schwartz hs hs' W w hW1 hW2
  exact apply_eq_of_tendsto (B fL).continuous (tendsto_toLp_schwartz _ g (hlim q hq2 hq'))
    (tendsto_integral_mul_of_two h2 (g.memLp 2 two_ne_zero)
      (fun j ↦ (𝓕 (W j) : 𝓢(E n, ℂ)).memLp 2 two_ne_zero)
      (hlim 2 le_rfl ENNReal.ofNat_ne_top)) hstep

/-- A functional on `L^q` that is the integral against `h ∈ L²` on the test functions is so on the
integrable functions of `L^q ∩ L²`. -/
private theorem apply_toLp_eq_of_forall_schwartz [Fact (1 ≤ q)] (hq' : q ≠ ∞)
    (φ : Lp ℂ q (volume : Measure (E n)) →L[ℂ] ℂ) {h : E n → ℂ} (h2 : MemLp h 2)
    (hS : ∀ g : 𝓢(E n, ℂ), φ (g.toLp q volume) = ∫ x, h x * g x) {g : E n → ℂ}
    (hg1 : Integrable g) (hgq : MemLp g q) (hg2 : MemLp g 2) :
    φ (hgq.toLp g) = ∫ x, h x * g x := by
  set Q : (E n → ℂ) → Prop := fun g ↦
    ∀ hg : MemLp g q, MemLp g 2 → φ (hg.toLp g) = ∫ x, h x * g x
  have hQ : Q g := by
    refine of_forall_schwartz_of_tendsto (Fact.out : 1 ≤ q) hq' Q (fun g hg _ ↦ ?_)
      (fun G g hG hGq hG2 hgq hg2 hlq hl2 _ _ ↦ ?_) hg1 hgq hg2
    · rw [← toLp_schwartz_eq g hg]
      exact hS g
    · exact apply_eq_of_tendsto φ.continuous
        ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hGq _ hgq).2 hlq)
        (tendsto_integral_mul_of_two h2 hg2 hG2 hl2) fun j ↦ hG j (hGq j) (hG2 j)
  exact hQ hgq hg2

/-- The estimate of Theorem 5.1 for `p ≤ 2`, when the boundary of `K` has measure zero. -/
private theorem eLpNorm_fourierInv_indicator_le_of_le_two [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hq2 : 2 ≤ q) (hp' : p ≠ ∞) (hq' : q ≠ ∞) (hK : IsCompact K)
    (hb : volume (frontier K) = 0)
    {B : Lp ℂ p (volume : Measure (E n)) →L[ℂ] Lp ℂ q (volume : Measure (E n)) →L[ℂ] ℂ}
    (hB : IsShiftInvariant B)
    (hon : ∀ (f : Lp ℂ p (volume : Measure (E n))) (g : Lp ℂ q (volume : Measure (E n))),
      HasSpectrumIn (f : E n → ℂ) K → B f g = ∫ x, f x * g x)
    (hoff : ∀ f, ∀ g : 𝓢(E n, ℂ), Disjoint (tsupport (𝓕⁻ (g : E n → ℂ))) K →
      B f (g.toLp q) = 0)
    (f : 𝓢(E n, ℂ)) :
    eLpNorm (𝓕⁻ (K.indicator (𝓕 (f : E n → ℂ)))) p volume ≤ ‖B‖₊ * eLpNorm f p volume := by
  rw [show 𝓕 (f : E n → ℂ) = (𝓕 f : 𝓢(E n, ℂ)) from SchwartzMap.fourier_coe f]
  have i1 : Integrable (K.indicator ((𝓕 f : 𝓢(E n, ℂ)) : E n → ℂ)) :=
    (𝓕 f : 𝓢(E n, ℂ)).integrable.indicator hK.isClosed.measurableSet
  have m1 : MemLp (K.indicator ((𝓕 f : 𝓢(E n, ℂ)) : E n → ℂ)) 2 :=
    ((𝓕 f : 𝓢(E n, ℂ)).memLp 2 two_ne_zero).indicator hK.isClosed.measurableSet.nullMeasurableSet
  obtain ⟨h, hh⟩ : ∃ h : E n → ℂ,
      h = 𝓕⁻ (K.indicator ((𝓕 f : 𝓢(E n, ℂ)) : E n → ℂ)) := ⟨_, rfl⟩
  rw [← hh]
  have h2 : MemLp h 2 := hh ▸ memLp_two_fourierInv i1 m1
  obtain ⟨fL, hfLdef⟩ : ∃ fL : Lp ℂ p (volume : Measure (E n)), fL = f.toLp p volume :=
    ⟨_, rfl⟩
  have hfLf : fL =ᵐ[volume] f := hfLdef ▸ coeFn_toLp_schwartz f
  have hfL : ‖fL‖ₑ = eLpNorm f p volume := by
    rw [Lp.eNorm_def]
    exact eLpNorm_congr_ae hfLf
  have hS := apply_schwartz_eq hq2 hp' hq' hK hb hB hon hoff f fL hfLf hh h2
  rw [← hfL]
  refine h2.aestronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_inner_simpleFunc_le
    (𝕜 := ℂ) (q' := q) hp' fun s hs ↦ ?_
  have hsm (t : ℝ≥0∞) : MemLp (star (s : E n → ℂ)) t :=
    (SimpleFunc.memLp_of_finite_measure_preimage t (SimpleFunc.integrable_iff.1 hs)).star
  have h6 := apply_toLp_eq_of_forall_schwartz hq' (B fL) h2 hS
    (memLp_one_iff_integrable.1 (hsm 1)) (hsm q) (hsm 2)
  have h7 : ∫ x, inner ℂ (h x) (s x) = star (∫ x, h x * star (s : E n → ℂ) x) := by
    rw [← starRingEnd_apply, ← integral_conj]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [RCLike.inner_apply, mul_comm]
  have h8 (z : ℂ) : ‖star z‖ₑ = ‖z‖ₑ := by
    rw [← ofReal_norm, norm_star, ofReal_norm]
  rw [h7, h8, ← h6]
  refine (eNorm_apply₂_le B _ _).trans_eq ?_
  rw [Lp.eNorm_toLp (hsm q), eLpNorm_star]

/-- The interpolation operator is bounded. -/
theorem IsCompleteInterpolating.isSampling (hp : 1 ≤ p) (hp' : p ≠ ∞) (hK : IsCompact K)
    (h : IsCompleteInterpolating p K Λ) : IsSampling p K Λ := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  obtain ⟨S, hS⟩ := h.exists_interpolationCLM hp' hK
  refine ⟨max ‖S‖₊ 1, fun f hf ↦ ?_⟩
  by_cases htop : sampleNorm p Λ f = ∞
  · rw [htop, ENNReal.mul_top]
    · exact le_top
    · exact ENNReal.coe_ne_zero.2 (zero_lt_one.trans_le (le_max_right _ _)).ne'
  have ha : MemLp (fun x : Λ ↦ f x) p Measure.count :=
    (memLp_iff_eLpNorm_of_ne_zero hp0).2 (Ne.lt_top htop)
  obtain ⟨g, hg, hga, hSg⟩ := hS (ha.toLp _)
  have hval (x : Λ) : g x = f x := by
    rw [hga x]
    exact Measure.ae_count_iff.1 ha.coeFn_toLp x
  have hgf : g = f := (h _ ha).unique ⟨hg, hval⟩ ⟨hf, fun _ ↦ rfl⟩
  rw [← hgf, ← eLpNorm_congr_ae hSg, ← Lp.eNorm_def, hgf]
  refine (S.le_opENorm _).trans ?_
  rw [Lp.eNorm_toLp ha]
  exact mul_le_mul_left (ENNReal.coe_le_coe.2 (le_max_left _ _)) _

theorem IsCompleteInterpolating.isInterpolating (h : IsCompleteInterpolating p K Λ) :
    IsInterpolating p K Λ := by
  exact fun a ha ↦ (h a ha).exists

/-- A complete interpolating sequence is separated. -/
theorem IsCompleteInterpolating.isSeparatedFor (hp : 1 ≤ p) (hp' : p ≠ ∞) (hK : IsCompact K)
    (h : IsCompleteInterpolating p K Λ) : IsSeparatedFor dist Λ := by
  exact h.isSeparatedFor_aux hp hp' hK

/-- The average of the conjugates of the interpolation operator by the translations, in the limit: a
bounded bilinear form, invariant by translations. It represents an operator from `L^p` to `E_K^p`
that is the identity on `E_K^p`. -/
theorem IsCompleteInterpolating.exists_invariant_form [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp' : p ≠ ∞)
    (hq' : q ≠ ∞) (hpq : p.HolderConjugate q) (hK : IsCompact K)
    (h : IsCompleteInterpolating p K Λ) :
    ∃ B : Lp ℂ p (volume : Measure (E n)) →L[ℂ] Lp ℂ q (volume : Measure (E n)) →L[ℂ] ℂ,
      (∀ (y : E n) (f f' : Lp ℂ p (volume : Measure (E n)))
        (g g' : Lp ℂ q (volume : Measure (E n))), f' =ᵐ[volume] (fun x ↦ f (x - y)) →
          g' =ᵐ[volume] (fun x ↦ g (x - y)) → B f' g' = B f g) ∧
      (∀ (f : Lp ℂ p (volume : Measure (E n))) (g : Lp ℂ q (volume : Measure (E n))),
        HasSpectrumIn (f : E n → ℂ) K → B f g = ∫ x, f x * g x) ∧
      ∀ f, ∀ g : 𝓢(E n, ℂ), Disjoint (tsupport (𝓕⁻ (g : E n → ℂ))) K →
        B f (g.toLp q) = 0 := by
  have := hpq
  have hp : 1 ≤ p := Fact.out
  obtain ⟨T, hTK, hTid⟩ := h.exists_projection hp' hK
  obtain ⟨B, hB, hBc⟩ := exists_average_form (q := q) hp' hq' T
  refine ⟨B, fun y f f' g g' hf hg ↦ ?_, fun f g hf ↦ ?_, fun f g hg ↦ ?_⟩
  · have e1 : f' = shiftLp p y f := Lp.ext (hf.trans (coeFn_shiftLp y f).symm)
    have e2 : g' = shiftLp q y g := Lp.ext (hg.trans (coeFn_shiftLp y g).symm)
    rw [e1, e2, hB]
  · refine hBc f g _ fun x ↦ ?_
    rw [hTid (shiftLp p x f) ((hf.translate x).congr_ae (coeFn_shiftLp x f).symm),
      isShiftInvariant_pairingLp x f g, pairingLp_apply]
  · refine hBc f _ 0 fun x ↦ ?_
    set gx : 𝓢(E n, ℂ) := SchwartzMap.compSubConstCLM ℂ x g
    have hgx : (gx : E n → ℂ) = fun z ↦ g (z - x) := by
      funext z
      simp [gx]
    set φ : 𝓢(E n, ℂ) := 𝓕⁻ gx with hφ
    have hFφ : 𝓕 (φ : E n → ℂ) = gx := by
      rw [← SchwartzMap.fourier_coe, hφ, FourierTransform.fourier_fourierInv_eq]
    have hφg : (φ : E n → ℂ) =
        fun ξ ↦ (Real.fourierChar ⟪x, ξ⟫ : ℂ) * 𝓕⁻ (g : E n → ℂ) ξ := by
      funext ξ
      rw [hφ, SchwartzMap.fourierInv_coe, hgx, Real.fourierInv_eq, Real.fourierInv_eq,
        ← integral_add_right_eq_self _ x, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      simp only [add_sub_cancel_right, Circle.smul_def, smul_eq_mul, inner_add_left,
        AddChar.map_add_eq_mul, Circle.coe_mul]
      ring
    have hd : Disjoint (tsupport φ) K := by
      refine hg.mono_left ?_
      rw [hφg]
      exact tsupport_mul_subset_right
    have h0 := (hTK (shiftLp p x f)).integral_eq_zero hp (Lp.memLp _) φ hd
    rw [pairingLp_apply, ← h0, hFφ, hgx]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_shiftLp x (g.toLp q volume), (measurePreserving_sub_right volume x
      ).quasiMeasurePreserving.ae_eq_comp (coeFn_toLp_schwartz (p := q) g)] with z e1 e2
    simp only [Function.comp_apply] at e2
    rw [e1, e2]

/-- The proof of Theorem 5.1 for every compact set and every `p`, on the test functions that vanish
near the boundary of `K`. -/
theorem IsCompleteInterpolating.isRestrictedMultiplier (hp : 1 < p) (hp' : p ≠ ∞)
    (hK : IsCompact K) (h : IsCompleteInterpolating p K Λ) :
    IsRestrictedMultiplier p K univ := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  have hpq := ENNReal.HolderConjugate.conjExponent hp.le
  set q := p.conjExponent
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hq' : q ≠ ∞ := fun hq ↦ hp.ne' ((ENNReal.HolderConjugate.eq_top_iff_eq_one q p).1 hq)
  obtain ⟨B, hinv, hon, hoff⟩ := h.exists_invariant_form hp' hq' hpq hK
  have hB : IsShiftInvariant B := fun y f g ↦
    hinv y f _ g _ (coeFn_shiftLp y f) (coeFn_shiftLp y g)
  refine ⟨‖B‖₊, fun F hF _ hd ↦ ?_⟩
  obtain ⟨F₁, F₂, hsplit, h1, -, -, h2c, h2s⟩ := exists_split hK.isClosed F hF hd
  rw [← h1, ← SchwartzMap.fourierInv_coe, ← SchwartzMap.fourierInv_coe]
  obtain ⟨f, hfdef⟩ : ∃ f : Lp ℂ p (volume : Measure (E n)),
      f = (𝓕⁻ F : 𝓢(E n, ℂ)).toLp p volume := ⟨_, rfl⟩
  have hf : ‖f‖ₑ = eLpNorm (𝓕⁻ F : 𝓢(E n, ℂ)) p volume := by
    rw [hfdef, Lp.eNorm_def]
    exact eLpNorm_congr_ae (coeFn_toLp_schwartz (p := p) _)
  rw [← hf]
  refine eLpNorm_le_of_apply_eq hp' hq' B f ((𝓕⁻ F₁).memLp p hp0) fun g ↦ ?_
  have hmem (V : 𝓢(E n, ℂ)) {L : Set (E n)} (hV : tsupport V ⊆ L) :
      HasSpectrumIn ((𝓕⁻ V : 𝓢(E n, ℂ)).toLp p volume : E n → ℂ) L := by
    refine (fourierInv_mem_PW V hV hp0).2.2.congr_ae ?_
    rw [← SchwartzMap.fourierInv_coe]
    exact (coeFn_toLp_schwartz (𝓕⁻ V)).symm
  have hF1K : tsupport F₁ ⊆ K := by
    rw [h1]
    refine closure_minimal ?_ hK.isClosed
    rw [support_indicator]
    exact inter_subset_left
  have e1 : B ((𝓕⁻ F₁ : 𝓢(E n, ℂ)).toLp p volume) (g.toLp q volume) = ∫ x, (𝓕⁻ F₁) x * g x := by
    rw [hon _ _ (hmem F₁ hF1K)]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_toLp_schwartz (p := p) (𝓕⁻ F₁),
      coeFn_toLp_schwartz (p := q) g] with x a b
    rw [a, b]
  have e2 : B ((𝓕⁻ F₂ : 𝓢(E n, ℂ)).toLp p volume) (g.toLp q volume) = 0 :=
    apply_eq_zero_of_spectrum hp' hq' hK hB hoff h2c h2s _ (hmem F₂ subset_rfl) g
  have e3 : f = (𝓕⁻ F₁ : 𝓢(E n, ℂ)).toLp p volume + (𝓕⁻ F₂ : 𝓢(E n, ℂ)).toLp p volume := by
    have : 𝓕⁻ F = 𝓕⁻ F₁ + 𝓕⁻ F₂ := by
      rw [hsplit, FourierTransform.fourierInv_add]
    rw [hfdef, this]
    exact map_add (SchwartzMap.toLpCLM ℂ ℂ p volume) _ _
  rw [e3, map_add, add_apply, e1, e2, add_zero]

/-- **Theorem 5.1**, for `p ≥ 2` or when the boundary of `K` has measure zero. -/
theorem IsCompleteInterpolating.isMultiplier (hp : 1 < p) (hp' : p ≠ ∞) (hK : IsCompact K)
    (hb : 2 ≤ p ∨ volume (frontier K) = 0) (h : IsCompleteInterpolating p K Λ) :
    IsMultiplier p (chi K) := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  have hpq := ENNReal.HolderConjugate.conjExponent hp.le
  set q := p.conjExponent
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hq' : q ≠ ∞ := fun hq ↦ hp.ne' ((ENNReal.HolderConjugate.eq_top_iff_eq_one q p).1 hq)
  obtain ⟨B, hinv, hon, hoff⟩ := h.exists_invariant_form hp' hq' hpq hK
  have hB : IsShiftInvariant B := fun y f g ↦
    hinv y f _ g _ (coeFn_shiftLp y f) (coeFn_shiftLp y g)
  refine ⟨‖B‖₊, fun f ↦ ?_⟩
  have hchi : (fun ξ ↦ chi K ξ * 𝓕 (f : E n → ℂ) ξ) = K.indicator (𝓕 (f : E n → ℂ)) := by
    funext ξ
    by_cases hξ : ξ ∈ K <;> simp [chi, hξ]
  rw [hchi]
  rcases le_total 2 p with hp2 | hp2
  · exact eLpNorm_fourierInv_indicator_le_of_two_le hp2 hp' hq' hK hB hon hoff f
  have hq2 : 2 ≤ q := by
    have h1 := ENNReal.HolderConjugate.inv_add_inv_eq_one p q
    have h2 : (2 : ℝ≥0∞)⁻¹ ≤ p⁻¹ := ENNReal.inv_le_inv.2 hp2
    have h3 : q⁻¹ ≤ 2⁻¹ := by
      refine (ENNReal.add_le_add_iff_left (a := 2⁻¹) (by simp)).1 ?_
      rw [ENNReal.inv_two_add_inv_two, ← h1]
      exact add_le_add h2 le_rfl
    exact ENNReal.inv_le_inv.1 h3
  rcases hb with hb | hb
  · exact eLpNorm_fourierInv_indicator_le_of_two_le hb hp' hq' hK hB hon hoff f
  · exact eLpNorm_fourierInv_indicator_le_of_le_two hq2 hp' hq' hK hb hB hon hoff f

/-- **Corollary 5.1**, for `n ≥ 2` and boundary of class `C¹`. -/
theorem IsC1Domain.not_isCompleteInterpolating (hK : IsC1Domain K) (hn : 2 ≤ n) (hp : 1 < p)
    (hp' : p ≠ ∞) (hp2 : p ≠ 2) (Λ : Set (E n)) : ¬ IsCompleteInterpolating p K Λ := by
  intro h
  have hij : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    simp [Fin.ext_iff]
  refine not_isRestrictedMultiplier hp hp' hp2 isOpen_univ hij (fun s _ ↦ ?_)
    (h.isRestrictedMultiplier hp hp' hK.isCompact)
  have hv : (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ) +
      s • EuclideanSpace.single (⟨1, by omega⟩ : Fin n) (1 : ℝ) : E n) ≠ 0 := by
    intro h0
    have := congrArg (fun w : E n ↦ w ⟨0, by omega⟩) h0
    simp [hij] at this
  obtain ⟨x, -, hx⟩ := hK.exists_hasHalfSpaceBlowup hv
  exact ⟨x, mem_univ x, hx⟩

end StableSampling
