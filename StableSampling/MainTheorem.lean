/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.LatticeSampling
public import StableSampling.Multiplier
public import StableSampling.Density
public import TauCeti.Analysis.Fourier.LpSpace

/-!
# Sampling on the lattice and multipliers (Theorem 3.1)

For a compact fundamental domain `K` of `ℤⁿ`, the following are compared: (a) `χ_K` is an
`L^p` multiplier; (b) `ℤⁿ` is sampling for `E_K^p`; (c) `ℤⁿ` is interpolating; (d) the restriction
to `ℤⁿ` is an isomorphism onto `ℓ^p`. Here (a) ⇒ (b), (a) ⇒ (c) and (a) ⇔ (d) are proved for
`1 < p < ∞`, (b) ⇒ (a) for `p ≥ 2` and (c) ⇒ (a) for `p ≤ 2`.
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

variable {n : ℕ} {p : ℝ≥0∞} {K : Set (E n)}

/-! ### The function `f_c = 𝓕⁻(χ_K · trigPoly c)` -/

/-- Multiplication by `χ_K` is restriction to `K`. -/
private theorem chi_mul_eq_indicator (K : Set (E n)) (g : E n → ℂ) :
    (fun ξ ↦ chi K ξ * g ξ) = K.indicator g := by
  funext ξ
  by_cases h : ξ ∈ K <;> simp [chi, h]

/-- `χ_K` is a.e. strongly measurable. -/
private theorem aestronglyMeasurable_chi (hK : IsCompact K) :
    AEStronglyMeasurable (chi K) volume :=
  aestronglyMeasurable_const.indicator hK.measurableSet

/-- `χ_K` is bounded by `1`. -/
private theorem norm_chi_le (K : Set (E n)) : ∀ᵐ ξ, ‖chi K ξ‖ ≤ 1 :=
  Eventually.of_forall fun ξ ↦ by
    by_cases h : ξ ∈ K <;> simp [chi, h]

/-- `χ_K` has compact support when `K` is compact. -/
private theorem hasCompactSupport_chi (hK : IsCompact K) : HasCompactSupport (chi K) :=
  HasCompactSupport.intro hK fun _ hx ↦ indicator_of_notMem hx _

/-- For `χ_K`, being a multiplier and being a periodic multiplier are equivalent. -/
private theorem multiplier_iff (hp : 1 ≤ p) (hK : IsCompact K) :
    IsMultiplier p (chi K) ↔ IsPeriodicMultiplier p (chi K) :=
  isMultiplier_iff_isPeriodicMultiplier hp (aestronglyMeasurable_chi hK) (norm_chi_le K)
    (hasCompactSupport_chi hK)

/-- The inverse Fourier transform of `χ_K · trigPoly c`. -/
private def fc (K : Set (E n)) (c : (Fin n → ℤ) →₀ ℂ) : E n → ℂ :=
  𝓕⁻ fun ξ ↦ chi K ξ * trigPoly c ξ

/-- The character `ξ ↦ e^{-2πi⟪v, ξ⟫}` is continuous. -/
private theorem continuous_fourierChar_inner (v : E n) :
    Continuous fun ξ : E n ↦ (Real.fourierChar (-⟪v, ξ⟫) : ℂ) :=
  continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
    (continuous_const.inner continuous_id).neg)

/-- A trigonometric polynomial is continuous. -/
private theorem continuous_trigPoly (c : (Fin n → ℤ) →₀ ℂ) : Continuous (trigPoly c) :=
  continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (continuous_fourierChar_inner _)

/-- `χ_K g` is integrable for continuous `g`. -/
private theorem integrable_chi_mul (hK : IsCompact K) {g : E n → ℂ} (hg : Continuous g) :
    Integrable fun ξ ↦ chi K ξ * g ξ := by
  rw [chi_mul_eq_indicator]
  exact (hg.continuousOn.integrableOn_compact hK).integrable_indicator hK.measurableSet

/-- `χ_K g` is square integrable for continuous `g`. -/
private theorem memLp_two_chi_mul (hK : IsCompact K) {g : E n → ℂ} (hg : Continuous g) :
    MemLp (fun ξ ↦ chi K ξ * g ξ) 2 volume := by
  rw [chi_mul_eq_indicator, memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet]
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact MemLp.of_bound hg.aestronglyMeasurable C
    (ae_restrict_of_forall_mem hK.measurableSet hC)

/-- The function `𝓕⁻(χ_K · trigPoly c)` belongs to `E_K^2`. -/
private theorem fc_mem_PW_two (hK : IsCompact K) (c : (Fin n → ℤ) →₀ ℂ) : fc K c ∈ PW 2 K := by
  have hi := integrable_chi_mul hK (continuous_trigPoly c)
  have h2 := memLp_two_chi_mul hK (continuous_trigPoly c)
  refine ⟨?_, ?_, ?_⟩
  · exact hi.continuous_fourierInv
  · exact (Lp.memLp _).ae_eq (hi.coeFn_fourierInv_toLp h2)
  · exact hasSpectrumIn_fourierInv hi (Eventually.of_forall fun ξ hξ ↦ by simp [chi, hξ])

/-- If `K` is a fundamental domain, `𝓕⁻(χ_K · trigPoly c)` takes the value `c k` at `k`. -/
private theorem fc_latticePt (hK : IsCompact K) (hf : IsFundDomain K)
    (c : (Fin n → ℤ) →₀ ℂ) (k : Fin n → ℤ) : fc K c (latticePt k) = c k := by
  have h1 : ∀ ξ : E n, Real.fourierChar ⟪ξ, latticePt k⟫ • (chi K ξ * trigPoly c ξ) =
      K.indicator (fun ξ ↦ ∑ l ∈ c.support,
        c l * (Real.fourierChar ⟪latticePt (k - l), ξ⟫ : ℂ)) ξ := by
    intro ξ
    by_cases hξ : ξ ∈ K
    swap
    · simp [chi, hξ]
    rw [indicator_of_mem hξ, chi, indicator_of_mem hξ, Pi.one_apply, one_mul, Circle.smul_def,
      smul_eq_mul, trigPoly, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_left_comm, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, latticePt_sub,
      inner_sub_left,
      real_inner_comm ξ (latticePt k), ← sub_eq_add_neg]
  have h2 : ∀ l, IntegrableOn (fun ξ : E n ↦
      c l * (Real.fourierChar ⟪latticePt (k - l), ξ⟫ : ℂ)) K := fun l ↦
    (by fun_prop : Continuous fun ξ : E n ↦
      c l * (Real.fourierChar ⟪latticePt (k - l), ξ⟫ : ℂ)).continuousOn.integrableOn_compact hK
  rw [fc, Real.fourierInv_eq]
  simp_rw [h1]
  rw [integral_indicator hK.measurableSet, integral_finsetSum _ fun l _ ↦ h2 l]
  simp_rw [integral_const_mul, setIntegral_fourierChar_of_isFundDomain hK hf, sub_eq_zero,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.1 h).symm

/-- The map `c ↦ 𝓕⁻(χ_K · trigPoly c)` respects differences. -/
private theorem fc_sub (hK : IsCompact K) (c d : (Fin n → ℤ) →₀ ℂ) :
    fc K (c - d) = fc K c - fc K d := by
  have h : ∀ ξ : E n, trigPoly (c - d) ξ = trigPoly c ξ - trigPoly d ξ := fun ξ ↦
    Finsupp.sum_sub_index fun _ _ _ ↦ sub_mul _ _ _
  funext v
  have hi : ∀ c : (Fin n → ℤ) →₀ ℂ, Integrable fun ξ ↦
      Real.fourierChar ⟪ξ, v⟫ • (chi K ξ * trigPoly c ξ) := fun c ↦ by
    have h1 := integrable_chi_mul hK (continuous_trigPoly c)
    have h2 : Continuous fun ξ : E n ↦ Real.fourierChar ⟪ξ, v⟫ :=
      Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)
    exact h1.mono (h2.aestronglyMeasurable.smul h1.aestronglyMeasurable)
      (Eventually.of_forall fun ξ ↦ (Circle.norm_smul _ _).le)
  simp only [fc, Pi.sub_apply, Real.fourierInv_eq, h, mul_sub, smul_sub]
  exact integral_sub (hi c) (hi d)

/-- A finitely supported sequence belongs to `ℓ^p`. -/
private theorem memLp_finsupp (p : ℝ≥0∞) (c : (Fin n → ℤ) →₀ ℂ) : MemLp c p Measure.count :=
  memLp_count_iff.2 ⟨(memℓp_zero c.hasFiniteSupport).of_exponent_ge zero_le,
    (countable_range _).isSeparable⟩

/-! ### (a) ⇒ (b) -/

/-- The sampling inequality for inverse Fourier transforms of test functions, by the Poisson
formula. -/
private theorem exists_le_fourierInv (hp : 1 ≤ p) (hK : IsCompact K) (hf : IsFundDomain K)
    (h : IsMultiplier p (chi K)) : ∃ C : ℝ≥0, ∀ F : 𝓢(E n, ℂ), tsupport F ⊆ interior K →
      eLpNorm (𝓕⁻ (F : E n → ℂ)) p volume ≤
        C * sampleNorm p (lattice n) (𝓕⁻ (F : E n → ℂ)) := by
  obtain ⟨C, hC⟩ := ((multiplier_iff hp hK).1 h).exists_le_of_summable
    (aestronglyMeasurable_chi hK) (norm_chi_le K) (hasCompactSupport_chi hK)
  refine ⟨C, fun F hF ↦ ?_⟩
  let g : 𝓢(E n, ℂ) := 𝓕⁻ F
  have hg : 𝓕⁻ (F : E n → ℂ) = g := (SchwartzMap.fourierInv_coe F).symm
  rw [hg, sampleNorm_lattice]
  have hsum : Summable fun k : Fin n → ℤ ↦ ‖g (latticePt k)‖ := by
    simpa only [zero_add] using summable_norm_latticePt g 0
  have hFg : ∀ v : E n, 𝓕 (F : E n → ℂ) v = g (-v) := fun v ↦ by
    rw [← hg, Real.fourierInv_eq_fourier_neg, neg_neg]
  have hper : ∀ ξ : E n, ∑' l : Fin n → ℤ, F (ξ + latticePt l) =
      ∑' k : Fin n → ℤ, g (latticePt k) * Real.fourierChar (-⟪latticePt k, ξ⟫) := by
    intro ξ
    rw [tsum_latticePt_eq F ξ, ← (Equiv.neg (Fin n → ℤ)).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [Equiv.neg_apply, hFg, latticePt_neg, neg_neg, inner_neg_right, real_inner_comm]
  have hae : ∀ᵐ ξ : E n, chi K ξ * (∑' k : Fin n → ℤ,
      g (latticePt k) * Real.fourierChar (-⟪latticePt k, ξ⟫)) = F ξ := by
    have hnull : ∀ᵐ ξ : E n, ∀ l : Fin n → ℤ, l ≠ 0 → ¬(ξ ∈ K ∧ ξ + latticePt l ∈ K) := by
      refine ae_all_iff.2 fun l ↦ ?_
      by_cases hl : l = 0
      · exact Eventually.of_forall fun _ h ↦ absurd hl h
      have h0 := measure_eq_zero_iff_ae_notMem.1 (hf.2 (-l) (neg_ne_zero.2 hl))
      filter_upwards [h0] with ξ hξ _
      rwa [mem_ofPred_eq, latticePt_neg, sub_neg_eq_add] at hξ
    have hF0 : ∀ ξ, ξ ∉ K → F ξ = 0 := fun ξ hξ ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hξ (interior_subset (hF h))
    filter_upwards [hnull] with ξ hξ
    by_cases hξK : ξ ∈ K
    · rw [chi, indicator_of_mem hξK, Pi.one_apply, one_mul, ← hper, tsum_eq_single 0]
      · rw [latticePt_zero, add_zero]
      · exact fun l hl ↦ hF0 _ fun h ↦ hξ l hl ⟨hξK, h⟩
    · rw [chi, indicator_of_notMem hξK, zero_mul, hF0 ξ hξK]
  have heq : (𝓕⁻ fun ξ ↦ chi K ξ * ∑' k : Fin n → ℤ,
      g (latticePt k) * Real.fourierChar (-⟪latticePt k, ξ⟫)) = g := by
    refine Eq.trans ?_ hg
    funext v
    rw [Real.fourierInv_eq, Real.fourierInv_eq]
    refine integral_congr_ae ?_
    filter_upwards [hae] with ξ hξ
    rw [hξ]
  have := hC _ hsum
  rwa [heq] at this

/-! ### Interpolation with a bound -/

/-- By the open mapping theorem, stable interpolation gives a solution with a bound. -/
private theorem exists_lift (hp : 1 ≤ p) (hK : IsCompact K) (h : IsInterpolating p K (lattice n)) :
    ∃ C : ℝ≥0, ∀ c : (Fin n → ℤ) → ℂ, MemLp c p Measure.count →
      ∃ f ∈ PW p K, (∀ k, f (latticePt k) = c k) ∧
        eLpNorm f p volume ≤ C * eLpNorm c p Measure.count := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  let V : Submodule ℂ (Lp ℂ p (volume : Measure (E n))) :=
    { carrier := {G | ∃ g ∈ PW p K, g =ᵐ[volume] G}
      add_mem' := by
        rintro G H ⟨g, hg, hgG⟩ ⟨k, hk, hkH⟩
        exact ⟨g + k, PW_add hp hg hk, (hgG.add hkH).trans (Lp.coeFn_add G H).symm⟩
      zero_mem' := ⟨0, zero_mem_PW, (Lp.coeFn_zero ℂ p volume).symm⟩
      smul_mem' := by
        rintro a G ⟨g, hg, hgG⟩
        exact ⟨a • g, PW_smul a hg, (hgG.const_smul a).trans (Lp.coeFn_smul a G).symm⟩ }
  have hV : IsClosed (V : Set (Lp ℂ p (volume : Measure (E n)))) := by
    refine IsSeqClosed.isClosed fun G H hG hGH ↦ ?_
    choose g hg hgG using hG
    refine exists_mem_PW_of_tendsto hp hK hg (Lp.memLp H) ?_
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' G H).1 hGH).congr fun j ↦ ?_
    exact eLpNorm_congr_ae ((hgG j).symm.sub EventuallyEq.rfl)
  have : CompleteSpace V := hV.completeSpace_coe
  let r : V → E n → ℂ := fun G ↦ G.property.choose
  have hr : ∀ G : V, r G ∈ PW p K ∧ r G =ᵐ[volume] (G : Lp ℂ p (volume : Measure (E n))) :=
    fun G ↦ G.property.choose_spec
  have huniq : ∀ (G : V) (g : E n → ℂ), Continuous g →
      g =ᵐ[volume] (G : Lp ℂ p (volume : Measure (E n))) → r G = g := fun G g hg hgG ↦
    ((hr G).1.1.ae_eq_iff_eq volume hg).1 ((hr G).2.trans hgG.symm)
  obtain ⟨C', hC'⟩ := exists_sampleNorm_le hp hK (isSeparatedFor_lattice (n := n))
  have hbound : ∀ G : V, eLpNorm (fun k ↦ r G (latticePt k)) p Measure.count ≤
      C' * eLpNorm (r G) p volume := fun G ↦ by
    rw [← sampleNorm_lattice]
    exact hC' _ (hr G).1
  have hmem : ∀ G : V, MemLp (fun k ↦ r G (latticePt k)) p Measure.count := fun G ↦
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2
      ((hbound G).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (hr G).1.2.1.eLpNorm_lt_top))
  let T : V →ₗ[ℂ] Lp ℂ p (Measure.count : Measure (Fin n → ℤ)) :=
    { toFun := fun G ↦ (hmem G).toLp _
      map_add' := fun G H ↦ by
        have h1 : r (G + H) = r G + r H :=
          huniq _ _ ((hr G).1.1.add (hr H).1.1)
            (((hr G).2.add (hr H).2).trans (Lp.coeFn_add _ _).symm)
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun k ↦ congrFun h1 _)
      map_smul' := fun a G ↦ by
        have h1 : r (a • G) = a • r G :=
          huniq _ _ ((hr G).1.1.const_smul a)
            (((hr G).2.const_smul a).trans (Lp.coeFn_smul _ _).symm)
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun k ↦ congrFun h1 _) }
  have hnorm : ∀ G : V, eLpNorm (r G) p volume = ‖G‖ₑ := fun G ↦
    (eLpNorm_congr_ae (hr G).2).trans (Lp.eNorm_def _).symm
  have hT : ∀ G : V, ‖T G‖ ≤ C' * ‖G‖ := fun G ↦ by
    have h1 : ‖T G‖ₑ ≤ C' * ‖G‖ₑ := by
      rw [← hnorm]
      exact (Lp.eNorm_toLp (hmem G)).trans_le (hbound G)
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top) h1
    simpa using h2
  have hsurj : Function.Surjective (T.mkContinuous C' hT) := fun b ↦ by
    obtain ⟨f, hf, hfb⟩ := isInterpolating_lattice_iff.1 h b (Lp.memLp b)
    have hG : hf.2.1.toLp f ∈ V := ⟨f, hf, hf.2.1.coeFn_toLp.symm⟩
    have h1 : r ⟨_, hG⟩ = f := huniq _ _ hf.1 hf.2.1.coeFn_toLp.symm
    refine ⟨⟨_, hG⟩, Lp.ext ((hmem _).coeFn_toLp.trans (Eventually.of_forall fun k ↦ ?_))⟩
    rw [h1]
    exact hfb k
  obtain ⟨C, hC0, hC⟩ := (T.mkContinuous C' hT).exists_preimage_norm_le hsurj
  refine ⟨⟨C, hC0.le⟩, fun c hc ↦ ?_⟩
  obtain ⟨G, hG, hGn⟩ := hC (hc.toLp c)
  have hGc : (hmem G).toLp _ = hc.toLp c := hG
  rw [MemLp.toLp_eq_toLp_iff] at hGc
  refine ⟨r G, (hr G).1, fun k ↦ Measure.ae_count_iff.1 hGc k, ?_⟩
  rw [hnorm, ← Lp.eNorm_toLp hc, ← ofReal_norm, ← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal hGn).trans_eq ?_
  rw [ENNReal.ofReal_mul hC0.le, ENNReal.ofReal_eq_coe_nnreal hC0.le]
  rfl

/-- **Theorem 3.1, (a) ⇒ (b)**: if `χ_K` is an `L^p` multiplier and `K` is a fundamental domain
with locally epigraph boundary, then `ℤⁿ` is sampling for `E_K^p`. -/
theorem IsMultiplier.isSampling (hp : 1 < p) (hp' : p ≠ ∞) (hK : IsCompact K)
    (hr : IsLocalEpigraph K) (hf : IsFundDomain K) (h : IsMultiplier p (chi K)) :
    IsSampling p K (lattice n) := by
  obtain ⟨C, hC⟩ := exists_le_fourierInv hp.le hK hf h
  obtain ⟨C', hC'⟩ := exists_sampleNorm_le hp.le hK (isSeparatedFor_lattice (n := n))
  refine ⟨C, fun f hfp ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_⟩
  set D : ℝ≥0∞ := 1 + C * C' with hD
  have hD0 : D ≠ 0 := (zero_lt_one.trans_le le_self_add).ne'
  have hDt : D ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top ENNReal.coe_ne_top
      ENNReal.coe_ne_top⟩
  have hδ : (0 : ℝ≥0∞) < ε / D := ENNReal.div_pos (ENNReal.coe_ne_zero.2 hε.ne') hDt
  obtain ⟨F, -, hF, hfF⟩ := exists_schwartz_near hp.le hp' hK hr hfp hδ
  set g : E n → ℂ := 𝓕⁻ (F : E n → ℂ) with hg
  have hgp : g ∈ PW p K := by
    rw [hg, ← SchwartzMap.fourierInv_coe]
    simpa only [← SchwartzMap.fourierInv_coe] using
      fourierInv_mem_PW F (hF.trans interior_subset) (zero_lt_one.trans hp).ne'
  have hsample : sampleNorm p (lattice n) g ≤
      sampleNorm p (lattice n) f + C' * eLpNorm (f - g) p volume := by
    have h1 : (fun x : lattice n ↦ g x) =
        (fun x : lattice n ↦ f x) + fun x : lattice n ↦ (g - f) x := by
      funext x
      simp
    have h2 := hC' (g - f) (PW_sub hp.le hgp hfp)
    rw [eLpNorm_sub_comm] at h2
    rw [sampleNorm, h1]
    exact (eLpNorm_add_le hp.le).trans (add_le_add_right h2 _)
  have h3 : eLpNorm f p volume ≤ eLpNorm (f - g) p volume + eLpNorm g p volume := by
    conv_lhs => rw [← sub_add_cancel f g]
    exact eLpNorm_add_le hp.le
  calc eLpNorm f p volume
      ≤ eLpNorm (f - g) p volume + C * sampleNorm p (lattice n) g :=
        h3.trans (add_le_add_right (hC F hF) _)
    _ ≤ eLpNorm (f - g) p volume +
          C * (sampleNorm p (lattice n) f + C' * eLpNorm (f - g) p volume) := by gcongr
    _ = C * sampleNorm p (lattice n) f + D * eLpNorm (f - g) p volume := by
        rw [hD]
        ring
    _ ≤ C * sampleNorm p (lattice n) f + D * (ε / D) := by gcongr
    _ = C * sampleNorm p (lattice n) f + ε := by rw [ENNReal.mul_div_cancel hD0 hDt]

/-- **Theorem 3.1, (a) ⇒ (c)**: if `χ_K` is an `L^p` multiplier and `K` is a fundamental domain,
then `ℤⁿ` is interpolating for `E_K^p`. No regularity of `K` is needed. -/
theorem IsMultiplier.isInterpolating (hp : 1 < p) (hp' : p ≠ ∞) (hK : IsCompact K)
    (hf : IsFundDomain K) (h : IsMultiplier p (chi K)) : IsInterpolating p K (lattice n) := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨C, hC⟩ := (multiplier_iff hp.le hK).1 h
  rw [isInterpolating_lattice_iff]
  intro a ha
  let s : ℕ → Finset (Fin n → ℤ) := fun N ↦ Finset.Icc (fun _ ↦ -(N : ℤ)) fun _ ↦ (N : ℤ)
  have hs : ∀ k, ∀ᶠ N in atTop, k ∈ s N := by
    intro k
    filter_upwards [eventually_ge_atTop (∑ i, (k i).natAbs)] with N hN
    have h1 : ∀ i, (k i).natAbs ≤ N := fun i ↦
      (Finset.single_le_sum (f := fun i ↦ (k i).natAbs) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)).trans hN
    refine Finset.mem_Icc.2 ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have := h1 i
      change -(N : ℤ) ≤ k i
      omega
    · have := h1 i
      change k i ≤ (N : ℤ)
      omega
  let c : ℕ → (Fin n → ℤ) →₀ ℂ := fun N ↦
    Finsupp.onFinset (s N) ((s N : Set (Fin n → ℤ)).indicator a)
      fun _ hk ↦ mem_of_indicator_ne_zero hk
  have hc : ∀ N, (c N : (Fin n → ℤ) → ℂ) = (s N : Set (Fin n → ℤ)).indicator a := fun _ ↦ rfl
  have hd : Tendsto (fun N ↦ eLpNorm ((c N : (Fin n → ℤ) → ℂ) - a) p Measure.count)
      atTop (𝓝 0) := by
    refine tendsto_eLpNorm_zero_of_dominated hp.le hp' ha
      (Eventually.of_forall fun N ↦ (measurable_of_countable _).aestronglyMeasurable) 1
      (Eventually.of_forall fun N k ↦ ?_) fun k ↦ ?_
    · rw [one_mul, Pi.sub_apply, hc]
      by_cases hk : k ∈ (s N : Set (Fin n → ℤ)) <;> simp [hk]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hs k] with N hN
      rw [Pi.sub_apply, hc, indicator_of_mem (Finset.mem_coe.2 hN), sub_self]
  have hF : ∀ N, fc K (c N) ∈ PW p K := fun N ↦
    ⟨(fc_mem_PW_two hK _).1,
      (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans hp).ne').2
        ((hC (c N)).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
          (memLp_finsupp p (c N)).eLpNorm_lt_top)), (fc_mem_PW_two hK _).2.2⟩
  let G : ℕ → Lp ℂ p (volume : Measure (E n)) := fun N ↦ (hF N).2.1.toLp _
  have hd' : Tendsto (fun N ↦ (C : ℝ≥0∞) *
      eLpNorm ((c N : (Fin n → ℤ) → ℂ) - a) p Measure.count) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul hd (Or.inr (ENNReal.coe_ne_top (r := C)))
  have hcauchy : CauchySeq G := by
    refine EMetric.cauchySeq_iff.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hd'.eventually_lt_const (ENNReal.half_pos hε.ne'))
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    have h1 : eLpNorm (fc K (c i) - fc K (c j)) p volume ≤
        C * eLpNorm ((c i : (Fin n → ℤ) → ℂ) - a) p Measure.count +
          C * eLpNorm ((c j : (Fin n → ℤ) → ℂ) - a) p Measure.count := by
      rw [← fc_sub hK, ← mul_add]
      refine (hC (c i - c j)).trans (mul_le_mul_right ?_ _)
      have h2 : ((c i - c j : (Fin n → ℤ) →₀ ℂ) : (Fin n → ℤ) → ℂ) =
          ((c i : (Fin n → ℤ) → ℂ) - a) - ((c j : (Fin n → ℤ) → ℂ) - a) := by
        rw [Finsupp.coe_sub, sub_sub_sub_cancel_right]
      rw [h2]
      exact eLpNorm_sub_le hp.le
    rw [Lp.edist_toLp_toLp]
    exact (h1.trans_lt (ENNReal.add_lt_add (hN i hi) (hN j hj))).trans_eq (ENNReal.add_halves ε)
  obtain ⟨H, hH⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlim : Tendsto (fun N ↦ eLpNorm (fc K (c N) - ⇑H) p volume) atTop (𝓝 0) := by
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' G H).1 hH).congr fun N ↦ ?_
    exact eLpNorm_congr_ae ((hF N).2.1.coeFn_toLp.sub EventuallyEq.rfl)
  obtain ⟨g, hg, hgH⟩ := exists_mem_PW_of_tendsto hp.le hK hF (Lp.memLp H) hlim
  refine ⟨g, hg, fun k ↦ ?_⟩
  obtain ⟨C₁, hC₁⟩ := exists_norm_le_of_mem_PW (n := n) hp.le hK
  have h0 : Tendsto (fun N ↦ ‖fc K (c N) (latticePt k) - g (latticePt k)‖ₑ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N ↦ (C₁ : ℝ≥0∞) * eLpNorm (fc K (c N) - ⇑H) p volume)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul hlim (Or.inr (ENNReal.coe_ne_top (r := C₁)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun _ ↦ zero_le) fun N ↦ ?_
    refine (hC₁ _ (PW_sub hp.le (hF N) hg) (latticePt k)).trans_eq ?_
    rw [eLpNorm_congr_ae (EventuallyEq.rfl.sub hgH)]
  have h2 : Tendsto (fun N ↦ ‖fc K (c N) (latticePt k) - g (latticePt k)‖ₑ) atTop
      (𝓝 ‖a k - g (latticePt k)‖ₑ) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hs k] with N hN
    rw [fc_latticePt hK hf, hc, indicator_of_mem (Finset.mem_coe.2 hN)]
  have h3 := tendsto_nhds_unique h2 h0
  rw [eNorm_eq_zero, sub_eq_zero] at h3
  exact h3.symm

/-- **Theorem 3.1, (b) ⇒ (a)** for `p ≥ 2`: if `ℤⁿ` is sampling for `E_K^p` and `K` is a
fundamental domain, then `χ_K` is an `L^p` multiplier. No regularity of `K` is needed. -/
theorem IsSampling.isMultiplier (hp : 2 ≤ p) (hK : IsCompact K)
    (hf : IsFundDomain K) (h : IsSampling p K (lattice n)) : IsMultiplier p (chi K) := by
  have hp1 : 1 ≤ p := one_le_two.trans hp
  obtain ⟨C, hC⟩ := h
  refine (multiplier_iff hp1 hK).2 ⟨C, fun c ↦ ?_⟩
  have h1 := hC (fc K c) (PW_mono_exponent one_le_two hp hK (fc_mem_PW_two hK c))
  have h2 : (fun k ↦ fc K c (latticePt k)) = c := funext (fc_latticePt hK hf c)
  rwa [sampleNorm_lattice, h2] at h1

/-- **Theorem 3.1, (c) ⇒ (a)** for `p ≤ 2`: if `ℤⁿ` is interpolating for `E_K^p` and `K` is a
fundamental domain, then `χ_K` is an `L^p` multiplier. No regularity of `K` is needed. -/
theorem IsInterpolating.isMultiplier (hp : 1 < p) (hp' : p ≤ 2) (hK : IsCompact K)
    (hf : IsFundDomain K) (h : IsInterpolating p K (lattice n)) : IsMultiplier p (chi K) := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨C, hC⟩ := exists_lift hp.le hK h
  refine (multiplier_iff hp.le hK).2 ⟨C, fun c ↦ ?_⟩
  obtain ⟨f, hfp, hfc, hfn⟩ := hC c (memLp_finsupp p c)
  have hsub : f - fc K c ∈ PW 2 K :=
    PW_sub one_le_two (PW_mono_exponent hp.le hp' hK hfp) (fc_mem_PW_two hK c)
  have h0 : eLpNorm (f - fc K c) 2 volume = 0 := by
    have h1 : (fun k ↦ (f - fc K c) (latticePt k)) = 0 := by
      funext k
      rw [Pi.sub_apply, hfc, fc_latticePt hK hf, sub_self, Pi.zero_apply]
    rw [← sampleNorm_two_eq hK hf hsub, sampleNorm_lattice, h1, eLpNorm_zero]
  have h2 : f - fc K c = 0 :=
    (hsub.1.ae_eq_iff_eq volume continuous_zero).1
      ((eLpNorm_eq_zero_iff two_ne_zero).1 h0)
  change eLpNorm (fc K c) p volume ≤ _
  rwa [← sub_eq_zero.1 h2]

/-- **Theorem 3.1, (a) ⇔ (d)**: `χ_K` is an `L^p` multiplier if and only if the restriction to
`ℤⁿ` is an isomorphism from `E_K^p` onto `ℓ^p`. -/
theorem isMultiplier_iff_isRestrictionIso (hp : 1 < p) (hp' : p ≠ ∞) (hK : IsCompact K)
    (hr : IsLocalEpigraph K) (hf : IsFundDomain K) :
    IsMultiplier p (chi K) ↔ IsRestrictionIso p K (lattice n) := by
  refine ⟨fun h ↦ ⟨exists_sampleNorm_le hp.le hK isSeparatedFor_lattice,
    h.isSampling hp hp' hK hr hf, h.isInterpolating hp hp' hK hf⟩, fun h ↦ ?_⟩
  rcases le_total 2 p with h2 | h2
  · exact h.2.1.isMultiplier h2 hK hf
  · exact h.2.2.isMultiplier hp h2 hK hf

end StableSampling
