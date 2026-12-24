/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.PlancherelPolya
public import TauCeti.Analysis.Fourier.Poisson.Lattice
public import TauCeti.Algebra.Module.ZLattice.Summable
public import TauCeti.Analysis.Fourier.FourierCharDeriv

/-!
# The Poisson formula (Lemma 2.2)

The Poisson formula for Schwartz functions on `ℤⁿ`, its version for a compactly supported
distribution, and its version for the product of a function of `E_K^p` with the Fourier transform
of a test function.
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

variable {n : ℕ} {p : ℝ≥0∞} {K : Set (E n)}

/-- The lattice spanned by the standard basis, parametrized by `ℤⁿ`. -/
def latticeSpanEquiv (n : ℕ) :
    (Fin n → ℤ) ≃ Submodule.span ℤ (range (EuclideanSpace.basisFun (Fin n) ℝ)) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).latticeEquiv.toEquiv

/-- The element of the lattice with coordinates `k` is `latticePt k`. -/
theorem coe_latticeSpanEquiv (k : Fin n → ℤ) :
    (latticeSpanEquiv n k : E n) = latticePt k := by
  change ((EuclideanSpace.basisFun (Fin n) ℝ).latticeEquiv k : E n) = latticePt k
  rw [OrthonormalBasis.coe_latticeEquiv]
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (latticePt k)]
  simp [latticePt]

/-- The Poisson formula for Schwartz functions and the lattice `ℤⁿ`. -/
theorem tsum_latticePt_eq (h : 𝓢(E n, ℂ)) (v : E n) :
    ∑' k : Fin n → ℤ, h (v + latticePt k) =
      ∑' k : Fin n → ℤ, 𝓕 (h : E n → ℂ) (latticePt k) * Real.fourierChar ⟪v, latticePt k⟫ := by
  set o := EuclideanSpace.basisFun (Fin n) ℝ
  have h1 := (latticeSpanEquiv n).tsum_eq fun l : Submodule.span ℤ (range o) ↦ h (v + l)
  have h2 := (latticeSpanEquiv n).tsum_eq fun m : Submodule.span ℤ (range o) ↦
    𝓕 (h : E n → ℂ) m * Complex.exp (2 * Real.pi * Complex.I * ⟪v, (m : E n)⟫)
  simp only [coe_latticeSpanEquiv] at h1 h2
  rw [h1, SchwartzMap.tsum_eq_tsum_fourier_span_orthonormalBasis h o v, ← h2]
  refine tsum_congr fun k ↦ ?_
  rw [Real.fourierChar_apply]
  congr 2
  push_cast
  ring

/-- The Poisson formula for `F`, read as a Fourier series: the series with coefficients
`𝓕⁻F(k)` is the periodization of `F`. -/
theorem tsum_fourierInv_latticePt_mul_fourierChar (F : 𝓢(E n, ℂ)) (ξ : E n) :
    ∑' k : Fin n → ℤ, 𝓕⁻ (F : E n → ℂ) (latticePt k) * Real.fourierChar (-⟪latticePt k, ξ⟫) =
      ∑' k : Fin n → ℤ, F (ξ + latticePt k) := by
  rw [tsum_latticePt_eq F ξ, ← (Equiv.neg (Fin n → ℤ)).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [Equiv.neg_apply, latticePt_neg, Real.fourierInv_eq_fourier_neg, neg_neg, inner_neg_left,
    neg_neg, real_inner_comm]

/-- The values of a Schwartz function on a translate of `ℤⁿ` are absolutely summable. -/
theorem summable_norm_latticePt (h : 𝓢(E n, ℂ)) (v : E n) :
    Summable fun k : Fin n → ℤ ↦ ‖h (v + latticePt k)‖ := by
  refine (SchwartzMap.summable_norm_apply_sum_intCast_smul
    (SchwartzMap.compSubConstCLM ℂ (-v) h) (EuclideanSpace.basisFun (Fin n) ℝ)).congr fun k ↦ ?_
  rw [← OrthonormalBasis.coe_latticeEquiv,
    show ((EuclideanSpace.basisFun (Fin n) ℝ).latticeEquiv k : E n) = latticePt k from
      coe_latticeSpanEquiv k, SchwartzMap.compSubConstCLM_apply]
  simp [add_comm]

/-- `∑_k (1 + |k|)^{-(n+1)}` converges over `ℤⁿ`. -/
private theorem summable_one_add_norm_latticePt_inv :
    Summable fun k : Fin n → ℤ ↦ ((1 + ‖latticePt k‖) ^ (n + 1))⁻¹ := by
  set o := EuclideanSpace.basisFun (Fin n) ℝ
  have h := ZLattice.summable_one_add_norm_pow_inv (Submodule.span ℤ (range o.toBasis))
    (r := n + 1) (by rw [ZLattice.rank ℝ]; simp)
  have e : Submodule.span ℤ (range o.toBasis) = Submodule.span ℤ (range o) := by
    rw [o.coe_toBasis]
  refine (((latticeSpanEquiv n).trans (LinearEquiv.ofEq _ _ e.symm).toEquiv).summable_iff.2
    h).congr fun k ↦ ?_
  change ((1 + ‖(latticeSpanEquiv n k : E n)‖) ^ (n + 1))⁻¹ = _
  rw [coe_latticeSpanEquiv]

/-- A series of Schwartz functions whose seminorms are summable converges in the Schwartz space,
and its sum is the pointwise sum. -/
private theorem exists_hasSum_of_summable_seminorm {ι : Type*} (g : ι → 𝓢(E n, ℂ))
    (hg : ∀ N M : ℕ, ∃ u : ι → ℝ, Summable u ∧ ∀ i, SchwartzMap.seminorm ℂ N M (g i) ≤ u i) :
    ∃ G : 𝓢(E n, ℂ), HasSum g G ∧ ∀ x, G x = ∑' i, g i x := by
  choose u hu hgu using hg
  have hbound (N M : ℕ) (x : E n) (i : ι) :
      ‖x‖ ^ N * ‖iteratedFDeriv ℝ M (g i) x‖ ≤ u N M i :=
    (SchwartzMap.le_seminorm ℂ N M (g i) x).trans (hgu N M i)
  have hb0 (M : ℕ) (x : E n) (i : ι) : ‖iteratedFDeriv ℝ M (g i) x‖ ≤ u 0 M i := by
    simpa using hbound 0 M x i
  have hsm : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (g i) := fun i ↦ (g i).smooth ⊤
  have hD (M : ℕ) (x : E n) : iteratedFDeriv ℝ M (fun y ↦ ∑' i, g i y) x =
      ∑' i, iteratedFDeriv ℝ M (g i) x :=
    iteratedFDeriv_tsum_apply (v := fun k i ↦ u 0 k i) hsm (fun k _ ↦ hu 0 k)
      (fun k i y _ ↦ hb0 k y i) (by exact_mod_cast le_top) x
  have hsD (M : ℕ) (x : E n) : Summable fun i ↦ iteratedFDeriv ℝ M (g i) x :=
    Summable.of_norm_bounded (hu 0 M) fun i ↦ hb0 M x i
  have htail (N M : ℕ) (x : E n) (t : Set ι) :
      ‖x‖ ^ N * ‖∑' i : t, iteratedFDeriv ℝ M (g i) x‖ ≤ ∑' i : t, u N M i := by
    have h1 : Summable fun i : t ↦ ‖iteratedFDeriv ℝ M (g i) x‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ hb0 M x i)
        ((hu 0 M).subtype (· ∈ t))
    calc ‖x‖ ^ N * ‖∑' i : t, iteratedFDeriv ℝ M (g i) x‖
        ≤ ‖x‖ ^ N * ∑' i : t, ‖iteratedFDeriv ℝ M (g i) x‖ := by
          gcongr
          exact norm_tsum_le_tsum_norm h1
      _ = ∑' i : t, ‖x‖ ^ N * ‖iteratedFDeriv ℝ M (g i) x‖ := tsum_mul_left.symm
      _ ≤ ∑' i : t, u N M i :=
          Summable.tsum_le_tsum (fun i ↦ hbound N M x i) (h1.mul_left _) ((hu N M).subtype (· ∈ t))
  let G : 𝓢(E n, ℂ) :=
    { toFun := fun y ↦ ∑' i, g i y
      smooth' := contDiff_tsum (v := fun k i ↦ u 0 k i) hsm (fun k _ ↦ hu 0 k)
        (fun k i y _ ↦ hb0 k y i)
      decay' := fun N M ↦ ⟨∑' i : (univ : Set ι), u N M i, fun x ↦ by
        rw [hD, ← tsum_univ fun i ↦ iteratedFDeriv ℝ M (g i) x]
        exact htail N M x univ⟩ }
  refine ⟨G, ?_, fun x ↦ rfl⟩
  rw [HasSum, SummationFilter.unconditional_filter,
    (schwartz_withSeminorms ℂ (E n) ℂ).tendsto_nhds]
  rintro ⟨N, M⟩ ε hε
  filter_upwards [(tendsto_order.1 (tendsto_tsum_compl_atTop_zero (u N M))).2 ε hε] with s hs
  refine lt_of_le_of_lt ?_ hs
  change SchwartzMap.seminorm ℂ N M (∑ i ∈ s, g i - G) ≤ _
  rw [map_sub_rev]
  have hu0 (i : ι) : 0 ≤ u N M i := (apply_nonneg _ _).trans (hgu N M i)
  refine SchwartzMap.seminorm_le_bound ℂ N M _ (tsum_nonneg fun i ↦ hu0 i) fun x ↦ ?_
  have hco : ⇑(G - ∑ i ∈ s, g i) = (fun y ↦ ∑' i, g i y) - fun y ↦ ∑ i ∈ s, g i y := by
    funext y
    simp only [Pi.sub_apply, sub_apply, sum_apply]
    rfl
  have hGsm : ContDiff ℝ M fun y ↦ ∑' i, g i y := G.smooth M
  have hssm : ContDiff ℝ M fun y ↦ ∑ i ∈ s, g i y :=
    ContDiff.sum fun i _ ↦ (g i).smooth M
  rw [hco, iteratedFDeriv_sub_apply hGsm.contDiffAt hssm.contDiffAt, hD,
    iteratedFDeriv_fun_sum_apply fun i _ ↦ ((g i).smooth M).contDiffAt,
    ← (hsD M x).sum_add_tsum_subtype_compl s, add_sub_cancel_left]
  exact htail N M x {i | i ∉ s}

/-- Seminorms of the product of a compactly supported Schwartz function with a smooth function,
in terms of bounds for the derivatives of the latter near the support. -/
private theorem seminorm_smulLeftCLM_le {χ : 𝓢(E n, ℂ)} {R : ℝ} (hR : 0 ≤ R)
    (hχR : tsupport χ ⊆ Metric.closedBall 0 R) {w : E n → ℂ} (hw : w.HasTemperateGrowth)
    (ψ : 𝓢(E n, ℂ)) (hψ : ⇑ψ = fun x ↦ χ x * w x) (N M : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (hwb : ∀ j ≤ M, ∀ x : E n, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ j w x‖ ≤ b) :
    SchwartzMap.seminorm ℂ N M ψ ≤ (R ^ N *
      ∑ i ∈ Finset.range (M + 1), (M.choose i : ℝ) * SchwartzMap.seminorm ℂ 0 i χ) * b := by
  have hC : 0 ≤ ∑ i ∈ Finset.range (M + 1), (M.choose i : ℝ) * SchwartzMap.seminorm ℂ 0 i χ :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)
  refine SchwartzMap.seminorm_le_bound ℂ N M ψ (mul_nonneg (mul_nonneg (pow_nonneg hR N) hC) hb)
    fun x ↦ ?_
  by_cases hx : ‖x‖ ≤ R
  · rw [mul_assoc]
    refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx N) ?_ (norm_nonneg _) (pow_nonneg hR N)
    rw [hψ, Finset.sum_mul]
    refine (norm_iteratedFDeriv_mul_le (χ.smooth M) (hw.1.of_le (by exact_mod_cast le_top))
      x le_rfl).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine mul_le_mul (mul_le_mul_of_nonneg_left
      (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ χ i x) (Nat.cast_nonneg _))
      (hwb _ (Nat.sub_le _ _) x hx) (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))
  · have hxψ : x ∉ tsupport ψ := fun h ↦ by
      rw [hψ] at h
      exact hx (by simpa using hχR (tsupport_mul_subset_left h))
    have h0 : iteratedFDeriv ℝ M ψ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hxψ (tsupport_iteratedFDeriv_subset M h)
    rw [h0, norm_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (pow_nonneg hR N) hC) hb

/-- The character `ξ ↦ e^{-2πi⟪v, ξ⟫}`. -/
private def character (v ξ : E n) : ℂ := Real.fourierChar (-⟪v, ξ⟫)

/-- The derivatives of order `j` of the character of frequency `v` are bounded by `(2π|v|)^j`. -/
private theorem norm_iteratedFDeriv_character_le (v x : E n) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (character v) x‖ ≤ (2 * Real.pi * ‖v‖) ^ j := by
  set g : ℝ → ℂ := fun t ↦ Complex.exp (t * Complex.I) with hg
  set L : E n →L[ℝ] ℝ := (-(2 * Real.pi)) • innerSL ℝ v with hL
  have hchar : character v = g ∘ L := by
    funext ξ
    simp only [character, Real.fourierChar_apply, hg, hL, Function.comp_apply,
      smul_apply, innerSL_apply_apply, smul_eq_mul]
    congr 2
    push_cast
    ring
  have hgsm : ContDiff ℝ (⊤ : ℕ∞) g :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have hgd (m : ℕ) : iteratedDeriv m g = fun t ↦ Complex.I ^ m * g t := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [iteratedDeriv_succ, ih]
      funext t
      have h1 : HasDerivAt g (g t * Complex.I) t := by
        simpa [hg] using ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp
      rw [(h1.const_mul _).deriv, pow_succ]
      ring
  have hLn : ‖L‖ = 2 * Real.pi * ‖v‖ := by
    rw [hL, norm_smul, innerSL_apply_norm, norm_neg, Real.norm_of_nonneg Real.two_pi_pos.le]
  rw [hchar, L.iteratedFDeriv_comp_right hgsm x (by exact_mod_cast le_top), ← hLn]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hgd]
  simp [hg, Complex.norm_exp_ofReal_mul_I]

/-- The character of frequency `v` has temperate growth. -/
private theorem hasTemperateGrowth_character (v : E n) : (character v).HasTemperateGrowth := by
  have h : character v = fun ξ ↦ (Real.fourierChar ⟪ξ, -v⟫ : ℂ) := by
    funext ξ
    rw [character, inner_neg_right, real_inner_comm]
  rw [h]
  exact Real.hasTemperateGrowth_fourierChar_inner (-v)

/-- The cut-off translates of a Schwartz function are summable in the Schwartz space. -/
private theorem exists_hasSum_cutoff_translates {χ : 𝓢(E n, ℂ)} {R : ℝ} (hR : 0 ≤ R)
    (hχR : tsupport χ ⊆ Metric.closedBall 0 R) (φ : 𝓢(E n, ℂ))
    (τ : (Fin n → ℤ) → 𝓢(E n, ℂ)) (hτ : ∀ k ξ, τ k ξ = φ (ξ + latticePt k)) :
    ∃ G : 𝓢(E n, ℂ), HasSum (fun k ↦ SchwartzMap.smulLeftCLM ℂ χ (τ k)) G ∧
      ∀ ξ, G ξ = ∑' k, χ ξ * φ (ξ + latticePt k) := by
  have happ (k : Fin n → ℤ) : ⇑(SchwartzMap.smulLeftCLM ℂ χ (τ k)) = fun ξ ↦ χ ξ * τ k ξ :=
    SchwartzMap.smulLeftCLM_apply χ.hasTemperateGrowth (τ k)
  have hsem (N M : ℕ) : ∃ u : (Fin n → ℤ) → ℝ, Summable u ∧
      ∀ k, SchwartzMap.seminorm ℂ N M (SchwartzMap.smulLeftCLM ℂ χ (τ k)) ≤ u k := by
    set C : ℝ := R ^ N *
      ∑ i ∈ Finset.range (M + 1), (M.choose i : ℝ) * SchwartzMap.seminorm ℂ 0 i χ with hC
    set D : ℝ := 2 ^ (n + 1) *
      (Finset.Iic (n + 1, M)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) φ with hD
    have : 0 ≤ D := mul_nonneg (by positivity) (apply_nonneg _ _)
    refine ⟨fun k ↦ C * (D * (1 + R) ^ (n + 1)) * ((1 + ‖latticePt k‖) ^ (n + 1))⁻¹,
      summable_one_add_norm_latticePt_inv.mul_left _, fun k ↦ ?_⟩
    have hτk : ⇑(τ k) = fun ξ ↦ φ (ξ + latticePt k) := funext (hτ k)
    have hbk : ∀ j ≤ M, ∀ x : E n, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ j (τ k) x‖ ≤
        D * (1 + R) ^ (n + 1) * ((1 + ‖latticePt k‖) ^ (n + 1))⁻¹ := by
      intro j hj x hx
      rw [hτk, iteratedFDeriv_comp_add_right]
      have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (n + 1, M))
        (k := n + 1) (n := j) le_rfl hj φ (x + latticePt k)
      rw [← hD] at h
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have hP : 1 + ‖latticePt k‖ ≤ (1 + R) * (1 + ‖x + latticePt k‖) := by
        have := norm_sub_le (x + latticePt k) x
        rw [add_sub_cancel_left] at this
        nlinarith [norm_nonneg x, norm_nonneg (x + latticePt k)]
      calc ‖iteratedFDeriv ℝ j φ (x + latticePt k)‖ * (1 + ‖latticePt k‖) ^ (n + 1)
          ≤ ‖iteratedFDeriv ℝ j φ (x + latticePt k)‖ *
              ((1 + R) * (1 + ‖x + latticePt k‖)) ^ (n + 1) := by gcongr
        _ = ((1 + ‖x + latticePt k‖) ^ (n + 1) *
              ‖iteratedFDeriv ℝ j φ (x + latticePt k)‖) * (1 + R) ^ (n + 1) := by
            rw [mul_pow]
            ring
        _ ≤ D * (1 + R) ^ (n + 1) := by gcongr
    refine (seminorm_smulLeftCLM_le hR hχR (τ k).hasTemperateGrowth _ (happ k) N M
      (by positivity) hbk).trans_eq ?_
    rw [← hC]
    ring
  obtain ⟨G, hG, hGx⟩ := exists_hasSum_of_summable_seminorm _ hsem
  refine ⟨G, hG, fun ξ ↦ ?_⟩
  rw [hGx]
  exact tsum_congr fun k ↦ by simp only [happ, hτ]

/-- The cut-off characters, weighted by the values of the Fourier transform of a Schwartz
function, are summable in the Schwartz space. -/
private theorem exists_hasSum_cutoff_characters {χ : 𝓢(E n, ℂ)} {R : ℝ} (hR : 0 ≤ R)
    (hχR : tsupport χ ⊆ Metric.closedBall 0 R) (φ : 𝓢(E n, ℂ)) :
    ∃ G : 𝓢(E n, ℂ), HasSum (fun k : Fin n → ℤ ↦ 𝓕 (φ : E n → ℂ) (-latticePt k) •
        SchwartzMap.smulLeftCLM ℂ (character (latticePt k)) χ) G ∧
      ∀ ξ, G ξ = ∑' k : Fin n → ℤ,
        𝓕 (φ : E n → ℂ) (-latticePt k) * (χ ξ * character (latticePt k) ξ) := by
  have happ (k : Fin n → ℤ) : ⇑(SchwartzMap.smulLeftCLM ℂ (character (latticePt k)) χ) =
      fun ξ ↦ χ ξ * character (latticePt k) ξ := by
    funext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_character _), smul_eq_mul,
      mul_comm]
  have hsem (N M : ℕ) : ∃ u : (Fin n → ℤ) → ℝ, Summable u ∧
      ∀ k : Fin n → ℤ, SchwartzMap.seminorm ℂ N M (𝓕 (φ : E n → ℂ) (-latticePt k) •
        SchwartzMap.smulLeftCLM ℂ (character (latticePt k)) χ) ≤ u k := by
    set C : ℝ := R ^ N *
      ∑ i ∈ Finset.range (M + 1), (M.choose i : ℝ) * SchwartzMap.seminorm ℂ 0 i χ with hC
    have : 0 ≤ C := mul_nonneg (pow_nonneg hR N)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))
    set D : ℝ := 2 ^ (n + 1 + M) *
      (Finset.Iic (n + 1 + M, 0)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) (𝓕 φ) with hD
    refine ⟨fun k ↦ D * (C * 7 ^ M) * ((1 + ‖latticePt k‖) ^ (n + 1))⁻¹,
      summable_one_add_norm_latticePt_inv.mul_left _, fun k ↦ ?_⟩
    have hdec : ‖𝓕 (φ : E n → ℂ) (-latticePt k)‖ ≤
        D * ((1 + ‖latticePt k‖) ^ (n + 1 + M))⁻¹ := by
      have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (n + 1 + M, 0))
        (k := n + 1 + M) (n := 0) le_rfl le_rfl (𝓕 φ) (-latticePt k)
      rw [← hD, norm_iteratedFDeriv_zero, norm_neg, SchwartzMap.fourier_coe] at h
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      exact h
    have h7 : 1 + 2 * Real.pi * ‖latticePt k‖ ≤ 7 * (1 + ‖latticePt k‖) := by
      nlinarith [Real.pi_le_four, Real.pi_pos, Real.pi_lt_d2, norm_nonneg (latticePt k)]
    have hbk : ∀ j ≤ M, ∀ x : E n, ‖x‖ ≤ R →
        ‖iteratedFDeriv ℝ j (character (latticePt k)) x‖ ≤
          7 ^ M * (1 + ‖latticePt k‖) ^ M := by
      intro j hj x _
      have h1 : (1 : ℝ) ≤ 7 * (1 + ‖latticePt k‖) := by
        linarith [norm_nonneg (latticePt k)]
      refine (norm_iteratedFDeriv_character_le _ x j).trans ?_
      rw [← mul_pow]
      refine (pow_le_pow_left₀ (by positivity) ?_ j).trans (pow_le_pow_right₀ h1 hj)
      linarith
    have h := seminorm_smulLeftCLM_le hR hχR (hasTemperateGrowth_character (latticePt k)) _
      (happ k) N M (by positivity) hbk
    rw [← hC] at h
    rw [map_smul_eq_mul]
    refine (mul_le_mul hdec h (apply_nonneg _ _) ((norm_nonneg _).trans hdec)).trans_eq ?_
    have : (1 + ‖latticePt k‖) ≠ 0 := by positivity
    rw [pow_add _ (n + 1) M]
    field_simp
  obtain ⟨G, hG, hGx⟩ := exists_hasSum_of_summable_seminorm _ hsem
  refine ⟨G, hG, fun ξ ↦ ?_⟩
  rw [hGx]
  refine tsum_congr fun k ↦ ?_
  rw [smul_apply, happ, smul_eq_mul]

/-- A distribution supported by `K` does not distinguish test functions that agree near `K`. -/
private theorem apply_eq_of_eventuallyEq (T : 𝓢(E n, ℂ) →L[ℂ] ℂ)
    (hT : ∀ φ : 𝓢(E n, ℂ), Disjoint (tsupport φ) K → T φ = 0) {a b : 𝓢(E n, ℂ)}
    (h : ∀ᶠ ξ in 𝓝ˢ K, a ξ = b ξ) : T a = T b := by
  rw [← sub_eq_zero, ← map_sub]
  refine hT _ (Set.disjoint_right.2 fun x hx ↦ ?_)
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [h.filter_mono (nhds_le_nhdsSet hx)] with y hy
  simp [hy]

/-- **Lemma 2.2 (Poisson formula)**. Let `T` be a distribution with compact support, `χ` a test
function equal to one near the support; the function `𝓕 T` is `x ↦ T (χ e^{-2πi⟪x, ·⟫})`. The
periodic distribution `∑_k T(· - k)` has the Fourier coefficients `c(k) = 𝓕 T (k)`. Both series
converge. -/
theorem poisson_distribution (T : 𝓢(E n, ℂ) →L[ℂ] ℂ) (hK : IsCompact K)
    (hT : ∀ φ : 𝓢(E n, ℂ), Disjoint (tsupport φ) K → T φ = 0)
    (e : (Fin n → ℤ) → 𝓢(E n, ℂ))
    (he : ∀ k, ∀ᶠ ξ in 𝓝ˢ K, e k ξ = Real.fourierChar (-⟪latticePt k, ξ⟫)) (φ : 𝓢(E n, ℂ))
    (τ : (Fin n → ℤ) → 𝓢(E n, ℂ)) (hτ : ∀ k ξ, τ k ξ = φ (ξ + latticePt k)) :
    Summable (fun k ↦ T (τ k)) ∧
      Summable (fun k ↦ T (e k) * ∫ ξ, Real.fourierChar ⟪latticePt k, ξ⟫ * φ ξ) ∧
      ∑' k, T (τ k) = ∑' k, T (e k) * ∫ ξ, Real.fourierChar ⟪latticePt k, ξ⟫ * φ ξ := by
  obtain ⟨χ, hχc, -, hχ1⟩ := hK.exists_schwartzMap_cutoff isOpen_univ (subset_univ K)
  obtain ⟨R₀, hR₀⟩ := hχc.isCompact.isBounded.subset_closedBall 0
  set R := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  have hχR : tsupport χ ⊆ Metric.closedBall 0 R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨G₁, hG₁, hx₁⟩ := exists_hasSum_cutoff_translates hR hχR φ τ hτ
  obtain ⟨G₂, hG₂, hx₂⟩ := exists_hasSum_cutoff_characters hR hχR φ
  have hG : G₁ = G₂ := by
    ext ξ
    have hP : ∑' k, φ (ξ + latticePt k) =
        ∑' k : Fin n → ℤ, 𝓕 (φ : E n → ℂ) (-latticePt k) * character (latticePt k) ξ := by
      rw [tsum_latticePt_eq φ ξ, ← (Equiv.neg (Fin n → ℤ)).tsum_eq]
      refine tsum_congr fun k ↦ ?_
      rw [Equiv.neg_apply, latticePt_neg, inner_neg_right, real_inner_comm, character]
    rw [hx₁, hx₂, tsum_mul_left, hP, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by ring
  have h₁ (k : Fin n → ℤ) : T (SchwartzMap.smulLeftCLM ℂ χ (τ k)) = T (τ k) := by
    refine apply_eq_of_eventuallyEq T hT ?_
    filter_upwards [hχ1] with ξ hξ
    rw [SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth, hξ, one_smul]
  have h₂ (k : Fin n → ℤ) :
      T (SchwartzMap.smulLeftCLM ℂ (character (latticePt k)) χ) = T (e k) := by
    refine apply_eq_of_eventuallyEq T hT ?_
    filter_upwards [hχ1, he k] with ξ hξ hξe
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_character _), hξ, hξe,
      smul_eq_mul, mul_one, character]
  have h₃ (k : Fin n → ℤ) :
      𝓕 (φ : E n → ℂ) (-latticePt k) = ∫ ξ, Real.fourierChar ⟪latticePt k, ξ⟫ * φ ξ := by
    rw [Real.fourier_eq]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    simp only [inner_neg_right, neg_neg, Circle.smul_def, smul_eq_mul, real_inner_comm ξ]
  have hA := hG₁.mapL T
  have hB := hG₂.mapL T
  simp only [h₁] at hA
  simp only [map_smul, h₂, smul_eq_mul, h₃] at hB
  have hB' : HasSum (fun k ↦ T (e k) * ∫ ξ, Real.fourierChar ⟪latticePt k, ξ⟫ * φ ξ) (T G₂) := by
    simp_rw [mul_comm (T (e _))]
    exact hB
  exact ⟨hA.summable, hB'.summable, by rw [hA.tsum_eq, hG, hB'.tsum_eq]⟩

/-- The Poisson formula for the product of a function of `E_K^p` and the Fourier transform of a test
function `φ`: the term `j` of the sum on the right is the pairing of `𝓕 f` and `φ(· - j)`. -/
theorem integral_mul_fourier_eq_tsum (hp : 1 ≤ p) (hK : IsCompact K) {f : E n → ℂ}
    (hf : f ∈ PW p K) (φ : 𝓢(E n, ℂ)) :
    ∑' k : Fin n → ℤ, f (latticePt k) * 𝓕 (φ : E n → ℂ) (latticePt k) =
      ∑' j : Fin n → ℤ, ∫ x, f x * (𝓕 (φ : E n → ℂ) x * Real.fourierChar (-⟪x, latticePt j⟫)) := by
  obtain ⟨g, hg⟩ := exists_schwartz_eq_mul hp hK hf (𝓕 φ)
  rw [SchwartzMap.fourier_coe] at hg
  have h := tsum_latticePt_eq g 0
  simp only [zero_add, inner_zero_left, AddChar.map_zero_eq_one, Circle.coe_one, mul_one,
    hg] at h
  rw [h]
  refine tsum_congr fun j ↦ ?_
  rw [Real.fourier_eq]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [Circle.smul_def, smul_eq_mul, hg]
  ring

end StableSampling
