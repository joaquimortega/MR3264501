/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.Basic
public import AnalysisToolkit.Sequences.Carleson
public import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# The Plancherel–Pólya inequality (Lemma 2.1)
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

variable {n : ℕ} {p : ℝ≥0∞} {K Λ : Set (E n)}

/-- The lattice point of `0` is the origin. -/
@[simp]
theorem latticePt_zero : latticePt (0 : Fin n → ℤ) = 0 := by
  ext i
  simp [latticePt]

/-- `latticePt` is additive. -/
@[simp]
theorem latticePt_add (k l : Fin n → ℤ) : latticePt (k + l) = latticePt k + latticePt l := by
  ext i
  simp [latticePt]

/-- `latticePt` commutes with subtraction. -/
@[simp]
theorem latticePt_sub (k l : Fin n → ℤ) : latticePt (k - l) = latticePt k - latticePt l := by
  ext i
  simp [latticePt]

/-- `latticePt` commutes with negation. -/
@[simp]
theorem latticePt_neg (k : Fin n → ℤ) : latticePt (-k) = -latticePt k := by
  ext i
  simp [latticePt]

/-- Distinct integer vectors give distinct points of `ℝⁿ`. -/
theorem latticePt_injective : Function.Injective (latticePt (n := n)) := by
  intro k l h
  funext i
  have := congrArg (fun x : E n ↦ x i) h
  simpa [latticePt] using this

/-- The coordinates of the lattice point `k` are the integers `k i`. -/
theorem latticePt_apply (k : Fin n → ℤ) (i : Fin n) : latticePt k i = k i := rfl

/-- A ball contains only finitely many lattice points. -/
theorem finite_setOf_norm_latticePt_le (M : ℝ) :
    {k : Fin n → ℤ | ‖latticePt k‖ ≤ M}.Finite := by
  refine (Set.Finite.pi fun _ : Fin n ↦ Set.finite_Icc (-⌈M⌉) ⌈M⌉).subset fun k hk i _ ↦ ?_
  have h : |(k i : ℝ)| ≤ M := by
    have := PiLp.norm_apply_le (latticePt k) i
    rw [latticePt_apply, Real.norm_eq_abs] at this
    exact this.trans hk
  have h' : |k i| ≤ ⌈M⌉ := by exact_mod_cast h.trans (Int.le_ceil M)
  exact abs_le.1 h'

/-- A nonzero lattice point has norm at least `1`. -/
theorem one_le_norm_latticePt {k : Fin n → ℤ} (hk : k ≠ 0) : 1 ≤ ‖latticePt k‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
  refine le_trans ?_ (PiLp.norm_apply_le (latticePt k) i)
  rw [latticePt_apply, Real.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hi

/-- The parametrization of the lattice by `ℤⁿ`. -/
private def latticeEquivPt (n : ℕ) : (Fin n → ℤ) ≃ lattice n :=
  Equiv.ofInjective latticePt latticePt_injective

/-- The parametrization of the lattice preserves the counting measures. -/
private theorem measurePreserving_latticeEquivPt (n : ℕ) :
    MeasurePreserving (latticeEquivPt n) Measure.count Measure.count := by
  have : Countable (lattice n) := (countable_range _).to_subtype
  have hm : Measurable (latticeEquivPt n) := Measurable.of_discrete
  refine ⟨hm, Measure.ext_of_singleton fun x ↦ ?_⟩
  have h : latticeEquivPt n ⁻¹' {x} = {(latticeEquivPt n).symm x} := by
    ext k
    simp [Equiv.eq_symm_apply]
  rw [Measure.map_apply hm (measurableSet_singleton x), h, Measure.count_singleton,
    Measure.count_singleton]

/-- The samples on the lattice, as a function on `ℤⁿ`. -/
theorem sampleNorm_lattice (p : ℝ≥0∞) (f : E n → ℂ) :
    sampleNorm p (lattice n) f = eLpNorm (fun k : Fin n → ℤ ↦ f (latticePt k)) p Measure.count := by
  have : Countable (lattice n) := (countable_range _).to_subtype
  exact (eLpNorm_comp_equiv_count (latticeEquivPt n) fun x : lattice n ↦ f x).symm

/-- Interpolation on the lattice, with data on `ℤⁿ`. -/
theorem isInterpolating_lattice_iff : IsInterpolating p K (lattice n) ↔
    ∀ a : (Fin n → ℤ) → ℂ, MemLp a p Measure.count →
      ∃ f ∈ PW p K, ∀ k, f (latticePt k) = a k := by
  have : Countable (lattice n) := (countable_range _).to_subtype
  have hval (k : Fin n → ℤ) : ((latticeEquivPt n k : lattice n) : E n) = latticePt k := rfl
  constructor
  · intro h a ha
    let e : (Fin n → ℤ) ≃ᵐ lattice n :=
      ⟨latticeEquivPt n, Measurable.of_discrete, Measurable.of_discrete⟩
    have hmem : MemLp (a ∘ (latticeEquivPt n).symm) p Measure.count :=
      ha.comp_measurePreserving
        ((measurePreserving_latticeEquivPt n : MeasurePreserving e _ _).symm e)
    obtain ⟨f, hf, hfa⟩ := h _ hmem
    refine ⟨f, hf, fun k ↦ ?_⟩
    rw [← hval, hfa]
    simp
  · intro h a ha
    have hmem : MemLp (a ∘ latticeEquivPt n) p Measure.count :=
      ha.comp_measurePreserving (measurePreserving_latticeEquivPt n)
    obtain ⟨f, hf, hfa⟩ := h _ hmem
    refine ⟨f, hf, fun x ↦ ?_⟩
    have := hfa ((latticeEquivPt n).symm x)
    rwa [← hval, Function.comp_apply, Equiv.apply_symm_apply] at this

/-- The lattice `ℤⁿ` is separated. -/
theorem isSeparatedFor_lattice : IsSeparatedFor dist (lattice n) := by
  refine ⟨1, one_pos, ?_⟩
  rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ h
  rw [dist_eq_norm, ← latticePt_sub]
  exact one_le_norm_latticePt (sub_ne_zero.2 fun hkl ↦ h (hkl ▸ rfl))

/-- A continuous and rapidly decreasing function is summable on a separated set, uniformly with
respect to translations. -/
theorem exists_tsum_schwartz_le (hΛ : IsSeparatedFor dist Λ) (θ : 𝓢(E n, ℂ)) :
    ∃ C : ℝ≥0, ∀ x, ∑' l : Λ, ‖θ ((l : E n) - x)‖ₑ ≤ C := by
  set M : ℝ := 2 ^ (n + 1) *
    (Finset.Iic (n + 1, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) θ with hM
  have hM0 : 0 ≤ M := mul_nonneg (by positivity) (apply_nonneg _ _)
  have hdec (z : E n) : ‖θ z‖ ≤ M * (1 + ‖z‖) ^ (-((n : ℝ) + 1)) := by
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n + 1, 0))
      (k := n + 1) (n := 0) le_rfl le_rfl θ z
    rw [norm_iteratedFDeriv_zero, ← hM] at h
    have hz : (0 : ℝ) < 1 + ‖z‖ := by positivity
    have hcast : (1 + ‖z‖) ^ ((n : ℝ) + 1) = (1 + ‖z‖) ^ (n + 1) := by
      exact_mod_cast Real.rpow_natCast (1 + ‖z‖) (n + 1)
    rw [Real.rpow_neg hz.le, ← div_eq_mul_inv, hcast, le_div_iff₀ (by positivity), mul_comm]
    exact h
  obtain ⟨C, hC⟩ := hΛ.exists_tsum_one_add_dist_rpow_le (s := (n : ℝ) + 1) (by simp)
  refine ⟨M.toNNReal * C, fun x ↦ ?_⟩
  have hle (l : Λ) : ‖θ ((l : E n) - x)‖ₑ ≤
      ENNReal.ofReal M * ENNReal.ofReal ((1 + dist x (l : E n)) ^ (-((n : ℝ) + 1))) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_mul hM0, dist_comm, dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (hdec _)
  refine (tsum_le_tsum hle).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.coe_mul]
  exact mul_le_mul' le_rfl (hC x)

/-- Hölder's inequality for the measure with density `w`:
`(∫ g w)^q ≤ (∫ w)^(q - 1) ∫ g^q w` for `q ≥ 1`. -/
theorem rpow_lintegral_mul_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {g w : α → ℝ≥0∞}
    (hg : AEMeasurable g μ) (hw : AEMeasurable w μ) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ a, g a * w a ∂μ) ^ q ≤ (∫⁻ a, w a ∂μ) ^ (q - 1) * ∫⁻ a, g a ^ q * w a ∂μ := by
  rcases hq.eq_or_lt with rfl | hq1
  · simp
  have hq0 : 0 < q := by positivity
  have hpq : q.HolderConjugate q.conjExponent := Real.HolderConjugate.conjExponent hq1
  have h1 : q⁻¹ + q.conjExponent⁻¹ = 1 := hpq.inv_add_inv_eq_one
  have hsplit (a : α) : g a * w a = (g a * w a ^ q⁻¹) * w a ^ q.conjExponent⁻¹ := by
    rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (inv_nonneg.2 hq0.le)
      (inv_nonneg.2 hpq.symm.nonneg), h1, ENNReal.rpow_one]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (f := fun a ↦ g a * w a ^ q⁻¹)
    (g := fun a ↦ w a ^ q.conjExponent⁻¹) (hg.mul (hw.pow_const _)) (hw.pow_const _)
  simp only [Pi.mul_apply, ← hsplit] at h
  have h2 (a : α) : (g a * w a ^ q⁻¹) ^ q = g a ^ q * w a := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.rpow_inv_rpow hq0.ne']
  have h3 (a : α) : (w a ^ q.conjExponent⁻¹) ^ q.conjExponent = w a :=
    ENNReal.rpow_inv_rpow hpq.symm.pos.ne' _
  simp only [h2, h3] at h
  refine (ENNReal.rpow_le_rpow h hq0.le).trans_eq ?_
  have h4 : 1 / q.conjExponent * q = q - 1 := by
    rw [one_div, show q.conjExponent⁻¹ = 1 - q⁻¹ by linarith]
    field_simp
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq0.ne', ENNReal.rpow_one, h4, mul_comm]

/-- **Lemma 2.1 (Plancherel–Pólya)**: the restriction to a separated set is bounded from `E_K^p` to
`ℓ^p`, `1 ≤ p ≤ ∞`. -/
theorem exists_sampleNorm_le (hp : 1 ≤ p) (hK : IsCompact K) (hΛ : IsSeparatedFor dist Λ) :
    ∃ C : ℝ≥0, ∀ f ∈ PW p K, sampleNorm p Λ f ≤ C * eLpNorm f p volume := by
  have : Countable Λ := hΛ.countable.to_subtype
  have haes (f : E n → ℂ) :
      AEStronglyMeasurable (fun x : Λ ↦ f x) (Measure.count : Measure Λ) :=
    Measurable.of_discrete.aestronglyMeasurable
  rcases eq_or_ne p ∞ with rfl | hptop
  · refine ⟨1, fun f hf ↦ ?_⟩
    have hb (x : E n) : ‖f x‖ₑ ≤ eLpNorm f ∞ volume := by
      rw [eLpNorm_exponent_top hf.1.aestronglyMeasurable]
      have hd : Dense {y | ‖f y‖ₑ ≤ eLpNormEssSup f volume} :=
        Measure.dense_of_ae ae_le_eLpNormEssSup
      exact (isClosed_le hf.1.eNorm continuous_const).closure_subset (hd x)
    rw [sampleNorm, eLpNorm_exponent_top (haes f), ENNReal.coe_one, one_mul]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun x : Λ ↦ hb x)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  set q := p.toReal with hqdef
  have hq : 1 ≤ q := by simpa using ENNReal.toReal_mono hptop hp
  have hq0 : 0 < q := by positivity
  obtain ⟨θ, -, -, hθ⟩ := exists_reproducing hK isOpen_univ (subset_univ K)
  obtain ⟨C, hC⟩ := exists_tsum_schwartz_le hΛ θ
  set B : ℝ≥0∞ := ∫⁻ y, ‖θ y‖ₑ
  have hBtop : B ≠ ∞ := θ.integrable.hasFiniteIntegral.ne
  set A : ℝ≥0∞ := (B ^ (q - 1) * C) ^ q⁻¹ with hA
  have hAtop : A ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hq0.le)
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) hBtop) ENNReal.coe_ne_top)
  refine ⟨A.toNNReal, fun f hf ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hAtop]
  have hfm : AEMeasurable (fun y ↦ ‖f y‖ₑ) volume := hf.1.eNorm.aemeasurable
  have hθm (x : E n) : Measurable fun y ↦ ‖θ (x - y)‖ₑ :=
    (θ.continuous.comp (continuous_const.sub continuous_id)).eNorm.measurable
  have hpt (x : E n) : ‖f x‖ₑ ^ q ≤ B ^ (q - 1) * ∫⁻ y, ‖f y‖ₑ ^ q * ‖θ (x - y)‖ₑ := by
    have h1 : ‖f x‖ₑ ≤ ∫⁻ y, ‖f y‖ₑ * ‖θ (x - y)‖ₑ := by
      rw [eq_integral_of_mem_PW hp hf θ hθ x]
      exact (eNorm_integral_le_lintegral_eNorm _).trans_eq (by simp only [eNorm_mul])
    have h2 : ∫⁻ y, ‖θ (x - y)‖ₑ = B :=
      lintegral_sub_left_eq_self (fun y ↦ ‖θ y‖ₑ) x
    rw [← h2]
    exact (ENNReal.rpow_le_rpow h1 hq0.le).trans
      (rpow_lintegral_mul_le volume hfm (hθm x).aemeasurable hq)
  have hsum : ∑' l : Λ, ‖f l‖ₑ ^ q ≤ (B ^ (q - 1) * C) * ∫⁻ y, ‖f y‖ₑ ^ q := by
    refine (tsum_le_tsum (fun l : Λ ↦ hpt l)).trans ?_
    rw [ENNReal.tsum_mul_left, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    have hm (l : Λ) : AEMeasurable (fun y ↦ ‖f y‖ₑ ^ q * ‖θ ((l : E n) - y)‖ₑ) volume :=
      (hfm.pow_const _).mul (hθm _).aemeasurable
    rw [← lintegral_tsum hm, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono fun y ↦ ?_
    rw [ENNReal.tsum_mul_left, mul_comm (C : ℝ≥0∞)]
    exact mul_le_mul' le_rfl (hC y)
  rw [sampleNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop (haes f),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf.1.aestronglyMeasurable,
    lintegral_count, ← hqdef, hA, one_div,
    ← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hq0.le)]
  exact ENNReal.rpow_le_rpow hsum (inv_nonneg.2 hq0.le)

end StableSampling
