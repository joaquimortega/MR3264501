/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.Basic
public import AnalysisToolkit.Sequences.Carleson

/-!
# The Plancherel–Pólya inequality (Lemma 2.1)

## Implementation notes

* The Hölder step of the proof is `rpow_lintegral_mul_le`; `Synthesis` uses it again, for the
  counting measure.
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

variable {n : ℕ} {p : ℝ≥0∞} {K Λ : Set (E n)}

@[simp]
theorem latticePt_zero : latticePt (0 : Fin n → ℤ) = 0 := by
  ext i
  simp [latticePt]

@[simp]
theorem latticePt_add (k l : Fin n → ℤ) : latticePt (k + l) = latticePt k + latticePt l := by
  ext i
  simp [latticePt]

@[simp]
theorem latticePt_sub (k l : Fin n → ℤ) : latticePt (k - l) = latticePt k - latticePt l := by
  ext i
  simp [latticePt]

@[simp]
theorem latticePt_neg (k : Fin n → ℤ) : latticePt (-k) = -latticePt k := by
  ext i
  simp [latticePt]

theorem latticePt_injective : Function.Injective (latticePt (n := n)) := by
  intro k l h
  funext i
  have := congrArg (fun x : E n ↦ x i) h
  simpa [latticePt] using this

/-- The parametrization of the lattice by `ℤⁿ`. -/
private def latticeEquivPt (n : ℕ) : (Fin n → ℤ) ≃ lattice n :=
  Equiv.ofInjective latticePt latticePt_injective

private theorem countable_lattice (n : ℕ) : Countable (lattice n) :=
  (latticeEquivPt n).symm.injective.countable

private theorem measurePreserving_latticeEquivPt (n : ℕ) :
    MeasurePreserving (latticeEquivPt n) Measure.count Measure.count := by
  have := countable_lattice n
  have hm : Measurable (latticeEquivPt n) := Measurable.of_discrete
  refine ⟨hm, Measure.ext_of_singleton fun x ↦ ?_⟩
  have h : latticeEquivPt n ⁻¹' {x} = {(latticeEquivPt n).symm x} := by
    ext k
    simp [Equiv.eq_symm_apply]
  rw [Measure.map_apply hm (measurableSet_singleton x), h, Measure.count_singleton,
    Measure.count_singleton]

private theorem eLpNorm_comp_latticeEquivPt (p : ℝ≥0∞) (a : lattice n → ℂ) :
    eLpNorm (a ∘ latticeEquivPt n) p Measure.count = eLpNorm a p Measure.count := by
  have := countable_lattice n
  exact eLpNorm_comp_measurePreserving Measurable.of_discrete.aestronglyMeasurable
    (measurePreserving_latticeEquivPt n)

/-- The samples on the lattice, as a function on `ℤⁿ`. -/
theorem sampleNorm_lattice (p : ℝ≥0∞) (f : E n → ℂ) :
    sampleNorm p (lattice n) f = eLpNorm (fun k : Fin n → ℤ ↦ f (latticePt k)) p Measure.count :=
  (eLpNorm_comp_latticeEquivPt p fun x : lattice n ↦ f x).symm

/-- Interpolation on the lattice, with data on `ℤⁿ`. -/
theorem isInterpolating_lattice_iff : IsInterpolating p K (lattice n) ↔
    ∀ a : (Fin n → ℤ) → ℂ, MemLp a p Measure.count →
      ∃ f ∈ PW p K, ∀ k, f (latticePt k) = a k := by
  have := countable_lattice n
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

theorem isSeparatedFor_lattice : IsSeparatedFor dist (lattice n) := by
  refine ⟨1, one_pos, ?_⟩
  rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 fun hkl : k = l ↦ h (hkl ▸ rfl)
  have h1 : (1 : ℤ) ≤ |k i - l i| := Int.one_le_abs (sub_ne_zero.2 hi)
  have h2 := PiLp.norm_apply_le (latticePt k - latticePt l) i
  rw [← dist_eq_norm] at h2
  refine le_trans ?_ h2
  simp only [latticePt, PiLp.sub_apply, Real.norm_eq_abs]
  exact_mod_cast h1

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
      have hopen : IsOpen {y | eLpNormEssSup f volume < ‖f y‖ₑ} :=
        isOpen_lt continuous_const hf.1.eNorm
      have h0 : volume {y | eLpNormEssSup f volume < ‖f y‖ₑ} = 0 := by
        have h := ae_le_essSup (μ := volume) (f := fun y ↦ ‖f y‖ₑ)
        rw [ae_iff] at h
        simpa only [not_le, eLpNormEssSup] using h
      have h1 := (hopen.measure_eq_zero_iff volume).1 h0
      exact not_lt.1 fun hx ↦ (Set.eq_empty_iff_forall_notMem.1 h1) x hx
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
