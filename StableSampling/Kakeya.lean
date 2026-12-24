/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# A Kakeya set

Strips over `[0, 1]` with a union of small measure whose continuations over `[2, 3]` are disjoint.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

/-- A sheared rectangle has the measure of the rectangle. -/
private lemma volume_setOf_sub_mem {I J : Set ℝ} (hI : MeasurableSet I) (hJ : MeasurableSet J)
    {f : ℝ → ℝ} (hf : Measurable f) :
    volume {z : ℝ × ℝ | z.1 ∈ I ∧ z.2 - f z.1 ∈ J} = volume I * volume J := by
  have h : MeasurePreserving (fun z : ℝ × ℝ ↦ (z.1, z.2 - f z.1)) (volume.prod volume)
      (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun x y ↦ y - f x)
      (measurable_snd.sub (hf.comp measurable_fst))
      (.of_forall fun x ↦ (measurePreserving_sub_right volume (f x)).map_eq)
  rw [Measure.volume_eq_prod, ← Measure.prod_prod]
  exact h.measure_preimage (hI.prod hJ).nullMeasurableSet

/-- The line with binary digits `e`: the sum of the first `k` terms. -/
private def kakeyaLine (m k : ℕ) (e : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range k, e i * (1 / 2) ^ (i + 1) * (t - i / m)

/-- The sum of the powers `2⁻ⁱ⁻¹` for `k ≤ i < m`. -/
private lemma sum_Ico_half_pow {k m : ℕ} (h : k ≤ m) :
    ∑ i ∈ Finset.Ico k m, (1 / 2 : ℝ) ^ (i + 1) = (1 / 2) ^ k - (1 / 2) ^ m := by
  simp_rw [pow_succ, ← Finset.sum_mul]
  rw [geom_sum_Ico' (by norm_num) h]
  ring

/-- The sum of the first `n` terms of the series `∑ (i + 1) 2⁻ⁱ⁻¹ = 2`, with its remainder. -/
private lemma sum_range_succ_mul_half_pow (n : ℕ) :
    ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * (1 / 2) ^ (i + 1) = 2 - (n + 2) * (1 / 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    push_cast
    ring

/-- The digits after the `l`-th one move the line down by at most `2 * 2⁻ˡ⁻¹ / m`
over `[l / m, (l + 1) / m]`. -/
private lemma kakeyaLine_tail {m l : ℕ} (hm : 0 < m) (hl : l < m) {e : ℕ → ℝ}
    (he : ∀ i, e i ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc ((l : ℝ) / m) ((l + 1) / m)) :
    kakeyaLine m m e t - kakeyaLine m (l + 1) e t
      ∈ Icc (-(2 * (1 / 2 : ℝ) ^ (l + 1) / m)) 0 := by
  have : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hw : ∀ i ∈ Finset.Ico (l + 1) m, t - i / m ≤ 0 ∧ -(((i : ℝ) - l) / m) ≤ t - i / m := by
    intro i hi
    have hi' : (l : ℝ) + 1 ≤ i := by exact_mod_cast (Finset.mem_Ico.1 hi).1
    have h1 : ((l : ℝ) + 1) / m ≤ i / m := by gcongr
    refine ⟨by linarith [ht.2], ?_⟩
    rw [sub_div, neg_sub]
    linarith [ht.1]
  have hsum : kakeyaLine m m e t - kakeyaLine m (l + 1) e t
      = ∑ i ∈ Finset.Ico (l + 1) m, e i * (1 / 2) ^ (i + 1) * (t - i / m) := by
    rw [kakeyaLine, kakeyaLine, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hl),
      add_sub_cancel_left]
  rw [hsum]
  constructor
  · have h1 : ∑ i ∈ Finset.Ico (l + 1) m, (1 / 2 : ℝ) ^ (i + 1) * -(((i : ℝ) - l) / m)
        ≤ ∑ i ∈ Finset.Ico (l + 1) m, e i * (1 / 2) ^ (i + 1) * (t - i / m) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have h2 := hw i hi
      have hp : (0 : ℝ) ≤ (1 / 2) ^ (i + 1) := by positivity
      calc (1 / 2 : ℝ) ^ (i + 1) * -(((i : ℝ) - l) / m)
          ≤ (1 / 2) ^ (i + 1) * (t - i / m) := mul_le_mul_of_nonneg_left h2.2 hp
        _ ≤ e i * ((1 / 2) ^ (i + 1) * (t - i / m)) :=
            le_mul_of_le_one_left (mul_nonpos_of_nonneg_of_nonpos hp h2.1) (he i).2
        _ = e i * (1 / 2) ^ (i + 1) * (t - i / m) := by ring
    refine le_trans ?_ h1
    have h3 : ∑ i ∈ Finset.Ico (l + 1) m, (1 / 2 : ℝ) ^ (i + 1) * -(((i : ℝ) - l) / m)
        = -((1 / 2) ^ (l + 1) / m *
          ∑ i ∈ Finset.range (m - (l + 1)), ((i : ℝ) + 1) * (1 / 2) ^ (i + 1)) := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show l + 1 + i + 1 = (l + 1) + (i + 1) by ring, pow_add _ (l + 1)]
      push_cast
      ring
    rw [h3, neg_le_neg_iff, sum_range_succ_mul_half_pow,
      show 2 * (1 / 2 : ℝ) ^ (l + 1) / m = (1 / 2) ^ (l + 1) / m * 2 by ring]
    refine mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
  · exact Finset.sum_nonpos fun i hi ↦ mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (he i).1 (by positivity)) (hw i hi).1

/-- The binary digits of `j < 2 ^ m`, extended by zero. -/
private def kakeyaDigit (m : ℕ) (j : Fin (2 ^ m)) (i : ℕ) : ℝ :=
  if h : i < m then ((finFunctionFinEquiv.symm j ⟨i, h⟩ : ℕ) : ℝ) else 0

/-- The digits are `0` or `1`. -/
private lemma kakeyaDigit_eq_zero_or_one (m : ℕ) (j : Fin (2 ^ m)) (i : ℕ) :
    kakeyaDigit m j i = 0 ∨ kakeyaDigit m j i = 1 := by
  unfold kakeyaDigit
  split
  · next h =>
    generalize finFunctionFinEquiv.symm j ⟨i, h⟩ = d
    fin_cases d <;> simp
  · simp

/-- The digits lie in `[0, 1]`. -/
private lemma kakeyaDigit_mem_Icc (m : ℕ) (j : Fin (2 ^ m)) (i : ℕ) :
    kakeyaDigit m j i ∈ Icc (0 : ℝ) 1 := by
  rcases kakeyaDigit_eq_zero_or_one m j i with h | h <;> simp [h]

/-- A number `j < 2 ^ m` is determined by its first `m` binary digits. -/
private lemma kakeyaDigit_injective {m : ℕ} {i j : Fin (2 ^ m)}
    (h : ∀ k < m, kakeyaDigit m i k = kakeyaDigit m j k) : i = j := by
  apply finFunctionFinEquiv.symm.injective
  funext ⟨k, hk⟩
  have := h k hk
  simp only [kakeyaDigit, dite_eq_left hk, Nat.cast_inj] at this
  exact Fin.ext this

/-- Over `[2, 3]` two lines with different digits are at distance at least `2⁻ᵐ`. -/
private lemma kakeyaLine_separated {m : ℕ} {e e' : ℕ → ℝ} {k : ℕ} (hk : k < m)
    (hlt : ∀ i < k, e i = e' i) (hek : e k = 1) (hek' : e' k = 0)
    (he : ∀ i, e i ∈ Icc (0 : ℝ) 1) (he' : ∀ i, e' i ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Icc (2 : ℝ) 3) :
    (1 / 2) ^ m ≤ kakeyaLine m m e t - kakeyaLine m m e' t := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hw : ∀ i < m, 1 ≤ t - i / m := by
    intro i hi
    have : (i : ℝ) / m ≤ 1 := (div_le_one hm').2 (by exact_mod_cast hi.le)
    linarith [ht.1]
  set d : ℕ → ℝ := fun i ↦ (e i - e' i) * (1 / 2) ^ (i + 1) * (t - i / m) with hd
  have hsum : kakeyaLine m m e t - kakeyaLine m m e' t = ∑ i ∈ Finset.range m, d i := by
    rw [kakeyaLine, kakeyaLine, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [hd]; ring
  have h0 : ∑ i ∈ Finset.range k, d i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [hd, hlt i (Finset.mem_range.1 hi)]
  have htail : ∑ i ∈ Finset.Ico (k + 1) m, -((1 / 2 : ℝ) ^ (i + 1) * (t - k / m))
      ≤ ∑ i ∈ Finset.Ico (k + 1) m, d i := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    obtain ⟨hki, him⟩ := Finset.mem_Ico.1 hi
    have h1 := hw i him
    have h2 : t - i / m ≤ t - k / m := by
      have : (k : ℝ) / m ≤ i / m := by
        gcongr
        exact_mod_cast (by omega : k ≤ i)
      linarith
    have hp : (0 : ℝ) ≤ (1 / 2) ^ (i + 1) := by positivity
    have h3 : -1 ≤ e i - e' i := by linarith [(he i).1, (he' i).2]
    have h4 := mul_le_mul_of_nonneg_right h3
      (mul_nonneg hp (by linarith : (0 : ℝ) ≤ t - i / m))
    have h5 := mul_le_mul_of_nonneg_left h2 hp
    simp only [hd]
    linarith
  rw [Finset.sum_neg_distrib, ← Finset.sum_mul, sum_Ico_half_pow (Nat.succ_le_of_lt hk),
    Nat.succ_eq_add_one]
    at htail
  rw [hsum, ← Finset.sum_range_add_sum_Ico d (Nat.succ_le_of_lt hk), Finset.sum_range_succ, h0]
  have hdk : d k = (1 / 2) ^ (k + 1) * (t - k / m) := by simp [hd, hek, hek']
  have h6 := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ (1 / 2) ^ m) (hw k hk)
  linarith

/-- The union of the strips over `[l / m, (l + 1) / m]` is small. -/
private lemma volume_kakeya_slab {m l : ℕ} (hm : 0 < m) (hl : l < m) :
    volume {z : ℝ × ℝ | z.1 ∈ Icc ((l : ℝ) / m) ((l + 1) / m) ∧
        ∃ j, z.2 - kakeyaLine m m (kakeyaDigit m j) z.1 ∈ Ico (0 : ℝ) ((1 / 2) ^ m)}
      ≤ ENNReal.ofReal (1 / m * (2 / m + 2 ^ (l + 1) * (1 / 2) ^ m)) := by
  have : (0 : ℝ) < m := Nat.cast_pos.2 hm
  set I := Icc ((l : ℝ) / m) ((l + 1) / m) with hI
  set J := Ico (-(2 * (1 / 2 : ℝ) ^ (l + 1) / m)) ((1 / 2) ^ m) with hJ
  set ext : (Fin (l + 1) → Fin 2) → ℕ → ℝ :=
    fun σ i ↦ if h : i < l + 1 then ((σ ⟨i, h⟩ : ℕ) : ℝ) else 0 with hext
  have hsub : {z : ℝ × ℝ | z.1 ∈ I ∧
        ∃ j, z.2 - kakeyaLine m m (kakeyaDigit m j) z.1 ∈ Ico (0 : ℝ) ((1 / 2) ^ m)}
      ⊆ ⋃ σ, {z : ℝ × ℝ | z.1 ∈ I ∧ z.2 - kakeyaLine m (l + 1) (ext σ) z.1 ∈ J} := by
    rintro z ⟨hz, j, hj⟩
    set σ : Fin (l + 1) → Fin 2 :=
      fun i ↦ finFunctionFinEquiv.symm j ⟨i, lt_of_lt_of_le i.isLt hl⟩
    have heq : kakeyaLine m (l + 1) (ext σ) z.1 = kakeyaLine m (l + 1) (kakeyaDigit m j) z.1 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.1 hi
      have him : i < m := lt_of_lt_of_le hi' hl
      simp only [hext, kakeyaDigit, dite_eq_left hi', dite_eq_left him, σ]
    have ht := kakeyaLine_tail hm hl (kakeyaDigit_mem_Icc m j) hz
    refine mem_iUnion.2 ⟨σ, hz, ?_⟩
    rw [heq]
    exact ⟨by linarith [ht.1, hj.1], by linarith [ht.2, hj.2]⟩
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  have hf : ∀ σ, Measurable (kakeyaLine m (l + 1) (ext σ)) := fun σ ↦ by
    unfold kakeyaLine
    fun_prop
  simp_rw [volume_setOf_sub_mem (I := I) (J := J) measurableSet_Icc measurableSet_Ico (hf _)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    hI, hJ, Real.volume_Icc, Real.volume_Ico, ← ENNReal.ofReal_mul (sub_nonneg.2 (by gcongr; simp)),
    nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have h2 : (2 : ℝ) ^ (l + 1) * (1 / 2) ^ (l + 1) = 1 := by
    rw [← mul_pow]; norm_num
  push_cast
  linear_combination (2 / (m : ℝ) ^ 2) * h2

/-- The sum of `2 ^ (l + 1 - m)` over `l < m` is at most `2`. -/
private lemma sum_two_pow_mul_half_pow (m : ℕ) :
    ∑ l ∈ Finset.range m, (2 : ℝ) ^ (l + 1) * (1 / 2) ^ m ≤ 2 := by
  simp_rw [pow_succ (2 : ℝ), ← Finset.sum_mul]
  rw [geom_sum_eq (by norm_num)]
  have h1 : (2 : ℝ) ^ m * (1 / 2) ^ m = 1 := by rw [← mul_pow]; norm_num
  have h2 : (0 : ℝ) ≤ (1 / 2) ^ m := by positivity
  linarith

/-- For every `ε > 0` there are `N` strips `{(t, y) | 0 ≤ y - (s j t + b j) < 1 / N}` with slopes in
`[0, 1]`, which are disjoint for `t ∈ [2, 3]` and have a union of measure at most `ε` for
`t ∈ [0, 1]`. -/
theorem exists_kakeya {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∃ s b : Fin N → ℝ, (∀ j, s j ∈ Icc (0 : ℝ) 1) ∧
      volume {z : ℝ × ℝ | z.1 ∈ Icc (0 : ℝ) 1 ∧
        ∃ j, z.2 - (s j * z.1 + b j) ∈ Ico (0 : ℝ) (1 / N)} ≤ ENNReal.ofReal ε ∧
      ∀ t ∈ Icc (2 : ℝ) 3, ∀ y : ℝ, ∀ i j, y - (s i * t + b i) ∈ Ico (0 : ℝ) (1 / N) →
        y - (s j * t + b j) ∈ Ico (0 : ℝ) (1 / N) → i = j := by
  obtain ⟨m, hm, hmε⟩ : ∃ m : ℕ, 0 < m ∧ 4 / (m : ℝ) ≤ ε := by
    obtain ⟨m, hm⟩ := exists_nat_gt (4 / ε)
    have hm0 : (0 : ℝ) < m := lt_trans (by positivity) hm
    refine ⟨m, Nat.cast_pos.1 hm0, ?_⟩
    rw [div_le_iff₀ hm0]
    rw [div_lt_iff₀ hε] at hm
    linarith
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hN : (1 : ℝ) / ((2 ^ m : ℕ) : ℝ) = (1 / 2) ^ m := by
    rw [div_pow, one_pow]; norm_num
  set s : Fin (2 ^ m) → ℝ :=
    fun j ↦ ∑ i ∈ Finset.range m, kakeyaDigit m j i * (1 / 2) ^ (i + 1) with hs
  set b : Fin (2 ^ m) → ℝ :=
    fun j ↦ -∑ i ∈ Finset.range m, kakeyaDigit m j i * (1 / 2) ^ (i + 1) * (i / m) with hb
  have hline : ∀ j t, s j * t + b j = kakeyaLine m m (kakeyaDigit m j) t := by
    intro j t
    simp only [hs, hb, kakeyaLine]
    rw [Finset.sum_mul, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine ⟨2 ^ m, by positivity, s, b, fun j ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (kakeyaDigit_mem_Icc m j i).1 (by positivity)
  · calc s j ≤ ∑ i ∈ Finset.Ico 0 m, (1 / 2 : ℝ) ^ (i + 1) := by
          rw [← Finset.range_eq_Ico]
          exact Finset.sum_le_sum fun i _ ↦
            mul_le_of_le_one_left (by positivity) (kakeyaDigit_mem_Icc m j i).2
      _ ≤ 1 := by
          rw [sum_Ico_half_pow (Nat.zero_le m), pow_zero]
          exact sub_le_self _ (by positivity)
  · simp_rw [hN, hline]
    have hcover : {z : ℝ × ℝ | z.1 ∈ Icc (0 : ℝ) 1 ∧
          ∃ j, z.2 - kakeyaLine m m (kakeyaDigit m j) z.1 ∈ Ico (0 : ℝ) ((1 / 2) ^ m)}
        ⊆ ⋃ l ∈ Finset.range m, {z : ℝ × ℝ | z.1 ∈ Icc ((l : ℝ) / m) ((l + 1) / m) ∧
          ∃ j, z.2 - kakeyaLine m m (kakeyaDigit m j) z.1 ∈ Ico (0 : ℝ) ((1 / 2) ^ m)} := by
      rintro z ⟨⟨h0, h1⟩, hz⟩
      simp only [mem_iUnion, Finset.mem_range, exists_prop]
      rcases h1.eq_or_lt with h1 | h1
      · refine ⟨m - 1, by omega, ?_, hz⟩
        rw [h1, Nat.cast_pred hm, sub_add_cancel, div_self hm'.ne']
        exact ⟨(div_le_one hm').2 (by linarith), le_rfl⟩
      · have hmz : 0 ≤ (m : ℝ) * z.1 := mul_nonneg hm'.le h0
        refine ⟨⌊(m : ℝ) * z.1⌋₊, (Nat.floor_lt hmz).2 (by nlinarith), ⟨?_, ?_⟩, hz⟩
        · rw [div_le_iff₀ hm', mul_comm z.1]
          exact Nat.floor_le hmz
        · rw [le_div_iff₀ hm', mul_comm z.1]
          exact (Nat.lt_floor_add_one _).le
    refine (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun l hl ↦
      volume_kakeya_slab hm (Finset.mem_range.1 hl)).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hmε)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_div_cancel₀ _ hm'.ne',
      show (4 : ℝ) / m = 1 / m * (2 + 2) by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (sum_two_pow_mul_half_pow m))
      (by positivity)
  · intro t ht y i j hi hj
    rw [hN, hline] at hi hj
    by_contra hij
    have hex : ∃ k, k < m ∧ kakeyaDigit m i k ≠ kakeyaDigit m j k := by
      by_contra h
      push Not at h
      exact hij (kakeyaDigit_injective h)
    obtain ⟨hk, hne⟩ := Nat.find_spec hex
    have hlt : ∀ l < Nat.find hex, kakeyaDigit m i l = kakeyaDigit m j l := by
      intro l hl
      by_contra h
      exact Nat.find_min hex hl ⟨hl.trans hk, h⟩
    rcases kakeyaDigit_eq_zero_or_one m i (Nat.find hex) with h1 | h1 <;>
      rcases kakeyaDigit_eq_zero_or_one m j (Nat.find hex) with h2 | h2
    · exact hne (h1.trans h2.symm)
    · have := kakeyaLine_separated hk (fun l hl ↦ (hlt l hl).symm) h2 h1
        (kakeyaDigit_mem_Icc m j) (kakeyaDigit_mem_Icc m i) ht
      linarith [hi.1, hi.2, hj.1, hj.2]
    · have := kakeyaLine_separated hk hlt h1 h2
        (kakeyaDigit_mem_Icc m i) (kakeyaDigit_mem_Icc m j) ht
      linarith [hi.1, hi.2, hj.1, hj.2]
    · exact hne (h1.trans h2.symm)

end StableSampling
