/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.Basic

/-!
# Density of the Schwartz functions (Lemma 2.4)
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

variable {n : ℕ} {p : ℝ≥0∞} {K : Set (E n)}

/-- Dominated convergence in `L^p`, `p < ∞`, for functions that tend to zero pointwise. -/
theorem tendsto_eLpNorm_zero_of_dominated {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {l : Filter ι} [l.IsCountablyGenerated] {F : ι → α → ℂ} {g : α → ℂ} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (hg : MemLp g p μ) (hF : ∀ᶠ i in l, AEStronglyMeasurable (F i) μ) (C : ℝ)
    (hb : ∀ᶠ i in l, ∀ x, ‖F i x‖ ≤ C * ‖g x‖) (h : ∀ x, Tendsto (fun i ↦ F i x) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (F i) p μ) l (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  have hlim : Tendsto (fun i ↦ ∫⁻ x, ‖F i x‖ₑ ^ p.toReal ∂μ) l (𝓝 (∫⁻ _, 0 ∂μ)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence'
      (fun x ↦ (ENNReal.ofReal C * ‖g x‖ₑ) ^ p.toReal) ?_ ?_ ?_ ?_
    · filter_upwards [hF] with i hi
      exact hi.eNorm.pow_const _
    · filter_upwards [hb] with i hi
      refine Eventually.of_forall fun x ↦ ENNReal.rpow_le_rpow ?_ hr.le
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul' (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hi x)
    · simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le]
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hr.le ENNReal.ofReal_ne_top)]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr.le ENNReal.ofReal_ne_top)
        (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp' hg.eLpNorm_lt_top).ne
    · refine Eventually.of_forall fun x ↦ ?_
      have h1 := ((h x).eNorm).ennrpow_const p.toReal
      rwa [eNorm_zero, ENNReal.zero_rpow_of_pos hr] at h1
  rw [lintegral_zero] at hlim
  have h2 := hlim.ennrpow_const (1 / p.toReal)
  rw [ENNReal.zero_rpow_of_pos (one_div_pos.2 hr)] at h2
  refine h2.congr' ?_
  filter_upwards [hF] with i hi
  exact (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hi).symm

/-- Near a point of `K` there is a direction in which `K` is moved into its interior. -/
private theorem exists_shift (hr : IsLocalEpigraph K) {x₀ : E n}
    (hx₀ : x₀ ∈ K) : ∃ r > 0, ∃ ν : E n, ∀ x ∈ K, x ∈ Metric.ball x₀ r → ∀ t ∈ Ioo 0 r,
      x + t • ν ∈ interior K := by
  by_cases h : x₀ ∈ interior K
  · obtain ⟨r, hr0, hr⟩ := Metric.isOpen_iff.1 isOpen_interior x₀ h
    refine ⟨r, hr0, 0, fun x _ hx t _ ↦ ?_⟩
    rw [smul_zero, add_zero]
    exact hr hx
  have hfr : x₀ ∈ frontier K := ⟨subset_closure hx₀, h⟩
  obtain ⟨V, hV, ν, hν, A, -, h1, h2⟩ := hr x₀ hfr
  obtain ⟨r, hr0, hrV⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨r / 3, by positivity, ν, fun x hxK hx t ht ↦ ?_⟩
  rw [Metric.mem_ball] at hx
  have hxV : x ∈ V := hrV (by rw [Metric.mem_ball]; linarith)
  have hyV : x + t • ν ∈ V := by
    refine hrV ?_
    rw [Metric.mem_ball]
    have h3 : dist (x + t • ν) x = t := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hν, mul_one,
        Real.norm_of_nonneg ht.1.le]
    have h4 := dist_triangle (x + t • ν) x x₀
    linarith [ht.2]
  have hproj : (ℝ ∙ ν)ᗮ.orthogonalProjectionOnto (x + t • ν) =
      (ℝ ∙ ν)ᗮ.orthogonalProjectionOnto x := by
    rw [map_add, map_smul,
      Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero, smul_zero,
      add_zero]
  have hinner : ⟪ν, x + t • ν⟫ = ⟪ν, x⟫ + t := by
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hν, one_pow, mul_one]
  have hA := (h1 x hxV).1 hxK
  have hlt : A ((ℝ ∙ ν)ᗮ.orthogonalProjectionOnto (x + t • ν)) < ⟪ν, x + t • ν⟫ := by
    rw [hproj, hinner]
    linarith [ht.1]
  have hyK : x + t • ν ∈ K := (h1 _ hyV).2 hlt.le
  by_contra hcon
  exact hlt.ne ((h2 _ hyV).1 ⟨subset_closure hyK, hcon⟩)

/-- A finite smooth partition of unity near `K`, adapted to the shifts of `exists_shift`. -/
private theorem exists_partition (hK : IsCompact K) (hr : IsLocalEpigraph K) :
    ∃ (m : ℕ) (χ : Fin m → 𝓢(E n, ℂ)) (ν : Fin m → E n) (r : Fin m → ℝ), (∀ i, 0 < r i) ∧
      (∀ i, HasCompactSupport (χ i)) ∧ (∀ᶠ ξ in 𝓝ˢ K, ∑ i, χ i ξ = 1) ∧
      ∀ i, ∀ x ∈ K, x ∈ tsupport (χ i) → ∀ t ∈ Ioo 0 (r i), x + t • ν i ∈ interior K := by
  choose! r hr0 ν hν using fun x (hx : x ∈ K) ↦ exists_shift hr hx
  obtain ⟨s, hsK, hs⟩ := hK.elim_nhds_subcover (fun x ↦ Metric.ball x (r x))
    fun x hx ↦ Metric.ball_mem_nhds x (hr0 x hx)
  let c : Fin s.card → E n := fun i ↦ (s.equivFin.symm i : E n)
  have hc : ∀ i, c i ∈ K := fun i ↦ hsK _ (s.equivFin.symm i).property
  have hcov : K ⊆ ⋃ i, Metric.ball (c i) (r (c i)) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hs hx)
    refine mem_iUnion.2 ⟨s.equivFin ⟨y, hy⟩, ?_⟩
    simpa [c] using hxy
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open
    (isOpen_iUnion fun _ ↦ Metric.isOpen_ball) hcov
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (modelWithCornersSelf ℝ (E n))
    (s := Metric.cthickening δ K) Metric.isClosed_cthickening
    (fun i ↦ Metric.ball (c i) (r (c i))) (fun _ ↦ Metric.isOpen_ball) hδU
  have hsub : ∀ i, tsupport (fun x ↦ (f i x : ℂ)) ⊆ Metric.ball (c i) (r (c i)) := fun i ↦
    (tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero (f i)).trans (hf i)
  have hcs : ∀ i, HasCompactSupport (fun x ↦ (f i x : ℂ)) := fun i ↦
    (isCompact_closedBall (c i) (r (c i))).of_isClosed_subset (isClosed_tsupport _)
      ((hsub i).trans Metric.ball_subset_closedBall)
  have hsm : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (f i x : ℂ)) := fun i ↦
    Complex.ofRealCLM.contDiff.comp (f i).contMDiff.contDiff
  refine ⟨s.card, fun i ↦ (hcs i).toSchwartzMap (hsm i), fun i ↦ ν (c i), fun i ↦ r (c i),
    fun i ↦ hr0 _ (hc i), fun i ↦ hcs i, ?_, fun i x hx hxs t ht ↦ ?_⟩
  · have hnhds : Metric.cthickening δ K ∈ 𝓝ˢ K := Filter.mem_of_superset
      (Metric.isOpen_thickening.mem_nhdsSet.2 (Metric.self_subset_thickening hδ K))
      (Metric.thickening_subset_cthickening δ K)
    filter_upwards [hnhds] with ξ hξ
    change ∑ i, (f i ξ : ℂ) = 1
    rw [← Complex.ofReal_sum, ← finsum_eq_sum_of_fintype, f.sum_eq_one hξ, Complex.ofReal_one]
  · exact hν _ (hc i) x hx (hsub i hxs) t ht

private theorem PW_sum (hp : 1 ≤ p) {ι : Type*} (s : Finset ι) {g : ι → E n → ℂ}
    (hg : ∀ i ∈ s, g i ∈ PW p K) : ∑ i ∈ s, g i ∈ PW p K :=
  Finset.sum_induction g (fun f ↦ f ∈ PW p K) (fun _ _ ↦ PW_add hp) zero_mem_PW hg

/-- The pieces of `f ∈ E_K^p` with localized spectrum. -/
private theorem exists_pieces (hp : 1 ≤ p) {f : E n → ℂ} (hf : f ∈ PW p K) {m : ℕ}
    (χ : Fin m → 𝓢(E n, ℂ)) (hχ : ∀ᶠ ξ in 𝓝ˢ K, ∑ i, χ i ξ = 1) :
    ∃ F : Fin m → E n → ℂ, (∀ i, F i ∈ PW p (K ∩ tsupport (χ i))) ∧ f = ∑ i, F i := by
  let θ : Fin m → 𝓢(E n, ℂ) := fun i ↦ 𝓕⁻ (χ i)
  have hθ : ∀ i, 𝓕 (θ i : E n → ℂ) = χ i := fun i ↦ by
    rw [← SchwartzMap.fourier_coe]
    simp [θ]
  refine ⟨fun i ↦ conv f (θ i), fun i ↦ ?_, ?_⟩
  · have := conv_mem_PW hp hf.2.1 hf.2.2 (θ i)
    rwa [hθ i] at this
  have h1 : ∀ᶠ ξ in 𝓝ˢ K, 𝓕 ((∑ i, θ i : 𝓢(E n, ℂ)) : E n → ℂ) ξ = 1 := by
    have h2 : 𝓕 (∑ i, θ i) = ∑ i, χ i := by
      rw [← SchwartzMap.fourierTransformCLM_apply ℂ, map_sum]
      simp [θ]
    rw [← SchwartzMap.fourier_coe, h2]
    simpa only [sum_apply] using hχ
  funext x
  rw [eq_integral_of_mem_PW hp hf _ h1 x, Finset.sum_apply]
  simp only [sum_apply, Finset.mul_sum, conv]
  refine integral_finsetSum _ fun i _ ↦ ?_
  have : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent hp
  exact hf.2.1.integrable_mul (q := p.conjExponent)
    (((θ i).memLp p.conjExponent
    (ENNReal.HolderConjugate.ne_zero p.conjExponent p) volume).comp_measurePreserving
      (Measure.measurePreserving_sub_left volume x))

/-- A small modulation changes a function of `L^p` little. -/
private theorem tendsto_eLpNorm_modulate (hp : 1 ≤ p) (hp' : p ≠ ∞) {f : E n → ℂ}
    (hf : MemLp f p volume) (hc : Continuous f) (ν : E n) :
    Tendsto (fun t : ℝ ↦ eLpNorm
      (f - fun x ↦ (Real.fourierChar ⟪t • ν, x⟫ : ℂ) * f x) p volume) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous fun q : ℝ × E n ↦ (Real.fourierChar ⟪q.1 • ν, q.2⟫ : ℂ) :=
    continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
      ((continuous_fst.smul continuous_const).inner continuous_snd))
  refine tendsto_eLpNorm_zero_of_dominated hp hp' hf
    (Eventually.of_forall fun t ↦ ?_) 2 (Eventually.of_forall fun t x ↦ ?_) fun x ↦ ?_
  · exact (hc.sub ((hcont.comp (Continuous.prodMk_right t)).mul hc)).aestronglyMeasurable
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Circle.norm_coe, one_mul, two_mul]
  · have h1 : Continuous fun t : ℝ ↦ f x - (Real.fourierChar ⟪t • ν, x⟫ : ℂ) * f x :=
      continuous_const.sub ((hcont.comp (Continuous.prodMk_left x)).mul continuous_const)
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h2

/-- Approximation of `f ∈ E_K^p` by a function with spectrum in a compact set inside `K`. -/
private theorem exists_near_compact_interior (hp : 1 ≤ p) (hp' : p ≠ ∞) (hK : IsCompact K)
    (hr : IsLocalEpigraph K) {f : E n → ℂ} (hf : f ∈ PW p K) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ L : Set (E n), IsCompact L ∧ L ⊆ interior K ∧ ∃ h ∈ PW p L, eLpNorm (f - h) p volume ≤ ε := by
  obtain ⟨m, χ, ν, r, hr0, -, hχ, hshift⟩ := exists_partition hK hr
  obtain ⟨F, hF, hsum⟩ := exists_pieces hp hf χ hχ
  let G : ℝ → Fin m → E n → ℂ :=
    fun t i x ↦ (Real.fourierChar ⟪t • ν i, x⟫ : ℂ) * F i x
  have hlim : Tendsto (fun t ↦ ∑ i, eLpNorm (F i - G t i) p volume) (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) ↦
      tendsto_eLpNorm_modulate hp hp' (hF i).2.1 (hF i).1 (ν i)
    simpa only [Finset.sum_const_zero] using this
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, t ∈ Ioo 0 (r i) :=
    eventually_all.2 fun i ↦ Ioo_mem_nhdsGT (hr0 i)
  obtain ⟨t, ht, htr⟩ := ((hlim.eventually_le_const hε).and hsmall).exists
  let L : Fin m → Set (E n) := fun i ↦ (t • ν i + ·) '' (K ∩ tsupport (χ i))
  have hL : IsCompact (⋃ i, L i) := isCompact_iUnion fun i ↦
    (hK.inter_right (isClosed_tsupport _)).image (continuous_const.add continuous_id)
  have hLK : (⋃ i, L i) ⊆ interior K := by
    refine iUnion_subset fun i ↦ ?_
    rintro _ ⟨x, hx, rfl⟩
    change t • ν i + x ∈ interior K
    rw [add_comm]
    exact hshift i x hx.1 hx.2 t (htr i)
  have hG : ∀ i, G t i ∈ PW p (⋃ i, L i) := by
    intro i
    have hcont : Continuous fun x : E n ↦ (Real.fourierChar ⟪t • ν i, x⟫ : ℂ) :=
      continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
        (continuous_const.inner continuous_id))
    have hGc : Continuous (G t i) := hcont.mul (hF i).1
    refine PW_mono_set (subset_iUnion L i) ⟨hGc, ?_, (hF i).2.2.modulate _⟩
    refine (hF i).2.1.of_le hGc.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    simp [G]
  refine ⟨_, hL, hLK, ∑ i, G t i, PW_sum hp _ fun i _ ↦ hG i, ?_⟩
  rw [hsum, ← Finset.sum_sub_distrib]
  exact (eLpNorm_sum_le hp).trans ht

/-- Schwartz functions with Fourier transform in a small ball, converging to one. -/
private theorem exists_approx_one :
    ∃ (w : 𝓢(E n, ℂ)), w 0 = 1 ∧ ∀ η : ℝ, 0 < η → ∃ wη : 𝓢(E n, ℂ),
      (∀ x, wη x = w (η • x)) ∧ tsupport (𝓕 (wη : E n → ℂ)) ⊆ Metric.closedBall 0 η := by
  let b : ContDiffBump (0 : E n) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let B : E n → ℂ := fun x ↦ (b.normed volume x : ℂ)
  have hBc : HasCompactSupport B := b.hasCompactSupport_normed.comp_left Complex.ofReal_zero
  have hBs : ContDiff ℝ (⊤ : ℕ∞) B := Complex.ofRealCLM.contDiff.comp b.contDiff_normed
  let w : 𝓢(E n, ℂ) := 𝓕⁻ (hBc.toSchwartzMap hBs)
  have hw : ∀ x, w x = ∫ ξ, Real.fourierChar ⟪ξ, x⟫ • B ξ := fun x ↦ by
    change (𝓕⁻ (hBc.toSchwartzMap hBs) : 𝓢(E n, ℂ)) x = _
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    rfl
  refine ⟨w, ?_, fun η hη ↦ ?_⟩
  · rw [hw]
    simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul, B]
    rw [integral_complex_ofReal, b.integral_normed, Complex.ofReal_one]
  let Bη : E n → ℂ := fun ξ ↦ ((η ^ n)⁻¹ : ℝ) • B (η⁻¹ • ξ)
  have hsupp : tsupport Bη ⊆ Metric.closedBall 0 η := by
    refine closure_minimal (fun ξ hξ ↦ ?_) Metric.isClosed_closedBall
    have h1 : η⁻¹ • ξ ∈ Function.support (b.normed volume) := fun h0 ↦ hξ (by simp [Bη, B, h0])
    rw [b.support_normed_eq, mem_ball_zero_iff, norm_smul, norm_inv,
      Real.norm_of_nonneg hη.le, inv_mul_lt_iff₀ hη] at h1
    rw [mem_closedBall_zero_iff]
    exact h1.le.trans_eq (mul_one η)
  have hBηc : HasCompactSupport Bη :=
    (isCompact_closedBall (0 : E n) η).of_isClosed_subset (isClosed_tsupport _) hsupp
  have hBηs : ContDiff ℝ (⊤ : ℕ∞) Bη := (hBs.comp (contDiff_const_smul η⁻¹)).const_smul _
  refine ⟨𝓕⁻ (hBηc.toSchwartzMap hBηs), fun x ↦ ?_, ?_⟩
  · rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, hw]
    change (∫ ξ, Real.fourierChar ⟪ξ, x⟫ • (((η ^ n)⁻¹ : ℝ) • B (η⁻¹ • ξ))) = _
    have h1 := Measure.integral_comp_inv_smul_of_nonneg volume
      (fun ζ : E n ↦ Real.fourierChar ⟪ζ, η • x⟫ • B ζ) hη.le
    rw [finrank_euclideanSpace_fin] at h1
    have h2 : ∀ ξ : E n, ⟪η⁻¹ • ξ, η • x⟫ = ⟪ξ, x⟫ := fun ξ ↦ by
      rw [real_inner_smul_left, real_inner_smul_right, inv_mul_cancel_left₀ hη.ne']
    simp only [h2] at h1
    simp_rw [smul_comm (Real.fourierChar _) ((η ^ n)⁻¹ : ℝ)]
    rw [integral_smul, h1, inv_smul_smul₀ (pow_ne_zero n hη.ne')]
  · rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
    exact hsupp

/-- Regularization: a function of `L^p` with compact spectrum `L` is approximated by Schwartz
functions with spectrum near `L`. -/
private theorem exists_schwartz_near_compact (hp : 1 ≤ p) (hp' : p ≠ ∞) {L : Set (E n)}
    (hL : IsCompact L) {h : E n → ℂ} (hh : h ∈ PW p L) {η₀ : ℝ} (hη₀ : 0 < η₀) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ g : 𝓢(E n, ℂ), HasSpectrumIn g (L + Metric.closedBall 0 η₀) ∧
      eLpNorm (h - ⇑g) p volume ≤ ε := by
  obtain ⟨w, hw0, hw⟩ := exists_approx_one (n := n)
  choose! wη hwη hsupp using hw
  let C := SchwartzMap.seminorm ℝ 0 0 w
  have hlim : Tendsto (fun η : ℝ ↦ eLpNorm (h - fun x ↦ h x * w (η • x)) p volume)
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_eLpNorm_zero_of_dominated hp hp' hh.2.1 (Eventually.of_forall fun η ↦ ?_)
      (1 + C) (Eventually.of_forall fun η x ↦ ?_) fun x ↦ ?_
    · exact (hh.1.sub (hh.1.mul (w.continuous.comp
        (continuous_const_smul η)))).aestronglyMeasurable
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, add_mul, one_mul, mul_comm C]
      gcongr
      exact SchwartzMap.norm_le_seminorm ℝ w _
    · have h1 : Continuous fun η : ℝ ↦ h x - h x * w (η • x) := continuous_const.sub
        (continuous_const.mul (w.continuous.comp (continuous_id.smul continuous_const)))
      have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [hw0] using h2
  obtain ⟨η, ht, hη⟩ := ((hlim.eventually_le_const hε).and
    (Ioo_mem_nhdsGT hη₀)).exists
  have hsub : tsupport (𝓕 (wη η : E n → ℂ)) ⊆ Metric.closedBall 0 η := hsupp η hη.1
  have hcs : HasCompactSupport (𝓕 (wη η : E n → ℂ)) :=
    (isCompact_closedBall (0 : E n) η).of_isClosed_subset (isClosed_tsupport _) hsub
  obtain ⟨g, hg⟩ := exists_schwartz_eq_mul hp hL hh (wη η)
  have hgeq : (g : E n → ℂ) = fun x ↦ h x * wη η x := funext hg
  refine ⟨g, ?_, ?_⟩
  · rw [hgeq]
    have h1 := hh.2.2.mul_schwartz (wη η) hcs
    intro φ hφ hd
    exact h1 φ hφ (hd.mono_right (add_subset_add_left
      (hsub.trans (Metric.closedBall_subset_closedBall hη.2.le))))
  · have : (g : E n → ℂ) = fun x ↦ h x * w (η • x) := by
      rw [hgeq]
      exact funext fun x ↦ by rw [hwη η hη.1]
    rw [this]
    exact ht

/-- **Lemma 2.4**, with test functions supported in the interior of `K`. Connectedness is not
needed. -/
theorem exists_schwartz_near (hp : 1 ≤ p) (hp' : p ≠ ∞) (hK : IsCompact K)
    (hr : IsLocalEpigraph K) {f : E n → ℂ} (hf : f ∈ PW p K) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ F : 𝓢(E n, ℂ), HasCompactSupport F ∧ tsupport F ⊆ interior K ∧
      eLpNorm (f - 𝓕⁻ (F : E n → ℂ)) p volume ≤ ε := by
  obtain ⟨L, hL, hLK, h, hh, hfh⟩ :=
    exists_near_compact_interior hp hp' hK hr hf (ENNReal.half_pos hε.ne')
  obtain ⟨η₀, hη₀, hηK⟩ := hL.exists_cthickening_subset_open isOpen_interior hLK
  have hM : L + Metric.closedBall 0 η₀ ⊆ interior K := by
    rwa [hL.add_closedBall_zero hη₀.le]
  have hMc : IsCompact (L + Metric.closedBall 0 η₀) := hL.add (isCompact_closedBall _ _)
  obtain ⟨g, hg, hhg⟩ :=
    exists_schwartz_near_compact hp hp' hL hh hη₀ (ENNReal.half_pos hε.ne')
  have hsupp : tsupport (𝓕 g : 𝓢(E n, ℂ)) ⊆ L + Metric.closedBall 0 η₀ := by
    rw [SchwartzMap.fourier_coe]
    exact tsupport_fourier_subset hMc.isClosed g hg
  have hinv : 𝓕⁻ ((𝓕 g : 𝓢(E n, ℂ)) : E n → ℂ) = g := by
    rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
  refine ⟨𝓕 g, hMc.of_isClosed_subset (isClosed_tsupport _) hsupp, hsupp.trans hM, ?_⟩
  rw [hinv]
  have h1 : f - ⇑g = (f - h) + (h - ⇑g) := (sub_add_sub_cancel f h g).symm
  rw [h1]
  refine (eLpNorm_add_le hp).trans ?_
  exact (add_le_add hfh hhg).trans (ENNReal.add_halves ε).le

/-! ## Implementation notes

The proof is that of the paper. A shift direction is chosen at every point of `K` (zero in the
interior), and the partition of unity is equal to one on a neighbourhood of `K`, as the
reproducing formula needs. The last regularization is the product with `w(η ·)`, where `𝓕 w` is
a normalized bump function; it replaces the convolution of the paper.
-/

end StableSampling
