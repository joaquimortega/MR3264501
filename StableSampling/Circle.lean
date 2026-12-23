/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import StableSampling.Basic
public import TauCeti.Analysis.Fourier.VanDerCorput

/-!
# Lemma 2.4 fails for the circle

The remark after Lemma 2.4: for `K = {|ξ| = 1}` in the plane and `p > 4`, the Schwartz functions
are not dense in `E_K^p`.
-/

open Set Filter Topology MeasureTheory AnalysisToolkit
open scoped ENNReal NNReal FourierTransform SchwartzMap RealInnerProductSpace Pointwise

@[expose] public noncomputable section

namespace StableSampling

/-- The Fourier transform of the arc length of the unit circle. -/
def circleWave (x : E 2) : ℂ :=
  ∫ t in (0 : ℝ)..2 * Real.pi, Real.fourierChar (x 0 * Real.cos t + x 1 * Real.sin t)

theorem exists_norm_circleWave_le :
    ∃ C : ℝ, ∀ x : E 2, ‖circleWave x‖ ≤ C * (1 + ‖x‖) ^ (-(1 / 2) : ℝ) := by
  sorry

theorem circleWave_mem_PW {p : ℝ≥0∞} (hp : 4 < p) :
    circleWave ∈ PW p (Metric.sphere (0 : E 2) 1) := by
  sorry

theorem circleWave_ne_zero : circleWave ≠ 0 := by
  sorry

/-- A Schwartz function with spectrum in a null set is zero. -/
theorem schwartz_eq_zero_of_mem_PW {n : ℕ} {p : ℝ≥0∞} {K : Set (E n)} (hK : IsClosed K)
    (h0 : volume K = 0) (f : 𝓢(E n, ℂ)) (hf : (f : E n → ℂ) ∈ PW p K) : f = 0 := by
  sorry

end StableSampling
