# M06 — `Circle.lean`: the remark after Lemma 2.4 (p. 344)
Depends on: M01; Tau Ceti `Analysis.Fourier.VanDerCorput`: `norm_integral_cexp_le_of_le_abs_deriv`, `norm_integral_cexp_le_of_le_abs_iteratedDerivWithin` (`k = 2`).
1. *Decay.* `x = r(cos α, sin α)`: `circleWave x = ∫_0^{2π} e(r cos(t-α))dt = ∫_0^{2π} e^{i(2πr)cos t}dt` by periodicity. Split `[0,2π]` into the 8 intervals of length `π/4`. In those where `|cos| ≥ √2/2` use the second derivative (`φ'' = -cos`), in the others `|sin| ≥ √2/2` and `sin` is monotone: first derivative. Total `≤ C(r^{-1/2} + r^{-1})` for `r ≥ 1`, and `|circleWave| ≤ 2π`.
2. *`circleWave_mem_PW`.* Continuous (parametric integral on a compact interval). `L^p`, `p > 4`: `∫_{ℝ²}(1+|x|)^{-p/2} < ∞` as `p/2 > 2` (`integrable_one_add_norm`); `p = ∞` bounded. Spectrum: Fubini, `∫ circleWave 𝓕φ = ∫_0^{2π} (∫ e(⟪x,ω_t⟫) 𝓕φ(x) dx) dt = ∫_0^{2π} φ(ω_t) dt = 0` by inversion, `ω_t = (cos t, sin t)` in the circle.
3. `circleWave 0 = 2π ≠ 0`.
4. `schwartz_eq_zero_of_mem_PW`: `tsupport 𝓕f ⊆ K` (M01.7), so `𝓕f = 0` a.e., by continuity everywhere; injectivity.

## Implementation notes
* Step 1: the eight arcs are treated by `norm_integral_cexp_cos_le_of_nonneg` (where `cos 2t ≥ 0`, second derivative) and `norm_integral_cexp_cos_le_of_nonpos` (where `cos 2t ≤ 0`, first derivative); the sum is `norm_integral_cexp_cos_two_pi_le`, and `circleWave_eq` is the reduction to polar coordinates. The constant in `exists_norm_circleWave_le` is 64.
