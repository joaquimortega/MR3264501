# M11 — `Kakeya.lean`
Depends on: Mathlib only. An explicit construction (no Perron tree).
`m ≥ 1`, `N = 2^m`, `ε ∈ {0,1}^m` (digits `ε_1,…,ε_m`; `Fin m → Bool`, then an equivalence with `Fin N`). `y_ε(t) = ∑_{i=1}^m ε_i 2^{-i}(t - (i-1)/m)`: slope `s = ∑ε_i2^{-i} ∈ [0,1]`, intercept `b = -∑ε_i2^{-i}(i-1)/m`. Strip: `0 ≤ y - y_ε(t) < 2^{-m}`.
1. *Small union.* `t ∈ [(l-1)/m, l/m]`, `1 ≤ l ≤ m`. Strips with the same first `l` digits: the other digits contribute `∑_{i>l}ε_i2^{-i}(t-(i-1)/m)`, with `-(i-l)/m ≤ t-(i-1)/m ≤ 0` for `i > l`. So this is in `[-2^{-l}·2/m, 0]` (`∑_{j≥1}j2^{-j} ≤ 2`). The section at `t` is in the union of `2^l` intervals of length `2^{-l}·2/m + 2^{-m}`: measure `≤ 2/m + 2^{l-m}`.
   Integrate: `∑_l (1/m)(2/m + 2^{l-m}) ≤ 2/m + 2/m = 4/m`. Choose `m ≥ 4/ε`. (Fubini: `Measure.prod_apply`, the set is measurable: finite union of closed/half-open conditions.)
2. *Disjoint continuation.* `t ∈ [2,3]`: `w_i = t-(i-1)/m ≥ 1`, decreasing in `i`. If `ε ≠ ε'`, `i₀` the first different digit, `ε_{i₀} = 1`, `ε'_{i₀} = 0`: `y_ε - y_{ε'} ≥ w_{i₀}2^{-i₀} - ∑_{i>i₀}w_i2^{-i} ≥ w_{i₀}(2^{-i₀} - ∑_{i₀<i≤m}2^{-i}) = w_{i₀}2^{-m} ≥ 2^{-m}`. So the half-open strips are disjoint.

## Implementation notes
* `N = 2 ^ m`, and the `j`-th line is `y = ∑_{i < m} εᵢ 2⁻ⁱ⁻¹ (t - i / m)`, where `ε` are the binary digits of `j` (`finFunctionFinEquiv`, `kakeyaDigit`).
* The measure of a strip is computed with `volume_setOf_sub_mem` (a shear preserves the measure). The union over `[0, 1]` has measure at most `4 / m`.
