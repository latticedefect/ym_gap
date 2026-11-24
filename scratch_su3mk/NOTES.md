# The heat-kernel Migdal–Kadanoff model at SU(3) (2026-11-24)

Laboratory for `YMGap/SU3Group.lean`. Tom, 2026-11-24: "what about su3?", then "Yes, do both" (make `SU(3)` a simple
`GaugeGroup`; redo the 1.030 check at `SU(3)`). Run: `sage -python su3mk.py` (numpy); output `su3mk.out`.

1. **Their Casimir at SU(3)** from the structure constants `brk` of the Lean file: `tr(ad_{A₀₁}²) = −12`,
   `‖A₀₁‖² = 2/3` in `−(1/3) tr(XY)`, Casimir `18 = 2N²`, `slope = 33/(4π²) = 0.8359`. Proved in Lean
   (`casimir₃`, `slope₃`).
2. **The matched start `A₃ = 6`.** Their price `1 − Re tr u/3 ≈ |X|²/3` with `|X|² = −½ tr X²`, the heat kernel
   `≈ e^{−|X|²/c}`: `c₀ = 3/β = 6/b`. At `SU(N)`, `A_N = 2N`. Not computed numerically (a Taylor coefficient).
3. **The gain `κ₃ = 3/16`.** The MK map of the heat kernel `w_c = Σ d_λ e^{−c C₂(λ)} χ_λ`: bond moving `w_c⁴`,
   decimation of four, projected on the family by the fundamental character, `e^{−C_F R} = ⟨Re χ_F/N⟩⁴`. On the torus
   `w_c = j e^{−|H|²/c}` up to images of size `e^{−π²/c}` (`j = Π (α/2)/sin(α/2)`), Haar `Π sin²(α/2)`; quadrature on
   a grid in the Cartan plane. The check column reproduces `⟨χ_F/N⟩ = e^{−C_F c/4}` of the heat measure at `c/4` to
   `10⁻¹⁵`.

| `c` | SU(2): `(R − c)/c²` | SU(3): `(R − c)/c²` |
|---|---|---|
| 0.4 | 0.134035 | 0.208762 |
| 0.2 | 0.129334 | 0.197459 |
| 0.1 | 0.127124 | 0.192329 |
| 0.05 | 0.126052 | 0.189878 |
| 0.02 | 0.125418 | 0.188443 |
| 0.01 | 0.125209 | 0.187970 |

The limits are `1/8` and `3/16`: `κ_N = N/16` (the second-order computation of `SU3Group`'s docstring:
`Var(|X|²)/4 = (N² − 1)c²/128` against `C_F = (N² − 1)/(2N)`). The gain decreases to its limit as `c → 0`, so a
gain `R(c) ≥ c + κc²` valid on any `(0, c_s]` has `κ ≤ 3/16` at `SU(3)` (`1/8` at SU(2), `MixCount.kappa_le`).

4. **The ratio** `2 log 2 · slope_N/(A_N κ_N) = 44 log 2/(3π²) = 1.030047` at SU(2), SU(3), SU(4), SU(5) and at
   `SO(3) × ℤ/2` in `U(7)` (`A = 7/2`): `A_N κ_N = N²/8` and `slope_N = 11N²/(12π²)` scale together. The 3% is the
   Migdal–Kadanoff one-loop coefficient against the true one, the same at every `SU(N)`.
