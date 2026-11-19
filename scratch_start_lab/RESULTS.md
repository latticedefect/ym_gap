# Start lab: is there a start of the induction on exact small tori, and which quantity binds? (2026-11-18)

Lab numbers for finite groups (Z2, Q8, 2T, Z3, Δ(27)) on tori with one site across the sheet. They are not proofs, and
they say nothing directly about SU(2) at weak coupling or in four large dimensions. The section *What the numbers do not
say* at the end lists the limits.

## The question

`PLAN.md`, "How it closes against their proof … (2026-11-18)", item 5: "One scale: a torus where `Φ` and the no-flux
defect are small, at the scale where their RG stops (level 0, `bar ≥ 8.9·10⁵`), and the defects `R_k` controlled along
the chain from there." The steps of the induction are proved (`TorusTwist.xvortexDeficit_double_a`, `_double_i`,
`_quad`, `_chain`). Its start is open. Here we measure, on exact tori, whether a start with positive margin exists and
which quantity stops it.

The quantities are the ones in the Lean (`TorusTwist.xvortexDeficit`, `FluxSplit.noFlux`):

* `Φ(x) = 1 − (1/q) Σ_k Z_twisted(z^k; x)/Z(x)`, with the twist on the sheet of the plane `(i, a)` (`xsheetTwist`, corner
  `(x_i, x_a) = (−1, −1)`) and `z = −1` for Q8, 2T and Z2, `z = ω` for Z3 and Δ(27);
* `Z₀ = (1/q) Σ_k Z_twisted(z^k)`, so that `Φ = 1 − Z₀/Z`;
* `d(L) = 2 log Z(L) − log Z(2L)` and `d₀(L) = 2 log Z₀(L) − log Z₀(2L)`, where `L` is the period along `a`, the time
  circle, which is also the cut;
* the margin of the time chain `m(L₀, K) = −log Φ(L₀) − Σ_{k<K} 2^{−k−1} d(2^k L₀)`, with the time letter
  `p = exp(−m/L₀)`.

## What was computed

* **Geometry.** The torus is `(p_i, 1, 1; L)`: a slice `p_i × 1 × 1` across the time axis `a`, with `p_i = 1, 2, 4`, and
  time period `L`. The slice axis 0 is the Lean's `i`. Axes 1 and 2 are the sheet's own directions `j, k`. The twist
  lies on a plane that contains the cut, so it is the insertion of the centre symmetry `U_0` (the `i`-links at `x_i = −1`
  multiplied by `z`) into the trace: `Z_twisted(z^k; L) = tr(U_0^k T^L)`. This is the content of the Lean's
  `xtwistZ_eq_twTrace`. It follows that `Z₀ = tr(P₀ T^L)` and `Φ = Z_e/Z`, with `Z_e` the trace over the states that carry
  electric flux along `i`.
* **Method.** `T` commutes with `U_0`, so the code diagonalises the no-flux block and the `q − 1` flux blocks of `T`
  separately, and no cancellation occurs between sectors. Let `λ` be the vacuum eigenvalue, and define
  `E₀(L) = Σ_{no-flux, excited} (λ_j/λ)^L` and `Se(L) = Σ_{flux} (λ_j/λ)^L`. Then `Φ = Se/(1 + E₀ + Se)`. Every `L` is
  exact, including `2^K L₀` for `K` up to 60. On the slices `1×1×1` and `2×1×1`, a full diagonalisation also splits the
  populations by the flux along all three directions (`U_0`, `U_1`, `U_2`).
* **Runs.**
  * Z2: slices `1×1×1` (8 states), `2×1×1` (64), `4×1×1` (4096).
  * Q8: `1×1×1` (176 conjugation orbits) and `2×1×1` (8960 gauge orbits), the latter run once.
  * 2T: `1×1×1` (1312 orbits).
  * Z3: `1×1×1` and `2×1×1` (27 and 243 orbits).
  * Δ(27): `1×1×1` (2835 orbits).
  * Couplings: `β = 0.1, 0.25, 0.5, 1, 2, 3, 4, 6, 8`, plus 0.44 for Z2. Periods `L = 1…16`. Margins at
    `L₀ = 1, 2, 4, 8, 16` with `K = 1, 2, 3, 4, 8, 16, ∞`. `L*` is the least `L₀` with a positive margin for every `K`.
  * As the task asked, 2T on `2×1×1` was not run.
* **Files.**
  * `torus4.py`: a frozen copy of their code. It contains `ell_exchange.py` and `ell_kappa.py` at `02841f120`,
    `ell_q8_211.py` at `56445fc3e`, and `ell_delta27.py` at `19a1150a8`, taken by `git show`, with two renames.
  * `start_test.py`: the run.
  * `start_test.out`: the main run, 91 s, 1.6 GB.
  * `start_test_q8_211.out`: Q8 on `2×1×1`, 294 s, 5.5 GB peak. The resource usage is in the `.time` files.
  * `start_test_*_spectra.npz`: the block spectra, from which every number below can be recomputed.
  * `swap_check.py` and `swap_check.out`.
  * `flat_count.py` and `flat_count.out`: the classes of commuting triples.
* **Interpreter.** `research_tools/python/bin/python3` (Python 3.12, numpy 2.5.4). `/usr/bin/python3` has no numpy.

## Sanity checks

* **Their receipts.** `torus4.py` reproduces every digit printed in their `.out` files that was compared:
  * `ell_exchange.out`: Z2 `2×1×1` at β 0.44, Q8 `1×1×1` at β 1, 2T at β 4, with `L = 1…4`;
  * `ell_delta27.out`: Δ(27) at β 4;
  * `ell_q8_211.out`: Q8 `2×1×1` at β 1, `L = 1, 2`.
* **Brute force.** The sum over every configuration was compared with the spectra on these tori:
  * Z2: `1×1×1×3`, `2×1×1×2`, `4×1×1×1`;
  * Q8: `1×1×1×1`, `1×1×1×2`, `2×1×1×1` (8^8 configurations);
  * 2T: `1×1×1×1`;
  * Z3: `1×1×1×2`, `2×1×1×1`;
  * Δ(27): `1×1×1×1`.

  `Z` and `Z_twisted(z)` agree to at most 5·10⁻¹⁴ relative, and `Φ` to 3·10⁻¹⁶.
* **Matrix powers.** Traces by matrix powers are sums of positive terms. Against them, the spectra give `Z` and `Z₀` to
  8·10⁻¹⁴ and `Φ` to 2·10⁻¹⁴, in all 84 cases. `T` is `U_0`-invariant to 7·10⁻¹⁶. The closed form at `K = ∞` matches
  `K = 60` to 9·10⁻¹⁶.
* **The Lean inequalities hold on every number, with room.** The worst value of `log(LHS/RHS)` over all cases is:
  * `double_a`, on the matrix-power numbers, with `L = 1…8` (or `1…4` / `1…2` on the large slices): −9.0·10⁻⁵;
  * `double_i`, for `(1,1,1)→(2,1,1)` and `(2,1,1)→(4,1,1)` over `L = 1…16`: −0.039;
  * `quad`: −0.26.
* **The exchange of `i` and `a`** (`xvortexDeficit_swap`) holds across kernels. For example, `Φ(2×1×1; L=1)` equals
  `Φ(1×1×1; L=2)` for Z2, Z3 and Q8, and the analogous pairs hold for Z2 on `4×1×1`. The worst relative difference is
  7·10⁻¹³ (`swap_check.out`).
* **Z2 on `1×1×1` is exact in closed form.** The slice is three independent Ising links, so `Φ(L) = t^L/(1 + t^L)` with
  `t = tanh β`, and `m(L₀, ∞) = −L₀ log t − 2 log(1 + t^{L₀})`. The run reproduces both to 10⁻¹⁵. It also reproduces
  `L* = ⌈0.76449/(−log tanh β)⌉` at every β.

## Two identities the numbers obey: the chain's defects telescope

These are algebra on the definitions. They are checked numerically (the `K = 60` column, and the area chain to 10⁻¹⁶).
Whether the Lean states them was not checked.

1. **Time chain.** `Σ_{k<K} 2^{−k−1} d(2^k L₀) = log Z(L₀) − 2^{−K} log Z(2^K L₀)`. It follows that
   `m(L₀, K) = −log Z_e(L₀) + 2^{−K} log Z(2^K L₀)`, which decreases in `K` to
   **`m(L₀, ∞) = −log Se(L₀) = −log(Z_e(L₀)/λ^{L₀})`**. The chain's bound is therefore exactly
   `Z_e(2^K L₀) ≤ Z_e(L₀)^{2^K}`.

   Split along the flux: `m(L₀, ∞) = log((1 − Φ)/Φ) − δ₀`, where `δ₀ = log(Z₀(L₀)/λ^{L₀})` is the no-flux defect summed
   along the whole chain. The full defect is `δ = δ₀ − log(1 − Φ)`, and its flux part is a function of `Φ` alone.

2. **Area chain** (`xvortexDeficit_chain`, doubling `i` and then `a` at each step). The step factor satisfies
   `log R_k = 4 log Z(x_k) − log Z(x_{k+1})`, because the intermediate torus `y_k` cancels. Hence
   `m_A(L₀, K) = −log Z_e(x₀) + 4^{−K} log Z(x_K)`, which also decreases in `K`.

So the start is one inequality on the start torus. The flux sector's weight, measured against the vacuum alone (or
against the bulk free energy, for the area chain), must be below one. "The defects controlled along the chain" is not a
separate input: the defects sum to the free-energy offset of the start torus.

## Results

**Table A. Time chain, slice `1×1×1`.** Each cell is `m(1, ∞)` / `m(4, ∞)` / `L*`.

| β | Z2 | Q8 | 2T | Z3 | Δ(27) |
|---|---|---|---|---|---|
| 0.1 | +2.12 / +9.22 / 1 | +3.37 / +14.21 / 1 | +3.54 / +14.56 / 1 | +2.08 / +11.20 / 1 | +4.12 / +19.30 / 1 |
| 0.25 | +0.97 / +5.62 / 1 | +2.04 / +9.93 / 1 | +2.39 / +10.60 / 1 | +0.87 / +7.41 / 1 | +2.70 / +14.59 / 1 |
| 0.5 | +0.01 / +3.00 / 1 | +0.77 / +6.54 / 1 | +1.30 / +7.39 / 1 | −0.26 / +4.50 / 2 | +1.25 / +10.42 / 1 |
| 1 | −0.86 / +0.51 / 3 | −0.82 / +3.35 / 2 | −0.15 / +4.00 / 2 | −1.53 / +1.48 / 3 | −0.78 / +5.98 / 2 |
| 2 | −1.31 / −1.10 / 21 | −2.52 / +0.14 / 4 | −2.01 / +0.99 / 3 | −2.55 / −1.61 / 10 | −3.54 / +1.70 / 3 |
| 3 | −1.38 / −1.35 / 155 | −3.23 / −1.97 / 11 | −3.06 / −0.41 / 6 | −2.81 / −2.58 / 44 | −5.11 / −1.76 / 7 |
| 4 | −1.38 / −1.38 / 1140 | −3.52 / −3.01 / 29 | −3.69 / −1.41 / 10 | −2.87 / −2.82 / 197 | −5.86 / −4.35 / 19 |
| 6 | −1.39 / −1.39 / 62213 | −3.67 / −3.59 / 214 | −4.34 / −3.13 / 27 | −2.89 / −2.89 / 3938 | −6.31 / −6.08 / 156 |
| 8 | −1.39 / −1.39 / 3.4·10⁶ | −3.69 / −3.68 / 1578 | −4.61 / −4.11 / 72 | −2.89 / −2.89 / 79080 | −6.38 / −6.35 / 1195 |

**Table B. Time chain on the larger slices.** Each cell is `m(1, ∞)` / `m(4, ∞)` / `L*`.

| slice | β 0.1 | 0.25 | 0.5 | 1 | 2 | 3 | 4 | 6 | 8 |
|---|---|---|---|---|---|---|---|---|---|
| Z2 2×1×1 | +4.23/+18.45/1 | +1.96/+11.22/1 | +0.28/+5.71/1 | −0.84/+0.94/3 | −1.31/−1.09/19 | −1.38/−1.35/140 | −1.38/−1.38/1033 | −1.39/−1.39/56407 | −1.39/−1.39/3.1·10⁶ |
| Z2 4×1×1 | +8.46/+36.89/1 | +3.91/+22.45/1 | +0.80/+11.35/1 | −0.50/+2.97/2 | −1.24/−0.80/10 | −1.37/−1.31/70 | −1.38/−1.38/517 | −1.39/−1.39/28204 | −1.39/−1.39/1.5·10⁶ |
| Z3 2×1×1 | +4.86/+23.09/1 | +2.43/+15.52/1 | +0.27/+9.61/1 | −1.61/+2.85/3 | −2.60/−1.68/10 | −2.82/−2.62/44 | −2.88/−2.83/195 | −2.89/−2.89/3904 | −2.89/−2.89/78404 |
| Q8 2×1×1 | +6.98/+29.49/1 | +4.56/+22.08/1 | +2.23/+16.25/1 | −0.66/+9.36/2 | −2.56/+1.34/3 | −3.17/−1.56/7 | −3.48/−2.85/18 | −3.66/−3.57/125 | −3.68/−3.67/918 |

**Table C. The time letter `Φ(L)^{1/L}` on the `1×1×1` slice.** The asymptotic ratio is the top flux eigenvalue over
`λ`.

| group | β | L=1 | L=4 | L=16 | asymptotic ratio | flux gap | Φ(16) |
|---|---|---|---|---|---|---|---|
| Z2 | 0.25 | 0.197 | 0.245 | 0.245 | 0.2449 | 1.407 | 1.7·10⁻¹⁰ |
| Z2 | 1 | 0.432 | 0.708 | 0.761 | 0.7616 | 0.272 | 1.3·10⁻² |
| Z2 | 4 | 0.500 | 0.841 | 0.957 | 0.9993 | 0.0007 | 0.497 |
| Q8 | 0.25 | 0.093 | 0.084 | 0.084 | 0.0836 | 2.482 | 5.7·10⁻¹⁸ |
| Q8 | 1 | 0.341 | 0.422 | 0.427 | 0.4273 | 0.850 | 1.2·10⁻⁶ |
| Q8 | 4 | 0.435 | 0.810 | 0.940 | 0.9694 | 0.031 | 0.369 |
| 2T | 1 | 0.313 | 0.363 | 0.366 | 0.3659 | 1.006 | 1.0·10⁻⁷ |
| 2T | 4 | 0.489 | 0.807 | 0.908 | 0.9296 | 0.073 | 0.213 |
| Z3 | 1 | 0.518 | 0.615 | 0.561 | 0.5372 | 0.622 | 9.6·10⁻⁵ |
| Z3 | 4 | 0.665 | 0.901 | 0.973 | 0.9926 | 0.0074 | 0.640 |
| Δ(27) | 1 | 0.371 | 0.224 | 0.197 | 0.1887 | 1.668 | 5.2·10⁻¹² |
| Δ(27) | 4 | 0.614 | 0.877 | 0.933 | 0.9297 | 0.073 | 0.328 |

**Table D. The area chain.** It starts from `x₀ = (1,1,1; L₀)`. Z2 is computed to `K = 2` (through `4×1×1`); Q8 and Z3
only to `K = 1`. Each cell is `m_A(L₀, K)`, which decreases in `K`. The last column gives the time-chain margins
`m(L₀, ∞)` at `L₀ = 1 / 2 / 4` for comparison.

| β | Z2 L₀=1 (K=1/2) | Z2 L₀=2 | Z2 L₀=4 | Q8 L₀=1/2/4 (K=1) | Z3 L₀=1/2/4 (K=1) | Z2 time chain |
|---|---|---|---|---|---|---|
| 0.1 | +1.95/+1.93 | +4.23/+4.21 | +8.50/+8.46 | +3.31/+6.98/+13.97 | +1.90/+4.86/+10.44 | +2.12/+4.59/+9.22 |
| 0.25 | +0.67/+0.55 | +1.97/+1.84 | +4.15/+3.91 | +1.85/+4.56/+9.17 | +0.47/+2.43/+5.69 | +0.97/+2.70/+5.62 |
| 0.5 | −0.20/−0.48 | +0.39/+0.10 | +1.27/+0.82 | +0.34/+2.23/+4.68 | −0.77/+0.30/+1.76 | +0.01/+1.16/+3.00 |
| 1 | −0.69/−1.03 | −0.50/−0.79 | −0.15/−0.42 | −1.47/−0.56/−0.22 | −1.67/−1.25/−0.79 | −0.86/−0.37/+0.51 |
| 2 | −0.85/−1.24 | −0.83/−1.21 | −0.79/−1.15 | −2.43/−2.14/−1.68 | −2.01/−1.94/−1.77 | −1.31/−1.24/−1.10 |
| 8 | −0.87/−1.26 | −0.87/−1.26 | −0.87/−1.26 | −2.56/−2.56/−2.56 | −2.07/−2.07/−2.07 | −1.39/−1.39/−1.39 |

**Table E. What the failing margin is made of.** Slice `1×1×1`, `L₀ = 1`. The weights are populations in units of the
vacuum at period `L₀`:

* `E000`: no flux in any direction, excited;
* `E0x`: no flux along `i`, but flux along `j` or `k`;
* `Si0`: flux along `i` only;
* `Six`: flux along `i` together with flux along `j` or `k`.

So `E₀ = E000 + E0x`, `Se = Si0 + Six`, `m(1, ∞) = −log(Si0 + Six)`, `h = log((1 − Φ)/Φ)`, and `δ₀ = log(1 + E₀)`.

| group | β | Φ(1) | m(1,∞) | h | δ₀ | E000 | E0x | Si0 | Six | −log Si0 |
|---|---|---|---|---|---|---|---|---|---|---|
| Z2 | 1 | 0.432 | −0.86 | +0.27 | 1.13 | 0 | 2.10 | 0.76 | 1.60 | +0.27 |
| Z2 | 2 | 0.491 | −1.31 | +0.04 | 1.35 | 0 | 2.86 | 0.96 | 2.75 | +0.04 |
| Z2 | 8 | 0.500 | −1.39 | 0.00 | 1.39 | 0 | 3.00 | 1.00 | 3.00 | 0.00 |
| Q8 | 1 | 0.341 | −0.82 | +0.66 | 1.48 | 1.32 | 2.09 | 0.77 | 1.51 | +0.26 |
| Q8 | 2 | 0.422 | −2.52 | +0.32 | 2.83 | 6.42 | 9.57 | 3.24 | 9.16 | −1.18 |
| Q8 | 8 | 0.435 | −3.69 | +0.26 | 3.95 | 20.9 | 29.9 | 9.97 | 29.9 | −2.30 |
| 2T | 1 | 0.313 | −0.15 | +0.79 | 0.94 | 0.30 | 1.27 | 0.51 | 0.66 | +0.68 |
| 2T | 2 | 0.452 | −2.01 | +0.19 | 2.21 | 1.89 | 6.19 | 2.17 | 5.32 | −0.78 |
| 2T | 8 | 0.492 | −4.61 | +0.03 | 4.65 | 27.5 | 75.5 | 25.2 | 75.5 | −3.23 |
| Z3 | 1 | 0.518 | −1.53 | −0.07 | 1.46 | 0 | 3.30 | 1.07 | 3.55 | −0.07 |
| Z3 | 2 | 0.634 | −2.56 | −0.55 | 2.01 | 0 | 6.44 | 1.73 | 11.1 | −0.55 |
| Z3 | 8 | 0.667 | −2.89 | −0.69 | 2.20 | 0 | 8.00 | 2.00 | 16.0 | −0.69 |
| Δ(27) | 1 | 0.371 | −0.78 | +0.53 | 1.31 | 0.97 | 1.73 | 0.60 | 1.58 | +0.51 |
| Δ(27) | 2 | 0.562 | −3.54 | −0.25 | 3.29 | 8.02 | 17.7 | 4.89 | 29.4 | −1.59 |
| Δ(27) | 8 | 0.617 | −6.38 | −0.48 | 5.90 | 103 | 261 | 65.3 | 523 | −4.18 |

**The verdicts.** The rule, printed per case in the `.out` files, is:

* "start" when `m(L₀, ∞) > 0`;
* otherwise "Φ" when `Φ(L₀)` exceeds half its ceiling `(q − 1)/(2q)`, and "d₀" when it does not;
* a suffix "/jk" or "/glue" says whether the no-flux excited weight is mostly flux along `j, k` or mostly the sector with
  no flux at all.

| group | slices | the start holds at L₀ = 1 | needs L₀ = 2–4 | needs L₀ ≫ 4 | verdict where it fails |
|---|---|---|---|---|---|
| Z2 | 1×1×1, 2×1×1, 4×1×1 | β ≤ 0.5 (exactly β < 0.5044 on 1×1×1) | β = 1 | β ≥ 2 (L* = 21, 155, 1140, 6·10⁴, 3·10⁶ at β 2–8) | Φ/jk at every failing (β, L₀) |
| Q8 | 1×1×1, 2×1×1 | β ≤ 0.5 | β = 1, 2 | β ≥ 3 (L* 7 … 1578) | Φ/jk; d₀ on 2×1×1 at β 1, L₀ 1 (Φ = 0.17, δ₀ = 2.27) |
| 2T | 1×1×1 | β ≤ 0.5 | β = 1, 2 | β ≥ 3 (L* 6, 10, 27, 72) | Φ/jk |
| Z3 | 1×1×1, 2×1×1 | β ≤ 0.25 (and 0.5 on 2×1×1) | β = 0.5, 1 | β ≥ 2 (L* 10 … 79080) | Φ/jk; d₀/jk on 2×1×1 at β 1, L₀ 2 (m = −0.001) |
| Δ(27) | 1×1×1 | β ≤ 0.5 | β = 1, 2 | β ≥ 3 (L* 7 … 1195) | Φ/jk |

## Conclusions

1. **A start with positive margin exists on every torus tested, at strong coupling.**
   * At `L₀ = 1` the time chain's margin is positive for β ≤ 0.5 for Z2, Q8, 2T and Δ(27), and for β ≤ 0.25 for Z3 (β ≤ 0.5
     on Z3's `2×1×1`), on every slice.
   * At larger β a start exists once the time period is long enough. The required period `L*` grows like the inverse
     flux gap. For the finite groups this is exponential in β: for Z2, `L* ≈ 0.38 e^{2β}`, which is 21 at β 2 and 3.4·10⁶
     at β 8.
   * At `L*` the letter `p = exp(−m/L*)` is close to one, for example 0.9996 for Z2 at β 2.
2. **The defects along the chain are not an independent input.** They telescope to `log Z(L₀) − L₀ log λ` for the time
   chain and to `log Z(x₀) − lim 4^{−K} log Z(x_K)` for the area chain. The margin of the whole time chain is
   `−log(Z_e(L₀)/λ^{L₀})`. The start fails exactly when the flux sector's weight at period `L₀`, in units of the vacuum,
   is at least one.
3. **Which binds.**
   * At every failing point except two, `Φ(x₀)` is above half its ceiling: the flux sector is nearly degenerate with
     the vacuum. The exceptions are Q8 on `2×1×1` at β 1, `L₀ = 1`, and the marginal Z3 `2×1×1` case.
   * For `q = 2` the term `log((1 − Φ)/Φ)` is never negative. What turns the sign there is the no-flux defect `δ₀`.
   * At every failing point that was split by direction, `δ₀` is carried mostly by flux along the other two directions
     `j, k` (`E0x > E000`), not by excitations without any flux.
   * For the abelian groups on `1×1×1` there are no such excitations at all: `E000 = 0`.
   * At large β every state of a frozen finite group becomes degenerate with the vacuum. These states are the
     conjugation classes of flat slice configurations (commuting triples, `flat_count.out`): 8 for Z2, 27 for Z3, 92
     for Q8, 244 for 2T and 963 for Δ(27). The total weight `1 + E₀ + Se` at β 8 is 8, 27, 91.7, 205 and 953, still rising toward those
     counts for 2T and Δ(27).
   * For the non-abelian groups part of this weight lies in the sector without any flux: `E000` is 20.9 for Q8, 27.5 for
     2T and 103 for Δ(27).
   * The margin at large β is therefore `−log` of the number of flux-sector classes: `−log 4` for Z2, `−log 18` for Z3,
     `−log 40` for Q8.
4. **The flux along `i` alone is not what kills the Z2 start.** Restricted to flux along `i` with none along `j, k`, the
   margin is `−log Si0`. For Z2 on `1×1×1` that is exactly `−L₀ log tanh β` (from the closed form), positive at every β
   and vanishing as β → ∞.
   * For Z3 it tends to `−log 2`, because there are two flux values.
   * For Q8, 2T and Δ(27) it is negative from β ≈ 2: −1.18, −0.78 and −1.59 at β 2 with `L₀ = 1`.
   * The three-direction split of the flux sectors is not written in the Lean (`FluxSplit`, "What it does not do").
5. **`Φ` falls exponentially in the period at every β on these tori.** The rate is the flux gap.
   * At strong coupling `Φ(L)^{1/L}` reaches the asymptotic ratio by `L ≈ 4`.
   * The ratio falls with the flux's length along `i`. For Z2 and Z3 the ratio on `2×1×1` is exactly the square of the
     `1×1×1` value. For Q8 it is below the square (0.0853 against 0.4273² = 0.183 at β 1).
   * At large β the ratio approaches one: 0.9993 for Z2 at β 4, 0.9959 for Q8 at β 6, 0.9907 for 2T at β 8. For
     `L ≤ 16`, `Φ` then stays near its frozen value (Z2 1/2, Z3 2/3, Q8 40/92 = 0.435, Δ(27) 0.617), so `Φ(L)^{1/L}`
     reflects the ceiling and not the gap.
6. **The area chain is harder than the time chain.**
   * For Z2 at `K = 2` the area margin is positive at `L₀ = 1` only up to β 0.25, and at `L₀ = 2, 4` up to β 0.5.
     Every `L₀ ≤ 4` fails from β 1 on.
   * For Q8 and Z3 at `K = 1` the area margin is negative from β 1 at every `L₀ ≤ 4`.
   * The margin decreases in `K`, so these values bound the infinite area chain from above. A negative value is final; a
     positive one at `K ≤ 2` is not.
7. **The proved steps hold on every number with room.** This covers `double_a`, `double_i`, `quad`, the `i`/`a` swap,
   and the chain bound `log Φ(x_K) ≤ …`.

## What the numbers do not say

* They are for finite groups on tori with a one-site cross-section in `j, k`, with `p_i ≤ 4`. They are not SU(2) and not
  four large dimensions. They say nothing at their coupling `bar ≥ 8.9·10⁵`.
* Finite groups freeze at large β. The flux sectors become degenerate flat sectors whose splitting is a tunnelling
  amplitude, so `L*` grows like `e^{cβ}` and `Φ` tends to a frozen ceiling. SU(2) at weak coupling has a continuum of
  flat connections and no such freezing. The large-β rows describe the finite groups, not the continuum limit.
* A positive margin at small β is a strong-coupling statement. It is the regime where the bare letter is small.
* The finite-`K` area margins for Q8 and Z3 (`K = 1`) and for Z2 (`K = 2`) do not settle the infinite area chain when
  they are positive.
* The telescoping identities are elementary algebra checked on numbers. They were not looked for in the Lean, and they
  are not Lean statements here.
* Nothing here bounds `Φ` or the defects on any torus in general, and nothing in the Lean changed.

## Reproduce

```
cd ym_gap/scratch_start_lab
../../research_tools/python/bin/python3 start_test.py main   > start_test.out          # about 90 s, 1.6 GB
../../research_tools/python/bin/python3 start_test.py q8_211 > start_test_q8_211.out   # about 300 s, 5.5 GB; check memory first
../../research_tools/python/bin/python3 swap_check.py        > swap_check.out
../../research_tools/python/bin/python3 flat_count.py        > flat_count.out
```
