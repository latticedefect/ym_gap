import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.CharZero.Defs

/-!
# `HagedornGibbsBias` — the free Hagedorn points on `S³` are the two Gibbs biases of §4.5.2d

## The claim (Chapter 4 §4.5.2d, addendum of 2026-11-16; Chapter 5 §5.5.5)

A free gauge theory on `ℝ × S³` has a single-letter partition function `z(x)`, `x = e^{−β}`, and its
Hagedorn point is the first zero of `1 − z`. For the gauge field alone
`z_V(x) = 2x²(3 − x)/(1 − x)³`; for `𝒩 = 4` super Yang–Mills the same function in `y = √x`
(*The Hawking–Page transition at weak coupling*, hexagon:2611.00175v1, eqs. (9), (14)–(15), §8.2).

* `1 − z_V = (1 + x)(1 − 4x + x²)/(1 − x)³` (`letter_poly_gauge`); the root in `(0, 1)` is `2 − √3`
  (`hagedorn_root_sqrt3`).
* In `t = tanh(β/2) = (1 − x)/(1 + x)`: `1 − z_V = (3t² − 1)/(2t³)` (`letter_tanh_form`), so the Hagedorn
  point is `tanh(β/2) = 1/√3` (`tanh_at_sqrt3`). With `cos θ = 1/√3` the two-state odds
  `(1 + cos θ)/(1 − cos θ)` are `2 + √3` (`gibbs_odds_111`): row one of the table of §4.5.2d.
* The decoupled sectors `su(1|2)` and `su(1,1|1)` have `1 − z = (1 + y)(1 − y − y²)` up to the
  denominator (`letter_poly_su12`, `letter_poly_su111`); the root is `y = 1/φ`
  (`hagedorn_root_golden`), and there `tanh(β/2) = 1/√5` (`golden_sqrt5`, `tanh_at_golden`): row two.
* `su(2|3)` and `su(1,1|2)`: `1 − z = (1 + y)²(1 − 2y)`, the walk determinant of the triangle
  (`letter_poly_su23`, `letter_poly_su112`).
* Reflection: `z(y) + z(1/y) = 2` (`letter_reflection`, stated without division for `y·w = 1`).
* The letter function resolved by Hopf charge,
  `z(y, θ) = y²[6(1 + y²) + 16y cos θ + 2(3 − y²)y² cos 2θ]/(1 − y²)³`, reduces to `z(y)` at `θ = 0`
  and to `z(−y)` at `θ = π` (`hopf_closed_form_zero`, `hopf_closed_form_pi`); at `θ = 5π/6` it equals
  one at `y² = 1/3` (`hopf_five_sixths`).
* The number of `𝒩 = 4` letters at energy `k/2` is `6·C(k,2) − 2·C(k−1,2) = 2(k² − 1)`
  (`letter_count`).
* Dynkin walk determinants: `det(1 − y·A(A₄)) = (1 − y − y²)(1 + y − y²)`, the golden Hagedorn
  factor times the orbit-a factor of `det(1 − u·B₂(167))` (`dynkin_A4_split`, `orbit_a_det`);
  `det(1 − y·A(E₆)) = (1 − y²)(1 − 4y² + y⁴)` (`dynkin_E6_split`).
* The two-state odds are the ratio of the holonomy eigenvalue density at antipodal angles when
  `u₁ = ½` (`antipodal_density`).
* `𝒩 = 4` is the gauge field at half the inverse temperature: the trace `4` doubles to `14`
  (`chebyshev_doubling`); `su(1,2|3)` (content inferred): `letter_poly_su123`.
* The quartic coefficient of the `k`-letter model at its Hagedorn point is `−(1 − 1/k²)·G̃²`
  (`quartic_closed_form`; the inputs `Q₄`, `c₃` are computed by the engine, not formalised).
* With one hypermultiplet per edge of a `d`-regular graph the quartic coefficient per vertex is
  `−(d+1)/(d²(d−1))·G̃²`, that is `−2/9` on a 3-regular graph (`hyper_quartic_closed_form`).
* The backtrack family: the Eisenstein factor at its Ihara end, and the golden point `t = 1/φ` where
  the determinant is `det(1 − zB + z²)` and the Hagedorn point is `1/φ²` (`bartholdi_ihara_end`,
  `bartholdi_golden`, `golden_hagedorn_quartic`).
* The backtrack family at every coupling: the Eisenstein factor factorises, giving the Hagedorn point
  `1/(d−1+t)`, and the algebra of `b(t)` (`backtrack_eisenstein_factor`,
  `strong_exchange_denominator`, `b_line_degree_three`).
* The ordered phase: the uniform saddle `12zr(1 − r) = 1` (`ordered_saddle`) and the sign of the
  radial Eisenstein Hessian, which is `3z(2r − 1)/(1 − r) ≥ 0` for `r ≥ ½`
  (`ordered_radial_eisenstein`).

## Tier discipline

- Every statement below is a polynomial identity: **theorem-grade**.
- That `z_V`, the sector letter contents and the Hopf-charge resolution are the stated functions is
  taken from the paper and from the oscillator construction; it is not formalised here.
- "The Hagedorn points are the Gibbs biases": the numbers and their type (odds of one energy step)
  agree exactly; a common mechanism is **not** proved. *[identification]*

## Checked

Single file, against Mathlib only (no `Framework` import, no `sage` tactic). Not yet imported from
`Framework.lean`.
-/

namespace Framework.Substrate.HagedornGibbsBias

section CommRing

variable {R : Type*} [CommRing R]

/-! ### The letter polynomials -/

/-- The gauge-field letter function `z_V = 2x²(3−x)/(1−x)³`: numerator of `1 − z_V`.
The same identity in `y = √x` is the `𝒩 = 4` one. -/
theorem letter_poly_gauge (x : R) :
    (1 - x) ^ 3 - 2 * x ^ 2 * (3 - x) = (1 + x) * (1 - 4 * x + x ^ 2) := by ring

/-- `su(1|2)`: two scalars and one fermion, `z = 2y² + y³`. -/
theorem letter_poly_su12 (y : R) :
    1 - 2 * y ^ 2 - y ^ 3 = (1 + y) * (1 - y - y ^ 2) := by ring

/-- `su(1,1|1)`: `z = (y² + y³)/(1 − y²)`; the same golden factor. -/
theorem letter_poly_su111 (y : R) :
    (1 - y ^ 2) - (y ^ 2 + y ^ 3) = (1 + y) * (1 - y - y ^ 2) := by ring

/-- `su(2|3)`: three scalars and two fermions, `z = 3y² + 2y³`; `(1+y)²(1−2y) = det(1 − y·A(K₃))`. -/
theorem letter_poly_su23 (y : R) :
    1 - 3 * y ^ 2 - 2 * y ^ 3 = (1 + y) ^ 2 * (1 - 2 * y) := by ring

/-- `su(1,1|2)`: `z = (2y² + 2y³)/(1 − y²)`; the same factor as `su(2|3)`. -/
theorem letter_poly_su112 (y : R) :
    (1 - y ^ 2) - (2 * y ^ 2 + 2 * y ^ 3) = (1 + y) ^ 2 * (1 - 2 * y) := by ring

/-- The number of `𝒩 = 4` letters at energy `k/2`: `6·C(k,2) − 2·C(k−1,2) = 2(k² − 1)`. -/
theorem letter_count (k : R) :
    3 * k * (k - 1) - (k - 1) * (k - 2) = 2 * (k ^ 2 - 1) := by ring

/-! ### Reflection `β ↦ −β` -/

/-- `z(y) + z(1/y) = 2` for `z(y) = 2y²(3−y)/(1−y)³`, cleared of denominators with `w = 1/y`. -/
theorem letter_reflection (y w : R) (h : y * w = 1) :
    2 * y ^ 2 * (3 - y) * (1 - w) ^ 3 + 2 * w ^ 2 * (3 - w) * (1 - y) ^ 3
      = 2 * ((1 - y) ^ 3 * (1 - w) ^ 3) := by
  linear_combination
    (2 * y ^ 2 * w ^ 2 - 6 * y ^ 2 * w - 6 * y * w ^ 2 + 20 * y * w - 6 * y - 6 * w + 2) * h

/-! ### The Hagedorn point as a polarisation -/

/-- With `t = (1−x)/(1+x) = tanh(β/2)`: `1 − z_V = (3t² − 1)/(2t³)`, cleared of denominators. -/
theorem letter_tanh_form (x t : R) (h : x * (1 + t) = 1 - t) :
    2 * t ^ 3 * ((1 - x) ^ 3 - 2 * x ^ 2 * (3 - x)) = (3 * t ^ 2 - 1) * (1 - x) ^ 3 := by
  linear_combination
    (2 * x ^ 2 * t ^ 2 + x ^ 2 * t - 8 * x * t ^ 2 - x ^ 2 + 2 * t ^ 2 + 2 * x - t - 1) * h

/-- `x = 2 − √3` is a root of `1 − 4x + x²`. -/
theorem hagedorn_root_sqrt3 (r : R) (hr : r ^ 2 = 3) :
    1 - 4 * (2 - r) + (2 - r) ^ 2 = 0 := by
  linear_combination hr

/-- At `x = 2 − √3`: `(1 − x)·√3 = 1 + x`, that is `tanh(β/2) = 1/√3`. -/
theorem tanh_at_sqrt3 (r : R) (hr : r ^ 2 = 3) :
    (1 - (2 - r)) * r = 1 + (2 - r) := by
  linear_combination hr

/-- The `[111]` odds of §4.5.2d: `(1 + 1/√3)/(1 − 1/√3) = 2 + √3`, cleared of denominators. -/
theorem gibbs_odds_111 (r : R) (hr : r ^ 2 = 3) :
    r + 1 = (2 + r) * (r - 1) := by
  linear_combination (-1 : R) * hr

/-- `y = 1/φ` (that is `y² + y = 1`) is the Hagedorn point of `z = 2y² + y³`. -/
theorem hagedorn_root_golden (p : R) (hp : p ^ 2 + p = 1) :
    2 * p ^ 2 + p ^ 3 = 1 := by
  linear_combination (p + 1) * hp

/-- With `p = 1/φ`, `2p + 1 = √5`. -/
theorem golden_sqrt5 (p : R) (hp : p ^ 2 + p = 1) :
    (2 * p + 1) ^ 2 = 5 := by
  linear_combination 4 * hp

/-- At `x = p² = 1/φ²`: `(1 − x)·√5 = 1 + x`, that is `tanh(β/2) = 1/√5`. -/
theorem tanh_at_golden (p : R) (hp : p ^ 2 + p = 1) :
    (1 - p ^ 2) * (2 * p + 1) = 1 + p ^ 2 := by
  linear_combination (-2 * p) * hp

/-! ### The letter function resolved by Hopf charge -/

/-- At Hopf angle `θ = 0` the resolved function is `z(y)`. -/
theorem hopf_closed_form_zero (y : R) :
    y ^ 2 * (6 * (1 + y ^ 2) + 16 * y + 2 * (3 - y ^ 2) * y ^ 2) * (1 - y) ^ 3
      = 2 * y ^ 2 * (3 - y) * (1 - y ^ 2) ^ 3 := by ring

/-- At Hopf angle `θ = π` it is `z(−y)`: the rotation by `π` is `(−1)^F`. -/
theorem hopf_closed_form_pi (y : R) :
    y ^ 2 * (6 * (1 + y ^ 2) - 16 * y + 2 * (3 - y ^ 2) * y ^ 2) * (1 + y) ^ 3
      = 2 * y ^ 2 * (3 + y) * (1 - y ^ 2) ^ 3 := by ring

/-- `su(1,2|3)`, letter content inferred from the tabulated value: `z = (3y² + 6y³ − 2y⁴)/(1 − y²)²`;
the factor `1 − 3y + y²` has the root `y = 1/φ²`. -/
theorem letter_poly_su123 (y : R) :
    (1 - y ^ 2) ^ 2 - (3 * y ^ 2 + 6 * y ^ 3 - 2 * y ^ 4)
      = (1 - 3 * y + y ^ 2) * (1 + 3 * y + 3 * y ^ 2) := by ring

/-- The doubling map `λ ↦ λ² − 2`: if `y + 1/y = 4` then `y² + 1/y² = 14`. The gauge field's trace
`4` becomes the `𝒩 = 4` trace `14` on passing from `√x` to `x`. -/
theorem chebyshev_doubling (y w : R) (h1 : y + w = 4) (h2 : y * w = 1) :
    y ^ 2 + w ^ 2 = 14 := by
  linear_combination (y + w + 4) * h1 - 2 * h2

/-! ### The quartic coefficient of the `k`-letter model

For `k` holomorphic letters with the one-loop rule `H = Σ(1 − P)` the engine
`05_brandt_hamiltonian/sage/quartic_coefficient_engine_2026_11_16.py` gives
`Q₄ = 2k(k−1)²x³(1+2x)`, `c₃ = k(k−1)x³`, and `A₂ = 1 − kx²`. At the Hagedorn point `k·x = 1`
the combination `I = Q₄/2 + 2c₃²/A₂` is `1 − x² = 1 − 1/k²`, so `b = −(1 − 1/k²)·G̃²`. -/

/-- `I·A₂ = (1 − x²)·A₂` at `k·x = 1`, with `I·A₂ = (Q₄/2)·A₂ + 2c₃²`. -/
theorem quartic_closed_form (k x : R) (h : k * x = 1) :
    (k * (k - 1) ^ 2 * x ^ 3 * (1 + 2 * x)) * (1 - k * x ^ 2) + 2 * (k * (k - 1) * x ^ 3) ^ 2
      = (1 - x ^ 2) * (1 - k * x ^ 2) := by
  linear_combination
    (-k ^ 3 * x ^ 4 + 2 * k ^ 2 * x ^ 4 + k ^ 2 * x ^ 3 - k * x ^ 4 + k ^ 2 * x ^ 2
      - 2 * k * x ^ 3 - k * x ^ 2 + k * x - x ^ 2 + 1) * h

/-! ### The quartic coefficient with one hypermultiplet per edge

On a `d`-regular graph with the moment-map rule the graph engine
`05_brandt_hamiltonian/sage/quartic_coefficient_on_graphs_2026_11_16.py` gives, per vertex,
`Q₄ = 2d·x³(1+2x)`, `c₃ = d·x³`, `A₂ = 1 − d·x²`. At the Hagedorn point `d·x = 1`,
`I = Q₄/2 + 2c₃²/A₂ = x²(1+x)/(1−x) = (d+1)/(d²(d−1))`, and `A₂ = 1 − x`. -/

/-- `I·A₂ = x²(1 + x)` at `d·x = 1`, with `I·A₂ = (Q₄/2)·A₂ + 2c₃²`. For `d = 3`: `I = 2/9`. -/
theorem hyper_quartic_closed_form (d x : R) (h : d * x = 1) :
    d * x ^ 3 * (1 + 2 * x) * (1 - d * x ^ 2) + 2 * (d * x ^ 3) ^ 2 = x ^ 2 * (1 + x) := by
  linear_combination (-d * x ^ 4 + x ^ 3 + x ^ 2) * h

/-! ### The backtrack family

With weight `t` per backtrack the Eisenstein factor of the Bartholdi determinant of a 3-regular
graph is `1 − 3z + (1 − t)(2 + t)z²`: `1 − 3z` at `t = 1`, `(1 − z)(1 − 2z)` at `t = 0`, and
`1 − 3z + z²` at the golden point `t² + t = 1`, with zero `z = 1/φ²`. -/

/-- At `t = 0` the Eisenstein factor is the Ihara one. -/
theorem bartholdi_ihara_end (z : R) : 1 - 3 * z + 2 * z ^ 2 = (1 - z) * (1 - 2 * z) := by ring

/-- `(1 − t)(2 + t) = 1` exactly when `t² + t = 1`, that is at `t = 1/φ`. -/
theorem bartholdi_golden (t : R) (h : t ^ 2 + t = 1) : (1 - t) * (2 + t) = 1 := by
  linear_combination (-1 : R) * h

/-- With `p = 1/φ` (`p² + p = 1`), `z = p²` is a zero of `1 − 3z + z²`. -/
theorem golden_hagedorn_quartic (p : R) (h : p ^ 2 + p = 1) : 1 - 3 * p ^ 2 + (p ^ 2) ^ 2 = 0 := by
  linear_combination (p ^ 2 - p - 1) * h

/-! ### The backtrack family at every coupling

On the uniform mode the quadratic term is `(1 − (d−1+t)x)/(1 + (1−t)x)`, so the Hagedorn point is
`x = 1/(d−1+t)`; the quartic coefficient along that line is
`b = −(log t)²/d³ · t(d−1+t)[1 + 2t(d−1+t)/((d−1)(d−2+2t))]`. -/

/-- The Eisenstein factor of the Bartholdi determinant factorises. -/
theorem backtrack_eisenstein_factor (d t z : R) :
    1 - d * z + (1 - t) * (d - 1 + t) * z ^ 2 = (1 - (d - 1 + t) * z) * (1 - (1 - t) * z) := by ring

/-- The denominator of the exchange term at the Hagedorn point: `1 − (d−1+t²)x²` times
`(d−1+t)²` is `(d−1)(d−2+2t)`. -/
theorem strong_exchange_denominator (d t : R) :
    (d - 1 + t) ^ 2 - (d - 1 + t ^ 2) = (d - 1) * (d - 2 + 2 * t) := by ring

/-- For `d = 3` the bracket of `b(t)` is `(1 + 4t + t²)/(1 + 2t)`. -/
theorem b_line_degree_three (t : R) :
    t * (2 + t) * ((1 + 2 * t) + t * (2 + t)) = t * (2 + t) * (1 + 4 * t + t ^ 2) := by ring

/-! ### The ordered phase

Past the pole (`3z > 1`) the uniform saddle of the winding-one holonomy model has modulus
`r = (1 + c)/2` with `c² = 1 − 1/(3z)`; the saddle equation `V'(r) = 6zr` for the gapped
Gross–Witten–Wadia measure is `12·z·r·(1 − r) = 1`. -/

/-- `12 z r (1 − r) = 1` for `r = (1 + c)/2`, written as `3z(1 + c)(1 − c) = 1`. -/
theorem ordered_saddle (z c : R) (h : 3 * z * c ^ 2 = 3 * z - 1) :
    3 * z * (1 + c) * (1 - c) = 1 := by
  linear_combination (-1 : R) * h

/-- At the saddle the radial Hessian on the Eisenstein mode is `36z²r² − 3z = 3z(12zr² − 1)`.
With `12zr(1 − r) = 1` one has `(12zr² − 1)(1 − r) = 2r − 1`, so it equals `3z(2r − 1)/(1 − r)`,
which is zero at `r = ½` and positive for `½ < r < 1`. -/
theorem ordered_radial_eisenstein (z r : R) (h : 12 * z * r * (1 - r) = 1) :
    (12 * z * r ^ 2 - 1) * (1 - r) = 2 * r - 1 := by
  linear_combination r * h

/-! ### Dynkin walk determinants

`det(1 − y·A)` for the path `A₃` is `1 − 2y²`, the `su(2)` letter polynomial; for the triangle
(affine `Â₂`) it is `letter_poly_su23`; for `A₄` and `E₆` it is the left side of the next two
identities. The determinants themselves are the standard ones (checked numerically, not formalised). -/

/-- `det(1 − y·A(A₄)) = 1 − 3y² + y⁴` splits into the golden Hagedorn factor `1 − y − y²` and the
orbit-a factor `1 + y − y²` of `det(1 − u·B₂(167))`. The two are exchanged by `y ↦ −y`. -/
theorem dynkin_A4_split (y : R) :
    1 - 3 * y ^ 2 + y ^ 4 = (1 - y - y ^ 2) * (1 + y - y ^ 2) := by ring

/-- The orbit-a factor: eigenvalues `1/φ` and `−φ` (here `p = 1/φ`, `g = φ`) give `1 + u − u²`. -/
theorem orbit_a_det (u p g : R) (h1 : g = p + 1) (h2 : g * p = 1) :
    (1 - u * p) * (1 + u * g) = 1 + u - u ^ 2 := by
  linear_combination u * h1 - u ^ 2 * h2

/-- `det(1 − y·A(E₆)) = (1 − y²)(1 − 4y² + y⁴)`: the gauge-field Hagedorn factor `1 − 4x + x²`
at `x = y²`, Coxeter number `12`. -/
theorem dynkin_E6_split (y : R) :
    1 - 5 * y ^ 2 + 5 * y ^ 4 - y ^ 6 = (1 - y ^ 2) * (1 - 4 * y ^ 2 + y ^ 4) := by ring

/-- The two-state odds `(1 + c)/(1 − c)` are the ratio of the holonomy eigenvalue density
`1 + 2u·c` at `u = ½` to its value at the antipodal angle (`c ↦ −c`), cleared of denominators. -/
theorem antipodal_density (c u : R) (hu : 2 * u = 1) :
    (1 + 2 * u * c) * (1 - c) = (1 + c) * (1 + 2 * u * (-c)) := by
  linear_combination (c * (1 - c) + c * (1 + c)) * hu

/-! ### The gravitational side: the AdS₅ horizon equation and the Hecke factor at the place 2

Chapter 5 §5.5.5 item (xxiii). With `ρ = r₊/R` and `lam = 2πRT`, the Schwarzschild–AdS₅ temperature
`2πRT = 2ρ + 1/ρ` is the horizon equation `1 − lam·ρ + 2ρ² = 0`, the Hecke factor of the 3-regular
tree. The off-shell free energy is `(N²/R)(¾ρ² − (lam/2)ρ³ + ¾ρ⁴)`. The black-hole formulas are
the standard ones and are taken as given; only the polynomial identities are proved here. -/

/-- The derivative of the Landau function `¾ρ² − (lam/2)ρ³ + ¾ρ⁴` is `(3/2)·ρ` times the Hecke
factor (stated for the derivative polynomial, cleared of the factor `1/2`). -/
theorem hp_landau_derivative (ρ lam : R) :
    3 * ρ - 3 * lam * ρ ^ 2 + 6 * ρ ^ 3 = 3 * ρ * (1 - lam * ρ + 2 * ρ ^ 2) := by ring

/-- At the photon's eigenvalue `lam = 3` the Landau function is a perfect square (times `3/4`,
cleared): `3ρ² − 6ρ³ + 3ρ⁴ = 3(ρ(1 − ρ))²`. -/
theorem hp_perfect_square (ρ : R) :
    3 * ρ ^ 2 - 2 * 3 * ρ ^ 3 + 3 * ρ ^ 4 = 3 * (ρ * (1 - ρ)) ^ 2 := by ring

/-- On shell (`lam·t = 2t² + 1`) the free energy is `¼t²(1 − t²)` (cleared of the factor `1/4`):
it changes sign at `t = 1`, the Ihara root of the trivial representation. -/
theorem hp_onshell_free_energy (t lam : R) (h : lam * t = 2 * t ^ 2 + 1) :
    3 * t ^ 2 - 2 * lam * t ^ 3 + 3 * t ^ 4 = t ^ 2 * (1 - t ^ 2) := by
  linear_combination (-2 * t ^ 2) * h

/-- The functional equation `t ↦ 1/(2t)` exchanges the two horizons: if `2ab = 1` then `a` is a
root of the Hecke factor exactly when `b` is. -/
theorem hp_small_large_exchange (a b lam : R) (hab : 2 * a * b = 1) :
    2 * a ^ 2 * (1 - lam * b + 2 * b ^ 2) = 1 - lam * a + 2 * a ^ 2 := by
  linear_combination (2 * a * b + 1 - lam * a) * hab

/-- In boundary dimension `d` the horizon equation `dρ² − lam(d−2)ρ + (d−2) = 0` is `(d−2)` times
the Hecke factor of degree `q` exactly when `q(d − 2) = d`. -/
theorem hp_general_dimension (d ρ q lam : R) (hq : q * (d - 2) = d) :
    d * ρ ^ 2 - lam * (d - 2) * ρ + (d - 2) = (d - 2) * (1 - lam * ρ + q * ρ ^ 2) := by
  linear_combination (-ρ ^ 2) * hq

/-- `q(d − 2) = d` is `(q − 1)(d − 2) = 2`: in integers, `(d, q) = (4, 2)` or `(3, 3)`. -/
theorem hp_degree_dimension (d q : R) (hq : q * (d - 2) = d) :
    (q - 1) * (d - 2) = 2 := by
  linear_combination hq

/-- The gap floor: Perron value minus Ramanujan bound, `(q + 1) − 2√q = (√q − 1)²` (`r = √q`).
In the dictionary it is the window between the Hawking–Page and the minimum temperature. -/
theorem hp_gap_floor_is_window (q r : R) (hr : r ^ 2 = q) :
    (q + 1) - 2 * r = (r - 1) ^ 2 := by
  linear_combination -hr

/-- The Kesten–McKay (Plancherel) denominator of the `(p+1)`-regular tree is the factor of one
adjoint letter of fugacity `1/p` in an `SU(2)` holonomy of angle `θ` (`c = cos θ`,
`cos 2θ = 2c² − 1`): `p²·|1 − e^{2iθ}/p|² = (p + 1)² − 4p·c²`. Chapter 5 §5.5.5 item (xxvi). -/
theorem plancherel_is_haar_times_adjoint_letter (p c : R) :
    p ^ 2 - 2 * p * (2 * c ^ 2 - 1) + 1 = (p + 1) ^ 2 - 4 * p * c ^ 2 := by ring

/-- A mode factor of the linear determinant in the horizon variable: with `u·(1 + 2t²) = t`,
`(1 − lam·u)(1 + 2t²) = 1 − lam·t + 2t²`. -/
theorem hp_mode_factor_in_horizon_variable (t u lam : R) (hu : u * (1 + 2 * t ^ 2) = t) :
    (1 - lam * u) * (1 + 2 * t ^ 2) = 1 - lam * t + 2 * t ^ 2 := by
  linear_combination (-lam) * hu

/-- The change of variable `u = t/(1 + 2t²)` of Chapter 11 §11.5.1, cleared: `u·(2t² + 1) = t`
is `u·lam = 1` on shell. -/
theorem hp_hopping_is_inverse_temperature (t u lam : R) (h : lam * t = 2 * t ^ 2 + 1)
    (hu : u * (2 * t ^ 2 + 1) = t) : (u * lam - 1) * t = 0 := by
  linear_combination u * h + hu

/-- The photon's cost per flip `1/(q + 1)` in boundary dimension `d`: with `q(d − 2) = d`,
`(q + 1)(d − 2) = 2(d − 1)`, so `1/(q + 1) = (d − 2)/2(d − 1)` — `1/3` for AdS₅, `1/4` for AdS₄.
Chapter 7 §7.7.1k0 (addendum of 2026-11-16): a different family from `1/(S + 1) = 2/D`. -/
theorem hp_flip_cost_in_dimension (d q : R) (hq : q * (d - 2) = d) :
    (q + 1) * (d - 2) = 2 * (d - 1) := by
  linear_combination hq

/-- The 3-isogeny swaps the golden pair: if `a² + a − 1 = 0` then `−1 − a` is the other root.
Chapter 7 §7.7.1e (addendum of 2026-11-16): on the golden eigenspace `B₃ = −I − B₂`. -/
theorem golden_pair_swap (a : R) (ha : a ^ 2 + a - 1 = 0) :
    (-1 - a) ^ 2 + (-1 - a) - 1 = 0 := by
  linear_combination ha

/-- On the golden pair the quark transition `Δ = B₃ − B₂` squares to `5`: with `b = −1 − a` and
`a² + a − 1 = 0`, `(b − a)² = 5`, the `±√5` of Chapter 7 §7.7.1e. -/
theorem golden_pair_transition_sqrt5 (a b : R) (ha : a ^ 2 + a - 1 = 0) (hb : b = -1 - a) :
    (b - a) ^ 2 = 5 := by
  linear_combination (b - 3 * a - 1) * hb + 4 * ha

/-- On the golden pair the 3-isogeny and the 4-isogeny agree: with `a² + a − 1 = 0`, the Hecke
eigenvalue at 4, `a² − 2` (from `T₄ = T₂² − 2`), equals the one at 3, `−1 − a`. Chapter 10 §10.1.6
(the `k = 2` swap) and Chapter 7 §7.7.1e (addenda of 2026-11-16). -/
theorem golden_pair_T3_eq_T4 (a : R) (ha : a ^ 2 + a - 1 = 0) :
    a ^ 2 - 2 = -1 - a := by
  linear_combination ha

/-- The temporal transfer of the D4 Wilson fermion (Chapter 10 §10.4.4, 2026-10-05), cleared of `z`:
`−z·K₋ = −z(μ + 3) + 2z² + 1` is the Hecke factor `1 − (3 + μ)z + 2z²`, the AdS₅ horizon equation at
`2πRT = 3 + am` (Chapter 5 §5.5.5 items (xxiii), (xxx)). -/
theorem wilson_temporal_transfer_is_horizon_equation (z μ : R) :
    -(z * (μ + 3)) + 2 * z ^ 2 + 1 = 1 - (3 + μ) * z + 2 * z ^ 2 := by ring

/-- The companion transfer `T = [[λ, −2], [1, 0]]` of `x² − λx + 2` preserves the form
`M = [[1, −λ/2], [−λ/2, 2]]` up to the factor `2` (`TᵀMT = 2M`), written entrywise with `h = λ/2`.
`det M = 2 − h²` is positive exactly below the Ramanujan bound `λ² < 8`. -/
theorem wilson_transfer_invariant_form (h : R) :
    (2 * h) * (2 * h) * 1 + (2 * h) * 1 * (-h) + 1 * (2 * h) * (-h) + 1 * 1 * 2 = 2 * 1 ∧
    (2 * h) * (-2) * 1 + 1 * (-2) * (-h) = 2 * (-h) ∧
    (-2) * (-2) * 1 = 2 * 2 := by
  refine ⟨by ring, by ring, by ring⟩

end CommRing

section Field

variable {K : Type*} [Field K] [CharZero K]

/-- At Hopf angle `θ = 5π/6` (`cos θ = −√3/2 = −(3/2)y` at `y = 1/√3`, `cos 2θ = 2cos²θ − 1`)
the resolved letter function equals one at `y² = 1/3`, that is `x = 1/3`. -/
theorem hopf_five_sixths (y : K) (hy : y ^ 2 = 1 / 3) :
    y ^ 2 * (6 * (1 + y ^ 2) + 16 * y * (-(3 / 2) * y)
        + 2 * (3 - y ^ 2) * y ^ 2 * (2 * (-(3 / 2) * y) ^ 2 - 1))
      = (1 - y ^ 2) ^ 3 := by
  linear_combination (-9 * y ^ 6 + 27 * y ^ 4 - 18 * y ^ 2 + 3) * hy

end Field

end Framework.Substrate.HagedornGibbsBias
