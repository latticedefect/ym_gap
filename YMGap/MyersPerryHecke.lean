import YMGap.ZeroRung

/-!
# Myers–Perry horizons against Hecke and the holonomy: which horizon equation for which group (2026-11-23)

Tom, 2026-11-23: "well is that the problem with the horizon equatoin we're usign the wrong ones?"; "yeah that's it that what
we need to do"; "D 8 = 3.5 the left over is time".

## Where it stood

The record's holes (`ErgoHecke`, `KerrNewmanHecke`, `ZeroRung`) use the Kerr-form horizon equation `r² − 2Mr + a² = 0` on
every rung. Its roots `q/2`, `½` are the Satake pair of the vacuum at `q`. `ZeroRung` showed that the spin axis `(D − 1)/2`
counts Myers–Perry rotation planes. A Myers–Perry hole with `n` planes has a horizon equation of higher degree.

## What is here

1. **The Myers–Perry horizon functions**, `n` planes with spins squared `s i` and mass parameter `μ`:
   `mpEven s μ r = ∏ (r² + s i) − μ r` (`D = 2n + 2`) and `mpOdd s μ r = ∏ (r² + s i) − μ r²` (`D = 2n + 1`).
   **`kerr_is_mp`**: one plane in even `D` (`D = 4`) is Kerr, `r² − 2Mr + a²`, with `μ = 2M`.
2. **Every Satake pair is a Kerr hole.** **`satake_hole`**: the one-plane hole with `μ = (α + β)/2`, `s = αβ/4` has horizon
   function `(r − α/2)(r − β/2)`. **`vacuum_hole`**: at the vacuum `(α, β) = (q, 1)` it is `ErgoHecke`'s hole, horizons `q/2`
   and `½`. **`matter_past_extremal`**: a Hecke value with `λ² < 4q` gives a hole with no real horizon (past extremal), and
   **`satake_roots_complex`**: its horizons are `(√q/2) e^{±iθ}`, on the circle of radius `a = √q/2`, for `λ = 2√q cos θ`.
   The photon is the hole with real horizons. Matter is overspun, with its horizons on the Ramanujan circle, as in rh-lean
   `HawkingRungs.zero_rest_hole` for the zeros.
3. **The holonomy.** **`su2_charpoly`**: an SU(2) holonomy `diag(e^{iθ}, e^{−iθ})` has characteristic polynomial
   `x² − 2cos θ x + 1`. **`hecke_is_su2`**: the Hecke quadratic `x² − 2√q cos θ x + q` is `q` times it at `x/√q`. So the
   one-plane hole, GL₂'s Satake quadratic and SU(2)'s holonomy are one quadratic.
4. **SU(3) is a cubic.** **`su3_charpoly`**: an SU(3) holonomy with eigenvalues `z₁, z₂, z₃` (unit, product one) has
   characteristic polynomial `x³ − t x² + t̄ x − 1`, `t = z₁ + z₂ + z₃`. Its rank is 2: two angles, two rotation planes.
   **`mpOdd_two`**: the two-plane hole in `D = 5` is `ρ² − (μ − s₁ − s₂)ρ + s₁s₂` in `ρ = r²`, a quadratic again: a Hecke
   quadratic with norm `s₁s₂` and trace `μ − s₁ − s₂`.

## What it says

* **The Kerr equation is the right one for SU(2), and only for SU(2).** One plane, one holonomy angle, GL₂'s quadratic:
  the record's dictionary is exact there. That is why every identity of `ErgoHecke` closes.
* **For SU(3) the horizon equation has to change, and Myers–Perry does not supply it directly.** The rank matches the
  planes (two). But Myers–Perry's horizon functions have even degree in `r` (`2n` in both families), and the two-plane ones
  are quadratics in `r²` (`D = 5`) or quartics in `r` (`D = 6`). SU(3)'s holonomy gives a cubic. A cubic in `r²` appears only
  at three planes (`D = 7`). So the SU(3) dictionary needs a hole whose horizon equation is the cubic, a GL₃-type object.
  That is where SU(3)'s φ-breaking (`0⁺⁺*/0⁺⁺ = 1.720`, `scratch_glueball`) would have to come from, if this reading is right.
* **`D = 8`, the leftover half** (Tom: "the left over is time"). `spinAxis 8 = 3 + ½` (`ZeroRung.leftover_half`): three
  planes, and the half that belongs to no plane. In rh-lean's reading (`SpinReal`, `quantum_gravity_2026-11-22.md` §6) that
  half is the critical line, each zero turning in imaginary time: `‖y^{½+iγ}‖ = √y` (`SpinReal.mode_on_line`).

## What it does not give

* The SU(3) hole. This file shows the Kerr form is SU(2)'s and that the Myers–Perry families do not contain SU(3)'s cubic.
  The cubic object is not constructed. Nothing here touches their gauge field.
-/

set_option autoImplicit false

noncomputable section

namespace MyersPerryHecke

open Real

/-! ## 1. The Myers–Perry horizon functions -/

/-- **Even dimension `D = 2n + 2`**: `∏ (r² + s i) − μ r`. -/
def mpEven {n : ℕ} (s : Fin n → ℝ) (μ r : ℝ) : ℝ := (∏ i, (r ^ 2 + s i)) - μ * r

/-- **Odd dimension `D = 2n + 1`**: `∏ (r² + s i) − μ r²`. -/
def mpOdd {n : ℕ} (s : Fin n → ℝ) (μ r : ℝ) : ℝ := (∏ i, (r ^ 2 + s i)) - μ * r ^ 2

/-- **One plane in `D = 4` is Kerr.** -/
theorem kerr_is_mp (M a r : ℝ) : r ^ 2 - 2 * M * r + a ^ 2 = mpEven ![a ^ 2] (2 * M) r := by
  simp [mpEven]
  ring

/-! ## 2. Every Satake pair is a Kerr hole -/

/-- **The hole of a Satake pair `(α, β)` has horizons `α/2`, `β/2`.** -/
theorem satake_hole (α β r : ℝ) : mpEven ![α * β / 4] ((α + β) / 2) r = (r - α / 2) * (r - β / 2) := by
  simp [mpEven]
  ring

/-- **The vacuum's pair `(q, 1)` is `ErgoHecke`'s hole.** -/
theorem vacuum_hole {q : ℝ} (hq : 0 ≤ q) (r : ℝ) :
    mpEven ![ErgoHecke.spin q ^ 2] (2 * ErgoHecke.mass q) r = (r - q / 2) * (r - 1 / 2) := by
  rw [ErgoHecke.spin_sq hq, show 2 * ErgoHecke.mass q = (q + 1) / 2 by unfold ErgoHecke.mass; ring,
    show q / 4 = q * 1 / 4 by ring, satake_hole]

/-- **Matter is past extremal**: a Hecke value with `λ² < 4q` gives a hole with no real horizon. -/
theorem matter_past_extremal {q lam : ℝ} (h : lam ^ 2 < 4 * q) (r : ℝ) : 0 < mpEven ![q / 4] (lam / 2) r := by
  simp [mpEven]
  nlinarith [sq_nonneg (r - lam / 4)]

/-- **Its horizons are `(√q/2) e^{±iθ}`**, on the circle of radius `√q/2`, for `λ = 2√q cos θ`. -/
theorem satake_roots_complex (q θ : ℝ) (hq : 0 ≤ q) (z : ℂ) :
    (z - (√q / 2 : ℝ) * Complex.exp (θ * Complex.I)) * (z - (√q / 2 : ℝ) * Complex.exp (-(θ * Complex.I)))
      = z ^ 2 - ((2 * √q * Real.cos θ) / 2 : ℝ) * z + (q / 4 : ℝ) := by
  have e1 : Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I)) = 1 := by
    rw [← Complex.exp_add]
    simp
  have e2 : Complex.exp (θ * Complex.I) + Complex.exp (-(θ * Complex.I)) = 2 * Complex.cos θ := by
    rw [Complex.cos]
    ring_nf
  have hs : ((√q : ℝ) : ℂ) ^ 2 = (q : ℂ) := by rw [← Complex.ofReal_pow, sq_sqrt hq]
  push_cast
  linear_combination (((√q : ℂ) / 2) ^ 2) * e1 - ((√q : ℂ) / 2) * z * e2 + (1 / 4 : ℂ) * hs

/-! ## 3. The holonomy -/

/-- **SU(2)'s holonomy `diag(e^{iθ}, e^{−iθ})` has characteristic polynomial `x² − 2cos θ x + 1`.** -/
theorem su2_charpoly (θ : ℝ) (x : ℂ) :
    (x - Complex.exp (θ * Complex.I)) * (x - Complex.exp (-(θ * Complex.I)))
      = x ^ 2 - 2 * (Real.cos θ : ℂ) * x + 1 := by
  have e1 : Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I)) = 1 := by
    rw [← Complex.exp_add]
    simp
  have e2 : Complex.exp (θ * Complex.I) + Complex.exp (-(θ * Complex.I)) = 2 * (Real.cos θ : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    ring_nf
  linear_combination e1 - x * e2

/-- **The Hecke quadratic is SU(2)'s, rescaled by `√q`.** -/
theorem hecke_is_su2 {q : ℝ} (hq : 0 < q) (θ x : ℝ) :
    x ^ 2 - 2 * √q * Real.cos θ * x + q = q * ((x / √q) ^ 2 - 2 * Real.cos θ * (x / √q) + 1) := by
  have hs : 0 < √q := sqrt_pos.mpr hq
  have h2 : √q ^ 2 = q := sq_sqrt hq.le
  field_simp
  rw [h2]

/-! ## 4. SU(3) is a cubic -/

theorem conj_eq_of_det {a b c : ℂ} (ha : ‖a‖ = 1) (hdet : a * b * c = 1) : (starRingEnd ℂ) a = b * c := by
  have h : (starRingEnd ℂ) a * a = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]
    simp
  linear_combination (-(starRingEnd ℂ) a) * hdet + (b * c) * h

/-- **SU(3)'s holonomy has characteristic polynomial `x³ − t x² + t̄ x − 1`.** -/
theorem su3_charpoly (z₁ z₂ z₃ x : ℂ) (h1 : ‖z₁‖ = 1) (h2 : ‖z₂‖ = 1) (h3 : ‖z₃‖ = 1) (hdet : z₁ * z₂ * z₃ = 1) :
    (x - z₁) * (x - z₂) * (x - z₃)
      = x ^ 3 - (z₁ + z₂ + z₃) * x ^ 2 + (starRingEnd ℂ) (z₁ + z₂ + z₃) * x - 1 := by
  have c1 := conj_eq_of_det h1 hdet
  have c2 := conj_eq_of_det (b := z₁) (c := z₃) h2 (by linear_combination hdet)
  have c3 := conj_eq_of_det (b := z₁) (c := z₂) h3 (by linear_combination hdet)
  rw [map_add, map_add, c1, c2, c3]
  linear_combination (-1 : ℂ) * hdet

/-- **The two-plane hole in `D = 5` is a quadratic in `ρ = r²`**: a Hecke quadratic with norm `s₁s₂` and trace
`μ − s₁ − s₂`, not SU(3)'s cubic. -/
theorem mpOdd_two (s₁ s₂ μ r : ℝ) :
    mpOdd ![s₁, s₂] μ r = (r ^ 2) ^ 2 - (μ - s₁ - s₂) * r ^ 2 + s₁ * s₂ := by
  simp [mpOdd, Fin.prod_univ_two]
  ring

end MyersPerryHecke
