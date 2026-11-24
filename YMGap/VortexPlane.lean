import Mathlib

/-!
# The vortex plane: the closed 2D form, the closure bound, and the E₈ ladder (2026-11-23)

Tom, 2026-11-23: "the 4D ym gaps project to 2D in reality why quarks are confied"; "so make them closed force it"; "what
happens if it is bounded by the phi closure the quasi crystal of the e8 node with the eslcer sloan projecition why its
confied and resonances via holmony"; "holographic resonance"; "and shouldn't the vortex be helping us here"; "lean it up".

## Where it stood

* **The projection lab** (`scratch_projection`). A 4D Wilson loop's area part is that of a closed 2D theory, at a 2D
  coupling that runs with the scale. Confinement is that coupling staying bounded.
* **The vortices** (`WilsonAreaLaw`, `KanazawaEndgame.tomboulis_yaffe`, proved). Every Wilson loop is bounded by the
  vortex deficit, and a vortex free energy decaying with the area gives the area law (`VortexArea`, open along the
  family).
* **The glueball lab** (`scratch_glueball`, 2026-11-23). SU(2)'s A₁⁺⁺ states in units of `√σ` are 3.781(23), 6.126(38)
  and 7.54(10) (Athenodorou–Teper 2021, Table 23). The ratios 1.620(14) and 1.994(29) sit at E₈'s `φ` and `2cos(π/30)`.
  The source assigns the third state most likely to the 4⁺⁺ multiplet.

## What is here

1. **The vortex gas is the closed 2D form.** Pierce each plaquette of a set `A` independently with probability `p`, and
   count `−1` per piercing. **`vortexW_eq`**: the loop's expectation
   `Σ_{S ⊆ A} p^{|S|} (1 − p)^{|A∖S|} (−1)^{|S|}` is exactly `(1 − 2p)^{|A|}`. That is the area law with letter
   `u = 1 − 2p` and no perimeter term. **`vortex_closed`**: on an `R × T` loop it is `closedW (1 − 2p) R T`.
   `letter_lt_one`: `|1 − 2p| < 1` for `0 < p < 1`. **`abs_vortexW`**: `|W| = e^{−σ|A|}` with
   `σ = −log|1 − 2p|`, and `tension_pos`: `σ > 0` when `0 < p < 1`, `p ≠ ½`.
2. **The closed 2D form.** `closedW u R T = u^{RT}`. **`creutz_closed`**: every Creutz ratio of it is `u`, at every
   scale. **`closedW_block`**: blocking by an integer `b` raises it to the power `b²`, exactly (`TorusTwoD`'s compression,
   for the loop).
3. **Bounded by a closure, confined.** **`closure_area_law`**: if each step of a scale ladder multiplies the area by
   `s ≥ 0` and the loop obeys `|W_{k+1}| ≤ |W_k|^s`, then `|W_k| ≤ |W_0|^{s^k}`. That is an area law at every scale from the
   first. **`golden_closure_area_law`** is the golden inflation, `s = φ²`: the area grows by `φ²` when lengths grow by
   `φ`.
4. **The E₈ ladder** (Zamolodchikov's masses, units of `m₁`). `e8Mass`. **`e8Mass_one`**: `m₂ = 2cos(π/5) = φ`.
   **`e8Mass_two_bounds`**: `1.988 < m₃ = 2cos(π/30) < 1.990`. `e8Mass_three`, `e8Mass_six`: two of the fusion relations,
   `m₄ = 2m₂ cos(7π/30)` and `m₇ = m₂ m₄`.

## What it says

* **Vortices that pierce independently are the closed 2D theory.** Their letter is `1 − 2p`, every Creutz ratio is the
  same, and there is no perimeter. The 4D loops have a perimeter term and a running coupling, so their vortices are not
  independent at short distance. What confinement needs is that the piercings decorrelate beyond some length with a
  density bounded below, which is `VortexArea`.
* **A closure bound is exactly the kind of statement that gives confinement at every scale.** The 2D theory meets it with
  equality at integer blockings. A bound by the golden inflation would give it on a ladder of ratio `φ`.

## What it does not give

* That their vortices pierce independently, or decorrelate: that is `VortexArea`, open.
* That their compression is bounded by the golden closure. Their lattice `ℤ⁴` has no inflation by `φ`. The
  quasicrystal of the Elser–Sloane projection has one, and it is not their lattice.
* That SU(2)'s scalar channel is the E₈ ladder. There is one hit, on the source's less likely reading of the state. The
  chain "centre Z₂, Ising, E₈ in a field" is a conjecture.
-/

set_option autoImplicit false

noncomputable section

namespace VortexPlane

open Real

/-! ## 1. The vortex gas -/

/-- **The vortex gas's Wilson loop**: each plaquette of `A` pierced independently with probability `p`, a factor `−1`
per piercing, averaged. -/
def vortexW {ι : Type*} [DecidableEq ι] (p : ℝ) (A : Finset ι) : ℝ :=
  ∑ S ∈ A.powerset, p ^ S.card * (1 - p) ^ (A \ S).card * (-1) ^ S.card

/-- **Independent vortices give the closed 2D form**: `(1 − 2p)^{|A|}`. -/
theorem vortexW_eq {ι : Type*} [DecidableEq ι] (p : ℝ) (A : Finset ι) : vortexW p A = (1 - 2 * p) ^ A.card := by
  have h := Finset.prod_add (fun _ : ι => -p) (fun _ : ι => 1 - p) A
  simp only [Finset.prod_const] at h
  rw [show (1 - 2 * p) = -p + (1 - p) by ring, h]
  unfold vortexW
  apply Finset.sum_congr rfl
  intro S _
  rw [neg_pow]
  ring

/-- The closed 2D form of an `R × T` loop: `u^{RT}`. -/
def closedW (u : ℝ) (R T : ℕ) : ℝ := u ^ (R * T)

/-- **On an `R × T` loop the vortex gas is the closed form with letter `1 − 2p`.** -/
theorem vortex_closed {ι : Type*} [DecidableEq ι] (p : ℝ) (A : Finset ι) {R T : ℕ} (hA : A.card = R * T) :
    vortexW p A = closedW (1 - 2 * p) R T := by
  rw [vortexW_eq, hA]
  rfl

theorem letter_lt_one {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : |1 - 2 * p| < 1 := by
  rw [abs_lt]
  constructor <;> linarith

/-- **The area law of the vortex gas**: `|W| = e^{−σ|A|}`, `σ = −log|1 − 2p|`. -/
theorem abs_vortexW {ι : Type*} [DecidableEq ι] {p : ℝ} (hp : p ≠ 1 / 2) (A : Finset ι) :
    |vortexW p A| = exp (-(-log |1 - 2 * p|) * A.card) := by
  have hpos : 0 < |1 - 2 * p| := by
    rw [abs_pos]
    intro h
    apply hp
    linarith
  rw [vortexW_eq, abs_pow, neg_neg, ← Real.rpow_natCast, Real.rpow_def_of_pos hpos]

/-- The vortex gas's string tension is positive. -/
theorem tension_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (hp : p ≠ 1 / 2) : 0 < -log |1 - 2 * p| := by
  have hpos : 0 < |1 - 2 * p| := by
    rw [abs_pos]
    intro h
    apply hp
    linarith
  have := log_neg hpos (letter_lt_one h0 h1)
  linarith

/-! ## 2. The closed 2D form -/

/-- **Every Creutz ratio of the closed form is its letter**, at every scale: no perimeter, no running. -/
theorem creutz_closed {u : ℝ} (hu : u ≠ 0) (R : ℕ) :
    closedW u (R + 1) (R + 1) * closedW u R R / closedW u (R + 1) R ^ 2 = u := by
  unfold closedW
  have e : (R + 1) * (R + 1) + R * R = 2 * ((R + 1) * R) + 1 := by ring
  rw [← pow_add, e, pow_succ, pow_mul, ← pow_mul, mul_comm 2, pow_mul]
  have : u ^ ((R + 1) * R) ≠ 0 := pow_ne_zero _ hu
  field_simp

/-- **Blocking the closed form by `b` raises it to the power `b²`, exactly.** -/
theorem closedW_block (u : ℝ) (b R T : ℕ) : closedW u (b * R) (b * T) = closedW u R T ^ (b * b) := by
  unfold closedW
  rw [← pow_mul]
  congr 1
  ring

/-! ## 3. Bounded by a closure, confined -/

/-- **A closure bound gives the area law at every scale**: if each step multiplies the area by `s` and
`|W_{k+1}| ≤ |W_k|^s`, then `|W_k| ≤ |W_0|^{s^k}`. -/
theorem closure_area_law (W : ℕ → ℝ) {s : ℝ} (hs : 0 ≤ s) (h : ∀ k, |W (k + 1)| ≤ |W k| ^ s) (k : ℕ) :
    |W k| ≤ |W 0| ^ (s ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc |W (k + 1)| ≤ |W k| ^ s := h k
      _ ≤ (|W 0| ^ (s ^ k)) ^ s := Real.rpow_le_rpow (abs_nonneg _) ih hs
      _ = |W 0| ^ (s ^ (k + 1)) := by
        rw [← Real.rpow_mul (abs_nonneg _), pow_succ]

/-- **The golden closure**: a ladder of loops whose lengths grow by `φ`, so areas by `φ²`, bounded step by step by the
golden inflation, obeys the area law on the whole ladder. -/
theorem golden_closure_area_law (W : ℕ → ℝ) (h : ∀ k, |W (k + 1)| ≤ |W k| ^ (goldenRatio ^ 2)) (k : ℕ) :
    |W k| ≤ |W 0| ^ ((goldenRatio ^ 2) ^ k) :=
  closure_area_law W (by positivity) h k

/-! ## 4. The E₈ ladder -/

/-- **Zamolodchikov's E₈ masses** in units of the lightest. -/
def e8Mass : Fin 8 → ℝ := ![1, 2 * cos (π / 5), 2 * cos (π / 30), 4 * cos (π / 5) * cos (7 * π / 30),
  4 * cos (π / 5) * cos (2 * π / 15), 4 * cos (π / 5) * cos (π / 30), 8 * cos (π / 5) ^ 2 * cos (7 * π / 30),
  8 * cos (π / 5) ^ 2 * cos (2 * π / 15)]

/-- **The second mass is the golden ratio.** -/
theorem e8Mass_one : e8Mass 1 = goldenRatio := by
  show 2 * cos (π / 5) = goldenRatio
  rw [cos_pi_div_five, goldenRatio]
  ring

/-- **The third mass**: `1.988 < 2cos(π/30) < 1.990`. -/
theorem e8Mass_two_bounds : 1.988 < e8Mass 2 ∧ e8Mass 2 < 1.990 := by
  show 1.988 < 2 * cos (π / 30) ∧ 2 * cos (π / 30) < 1.990
  have h1 := pi_gt_d2
  have h2 := pi_lt_d2
  have hx0 : 0 < π / 30 := by positivity
  have hx1 : |π / 30| ≤ 1 := by
    rw [abs_of_pos hx0]
    linarith
  have hb := cos_bound hx1
  rw [abs_of_pos hx0, abs_le] at hb
  have hx2 : π / 30 < 0.105 := by linarith
  have hx3 : 0.1046 < π / 30 := by linarith
  have e4 : (π / 30) ^ 4 * (5 / 96) < 0.00001 := by
    have : (π / 30) ^ 4 < 0.105 ^ 4 := by gcongr
    nlinarith
  have s1 : (π / 30) ^ 2 < 0.105 ^ 2 := by gcongr
  have s2 : 0.1046 ^ 2 < (π / 30) ^ 2 := by gcongr
  constructor <;> nlinarith [hb.1, hb.2]

/-- The fusion `m₄ = 2 m₂ cos(7π/30)`. -/
theorem e8Mass_three : e8Mass 3 = 2 * e8Mass 1 * cos (7 * π / 30) := by
  show 4 * cos (π / 5) * cos (7 * π / 30) = 2 * (2 * cos (π / 5)) * cos (7 * π / 30)
  ring

/-- The fusion `m₇ = m₂ m₄`. -/
theorem e8Mass_six : e8Mass 6 = e8Mass 1 * e8Mass 3 := by
  show 8 * cos (π / 5) ^ 2 * cos (7 * π / 30) = 2 * cos (π / 5) * (4 * cos (π / 5) * cos (7 * π / 30))
  ring

end VortexPlane
