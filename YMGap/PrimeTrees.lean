import YMGap.GoldenTree

/-!
# The three frequencies: the trees at 2, 3 and 5 (2026-11-15)

On the `(q+1)`-regular tree the kernel `C u^{d}` of `YMGap/GoldenTree.lean` is the Green's function of
`(u⁻¹ + q u) − A`. With `u = q^{−s}` the eigenvalue is `q^s + q^{1−s}`, the tree eigenvalue of real spectral
parameter `s` (`RH.WalkAngle` in the rh-lean repository), and the transfer eigenvalue is `q^{−s}`: the gap is
`s · log q`. At `s = 1` the eigenvalue is the photon `q + 1`, the weight is `1/q` and the gap is `log q`.

The cell `{2, 3, 5}` is the product of the trees at `2`, `3` and `5`, each at its photon point. Its kernel is
`(5/96)/N(x, y)` with `N = 2^{d₂} 3^{d₃} 5^{d₅}`, and a step in the tree at `p` multiplies the reflected kernel by
`1/p`: the three frequencies are `log 2`, `log 3`, `log 5`. They are rationally independent.

Thesis and record: the cell `{2, 3, 5}` and its three frequencies are Tom's (rh-lean,
`compute/receipts/2026-11-15_kerr_orbital_235/proposal.md`: "2,3,5 is one kerr"; the comb's frequencies
`log 2, log 3, log 5`). Nothing here is about a black hole, a gauge theory or the zeros of `ζ`.

## What is here

* `spectral_greens_function`: for `q ≥ 2` and `s > 0`, the kernel with weight `q^{−s}` is the Green's function of
  `(q^s + q^{1−s}) − A`.
* **`photon_greens_function`**: at `s = 1`, weight `1/q`, amplitude `q/(q² − 1)`, eigenvalue `q + 1`.
* `photon_gap`, `photon_transfer`: the gap is `log q`; `n` steps multiply the reflected kernel by `exp(−n log q)`.
* `golden_gap_eq_sigma_mul`: on the tree at 3 the golden gap is `σ` times the photon gap.
* `cellKernel`, **`cellKernel_eq`**: the cell's kernel is `(5/96)/N`.
* **`cell_transfer`**: steps `(n₂, n₃, n₅)` multiply the reflected cell kernel by
  `exp(−(n₂ log 2 + n₃ log 3 + n₅ log 5))`.
* `cell_greens_function`: the cell kernel is the Green's function of the product of the three operators
  `(3 − A₂)`, `(4 − A₃)`, `(6 − A₅)`.
* **`log_two_three_five_independent`**: `a log 2 + b log 3 + c log 5` determines the natural numbers `a, b, c`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.GoldenTree

open Finset

/-! ## The spectral parameter and the photon point -/

/-- The weight per step at spectral parameter `s` on the tree at `q`: `q^{−s}`. -/
def weightAt (q : ℕ) (s : ℝ) : ℝ := (q : ℝ) ^ (-s)

lemma weightAt_pos {q : ℕ} (hq : 2 ≤ q) (s : ℝ) : 0 < weightAt q s :=
  Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < q)) _

lemma weightAt_lt_one {q : ℕ} (hq : 2 ≤ q) {s : ℝ} (hs : 0 < s) : weightAt q s < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < q)) (neg_lt_zero.mpr hs)

lemma weightAt_inv {q : ℕ} (s : ℝ) : (weightAt q s)⁻¹ = (q : ℝ) ^ s := by
  rw [weightAt, Real.rpow_neg (Nat.cast_nonneg q), inv_inv]

lemma mul_weightAt {q : ℕ} (hq : 2 ≤ q) (s : ℝ) : (q : ℝ) * weightAt q s = (q : ℝ) ^ (1 - s) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  rw [weightAt, sub_eq_add_neg, Real.rpow_add hq0, Real.rpow_one]

/-- **The kernel at spectral parameter `s` is the Green's function of the tree eigenvalue `q^s + q^{1−s}`.** -/
theorem spectral_greens_function {q : ℕ} (hq : 2 ≤ q) {s : ℝ} (hs : 0 < s) (x y : Vertex q) :
    ((q : ℝ) ^ s + (q : ℝ) ^ (1 - s))
          * kernel (weightAt q s / (1 - weightAt q s ^ 2)) (weightAt q s) x y
        - adj (fun z => kernel (weightAt q s / (1 - weightAt q s ^ 2)) (weightAt q s) z y) x
      = if x = y then 1 else 0 := by
  have h := greens_function (q := q) (weightAt_pos hq s) (weightAt_lt_one hq hs) x y
  rwa [weightAt_inv, mul_weightAt hq] at h

/-- The kernel of the tree at `q` at its photon point: weight `1/q`, amplitude `q/(q² − 1)`. -/
def photonKernel (q : ℕ) (x y : Vertex q) : ℝ :=
  kernel ((q : ℝ) / ((q : ℝ) ^ 2 - 1)) ((q : ℝ)⁻¹) x y

/-- **The photon point.** With weight `1/q` the kernel is the Green's function of `(q + 1) − A`: the eigenvalue is
the photon's. -/
theorem photon_greens_function {q : ℕ} (hq : 2 ≤ q) (x y : Vertex q) :
    ((q : ℝ) + 1) * photonKernel q x y - adj (fun z => photonKernel q z y) x = if x = y then 1 else 0 := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hlt : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
  have h := greens_function (q := q) (u := (q : ℝ)⁻¹) (inv_pos.mpr hq0) hlt x y
  have hβ : ((q : ℝ)⁻¹)⁻¹ + (q : ℝ) * (q : ℝ)⁻¹ = (q : ℝ) + 1 := by
    field_simp
  have hden : (q : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hden' : (1 : ℝ) - ((q : ℝ)⁻¹) ^ 2 ≠ 0 := by
    have : ((q : ℝ)⁻¹) ^ 2 < 1 := by
      have h0 : (0 : ℝ) ≤ (q : ℝ)⁻¹ := (inv_pos.mpr hq0).le
      nlinarith
    linarith
  have hC : (q : ℝ)⁻¹ / (1 - ((q : ℝ)⁻¹) ^ 2) = (q : ℝ) / ((q : ℝ) ^ 2 - 1) := by
    rw [div_eq_div_iff hden' hden]
    field_simp
  rw [hβ, hC] at h
  exact h

/-- The gap at the photon point is `log q`. -/
lemma photon_gap (q : ℕ) : -Real.log ((q : ℝ)⁻¹) = Real.log q := by
  rw [Real.log_inv, neg_neg]

lemma inv_pow_eq_exp {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    ((q : ℝ)⁻¹) ^ n = Real.exp (-((n : ℝ) * Real.log q)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hq0, inv_pow]

/-- **The transfer step at the photon point.** Moving `n` steps deeper multiplies the reflected kernel by
`exp(−n log q)`: the frequency of the tree at `q` is `log q`. -/
theorem photon_transfer {q : ℕ} (hq : 2 ≤ q) (c : Fin q) (n : ℕ) (v w : List (Fin q)) :
    photonKernel q (reflect (future v)) (future ((shift c)^[n] w))
      = Real.exp (-((n : ℝ) * Real.log q)) * photonKernel q (reflect (future v)) (future w) := by
  simp only [photonKernel]
  rw [kernel_reflect_shift, inv_pow_eq_exp hq]

/-- On the tree at 3 the golden gap is `σ` times the photon gap `log 3`. -/
lemma golden_gap_eq_sigma_mul : -Real.log goldenWeight = goldenSigma * Real.log 3 := by
  have hl3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [golden_gap, goldenSigma]
  field_simp

/-! ## The cell `{2, 3, 5}` -/

/-- A vertex of the cell: a vertex of each of the trees at `2`, `3` and `5`. -/
abbrev Cell := Vertex 2 × Vertex 3 × Vertex 5

/-- The kernel of the cell: the product of the three photon kernels. -/
def cellKernel (x y : Cell) : ℝ :=
  photonKernel 2 x.1 y.1 * photonKernel 3 x.2.1 y.2.1 * photonKernel 5 x.2.2 y.2.2

/-- The integer `N(x, y) = 2^{d₂} 3^{d₃} 5^{d₅}`. -/
def cellNorm (x y : Cell) : ℕ :=
  2 ^ dist x.1 y.1 * 3 ^ dist x.2.1 y.2.1 * 5 ^ dist x.2.2 y.2.2

/-- **The kernel of the cell is `(5/96)/N`.** -/
theorem cellKernel_eq (x y : Cell) : cellKernel x y = 5 / 96 / (cellNorm x y : ℝ) := by
  simp only [cellKernel, photonKernel, kernel, cellNorm, inv_pow]
  push_cast
  field_simp
  ring

/-- **The cell kernel is the Green's function of the product of the three photon operators.** Applying
`3 − A` in the tree at 2, `4 − A` in the tree at 3 and `6 − A` in the tree at 5 gives the unit at `x = y`. -/
theorem cell_greens_function (x y : Cell) :
    ((3 : ℝ) * photonKernel 2 x.1 y.1 - adj (fun z => photonKernel 2 z y.1) x.1)
        * ((4 : ℝ) * photonKernel 3 x.2.1 y.2.1 - adj (fun z => photonKernel 3 z y.2.1) x.2.1)
        * ((6 : ℝ) * photonKernel 5 x.2.2 y.2.2 - adj (fun z => photonKernel 5 z y.2.2) x.2.2)
      = if x = y then 1 else 0 := by
  have h2 := photon_greens_function (q := 2) le_rfl x.1 y.1
  have h3 := photon_greens_function (q := 3) (by norm_num) x.2.1 y.2.1
  have h5 := photon_greens_function (q := 5) (by norm_num) x.2.2 y.2.2
  norm_num at h2 h3 h5
  rw [h2, h3, h5]
  obtain ⟨x2, x3, x5⟩ := x
  obtain ⟨y2, y3, y5⟩ := y
  by_cases e2 : x2 = y2 <;> by_cases e3 : x3 = y3 <;> by_cases e5 : x5 = y5 <;> simp [e2, e3, e5]

/-- **The three frequencies.** Reflecting in each tree and moving `(n₂, n₃, n₅)` steps deeper multiplies the cell
kernel by `exp(−(n₂ log 2 + n₃ log 3 + n₅ log 5))`. -/
theorem cell_transfer (n₂ n₃ n₅ : ℕ) (c₂ : Fin 2) (c₃ : Fin 3) (c₅ : Fin 5)
    (v₂ w₂ : List (Fin 2)) (v₃ w₃ : List (Fin 3)) (v₅ w₅ : List (Fin 5)) :
    cellKernel (reflect (future v₂), reflect (future v₃), reflect (future v₅))
        (future ((shift c₂)^[n₂] w₂), future ((shift c₃)^[n₃] w₃), future ((shift c₅)^[n₅] w₅))
      = Real.exp (-((n₂ : ℝ) * Real.log 2 + (n₃ : ℝ) * Real.log 3 + (n₅ : ℝ) * Real.log 5))
        * cellKernel (reflect (future v₂), reflect (future v₃), reflect (future v₅))
            (future w₂, future w₃, future w₅) := by
  simp only [cellKernel]
  rw [photon_transfer (q := 2) le_rfl, photon_transfer (q := 3) (by norm_num),
    photon_transfer (q := 5) (by norm_num)]
  have e : -((n₂ : ℝ) * Real.log 2 + (n₃ : ℝ) * Real.log 3 + (n₅ : ℝ) * Real.log 5)
      = -((n₂ : ℝ) * Real.log 2) + -((n₃ : ℝ) * Real.log 3) + -((n₅ : ℝ) * Real.log 5) := by ring
  rw [e, Real.exp_add, Real.exp_add]
  push_cast
  ring

/-! ## The three frequencies are independent -/

lemma factorization_two_three_five (a b c : ℕ) :
    (2 ^ a * 3 ^ b * 5 ^ c).factorization 2 = a ∧ (2 ^ a * 3 ^ b * 5 ^ c).factorization 3 = b
      ∧ (2 ^ a * 3 ^ b * 5 ^ c).factorization 5 = c := by
  have h2 : (2 : ℕ) ^ a ≠ 0 := by positivity
  have h3 : (3 : ℕ) ^ b ≠ 0 := by positivity
  have h5 : (5 : ℕ) ^ c ≠ 0 := by positivity
  rw [Nat.factorization_mul (mul_ne_zero h2 h3) h5, Nat.factorization_mul h2 h3, Nat.factorization_pow,
    Nat.factorization_pow, Nat.factorization_pow, Nat.prime_two.factorization, Nat.prime_three.factorization,
    Nat.prime_five.factorization]
  simp

/-- **`log 2`, `log 3`, `log 5` are independent.** A combination `a log 2 + b log 3 + c log 5` with natural
coefficients determines them: the three frequencies of the cell are incommensurable. -/
theorem log_two_three_five_independent (a b c a' b' c' : ℕ)
    (h : (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5
        = (a' : ℝ) * Real.log 2 + (b' : ℝ) * Real.log 3 + (c' : ℝ) * Real.log 5) :
    a = a' ∧ b = b' ∧ c = c' := by
  have key : ∀ x y z : ℕ, Real.log (((2 ^ x * 3 ^ y * 5 ^ z : ℕ) : ℝ))
      = (x : ℝ) * Real.log 2 + (y : ℝ) * Real.log 3 + (z : ℝ) * Real.log 5 := by
    intro x y z
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
  have hlog : Real.log (((2 ^ a * 3 ^ b * 5 ^ c : ℕ) : ℝ)) = Real.log (((2 ^ a' * 3 ^ b' * 5 ^ c' : ℕ) : ℝ)) := by
    rw [key, key, h]
  have hpos : ∀ x y z : ℕ, (0 : ℝ) < ((2 ^ x * 3 ^ y * 5 ^ z : ℕ) : ℝ) := by
    intro x y z
    exact_mod_cast Nat.pos_of_ne_zero (by positivity)
  have hreal := Real.log_injOn_pos (Set.mem_Ioi.mpr (hpos a b c)) (Set.mem_Ioi.mpr (hpos a' b' c')) hlog
  have hnat : 2 ^ a * 3 ^ b * 5 ^ c = 2 ^ a' * 3 ^ b' * 5 ^ c' := by exact_mod_cast hreal
  obtain ⟨f2, f3, f5⟩ := factorization_two_three_five a b c
  obtain ⟨g2, g3, g5⟩ := factorization_two_three_five a' b' c'
  rw [hnat] at f2 f3 f5
  exact ⟨f2.symm.trans g2, f3.symm.trans g3, f5.symm.trans g5⟩

end YangMills.GoldenTree
