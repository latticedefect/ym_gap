import Mathlib.Tactic

/-!
# The half-step of a block: quaternions of norm `q` on `ℤ⁴` (2026-11-15)

Tom's reading of the thesis's primes (confirmed 2026-11-15): `q` is a blocking scale, `P` the family of lattices.
A Hecke operator `T_q` on a quaternion module is a sum over the coarser sublattices `αΛ` for the quaternions `α` of
norm `q`; each is a rotation of `Λ` together with a dilation by `√q`.

The block step of the OpenAI submission (`YM/RG/Patch.lean`, `Block.lean`, `YM/Lattice/Subdivision.lean`) is a
different move. Its block side `L` is odd and at least `3`, and a coarse site `x` sits at the fine site `L · x`: the
coarse lattice is the scalar multiple `L · ℤ⁴`, the same lattice shape, index `L⁴`.

This file records, on `ℤ⁴` read as the integer quaternions, how the two are related:

* `normSq_mul`: multiplying by `α` multiplies every squared length by the norm of `α`: a similarity of scale `√q`.
* **`conj_mul_mul`**: multiplying by `α` and then by its conjugate is multiplication by the integer `q`. So the
  scalar block `q · ℤ⁴` is two half-steps, `ℤ⁴ ⊃ α ℤ⁴ ⊃ ᾱ α ℤ⁴ = q ℤ⁴`: the submission's step with `L = q` is the
  out-and-back pair, and the Hecke step is one of its halves.
* `count_three`, `count_five`, `count_seven`: there are `8 (q + 1) = 32, 48, 64` integer quaternions of norm
  `q = 3, 5, 7`. Up to the `8` units `±1, ±i, ±j, ±k` that is `q + 1` half-step sublattices: the degree of `T_q`.
  These are the three smallest block sides the submission allows. `q = 2` is not one of them (`L` is odd); the
  half-step of norm `2` is `1 + i`, the step of the `D4` lattice of the thesis's Wilson kernel.
* `coord_bound`: a quaternion of norm at most `7` has coordinates in `[−2, 2]`, so the counts are over all of `ℤ⁴`.

Nothing here is about a gauge field or a measure. No block kernel for a half-step is defined in the submission, in
the thesis or here; with one, the submission's step at `L = q` would factor into two Hecke-type steps.
-/

set_option autoImplicit false

namespace YangMills.HalfBlock

/-- An integer quaternion `a + b i + c j + d k`, as a point of `ℤ⁴`. -/
abbrev Q4 := ℤ × ℤ × ℤ × ℤ

/-- The norm `a² + b² + c² + d²`. -/
def normSq (x : Q4) : ℤ := x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2

/-- The quaternion product. -/
def mul (a x : Q4) : Q4 :=
  (a.1 * x.1 - a.2.1 * x.2.1 - a.2.2.1 * x.2.2.1 - a.2.2.2 * x.2.2.2,
   a.1 * x.2.1 + a.2.1 * x.1 + a.2.2.1 * x.2.2.2 - a.2.2.2 * x.2.2.1,
   a.1 * x.2.2.1 - a.2.1 * x.2.2.2 + a.2.2.1 * x.1 + a.2.2.2 * x.2.1,
   a.1 * x.2.2.2 + a.2.1 * x.2.2.1 - a.2.2.1 * x.2.1 + a.2.2.2 * x.1)

/-- The conjugate. -/
def conj (a : Q4) : Q4 := (a.1, -a.2.1, -a.2.2.1, -a.2.2.2)

/-- **A half-step is a similarity of scale `√q`**: the norm is multiplicative. -/
theorem normSq_mul (a x : Q4) : normSq (mul a x) = normSq a * normSq x := by
  simp only [normSq, mul]
  ring

/-- **Two half-steps are the scalar block**: `ᾱ (α x) = N(α) x`. -/
theorem conj_mul_mul (a x : Q4) :
    mul (conj a) (mul a x) = (normSq a * x.1, normSq a * x.2.1, normSq a * x.2.2.1, normSq a * x.2.2.2) := by
  simp only [mul, conj, normSq, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- A quaternion of norm at most `7` has every coordinate between `−2` and `2`. -/
theorem coord_bound (x : Q4) (h : normSq x ≤ 7) :
    (-2 ≤ x.1 ∧ x.1 ≤ 2) ∧ (-2 ≤ x.2.1 ∧ x.2.1 ≤ 2) ∧ (-2 ≤ x.2.2.1 ∧ x.2.2.1 ≤ 2) ∧
      (-2 ≤ x.2.2.2 ∧ x.2.2.2 ≤ 2) := by
  unfold normSq at h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    nlinarith [sq_nonneg x.1, sq_nonneg x.2.1, sq_nonneg x.2.2.1, sq_nonneg x.2.2.2]

/-- The coordinates that a quaternion of norm at most `7` can have. -/
def range2 : List ℤ := [-2, -1, 0, 1, 2]

/-- The integer quaternions of norm `q` with coordinates in `[−2, 2]`. -/
def ofNorm (q : ℤ) : List Q4 :=
  (range2.flatMap fun a => range2.flatMap fun b => range2.flatMap fun c => range2.map fun d => (a, b, c, d)).filter
    fun x => normSq x = q

set_option maxRecDepth 100000 in
/-- **`32 = 8 · 4` integer quaternions of norm `3`**: four half-step sublattices, the degree of `T_3`. -/
theorem count_three : (ofNorm 3).length = 32 := by decide

set_option maxRecDepth 100000 in
/-- **`48 = 8 · 6` integer quaternions of norm `5`**: six half-step sublattices, the degree of `T_5`. -/
theorem count_five : (ofNorm 5).length = 48 := by decide

set_option maxRecDepth 100000 in
/-- **`64 = 8 · 8` integer quaternions of norm `7`**: eight half-step sublattices, the degree of `T_7`. -/
theorem count_seven : (ofNorm 7).length = 64 := by decide

end YangMills.HalfBlock
