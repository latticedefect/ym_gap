import Mathlib
import YMGap.NormTwo
import YMGap.LadderBridge

/-!
# The half-step on the ladder: the rotation energy is the norm of `α − 1` (2026-11-17)

Tom, on `LadderBridge`: "explore other areas in the ymproof where this could connect"; of the three places found,
"Trace and table" (`TraceLadder.lean`), then "now write the blocks one". This is the blocks one.

## Where this comes from

* `YMGap/HalfBlock.lean`, `NormTwo.lean`: `ℤ⁴` read as the integer quaternions; a half-step of a block is
  multiplication by a quaternion `α` of norm `q`, a rotation with a dilation by `√q`; the lists of all quaternions
  of norm up to `7`.
* `YMGap/LadderGap.lean`: the rotation energy `q + 1 − 2√q cos θ ≥ (√q − 1)²` (`rotEnergy`,
  `gap_le_rotEnergy`), the plan's row Γ2; the ladder values `4cos²(π/n)` (`ladderS`).
* `YMGap/LadderBridge.lean`: the ladder value `s = σ²/p` of a trace `σ` and a determinant `p`; the corners
  `s = 0, 1, 4` of `(2,3,∞)` and the values `2`, `3` of the doubled and the tripled trace; at `q = 2` the rotation
  by `π/4` has the term `2` and the energy `1`, the cusp `2√2` and `3 − 2√2`.

## What is here

A quaternion `α = a + bi + cj + dk` has trace `2a` and norm `N = a² + b² + c² + d²`, and is the rotation by the
angle `θ` with `tr α = 2√N cos θ`, scaled by `√N` (`angle`, `tr_eq_angle`).

**1. The rotation energy is a norm.** `normSq_sub_one`: `N(α − 1) = N(α) − tr α + 1`.
**`rotEnergy_eq_normSq`**: `rotEnergy (N α) θ = N(α − 1)`: the energy `q + 1 − 2√q cos θ` of the plan's row Γ2 is
the squared distance from the half-step to the identity. `gap_le_normSq`: the bound `(√q − 1)²` is the reverse
triangle inequality `(|α| − 1)² ≤ |α − 1|²`.

**2. The ladder value of a half-step.** `ladderOf α = tr² / N`, which is `4cos² θ` (`ladderOf_angle`) and at most
`4` (`ladderOf_le_four`, from `tr_sq_le`): every half-step is on the rotation side of the ladder. It does not
change when `α` is scaled. `tr_mul_self`, `tr_mul_mul_self`: the trace of `α²` is `tr² − 2N` and that of `α³` is
`tr³ − 3N tr`, the doubled and the tripled trace of `LadderBridge` (`doubled_eq`, `tripled_eq`): the value `s = 2`
is where the square of the half-step has no real part, `s = 3` where its cube has none.

**3. A lattice half-step is at distance at least one.** `one_le_normSq_sub_one`: for an integer quaternion
`α ≠ 1`, `N(α − 1) ≥ 1`, whatever its norm. `cusp_lt_one`: at `q = 2` the bound of the ladder is `3 − 2√2 < 1`.
**`tr_le_two_of_norm_two`**, `tr_lt_edge_of_norm_two`: a half-step of norm two has trace at most `2`, where the
edge is `2√2`. This is one reading of Tom's "2 vs 2√2" (2026-11-17).

**4. The half-steps `1 + u`.** For a unit `u`: `N(1 + u) = 2 + tr u`, the ladder value of `1 + u` is its norm
(`ladderOf_one_add`), and its distance from the identity is one (`normSq_add_one_sub_one`).

* `onePlusI` (`1 + i`, norm two): ladder value `2 = ladderS 4`, the third corner of `(2,3,4)`; its square has no
  real part (`onePlusI_sq`); distance one from the identity (`onePlusI_sub_one`), which is
  `LadderBridge.rotEnergy_two_corner`.
* `onePlusOmega` (`1 + ω`, `ω = (1 + i + j + k)/2`, norm three; in doubled coordinates, below): ladder value
  `3 = ladderS 6`, the flat rung; its cube has no real part (`onePlusOmega_cube`); distance one from the identity
  (`onePlusOmega_sub_one`). `tr_le_three_of_norm_three`: a half-step of norm three has trace at most `3`, where
  the edge is `2√3`.

So the doubling and the tripling of the trace route (`s = 2`, `s = 3`) are the half-steps `1 + i` and `1 + ω` of
norm two and three.

**5. The units of the Hurwitz order sit on the three corners.** A Hurwitz quaternion is written in doubled
coordinates: `x` with four coordinates of one parity stands for `x/2` (`IsHurwitz`); its norm is `normSq x / 4`
and its ladder value is `ladderOf x`. `hurwitzUnits`: the units, `normSq x = 4` (`mem_hurwitzUnits`).
`hurwitzUnits_length`: twenty-four. **`hurwitzUnits_ladder`**: six have ladder value `0`, sixteen have `1`, two
have `4`. **`unit_corner`**: a unit has ladder value `ladderS 2`, `ladderS 3` or `4`: the corner `i`, the corner
`ρ` or the cusp of `(2,3,∞)`.

## What is and is not established

Exact: every statement above. Put together: the plan's row Γ2 (a rotation costs `q + 1 − 2√q cos θ`) is, for a
half-step, the distance `|α − 1|²`; on the lattice that distance is a positive integer, at least one, and the
value `(√q − 1)²` of the cusp is reached only by a real `α`, which is in the lattice only when `q` is a square. At
`q = 2` and `q = 3` the nearest half-steps are `1 + i` and `1 + ω`, at distance one, at the angles `π/4` and
`π/6`.

Readings, not theorems. That `N(π − 1) = q + 1 − t` is the number of points of an elliptic curve with Frobenius
`π` is classical; `Level167Curves.lean` has the curves by their invariants and no endomorphism, so it is not
joined here. That the trace of a half-step is the eigenvalue of a walk on classes: the ladder value of an
eigenvalue of `B_q` is `λ²/q` and Ramanujan is `s ≤ 4` (in `SurfaceGravity.lean`, as a velocity); here `s ≤ 4`
is Cauchy–Schwarz for one quaternion, a different statement.

Not established in this file (taken up the same day in `HurwitzOrder.lean` and `FrobeniusPoints.lean`: the
product, the count by trace for norms two and three, the numbers of points, Hasse's argument). The product
of Hurwitz quaternions is not set up (doubled coordinates carry the norm and the
trace only; the cube of `1 + ω` is computed on its double). No count of the half-steps of a given norm by their
trace beyond the units. Nothing about a gauge field, a measure or the transfer step. Not on a route.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.QuaternionLadder

open YangMills.HalfBlock LadderGap

/-! ## 1. Trace, norm, angle; the rotation energy -/

/-- The trace of an integer quaternion: twice its real part. -/
def tr (x : Q4) : ℤ := 2 * x.1

/-- The quaternion `1`. -/
def one : Q4 := (1, 0, 0, 0)

theorem normSq_nonneg (x : Q4) : 0 ≤ normSq x := by
  unfold normSq
  positivity

/-- `N(α − 1) = N(α) − tr α + 1`. -/
theorem normSq_sub_one (x : Q4) : normSq (x - one) = normSq x - tr x + 1 := by
  obtain ⟨a, b, c, d⟩ := x
  show (a - 1) ^ 2 + (b - 0) ^ 2 + (c - 0) ^ 2 + (d - 0) ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 - 2 * a + 1
  ring

/-- `N(α + 1) = N(α) + tr α + 1`. -/
theorem normSq_add_one (x : Q4) : normSq (x + one) = normSq x + tr x + 1 := by
  obtain ⟨a, b, c, d⟩ := x
  show (a + 1) ^ 2 + (b + 0) ^ 2 + (c + 0) ^ 2 + (d + 0) ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + 2 * a + 1
  ring

theorem tr_add_one (x : Q4) : tr (x + one) = tr x + 2 := by
  obtain ⟨a, b, c, d⟩ := x
  show 2 * (a + 1) = 2 * a + 2
  ring

/-- Cauchy–Schwarz: the trace squared is at most four times the norm. -/
theorem tr_sq_le (x : Q4) : tr x ^ 2 ≤ 4 * normSq x := by
  obtain ⟨a, b, c, d⟩ := x
  show (2 * a) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)
  nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]

/-- The trace of the square: the doubled trace of `LadderBridge`. -/
theorem tr_mul_self (x : Q4) : tr (mul x x) = tr x ^ 2 - 2 * normSq x := by
  simp only [tr, mul, normSq]
  ring

/-- The trace of the cube: the tripled trace of `LadderBridge`. -/
theorem tr_mul_mul_self (x : Q4) : tr (mul x (mul x x)) = tr x ^ 3 - 3 * normSq x * tr x := by
  simp only [tr, mul, normSq]
  ring

/-- The angle of a quaternion: it is the rotation by this angle, scaled by `√N`. -/
def angle (x : Q4) : ℝ := Real.arccos ((tr x : ℝ) / (2 * √(normSq x : ℝ)))

/-- `tr α = 2√N cos θ`. -/
theorem tr_eq_angle (x : Q4) (hx : 0 < normSq x) :
    (tr x : ℝ) = 2 * √(normSq x : ℝ) * Real.cos (angle x) := by
  have hN : (0 : ℝ) < (normSq x : ℝ) := by exact_mod_cast hx
  have hs : 0 < √(normSq x : ℝ) := Real.sqrt_pos.mpr hN
  have h2s : 0 < 2 * √(normSq x : ℝ) := by positivity
  have hle : (tr x : ℝ) ^ 2 ≤ (2 * √(normSq x : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hN.le]
    have h := tr_sq_le x
    have h' : ((tr x ^ 2 : ℤ) : ℝ) ≤ ((4 * normSq x : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    linarith
  obtain ⟨h1, h2⟩ := abs_le_of_sq_le_sq' hle h2s.le
  have hlo : -1 ≤ (tr x : ℝ) / (2 * √(normSq x : ℝ)) := by
    rw [le_div_iff₀ h2s]
    linarith
  have hhi : (tr x : ℝ) / (2 * √(normSq x : ℝ)) ≤ 1 := (div_le_one h2s).mpr h2
  unfold angle
  rw [Real.cos_arccos hlo hhi]
  have hne := h2s.ne'
  field_simp

/-- **The rotation energy of a half-step is the norm of `α − 1`.** -/
theorem rotEnergy_eq_normSq (x : Q4) (hx : 0 < normSq x) :
    rotEnergy (normSq x : ℝ) (angle x) = (normSq (x - one) : ℝ) := by
  unfold rotEnergy
  rw [← tr_eq_angle x hx, normSq_sub_one]
  push_cast
  ring

/-- The bound of the ladder, for a half-step: `(|α| − 1)² ≤ |α − 1|²`. -/
theorem gap_le_normSq (x : Q4) (hx : 0 < normSq x) :
    (√(normSq x : ℝ) - 1) ^ 2 ≤ (normSq (x - one) : ℝ) := by
  rw [← rotEnergy_eq_normSq x hx]
  exact gap_le_rotEnergy (by exact_mod_cast hx.le) _

/-! ## 2. The ladder value of a half-step -/

/-- The ladder value of a quaternion: the trace squared over the norm. -/
def ladderOf (x : Q4) : ℝ := (tr x : ℝ) ^ 2 / (normSq x : ℝ)

/-- Every half-step is on the rotation side of the ladder. -/
theorem ladderOf_le_four (x : Q4) : ladderOf x ≤ 4 := by
  unfold ladderOf
  have h := tr_sq_le x
  have hle : (tr x : ℝ) ^ 2 ≤ 4 * (normSq x : ℝ) := by
    have h' : ((tr x ^ 2 : ℤ) : ℝ) ≤ ((4 * normSq x : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    exact h'
  have hN : (0 : ℝ) ≤ (normSq x : ℝ) := by exact_mod_cast normSq_nonneg x
  rcases hN.eq_or_lt with h0 | h0
  · rw [← h0, div_zero]
    norm_num
  · rw [div_le_iff₀ h0]
    exact hle

/-- The ladder value is `4cos² θ`. -/
theorem ladderOf_angle (x : Q4) (hx : 0 < normSq x) : ladderOf x = 4 * Real.cos (angle x) ^ 2 := by
  have hN : (0 : ℝ) < (normSq x : ℝ) := by exact_mod_cast hx
  unfold ladderOf
  rw [tr_eq_angle x hx, mul_pow, mul_pow, Real.sq_sqrt hN.le, div_eq_iff hN.ne']
  ring

/-! ## 3. A lattice half-step is at distance at least one -/

/-- A nonzero integer quaternion has norm at least one. -/
theorem one_le_normSq {y : Q4} (hy : y ≠ 0) : 1 ≤ normSq y := by
  by_contra hlt
  have hnn := normSq_nonneg y
  have h0 : normSq y = 0 := by omega
  apply hy
  obtain ⟨a, b, c, d⟩ := y
  have h0' : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0 := h0
  have ha : a = 0 := (pow_eq_zero_iff two_ne_zero).mp
    (by linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d])
  have hb : b = 0 := (pow_eq_zero_iff two_ne_zero).mp
    (by linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d])
  have hc : c = 0 := (pow_eq_zero_iff two_ne_zero).mp
    (by linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d])
  have hd : d = 0 := (pow_eq_zero_iff two_ne_zero).mp
    (by linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d])
  subst ha hb hc hd
  rfl

/-- **A lattice half-step other than `1` is at distance at least one from `1`.** -/
theorem one_le_normSq_sub_one {x : Q4} (hx : x ≠ one) : 1 ≤ normSq (x - one) :=
  one_le_normSq (sub_ne_zero.mpr hx)

/-- At `q = 2` the bound of the ladder is below one. -/
theorem cusp_lt_one : rotEnergy 2 0 < 1 := by
  rw [LadderBridge.rotEnergy_two_cusp]
  have := LadderBridge.two_lt_edge.1
  linarith

/-- **A half-step of norm two has trace at most `2`.** -/
theorem tr_le_two_of_norm_two (x : Q4) (hx : normSq x = 2) : tr x ≤ 2 := by
  have h := tr_sq_le x
  rw [hx] at h
  by_contra hc
  have h3 : 3 ≤ tr x := by omega
  nlinarith

/-- `2` against `2√2`: the trace of a half-step of norm two, and the edge. -/
theorem tr_lt_edge_of_norm_two (x : Q4) (hx : normSq x = 2) :
    (tr x : ℝ) ≤ 2 ∧ (2 : ℝ) < 2 * √(normSq x : ℝ) := by
  refine ⟨by exact_mod_cast tr_le_two_of_norm_two x hx, ?_⟩
  rw [hx]
  push_cast
  exact LadderBridge.two_lt_edge.1

/-! ## 4. The half-steps `1 + u` -/

/-- **For a unit `u`, the half-step `1 + u` has ladder value equal to its norm.** -/
theorem ladderOf_one_add (u : Q4) (hu : normSq u = 1) (h : tr u ≠ -2) :
    ladderOf (u + one) = (normSq (u + one) : ℝ) := by
  have ht : (tr u : ℝ) ≠ -2 := by exact_mod_cast h
  have hd : (1 : ℝ) + (tr u : ℝ) + 1 ≠ 0 := by
    intro h0
    apply ht
    linarith
  unfold ladderOf
  rw [normSq_add_one, tr_add_one, hu]
  push_cast
  rw [div_eq_iff hd]
  ring

/-- The half-step `1 + u` is at the distance `N(u)` from the identity: one, for a unit. -/
theorem normSq_add_one_sub_one (u : Q4) : normSq (u + one - one) = normSq u := by
  rw [add_sub_cancel_right]

/-- The half-step `1 + i` of norm two. -/
def onePlusI : Q4 := (1, 1, 0, 0)

theorem onePlusI_norm : normSq onePlusI = 2 := by decide

theorem onePlusI_tr : tr onePlusI = 2 := by decide

/-- `1 + i` is at distance one from the identity. -/
theorem onePlusI_sub_one : normSq (onePlusI - one) = 1 := by decide

/-- The square of `1 + i` has no real part: the doubled trace vanishes. -/
theorem onePlusI_sq : tr (mul onePlusI onePlusI) = 0 := by decide

/-- The ladder value of `1 + i` is `2`, the third corner of `(2,3,4)`. -/
theorem onePlusI_ladder : ladderOf onePlusI = ladderS 4 := by
  rw [LadderBridge.ladderS_four]
  unfold ladderOf
  rw [onePlusI_tr, onePlusI_norm]
  norm_num

/-! ## 5. The Hurwitz order, in doubled coordinates -/

/-- A Hurwitz quaternion in doubled coordinates: the four coordinates have one parity. It stands for `x/2`. -/
def IsHurwitz (x : Q4) : Prop :=
  x.1 % 2 = x.2.1 % 2 ∧ x.2.1 % 2 = x.2.2.1 % 2 ∧ x.2.2.1 % 2 = x.2.2.2 % 2

instance : DecidablePred IsHurwitz := fun x => by
  unfold IsHurwitz
  infer_instance

/-- The half-step `1 + ω` of norm three, `ω = (1 + i + j + k)/2`, in doubled coordinates. -/
def onePlusOmega : Q4 := (3, 1, 1, 1)

theorem onePlusOmega_hurwitz : IsHurwitz onePlusOmega := by decide

/-- Its norm is three (`normSq = 4 · 3` in doubled coordinates). -/
theorem onePlusOmega_norm : normSq onePlusOmega = 4 * 3 := by decide

/-- `1 + ω` is at distance one from the identity (`2` in doubled coordinates). -/
theorem onePlusOmega_sub_one : normSq (onePlusOmega - (2, 0, 0, 0)) = 4 * 1 := by decide

/-- The cube of `1 + ω` has no real part: the tripled trace vanishes. -/
theorem onePlusOmega_cube : tr (mul onePlusOmega (mul onePlusOmega onePlusOmega)) = 0 := by decide

/-- The ladder value of `1 + ω` is `3`, the flat rung. -/
theorem onePlusOmega_ladder : ladderOf onePlusOmega = ladderS 6 := by
  rw [LadderBridge.ladderS_six]
  have h1 : tr onePlusOmega = 6 := by decide
  unfold ladderOf
  rw [h1, onePlusOmega_norm]
  norm_num

/-- **A half-step of norm three has trace at most `3`** (doubled coordinates: the trace of `x/2` is `x.1`). -/
theorem tr_le_three_of_norm_three (x : Q4) (hx : normSq x = 4 * 3) : x.1 ≤ 3 := by
  have h : x.1 ^ 2 ≤ normSq x := by
    unfold normSq
    nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2.1, sq_nonneg x.2.2.2]
  rw [hx] at h
  by_contra hc
  have h4 : 4 ≤ x.1 := by omega
  nlinarith

/-- The units of the Hurwitz order, in doubled coordinates. -/
def hurwitzUnits : List Q4 := (ofNorm 4).filter fun x => IsHurwitz x

theorem mem_hurwitzUnits (x : Q4) : x ∈ hurwitzUnits ↔ normSq x = 4 ∧ IsHurwitz x := by
  unfold hurwitzUnits
  rw [List.mem_filter, NormTwo.mem_ofNorm (by norm_num)]
  simp

set_option maxRecDepth 100000 in
/-- The Hurwitz order has twenty-four units. -/
theorem hurwitzUnits_length : hurwitzUnits.length = 24 := by decide

set_option maxRecDepth 100000 in
/-- **The ladder values of the twenty-four units**: six at `0`, sixteen at `1`, two at `4`. -/
theorem hurwitzUnits_ladder :
    (hurwitzUnits.filter fun x => x.1 ^ 2 = 0).length = 6 ∧
    (hurwitzUnits.filter fun x => x.1 ^ 2 = 1).length = 16 ∧
    (hurwitzUnits.filter fun x => x.1 ^ 2 = 4).length = 2 := by decide

/-- The ladder value of a unit, in doubled coordinates, is the square of its first coordinate. -/
theorem ladderOf_unit (x : Q4) (hx : normSq x = 4) : ladderOf x = (x.1 : ℝ) ^ 2 := by
  unfold ladderOf tr
  rw [hx]
  push_cast
  ring

/-- **A unit sits on a corner of `(2,3,∞)`**: its ladder value is `ladderS 2 = 0` (the corner `i`),
`ladderS 3 = 1` (the corner `ρ`) or `4` (the cusp). -/
theorem unit_corner (x : Q4) (hx : normSq x = 4) :
    ladderOf x = ladderS 2 ∨ ladderOf x = ladderS 3 ∨ ladderOf x = 4 := by
  rw [ladderOf_unit x hx, LadderBridge.ladderS_two, LadderBridge.ladderS_three]
  obtain ⟨⟨h1, h2⟩, -⟩ := coord_bound x (by rw [hx]; norm_num)
  have h : x.1 = -2 ∨ x.1 = -1 ∨ x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 := by omega
  rcases h with h | h | h | h | h <;> rw [h] <;> norm_num

end YangMills.QuaternionLadder

#print axioms YangMills.QuaternionLadder.rotEnergy_eq_normSq
#print axioms YangMills.QuaternionLadder.gap_le_normSq
#print axioms YangMills.QuaternionLadder.ladderOf_le_four
#print axioms YangMills.QuaternionLadder.one_le_normSq_sub_one
#print axioms YangMills.QuaternionLadder.tr_lt_edge_of_norm_two
#print axioms YangMills.QuaternionLadder.ladderOf_one_add
#print axioms YangMills.QuaternionLadder.onePlusI_ladder
#print axioms YangMills.QuaternionLadder.onePlusOmega_ladder
#print axioms YangMills.QuaternionLadder.hurwitzUnits_ladder
#print axioms YangMills.QuaternionLadder.unit_corner
