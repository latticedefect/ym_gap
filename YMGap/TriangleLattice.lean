import YMGap.LadderGap
import YMGap.E8Paths

/-!
# The triangle makes the lattice: the ladders merged (2026-11-18)

Tom, 2026-11-18: "so what are you doing we have our own ym ladders here"; "the ladders should merge the code should
show you the triangles make dimensions nad geometry".

## Where it comes from

* `LadderGap.lean`, the `(2, 3, n)` ladder: `excess n = π (1/n − 1/6)`, curvature × area by Gauss–Bonnet. The
  docstring of its `excess_eq` says "the numerator `6 − n` is the Cartan determinant of the tree `T_{2,3,n}`"; that is
  not proved there.
* rh-lean `intake/raw/plans_2026-11-03/triangle_family/NOTES.md` §6: "The map `D |-> (p,q,r)` is Tom's and has not
  been given"; the observation `E_N = T_{2,3,N-3}` is offered there from memory and not proposed.
* The code: `E8Paths.cartan_eq_E8` (the paper's Cartan matrix is Mathlib's `E₈` with its nodes relabelled; from the
  branch node its arms have `4, 2, 1` vertices, `paperNode`) and `E8Names.codeLabellings_length` (168).

## What is here

* `pathForm_eq`: the form of a path of `m` vertices joined at its end to a vertex `z m`, eliminated from the free end:
  weights `(k + 2)/(k + 1)` and, left on `z m`, `−m/(m + 1)`.
* **`starForm_eq`**: for every triangle `(p, q, r)`, the form of the star `T_{p,q,r}` (arms of `p − 1`, `q − 1`,
  `r − 1` vertices at a centre `c`) is a sum of squares with positive weights plus `(1/p + 1/q + 1/r − 1) c²`: the
  angle excess of the triangle with angles `π/p`, `π/q`, `π/r`, divided by `π`.
* **`star_23n`**: for `(2, 3, n)` that number is `LadderGap.excess n / π`. `star_23n_marks`: on the marks
  `z_k = (k + 1)/(m + 1) · c` of each arm the squares vanish and the form is the excess term.
* **`star_posDef`**: for `n < 6` (the sphere) the form is positive definite. **`star_affine_null`**: at `n = 6`
  (flat) the marks `3; 2, 4; 1, 2, 3, 4, 5; 6` (those of affine `E₈`) are a null vector. **`star_lorentzian`**: for
  `n > 6` (hyperbolic) the marks have negative square and the form is positive definite on the hyperplane `c = 0`:
  one negative direction, signature `(n + 2, 1)`, the shape of the Hodge index.
* `star_dimension`: the star of `(2, 3, n)` has `n + 3` vertices. The rung of dimension `D` is the triangle
  `(2, 3, D − 3)`.
* **`e8_star`**: the form of `E₈` (Mathlib's Cartan matrix, `E8Hodge.C8`) is the star of `(2, 3, 5)`, centre weight
  `1/30`. The code's `E₈` (`E8Paths.cartan_eq_E8`, `rows_eq_rootList`) is the `(2, 3, 5)` rung, and so is the `E₈` of
  `E8Hodge` and `DLadder`.
* **`code_klein`**: the code's 168 is `2(g − 1)/|excess(7)/π|` at genus `3`, Hurwitz's count for the `(2, 3, 7)`
  triangle.
* **The `(2, 3, 7)` rung is the Hodge model** (Tom: "Yes, join it"). `toStar`, `fromStar`: an integer change of
  variables and its integer inverse (`toStar_fromStar`, `fromStar_toStar`, `toStar_cast`, `fromStar_cast`) from
  rh-lean's `U ⊕ E₈` to the star of `(2, 3, 7)`: the `E₈` coordinates on the `(2, 3, 5)` sub-star, and on `U` the
  marks `δ` of the flat `(2, 3, 6)` sub-star and `α + δ`, `α` the last vertex. **`e10_hodge`**: the star's form at
  `toStar u` is `−B(u, u)`, `B = U ⊕ E₈(−1)` the Néron–Severi form of `E8Hodge`: `E₁₀ = T_{2,3,7} ≅ U ⊕ E₈`. The
  model's ample class `H = e + f` is `2δ + α` (`toStar_ample`), of square `−2` on the star (`e10_ample`): the one
  negative direction of `star_lorentzian`; on the `E₈` summand the star's form is the `E₈` form (`e10_shioda`).

## What this settles and what it does not

Settled: for the stars of the triangles, the dimension is the number of vertices and the geometry is the sign of the
weight left on the centre, which is the triangle's curvature: positive definite on the sphere, a null vector when flat,
one negative direction when hyperbolic. For `(2, 3, n)` the weight is `LadderGap.excess n / π`, so the triangle ladder
and the lattice ladder are one ladder, with `E₈` at `n = 5`; at `n = 7` the lattice is rh-lean's Hodge model
`U ⊕ E₈` up to sign, its ample class the negative direction (`e10_hodge`, `e10_ample`).

Not settled. The determinant `6 − n` as a statement about matrices for general `n` (it is the product of the weights;
only `n = 5` has `Matrix.det`, `E8Hodge.E₈_det`). That the code's
168 is the group of Klein's quartic (`GL(3, 2) ≅ PSL(2, 7)` and Hurwitz's theorem are classical; only the arithmetic is
here). The rungs `D = 4` and `D = 2` of rh-lean's D-ladder (`ℤ⁴`, `ℤ²`) are not stars of `(2, 3, D − 3)` (the star of
`(2, 3, 1)` is `A₄`). Nothing here is about gauge fields or on a route to the terminal (since: five of its theorems,
`arm_end`, `pathForm_eq`, `pathSquares_nonneg`, `starForm_eq` and `star_23n`, are on a route, used by the door
`jointExistenceWithGap_of_starIsometry` of `TriangleHodge.lean`, from `FamilyStarIsometry` and `FamilyPeriodDefect`,
by `dag/graph.jsonl`; still nothing here is about gauge fields).
-/

open Finset Matrix

noncomputable section

namespace YangMills.TriangleLattice

/-- The form of a path `z 0, …, z (m − 1)` whose vertex `m − 1` is joined to `z m`. -/
def pathForm (m : ℕ) (z : ℕ → ℝ) : ℝ := ∑ i ∈ range m, (2 * z i ^ 2 - 2 * z i * z (i + 1))

/-- The squares of the elimination along a path. -/
def pathSquares (m : ℕ) (z : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range m, ((k + 2 : ℝ) / (k + 1)) * (z k - ((k + 1 : ℝ) / (k + 2)) * z (k + 1)) ^ 2

/-- **Elimination along a path**, from its free end. -/
theorem pathForm_eq (m : ℕ) (z : ℕ → ℝ) :
    pathForm m z = pathSquares m z - ((m : ℝ) / (m + 1)) * z m ^ 2 := by
  induction m with
  | zero => simp [pathForm, pathSquares]
  | succ m ih =>
    have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
    have e1 : pathForm (m + 1) z = pathForm m z + (2 * z m ^ 2 - 2 * z m * z (m + 1)) := by
      simp only [pathForm, sum_range_succ]
    have e2 : pathSquares (m + 1) z = pathSquares m z +
        ((m + 2 : ℝ) / (m + 1)) * (z m - ((m + 1 : ℝ) / (m + 2)) * z (m + 1)) ^ 2 := by
      simp [pathSquares, sum_range_succ]
    rw [e1, e2, ih]
    push_cast
    field_simp
    ring

theorem pathSquares_nonneg (m : ℕ) (z : ℕ → ℝ) : 0 ≤ pathSquares m z :=
  sum_nonneg fun k _ => by positivity

/-- An arm of `m` vertices ending at the centre `c`. -/
def arm (m : ℕ) (z : ℕ → ℝ) (c : ℝ) : ℕ → ℝ := fun i => if i < m then z i else c

theorem arm_end (m : ℕ) (z : ℕ → ℝ) (c : ℝ) : arm m z c m = c := by simp [arm]

/-- The form of the star `T_{p,q,r}`: the centre `c` and three arms of `p − 1`, `q − 1`, `r − 1` vertices, each read
from its free end (`2c²` and the three path forms). -/
def starForm (p q r : ℕ) (a b d : ℕ → ℝ) (c : ℝ) : ℝ :=
  2 * c ^ 2 + pathForm (p - 1) (arm (p - 1) a c) + pathForm (q - 1) (arm (q - 1) b c) +
    pathForm (r - 1) (arm (r - 1) d c)

/-- The squares of the elimination along the three arms. -/
def starSquares (p q r : ℕ) (a b d : ℕ → ℝ) (c : ℝ) : ℝ :=
  pathSquares (p - 1) (arm (p - 1) a c) + pathSquares (q - 1) (arm (q - 1) b c) +
    pathSquares (r - 1) (arm (r - 1) d c)

/-- **The star of a triangle**: its form is the squares plus `(1/p + 1/q + 1/r − 1) c²`, the angle excess of the
triangle `(π/p, π/q, π/r)` over `π`. -/
theorem starForm_eq {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (a b d : ℕ → ℝ) (c : ℝ) :
    starForm p q r a b d c = starSquares p q r a b d c + (1 / p + 1 / q + 1 / r - 1) * c ^ 2 := by
  rw [starForm, starSquares, pathForm_eq, pathForm_eq, pathForm_eq, arm_end, arm_end, arm_end]
  have ep : ((p - 1 : ℕ) : ℝ) = p - 1 := by rw [Nat.cast_sub hp]; simp
  have eq' : ((q - 1 : ℕ) : ℝ) = q - 1 := by rw [Nat.cast_sub hq]; simp
  have er : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub hr]; simp
  rw [ep, eq', er]
  have hp' : (p : ℝ) ≠ 0 := by positivity
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have hr' : (r : ℝ) ≠ 0 := by positivity
  have kp : ((p : ℝ) - 1) / ((p : ℝ) - 1 + 1) = 1 - 1 / p := by rw [sub_add_cancel]; field_simp
  have kq : ((q : ℝ) - 1) / ((q : ℝ) - 1 + 1) = 1 - 1 / q := by rw [sub_add_cancel]; field_simp
  have kr : ((r : ℝ) - 1) / ((r : ℝ) - 1 + 1) = 1 - 1 / r := by rw [sub_add_cancel]; field_simp
  rw [kp, kq, kr]
  ring

/-- **The weight on the centre of `T_{2,3,n}` is the excess of the `(2, 3, n)` triangle** over `π`
(`LadderGap.excess`). -/
theorem star_23n {n : ℕ} (hn : 0 < n) (a b d : ℕ → ℝ) (c : ℝ) :
    starForm 2 3 n a b d c = starSquares 2 3 n a b d c + LadderGap.excess n / Real.pi * c ^ 2 := by
  rw [starForm_eq (by norm_num) (by norm_num) hn, LadderGap.excess]
  congr 1
  field_simp
  push_cast
  ring

/-- The marks: the arm of `m` vertices with `z k = (k + 1)/(m + 1) · c`. -/
noncomputable def marks (m : ℕ) (c : ℝ) : ℕ → ℝ := fun k => ((k + 1 : ℝ) / (m + 1)) * c

/-- On the marks the squares of a path vanish. -/
theorem pathSquares_marks (m : ℕ) (c : ℝ) : pathSquares m (arm m (marks m c) c) = 0 := by
  apply sum_eq_zero
  intro k hk
  rw [mem_range] at hk
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  by_cases hk1 : k + 1 < m
  · simp only [arm, if_pos hk, if_pos hk1, marks]
    push_cast
    field_simp
    ring
  · have hkm : k + 1 = m := by omega
    simp only [arm, if_pos hk, if_neg hk1, marks]
    subst hkm
    push_cast
    field_simp
    ring

/-- On the marks the squares of the star vanish. -/
theorem starSquares_marks (p q r : ℕ) (c : ℝ) :
    starSquares p q r (marks (p - 1) c) (marks (q - 1) c) (marks (r - 1) c) c = 0 := by
  simp [starSquares, pathSquares_marks]

/-- **On the marks the form is the excess.** -/
theorem star_23n_marks {n : ℕ} (hn : 0 < n) (c : ℝ) :
    starForm 2 3 n (marks 1 c) (marks 2 c) (marks (n - 1) c) c = LadderGap.excess n / Real.pi * c ^ 2 := by
  rw [star_23n hn]
  have := starSquares_marks 2 3 n c
  simp only [show (2 : ℕ) - 1 = 1 from rfl, show (3 : ℕ) - 1 = 2 from rfl] at this
  rw [this, zero_add]

/-- **`E₈` is the star of `(2, 3, 5)`**: Mathlib's Cartan form, with the centre at node 3 and the arms `1`; `0, 2`;
`7, 6, 5, 4`. -/
theorem e8_star (x : Fin 8 → ℝ) :
    x ⬝ᵥ (RH.Plans.E8Hodge.C8 *ᵥ x) =
      starForm 2 3 5 (fun _ => x 1) (fun i => if i = 0 then x 0 else x 2)
        (fun i => if i = 0 then x 7 else if i = 1 then x 6 else if i = 2 then x 5 else x 4) (x 3) := by
  rw [RH.Plans.E8Hodge.e8_form_expand]
  simp [starForm, pathForm, arm, sum_range_succ]
  ring

/-- With the centre at zero, a path whose squares vanish is zero. -/
theorem path_zero {m : ℕ} {z : ℕ → ℝ} (h : pathSquares m z = 0) (hm : z m = 0) : ∀ i ≤ m, z i = 0 := by
  have hsq := (sum_eq_zero_iff_of_nonneg (fun k _ => by positivity)).1 h
  have step : ∀ k < m, z k = ((k + 1 : ℝ) / (k + 2)) * z (k + 1) := by
    intro k hk
    have h0 := hsq k (mem_range.2 hk)
    have hpos : ((k + 2 : ℝ) / (k + 1)) ≠ 0 := by positivity
    have h1 := pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h0).resolve_left hpos)
    linarith
  have key : ∀ j i, i + j = m → z i = 0 := by
    intro j
    induction j with
    | zero => intro i hi; rw [show i = m by omega]; exact hm
    | succ j ih => intro i hi; rw [step i (by omega), ih (i + 1) (by omega), mul_zero]
  intro i hi
  exact key (m - i) i (by omega)

theorem arm_lt {m : ℕ} {z : ℕ → ℝ} {c : ℝ} {i : ℕ} (hi : i < m) : arm m z c i = z i := by simp [arm, hi]

/-- **Sphere side (`n < 6`): the form of `T_{2,3,n}` is positive definite.** -/
theorem star_posDef {n : ℕ} (hn : 0 < n) (h6 : n < 6) (a b d : ℕ → ℝ) (c : ℝ) :
    0 ≤ starForm 2 3 n a b d c ∧
      (starForm 2 3 n a b d c = 0 → c = 0 ∧ a 0 = 0 ∧ b 0 = 0 ∧ b 1 = 0 ∧ ∀ i < n - 1, d i = 0) := by
  have he := (LadderGap.excess_pos_iff hn).2 h6
  have hc : 0 < LadderGap.excess n / Real.pi := div_pos he Real.pi_pos
  have hA := pathSquares_nonneg (2 - 1) (arm (2 - 1) a c)
  have hB := pathSquares_nonneg (3 - 1) (arm (3 - 1) b c)
  have hD := pathSquares_nonneg (n - 1) (arm (n - 1) d c)
  rw [star_23n hn, starSquares]
  refine ⟨by positivity, fun h0 => ?_⟩
  have hc0 : c = 0 := by
    have : LadderGap.excess n / Real.pi * c ^ 2 = 0 := by nlinarith [sq_nonneg c]
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left hc.ne')
  subst hc0
  have eA : pathSquares (2 - 1) (arm (2 - 1) a 0) = 0 := by nlinarith [sq_nonneg (0 : ℝ)]
  have eB : pathSquares (3 - 1) (arm (3 - 1) b 0) = 0 := by nlinarith [sq_nonneg (0 : ℝ)]
  have eD : pathSquares (n - 1) (arm (n - 1) d 0) = 0 := by nlinarith [sq_nonneg (0 : ℝ)]
  have zA := path_zero eA (arm_end _ _ _)
  have zB := path_zero eB (arm_end _ _ _)
  have zD := path_zero eD (arm_end _ _ _)
  refine ⟨rfl, ?_, ?_, ?_, fun i hi => ?_⟩
  · have := zA 0 (by norm_num); rwa [arm_lt (by norm_num)] at this
  · have := zB 0 (by norm_num); rwa [arm_lt (by norm_num)] at this
  · have := zB 1 (by norm_num); rwa [arm_lt (by norm_num)] at this
  · have := zD i hi.le; rwa [arm_lt hi] at this

/-- **Flat (`n = 6`): affine `E₈`.** The marks `3; 2, 4; 1, 2, 3, 4, 5; 6` are a null vector. -/
theorem star_affine_null : starForm 2 3 6 (marks 1 6) (marks 2 6) (marks 5 6) 6 = 0 := by
  rw [star_23n_marks (by norm_num), (LadderGap.excess_eq_zero_iff (by norm_num)).2 rfl]
  simp

/-- **Hyperbolic side (`n > 6`): exactly one negative direction.** The marks with `c = 1` have negative square, and
the form is positive definite on the hyperplane `c = 0`: the signature is `(n + 2, 1)`. -/
theorem star_lorentzian {n : ℕ} (hn : 6 < n) :
    starForm 2 3 n (marks 1 1) (marks 2 1) (marks (n - 1) 1) 1 < 0 ∧
      ∀ a b d : ℕ → ℝ, 0 ≤ starForm 2 3 n a b d 0 ∧
        (starForm 2 3 n a b d 0 = 0 → a 0 = 0 ∧ b 0 = 0 ∧ b 1 = 0 ∧ ∀ i < n - 1, d i = 0) := by
  have hn0 : 0 < n := by omega
  refine ⟨?_, fun a b d => ?_⟩
  · rw [star_23n_marks hn0, one_pow, mul_one]
    exact div_neg_of_neg_of_pos ((LadderGap.excess_neg_iff hn0).2 hn) Real.pi_pos
  · have hA := pathSquares_nonneg (2 - 1) (arm (2 - 1) a 0)
    have hB := pathSquares_nonneg (3 - 1) (arm (3 - 1) b 0)
    have hD := pathSquares_nonneg (n - 1) (arm (n - 1) d 0)
    rw [star_23n hn0, starSquares]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    refine ⟨by positivity, fun h0 => ?_⟩
    have eA : pathSquares (2 - 1) (arm (2 - 1) a 0) = 0 := by linarith
    have eB : pathSquares (3 - 1) (arm (3 - 1) b 0) = 0 := by linarith
    have eD : pathSquares (n - 1) (arm (n - 1) d 0) = 0 := by linarith
    have zA := path_zero eA (arm_end _ _ _)
    have zB := path_zero eB (arm_end _ _ _)
    have zD := path_zero eD (arm_end _ _ _)
    refine ⟨?_, ?_, ?_, fun i hi => ?_⟩
    · have := zA 0 (by norm_num); rwa [arm_lt (by norm_num)] at this
    · have := zB 0 (by norm_num); rwa [arm_lt (by norm_num)] at this
    · have := zB 1 (by norm_num); rwa [arm_lt (by norm_num)] at this
    · have := zD i hi.le; rwa [arm_lt hi] at this

/-- **The triangle makes the dimension**: the star of `(2, 3, n)` has `n + 3` vertices. -/
theorem star_dimension {n : ℕ} (hn : 0 < n) : (2 - 1) + (3 - 1) + (n - 1) + 1 = n + 3 := by omega

/-- **The code's 168 is the `(2, 3, 7)` triangle's**: `2(g − 1)/|excess(7)/π|` at genus `3`. -/
theorem code_klein :
    (E8Names.codeLabellings.length : ℝ) = 2 * (3 - 1) / (-(LadderGap.excess 7 / Real.pi)) := by
  rw [E8Names.codeLabellings_length.1, LadderGap.excess]
  field_simp
  norm_num


/-! ## The `(2, 3, 7)` rung is the Hodge model

Tom, 2026-11-18: "Yes, join it". -/

section Hodge

open RH.Plans.E8Hodge

/-- The form of the star of `(2, 3, 7)` on ten coordinates: `v 0` the arm of one vertex; `v 1, v 2` the arm of two,
free end first; `v 3, …, v 8` the arm of six, free end first; `v 9` the centre. -/
def e10Form (v : Fin 10 → ℝ) : ℝ :=
  starForm 2 3 7 (fun _ => v 0) (fun i => if i = 0 then v 1 else v 2)
    (fun i => if i = 0 then v 3 else if i = 1 then v 4 else if i = 2 then v 5 else if i = 3 then v 6
      else if i = 4 then v 7 else v 8) (v 9)

/-- **The change of variables from rh-lean's Hodge model `U ⊕ E₈` to the star of `(2, 3, 7)`**: the `E₈` coordinates
on the `(2, 3, 5)` sub-star (as in `e8_star`), and `u₀ δ + u₁ (α + δ)` on `U`, with `δ = (3; 2, 4; 0, 1, 2, 3, 4, 5; 6)`
the marks of the flat `(2, 3, 6)` sub-star (`star_affine_null`) and `α` the free end of the arm of six. Integer
coefficients, over any commutative ring. -/
def toStar {R : Type*} [CommRing R] (u : Idx → R) : Fin 10 → R :=
  ![u (Sum.inr 1) + 3 * (u (Sum.inl 0) + u (Sum.inl 1)), u (Sum.inr 0) + 2 * (u (Sum.inl 0) + u (Sum.inl 1)),
    u (Sum.inr 2) + 4 * (u (Sum.inl 0) + u (Sum.inl 1)), u (Sum.inl 1), u (Sum.inl 0) + u (Sum.inl 1),
    u (Sum.inr 7) + 2 * (u (Sum.inl 0) + u (Sum.inl 1)), u (Sum.inr 6) + 3 * (u (Sum.inl 0) + u (Sum.inl 1)),
    u (Sum.inr 5) + 4 * (u (Sum.inl 0) + u (Sum.inl 1)), u (Sum.inr 4) + 5 * (u (Sum.inl 0) + u (Sum.inl 1)),
    u (Sum.inr 3) + 6 * (u (Sum.inl 0) + u (Sum.inl 1))]

/-- Its inverse, also with integer coefficients. -/
def fromStar {R : Type*} [CommRing R] (v : Fin 10 → R) : Idx → R :=
  Sum.elim ![v 4 - v 3, v 3]
    ![v 1 - 2 * v 4, v 0 - 3 * v 4, v 2 - 4 * v 4, v 9 - 6 * v 4, v 8 - 5 * v 4, v 7 - 4 * v 4, v 6 - 3 * v 4,
      v 5 - 2 * v 4]

/-- **The change of variables is invertible over every ring, `ℤ` included**: -/
theorem toStar_fromStar {R : Type*} [CommRing R] (v : Fin 10 → R) : toStar (fromStar v) = v := by
  funext i
  fin_cases i <;> simp [toStar, fromStar] <;> ring

theorem fromStar_toStar {R : Type*} [CommRing R] (u : Idx → R) : fromStar (toStar u) = u := by
  funext i
  rcases i with i | j
  · fin_cases i <;> simp [toStar, fromStar]
  · fin_cases j <;> simp [toStar, fromStar]

/-- It sends integer vectors to integer vectors, and so does its inverse: an isomorphism of lattices `ℤ¹⁰ ≅ ℤ¹⁰`. -/
theorem toStar_cast (u : Idx → ℤ) : toStar (fun i => (u i : ℝ)) = fun j => ((toStar u j : ℤ) : ℝ) := by
  funext j
  fin_cases j <;> simp [toStar]

theorem fromStar_cast (v : Fin 10 → ℤ) : fromStar (fun i => (v i : ℝ)) = fun j => ((fromStar v j : ℤ) : ℝ) := by
  funext j
  rcases j with i | j
  · fin_cases i <;> simp [fromStar]
  · fin_cases j <;> simp [fromStar]

/-- **The star of `(2, 3, 7)` is rh-lean's Hodge model, up to sign**: its form at `toStar u` is `−B(u, u)`, with
`B = U ⊕ E₈(−1)` the Néron–Severi form of `E8Hodge` (signature `(1, 9)`). So `E₁₀ = T_{2,3,7} ≅ U ⊕ E₈`. -/
theorem e10_hodge (u : Idx → ℝ) : e10Form (toStar u) = -latB u u := by
  rw [latB_self, e8_form_expand]
  simp [e10Form, starForm, pathForm, arm, sum_range_succ, toStar]
  ring

/-- The ample-type class `H = e + f` of the model is `2δ + α` on the star. -/
theorem toStar_ample : toStar Hcls = ![6, 4, 8, 1, 2, 4, 6, 8, 10, 12] := by
  funext i
  fin_cases i <;> simp [toStar, Hcls] <;> norm_num

/-- **The ample class is a vector of square `−2` of the star**: the model's `B(H, H) = 2` (`latB_H_H`), the one
negative direction of `star_lorentzian` at `n = 7`. -/
theorem e10_ample : e10Form (toStar Hcls) = -2 := by
  rw [e10_hodge, latB_H_H]

/-- On the `E₈` summand the star's form is the `E₈` Cartan form: Shioda's sections of height two are the roots of the
`(2, 3, 5)` sub-star (`E8Hodge.e8_height_two_card`, `E8Paths.rows_shioda_height`). -/
theorem e10_shioda (w : Fin 8 → ℝ) : e10Form (toStar (ι8 w)) = w ⬝ᵥ (C8 *ᵥ w) := by
  rw [e10_hodge, latB_ι8, neg_neg]

end Hodge

end YangMills.TriangleLattice
