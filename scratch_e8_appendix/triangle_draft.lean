import YMGap.LadderGap
import YMGap.E8Paths

/-! Draft of the merge of the ladders (2026-11-18): the star `T_{p,q,r}` of the triangle `(p, q, r)`. -/

open Finset Matrix

noncomputable section

namespace YangMills.TriangleLattice

/-- The form of a path `z 0, …, z (m − 1)` whose vertex `m − 1` is joined to `z m`. -/
def pathForm (m : ℕ) (z : ℕ → ℝ) : ℝ := ∑ i ∈ range m, (2 * z i ^ 2 - 2 * z i * z (i + 1))

/-- The squares of the elimination along a path. -/
def pathSquares (m : ℕ) (z : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range m, ((k + 2 : ℝ) / (k + 1)) * (z k - ((k + 1 : ℝ) / (k + 2)) * z (k + 1)) ^ 2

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

def starForm (p q r : ℕ) (a b d : ℕ → ℝ) (c : ℝ) : ℝ :=
  2 * c ^ 2 + pathForm (p - 1) (arm (p - 1) a c) + pathForm (q - 1) (arm (q - 1) b c) +
    pathForm (r - 1) (arm (r - 1) d c)

def starSquares (p q r : ℕ) (a b d : ℕ → ℝ) (c : ℝ) : ℝ :=
  pathSquares (p - 1) (arm (p - 1) a c) + pathSquares (q - 1) (arm (q - 1) b c) +
    pathSquares (r - 1) (arm (r - 1) d c)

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

theorem star_23n {n : ℕ} (hn : 0 < n) (a b d : ℕ → ℝ) (c : ℝ) :
    starForm 2 3 n a b d c = starSquares 2 3 n a b d c + LadderGap.excess n / Real.pi * c ^ 2 := by
  rw [starForm_eq (by norm_num) (by norm_num) hn, LadderGap.excess]
  congr 1
  field_simp
  push_cast
  ring

/-- The marks: the arm of `m` vertices with `z k = (k + 1)/(m + 1) · c`. -/
noncomputable def marks (m : ℕ) (c : ℝ) : ℕ → ℝ := fun k => ((k + 1 : ℝ) / (m + 1)) * c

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

/-- E₈ is the star of `(2, 3, 5)`. -/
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

end YangMills.TriangleLattice
