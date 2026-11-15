import YMGap.MomentOperator

/-!
# The golden tree kernel (2026-11-15)

The thesis note `thesis_final/15_self_energy_synthesis/paper/GOLDEN_KERR_TREE_ZETA_BRIDGE_2026-09-26.md` (§2–§3)
takes the Yang–Mills deficit `u = 3 − φ² = φ⁻²` as the weight per step on the 4-regular tree and states, in prose,
that `K(x, y) = φ^{−2 d(x,y)}/√5` is the kernel of `(βI − A)⁻¹` at `β = 6 − √5`, and that the Gaussian field with
this covariance is reflection positive across an edge. This file proves the statements about the kernel. Nothing
here is about a gauge theory or about four dimensions.

## The tree

The `(q+1)`-regular tree is cut at an edge. A vertex is a side of the edge and a word over `Fin q`, read from that
side's root (`Vertex q := Bool × List (Fin q)`). The neighbours of a vertex are its `q` children (append a letter)
and its parent (drop the last letter; the two roots are each other's parents). The distance `dist` strips the
common prefix on one side and passes through both roots across the edge. That `dist` is the graph distance of this
adjacency is not proved as a statement about Mathlib's `SimpleGraph.dist`; what is proved is the equation that
uses it, at every vertex (`resolvent`).

## What is here

* `neighbours_ne`, `neighbours_self`: from a vertex `x ≠ y` exactly one neighbour is one step closer to `y` and
  the other `q` are one step farther, in the form `u · Σ_{z ∼ x} u^{d(z,y)} = (1 + q u²) u^{d(x,y)}`.
* `resolvent`, **`greens_function`**: for `0 < u < 1`, `K = (u/(1 − u²)) u^{d}` satisfies
  `(u⁻¹ + q u) K(x, y) − Σ_{z ∼ x} K(z, y) = δ_{xy}`.
* **`reflection_positive`**: for the reflection `θ` exchanging the two sides, and `f` supported on one side,
  `Σ conj(f v) K(θ v, w) f w = C u |Σ f v u^{|v|}|²`. The reflected kernel has rank one.
* **`transfer_eigenvalue`**: moving the second argument `n` steps deeper multiplies the reflected form by `uⁿ`.
  On the one-particle space the transfer operator is multiplication by `u`; the gap is `−log u` per step.
* `ray_correlator`: along a ray the two-point function is `C uⁿ`.
* The φ box (`RH.Window.zeta_ne_zero_of_golden_fold` in the rh-lean repository): `tree_fold` (the reflected form of
  `f` minus its reflected form against the one-step translate is `‖A f‖² − ‖K (A f)‖²`, `A` linear, `K` multiplication
  by `√u`); **`golden_fold`** (at the golden weight `K` contracts by exactly `φ⁻¹` and the gap is exactly `φ⁻¹`);
  `sqrt_eq_one_sub_iff` (the contraction equals the gap exactly at `u = φ⁻²`: the golden orbit's weight one).
* Orbits and tilts: `kernel_reflect_tilt`, `reflection_null` (the reflected form depends on depths only; differences
  of tilted copies are null); `goldenClass_physical`, `goldenClass_internal`, `tilt_orthogonal`, `double_tilt` (the
  class of trace 3 stretches the direction of slope `1/φ` by `φ²` and shrinks the perpendicular one by `φ⁻²`).
* `golden_spectral_parameter`, `half_lt_goldenSigma`, `goldenSigma_lt_one`: the golden point is the tree eigenvalue
  `3^σ + 3^{1−σ}` at `σ = 2 log φ/log 3`, strictly between the balance point `1/2` and the photon `1`;
  `seven_eighths_lt_goldenSigma`: `σ > 7/8` (`φ¹⁶ > 3⁷`).
* `exists_ray_transfer`, **`exists_golden_transfer`**: the ray correlator fed to `exists_moment_operator`
  (`YMGap/MomentOperator.lean`, the construction used for the Wilson theory): a Hilbert space, a vector and a
  self-adjoint `T` with `‖T‖ ≤ u` and `⟪Tᵐ v, Tⁿ v⟫ = K(root, m + n steps along the ray)`; at the golden weight
  `‖T‖ ≤ φ⁻²`.
* The golden values (`q = 3`, `u = φ⁻²`): `goldenWeight_eq` (`u = 3 − φ²`), `golden_trace` (`u⁻¹ + u = 3`),
  `golden_beta` (`β = 6 − √5`), `golden_amplitude` (`C = 1/√5`), `golden_gap` (`−log u = 2 log φ`),
  **`golden_greens_function`**, `golden_kernel`, `golden_line` (on the line, `q = 1`, the same kernel is the
  Green's function of `3 − A`, that is of `−Δ + 1`), and `golden_residue`
  (`amplitude × gap = 2 log φ/√5`).
* `kerr_weight`, `amplitude_fixed_point`: with the Kerr ratio `κ`, `u = (1 − κ)/(1 + κ)` has amplitude
  `(1 − κ²)/(4κ)`, equal to `κ` exactly at `κ = 1/√5`, where `u = φ⁻²`.

## What is not here

* The Gaussian measure with this covariance and reflection positivity of all its cylinder observables (the note's
  §3, second half). Only the two-point statement is proved.
* That `2 log φ/√5` is the residue of `ζ_{ℚ(√5)}` at `s = 1` and equals `L(1, χ₅)`, and that `log φ` is the
  regulator of `ℚ(√5)`. `golden_residue` here is the identity between real numbers only; the identification is in
  `YMGap/GoldenArithmetic.lean`, on a copy of `GoldenResidue.lean` from the rh-lean repository adapted to this pin.
* Any statement about a lattice in four dimensions. On an amenable graph the parameter `6 − √5 < 4` is inside the
  spectrum of the adjacency operator.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.GoldenTree

open Finset

variable {q : ℕ}

/-! ## Words from a root -/

/-- The distance between two words read from the same root: strip the common prefix and add the lengths of what
remains. -/
def wdist : List (Fin q) → List (Fin q) → ℕ
  | a :: v, b :: w => if a = b then wdist v w else (v.length + 1) + (w.length + 1)
  | [], w => w.length
  | v, [] => v.length

@[simp] lemma wdist_nil_left (w : List (Fin q)) : wdist [] w = w.length := by
  cases w <;> simp [wdist]

@[simp] lemma wdist_nil_right (v : List (Fin q)) : wdist v [] = v.length := by
  cases v <;> simp [wdist]

@[simp] lemma wdist_cons_cons (a b : Fin q) (v w : List (Fin q)) :
    wdist (a :: v) (b :: w) = if a = b then wdist v w else (v.length + 1) + (w.length + 1) := by
  simp [wdist]

@[simp] lemma wdist_self (v : List (Fin q)) : wdist v v = 0 := by
  induction v with
  | nil => simp
  | cons a v ih => simp [ih]

lemma wdist_comm (v w : List (Fin q)) : wdist v w = wdist w v := by
  induction v generalizing w with
  | nil => simp
  | cons a v ih =>
    cases w with
    | nil => simp
    | cons b w =>
      by_cases h : a = b
      · subst h
        simp [ih]
      · have h' : ¬ b = a := fun e => h e.symm
        simp only [wdist_cons_cons, if_neg h, if_neg h']
        omega

@[simp] lemma wdist_append_singleton_self (v : List (Fin q)) (a : Fin q) : wdist (v ++ [a]) v = 1 := by
  induction v with
  | nil => simp
  | cons b v ih => simp [ih]

/-- The distance from the parent of `v` to `w`. The parent of the root is one step above the root; in the tree
cut at an edge it is the root of the other side. -/
def pdist (v w : List (Fin q)) : ℕ := if v = [] then w.length + 1 else wdist v.dropLast w

@[simp] lemma pdist_nil (w : List (Fin q)) : pdist [] w = w.length + 1 := by simp [pdist]

lemma pdist_cons_nil (a : Fin q) (v : List (Fin q)) : pdist (a :: v) [] = v.length := by
  simp [pdist]

lemma pdist_cons_cons_self (a : Fin q) (v w : List (Fin q)) : pdist (a :: v) (a :: w) = pdist v w := by
  cases v with
  | nil => simp [pdist]
  | cons c v => simp [pdist, List.dropLast]

lemma pdist_cons_cons_ne {a b : Fin q} (h : a ≠ b) (v w : List (Fin q)) :
    pdist (a :: v) (b :: w) = v.length + (w.length + 1) := by
  cases v with
  | nil => simp [pdist]
  | cons c v =>
    simp only [pdist, List.dropLast, wdist_cons_cons, if_neg h, List.length_cons, List.length_dropLast]
    simp

@[simp] lemma pdist_self (v : List (Fin q)) : pdist v v = 1 := by
  induction v with
  | nil => simp
  | cons a v ih => rw [pdist_cons_cons_self, ih]

/-- A sum over `Fin q` with one exceptional index. -/
lemma sum_ite_eq_fin (b : Fin q) (X Y : ℝ) :
    ∑ a : Fin q, (if a = b then X else Y) = X + ((q : ℝ) - 1) * Y := by
  have h : ∀ a : Fin q, (if a = b then X else Y) = Y + (if a = b then X - Y else 0) := by
    intro a
    split_ifs <;> ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- **One neighbour closer, `q` farther.** For distinct words on one side, the parent and the `q` children of `v`
are at distances `d ± 1` from `w`, exactly one of them at `d − 1`. -/
lemma neighbours_ne (u : ℝ) : ∀ v w : List (Fin q), v ≠ w →
    u * (u ^ pdist v w + ∑ a : Fin q, u ^ wdist (v ++ [a]) w) = (1 + q * u ^ 2) * u ^ wdist v w := by
  intro v
  induction v with
  | nil =>
    intro w hw
    cases w with
    | nil => exact absurd rfl hw
    | cons b w =>
      have hsum : ∑ a : Fin q, u ^ wdist ([] ++ [a]) (b :: w)
          = ∑ a : Fin q, (if a = b then u ^ w.length else u ^ (w.length + 2)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases h : a = b
        · simp [h]
        · simp only [List.nil_append, wdist_cons_cons, if_neg h, List.length_nil]
          congr 1
          omega
      rw [hsum, sum_ite_eq_fin]
      simp only [pdist_nil, wdist_nil_left, List.length_cons]
      ring
  | cons a v ih =>
    intro w hw
    cases w with
    | nil =>
      have hsum : ∑ c : Fin q, u ^ wdist ((a :: v) ++ [c]) [] = q * u ^ (v.length + 2) := by
        simp
      rw [hsum, pdist_cons_nil]
      simp only [wdist_nil_right, List.length_cons]
      ring
    | cons b w =>
      by_cases h : a = b
      · subst h
        have hvw : v ≠ w := fun e => hw (by rw [e])
        have h1 := ih w hvw
        simpa [pdist_cons_cons_self] using h1
      · have hsum : ∑ c : Fin q, u ^ wdist ((a :: v) ++ [c]) (b :: w)
            = q * u ^ (v.length + w.length + 3) := by
          have hterm : ∀ c : Fin q, u ^ wdist ((a :: v) ++ [c]) (b :: w) = u ^ (v.length + w.length + 3) := by
            intro c
            simp only [List.cons_append, wdist_cons_cons, if_neg h, List.length_append, List.length_cons,
              List.length_nil]
            congr 1
            omega
          rw [Finset.sum_congr rfl fun c _ => hterm c]
          simp
        rw [hsum, pdist_cons_cons_ne h]
        simp only [wdist_cons_cons, if_neg h]
        have e1 : v.length + (w.length + 1) = v.length + w.length + 1 := by omega
        have e2 : v.length + 1 + (w.length + 1) = v.length + w.length + 2 := by omega
        rw [e1, e2]
        ring

/-- At the vertex itself every neighbour is at distance one. -/
lemma neighbours_self (u : ℝ) (v : List (Fin q)) :
    u ^ pdist v v + ∑ a : Fin q, u ^ wdist (v ++ [a]) v = (q + 1) * u := by
  simp only [pdist_self, wdist_append_singleton_self, pow_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ## The regular tree cut at an edge -/

/-- A vertex of the `(q+1)`-regular tree cut at an edge: a side of the edge and the word from that side's root. -/
abbrev Vertex (q : ℕ) := Bool × List (Fin q)

/-- The distance: within a side, through the last common ancestor; across the edge, through both roots. -/
def dist (x y : Vertex q) : ℕ :=
  if x.1 = y.1 then wdist x.2 y.2 else x.2.length + 1 + y.2.length

/-- The parent; the two roots are each other's parents. -/
def parent (x : Vertex q) : Vertex q := if x.2 = [] then (!x.1, []) else (x.1, x.2.dropLast)

/-- The children. -/
def child (x : Vertex q) (a : Fin q) : Vertex q := (x.1, x.2 ++ [a])

/-- The adjacency operator: the sum over the `q + 1` neighbours. -/
def adj (f : Vertex q → ℝ) (x : Vertex q) : ℝ := f (parent x) + ∑ a : Fin q, f (child x a)

/-- The kernel `C u^{d(x,y)}`. -/
def kernel (C u : ℝ) (x y : Vertex q) : ℝ := C * u ^ dist x y

lemma parent_child (x : Vertex q) (a : Fin q) : parent (child x a) = x := by
  simp [parent, child]

lemma parent_parent_root (s : Bool) : parent (parent ((s, []) : Vertex q)) = (s, []) := by
  simp [parent]

lemma child_injective (x : Vertex q) : Function.Injective (child x) := by
  intro a b h
  simpa [child] using h

lemma parent_ne_child (x : Vertex q) (a : Fin q) : parent x ≠ child x a := by
  obtain ⟨s, v⟩ := x
  intro h
  by_cases hv : v = []
  · subst hv
    simp [parent, child] at h
  · have h2 := congrArg (fun z : Vertex q => z.2.length) h
    simp [parent, child, hv] at h2

lemma dist_self (x : Vertex q) : dist x x = 0 := by simp [dist]

lemma dist_comm (x y : Vertex q) : dist x y = dist y x := by
  obtain ⟨s, v⟩ := x
  obtain ⟨t, w⟩ := y
  by_cases h : s = t
  · subst h
    simp [dist, wdist_comm v w]
  · have h' : ¬ t = s := fun e => h e.symm
    simp only [dist, if_neg h, if_neg h']
    omega

lemma dist_parent (x y : Vertex q) :
    dist (parent x) y = if x.1 = y.1 then pdist x.2 y.2 else x.2.length + y.2.length := by
  obtain ⟨s, v⟩ := x
  obtain ⟨t, w⟩ := y
  cases v with
  | nil => cases s <;> cases t <;> simp [dist, parent, pdist] <;> omega
  | cons c v => cases s <;> cases t <;> simp [dist, parent, pdist]

lemma dist_child (x y : Vertex q) (a : Fin q) :
    dist (child x a) y = if x.1 = y.1 then wdist (x.2 ++ [a]) y.2 else x.2.length + 1 + 1 + y.2.length := by
  obtain ⟨s, v⟩ := x
  obtain ⟨t, w⟩ := y
  cases s <;> cases t <;> simp [dist, child]

/-- **The resolvent identity.** For `u ≠ 0` the kernel `C u^{d}` satisfies
`(u⁻¹ + q u) K(x, y) − Σ_{z ∼ x} K(z, y) = C (u⁻¹ − u) δ_{xy}`. -/
theorem resolvent (C : ℝ) {u : ℝ} (hu : u ≠ 0) (x y : Vertex q) :
    (u⁻¹ + q * u) * kernel C u x y - adj (fun z => kernel C u z y) x
      = if x = y then C * (u⁻¹ - u) else 0 := by
  obtain ⟨s, v⟩ := x
  obtain ⟨t, w⟩ := y
  simp only [adj, kernel, dist_parent, dist_child]
  by_cases hst : s = t
  · subst hst
    simp only [dist, if_true]
    by_cases hvw : v = w
    · subst hvw
      have h := neighbours_self (q := q) u v
      rw [if_pos rfl, ← Finset.mul_sum, ← mul_add, h, wdist_self, pow_zero]
      field_simp
      ring
    · have h := neighbours_ne (q := q) u v w hvw
      have hne : ((s, v) : Vertex q) ≠ (s, w) := fun e => hvw (congrArg Prod.snd e)
      have h2 : u ^ pdist v w + ∑ a : Fin q, u ^ wdist (v ++ [a]) w = (u⁻¹ + q * u) * u ^ wdist v w := by
        have h3 : u * (u ^ pdist v w + ∑ a : Fin q, u ^ wdist (v ++ [a]) w)
            = u * ((u⁻¹ + q * u) * u ^ wdist v w) := by
          rw [h]
          field_simp
        exact mul_left_cancel₀ hu h3
      rw [if_neg hne, ← Finset.mul_sum, ← mul_add, h2]
      ring
  · have hne : ((s, v) : Vertex q) ≠ (t, w) := fun e => hst (congrArg Prod.fst e)
    simp only [dist, if_neg hst, if_neg hne, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have e1 : v.length + 1 + w.length = (v.length + w.length) + 1 := by omega
    have e2 : v.length + 1 + 1 + w.length = (v.length + w.length) + 2 := by omega
    rw [e1, e2, pow_succ, pow_succ, pow_succ]
    field_simp
    ring

/-- **The kernel is the Green's function of `β − A`.** For `0 < u < 1`, with `β = u⁻¹ + q u` and
`C = u/(1 − u²)`, the kernel `C u^{d}` satisfies `β K(x, y) − Σ_{z ∼ x} K(z, y) = δ_{xy}`. -/
theorem greens_function {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (x y : Vertex q) :
    (u⁻¹ + q * u) * kernel (u / (1 - u ^ 2)) u x y - adj (fun z => kernel (u / (1 - u ^ 2)) u z y) x
      = if x = y then 1 else 0 := by
  rw [resolvent _ hu0.ne']
  have h1 : 1 - u ^ 2 ≠ 0 := by nlinarith
  have h2 : u / (1 - u ^ 2) * (u⁻¹ - u) = 1 := by
    field_simp
  rw [h2]

/-! ## Reflection across the edge -/

/-- The reflection exchanging the two sides of the edge. -/
def reflect (x : Vertex q) : Vertex q := (!x.1, x.2)

@[simp] lemma reflect_reflect (x : Vertex q) : reflect (reflect x) = x := by simp [reflect]

lemma dist_reflect (x y : Vertex q) : dist (reflect x) (reflect y) = dist x y := by
  obtain ⟨s, v⟩ := x
  obtain ⟨t, w⟩ := y
  cases s <;> cases t <;> simp [dist, reflect]

lemma parent_reflect (x : Vertex q) : parent (reflect x) = reflect (parent x) := by
  obtain ⟨s, v⟩ := x
  by_cases hv : v = [] <;> simp [parent, reflect, hv]

lemma child_reflect (x : Vertex q) (a : Fin q) : child (reflect x) a = reflect (child x a) := rfl

/-- The reflection is an automorphism: it commutes with the adjacency operator. -/
lemma adj_reflect (f : Vertex q → ℝ) (x : Vertex q) :
    adj (fun z => f (reflect z)) x = adj f (reflect x) := by
  simp [adj, parent_reflect, child_reflect]

/-- The vertex of the future side at the word `v`. -/
def future (v : List (Fin q)) : Vertex q := (true, v)

lemma dist_reflect_future (v w : List (Fin q)) :
    dist (reflect (future v)) (future w) = v.length + 1 + w.length := by
  simp [dist, reflect, future]

/-- Across the edge the kernel factorises: it has rank one. -/
theorem kernel_reflect_future (C u : ℝ) (v w : List (Fin q)) :
    kernel C u (reflect (future v)) (future w) = C * u * u ^ v.length * u ^ w.length := by
  rw [kernel, dist_reflect_future]
  ring

/-- **Reflection positivity of the two-point function.** For `f` supported on one side of the edge,
`Σ conj(f v) K(θ v, w) f w = C u |Σ f v u^{|v|}|²`. -/
theorem reflection_positive (C u : ℝ) (S : Finset (List (Fin q))) (f : List (Fin q) → ℂ) :
    ∑ v ∈ S, ∑ w ∈ S,
        (starRingEnd ℂ) (f v) * ((kernel C u (reflect (future v)) (future w) : ℝ) : ℂ) * f w
      = ((C * u : ℝ) : ℂ) * (Complex.normSq (∑ v ∈ S, f v * (u : ℂ) ^ v.length) : ℂ) := by
  have hK : ∀ v w : List (Fin q), ((kernel C u (reflect (future v)) (future w) : ℝ) : ℂ)
      = ((C * u : ℝ) : ℂ) * (u : ℂ) ^ v.length * (u : ℂ) ^ w.length := by
    intro v w
    rw [kernel_reflect_future]
    push_cast
    ring
  simp only [hK]
  rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [map_mul, map_pow, Complex.conj_ofReal]
  ring

/-- The reflected form is a nonnegative real number when `C, u ≥ 0`. -/
theorem reflection_positive_nonneg {C u : ℝ} (hC : 0 ≤ C) (hu : 0 ≤ u) (S : Finset (List (Fin q)))
    (f : List (Fin q) → ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧
      ∑ v ∈ S, ∑ w ∈ S,
        (starRingEnd ℂ) (f v) * ((kernel C u (reflect (future v)) (future w) : ℝ) : ℂ) * f w = (r : ℂ) := by
  refine ⟨C * u * Complex.normSq (∑ v ∈ S, f v * (u : ℂ) ^ v.length),
    mul_nonneg (mul_nonneg hC hu) (Complex.normSq_nonneg _), ?_⟩
  rw [reflection_positive]
  push_cast
  ring

/-! ## The transfer eigenvalue -/

/-- One step deeper into the future side, along the branch `c`. On the future side this is the restriction of a
translation of the tree along an axis through the edge. -/
def shift (c : Fin q) (v : List (Fin q)) : List (Fin q) := c :: v

lemma wdist_shift (c : Fin q) (v w : List (Fin q)) : wdist (shift c v) (shift c w) = wdist v w := by
  simp [shift]

lemma length_shift_iterate (c : Fin q) (n : ℕ) (w : List (Fin q)) :
    ((shift c)^[n] w).length = w.length + n := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    simp [shift]
    omega

/-- **The transfer eigenvalue.** Moving the second argument `n` steps deeper multiplies the reflected kernel by
`uⁿ`. -/
theorem kernel_reflect_shift (C u : ℝ) (c : Fin q) (n : ℕ) (v w : List (Fin q)) :
    kernel C u (reflect (future v)) (future ((shift c)^[n] w))
      = u ^ n * kernel C u (reflect (future v)) (future w) := by
  rw [kernel_reflect_future, kernel_reflect_future, length_shift_iterate, pow_add]
  ring

/-- **The transfer operator is multiplication by `u` on the reflected form.** The reflected form of `f` against
the `n`-step translate of `g` is `uⁿ` times the reflected form of `f` against `g`. -/
theorem transfer_eigenvalue (C u : ℝ) (c : Fin q) (n : ℕ) (S : Finset (List (Fin q)))
    (f g : List (Fin q) → ℂ) :
    ∑ v ∈ S, ∑ w ∈ S,
        (starRingEnd ℂ) (f v)
          * ((kernel C u (reflect (future v)) (future ((shift c)^[n] w)) : ℝ) : ℂ) * g w
      = (u : ℂ) ^ n * ∑ v ∈ S, ∑ w ∈ S,
        (starRingEnd ℂ) (f v) * ((kernel C u (reflect (future v)) (future w) : ℝ) : ℂ) * g w := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [kernel_reflect_shift]
  push_cast
  ring

/-- Along a ray the two-point function is `C uⁿ`. -/
theorem ray_correlator (C u : ℝ) (c : Fin q) (n : ℕ) :
    kernel C u (future []) (future ((shift c)^[n] [])) = C * u ^ n := by
  have h : dist (future ([] : List (Fin q))) (future ((shift c)^[n] [])) = n := by
    simp [dist, future, length_shift_iterate]
  rw [kernel, h]

/-! ## The golden values -/

/-- The golden weight per step, `u = φ⁻²`. -/
def goldenWeight : ℝ := (Real.goldenRatio ^ 2)⁻¹

lemma sqrt_five_sq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma sqrt_five_pos : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)

lemma goldenRatio_sq_eq : Real.goldenRatio ^ 2 = (3 + √5) / 2 := by
  unfold Real.goldenRatio
  linear_combination (1 / 4 : ℝ) * sqrt_five_sq

lemma goldenWeight_eq_sqrt : goldenWeight = (3 - √5) / 2 := by
  rw [goldenWeight, goldenRatio_sq_eq]
  have h : (3 + √5) / 2 * ((3 - √5) / 2) = 1 := by
    linear_combination (-1 / 4 : ℝ) * sqrt_five_sq
  exact (eq_inv_of_mul_eq_one_right h).symm

/-- The golden weight is the Yang–Mills deficit of the thesis: `φ⁻² = 3 − φ²`. -/
lemma goldenWeight_eq : goldenWeight = 3 - Real.goldenRatio ^ 2 := by
  rw [goldenWeight_eq_sqrt, goldenRatio_sq_eq]
  ring

lemma goldenWeight_pos : 0 < goldenWeight := by
  rw [goldenWeight]
  exact inv_pos.mpr (pow_pos Real.goldenRatio_pos 2)

lemma goldenWeight_lt_one : goldenWeight < 1 := by
  rw [goldenWeight]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ Real.one_lt_goldenRatio (by norm_num))

lemma goldenWeight_inv : goldenWeight⁻¹ = (3 + √5) / 2 := by
  rw [goldenWeight, inv_inv, goldenRatio_sq_eq]

/-- `u⁻¹ + u = 3`: the trace of the golden class. -/
lemma golden_trace : goldenWeight⁻¹ + goldenWeight = 3 := by
  rw [goldenWeight_inv, goldenWeight_eq_sqrt]
  ring

/-- `u⁻¹ − u = √5`. -/
lemma golden_sub : goldenWeight⁻¹ - goldenWeight = √5 := by
  rw [goldenWeight_inv, goldenWeight_eq_sqrt]
  ring

/-- On the 4-regular tree (`q = 3`) the golden weight gives `β = 6 − √5`. -/
lemma golden_beta : goldenWeight⁻¹ + ((3 : ℕ) : ℝ) * goldenWeight = 6 - √5 := by
  rw [goldenWeight_inv, goldenWeight_eq_sqrt]
  push_cast
  ring

/-- The amplitude at the golden weight is `1/√5`. -/
lemma golden_amplitude : goldenWeight / (1 - goldenWeight ^ 2) = 1 / √5 := by
  have h5 := sqrt_five_sq
  have hpos := sqrt_five_pos
  rw [goldenWeight_eq_sqrt]
  have hden : (1 : ℝ) - ((3 - √5) / 2) ^ 2 ≠ 0 := by
    have : (1 : ℝ) - ((3 - √5) / 2) ^ 2 = (3 * √5 - 5) / 2 := by linear_combination (-1 / 4 : ℝ) * h5
    rw [this]
    have h3 : (5 : ℝ) < 3 * √5 := by nlinarith
    linarith
  rw [div_eq_div_iff hden hpos.ne']
  linear_combination (-1 / 4 : ℝ) * h5

/-- The gap at the golden weight is `2 log φ`. -/
lemma golden_gap : -Real.log goldenWeight = 2 * Real.log Real.goldenRatio := by
  rw [goldenWeight, Real.log_inv, neg_neg, Real.log_pow]
  push_cast
  ring

/-- **The golden residue as amplitude times gap**: `(1/√5) · (−log u) = 2 log φ/√5`. -/
lemma golden_residue : 1 / √5 * (-Real.log goldenWeight) = 2 * Real.log Real.goldenRatio / √5 := by
  rw [golden_gap]
  ring

/-- **The golden tree kernel is the Green's function of `(6 − √5) − A` on the 4-regular tree.** -/
theorem golden_greens_function (x y : Vertex 3) :
    (6 - √5) * kernel (1 / √5) goldenWeight x y - adj (fun z => kernel (1 / √5) goldenWeight z y) x
      = if x = y then 1 else 0 := by
  have h := greens_function (q := 3) goldenWeight_pos goldenWeight_lt_one x y
  rwa [golden_amplitude, golden_beta] at h

/-- The golden kernel in closed form: `φ^{−2 d(x,y)}/√5`. -/
theorem golden_kernel (x y : Vertex q) :
    kernel (1 / √5) goldenWeight x y = ((Real.goldenRatio ^ 2)⁻¹) ^ dist x y / √5 := by
  rw [kernel, goldenWeight]
  ring

/-- **On the line the same kernel is the Green's function of `3 − A`, that is of `−Δ + 1`.** The line is the
tree with `q = 1`. -/
theorem golden_line (x y : Vertex 1) :
    3 * kernel (1 / √5) goldenWeight x y - adj (fun z => kernel (1 / √5) goldenWeight z y) x
      = if x = y then 1 else 0 := by
  have h := greens_function (q := 1) goldenWeight_pos goldenWeight_lt_one x y
  have hβ : goldenWeight⁻¹ + ((1 : ℕ) : ℝ) * goldenWeight = 3 := by
    rw [Nat.cast_one, one_mul, golden_trace]
  rwa [golden_amplitude, hβ] at h

/-- The golden correlator along a ray: `φ^{−2n}/√5`. -/
theorem golden_ray_correlator (c : Fin q) (n : ℕ) :
    kernel (1 / √5) goldenWeight (future []) (future ((shift c)^[n] [])) = goldenWeight ^ n / √5 := by
  rw [ray_correlator]
  ring

/-! ## The Kerr ratio -/

/-- With the Kerr ratio `κ = r₊/a` of the thesis, the weight `(1 − κ)/(1 + κ)` at `κ = 1/√5` is the golden
weight. -/
lemma kerr_weight : (1 - 1 / √5) / (1 + 1 / √5) = goldenWeight := by
  have h5 := sqrt_five_sq
  have hpos := sqrt_five_pos
  rw [goldenWeight_eq_sqrt]
  have hden : (1 : ℝ) + 1 / √5 ≠ 0 := by positivity
  rw [div_eq_iff hden]
  field_simp
  linear_combination (1 : ℝ) * h5

/-- The amplitude of the weight `(1 − κ)/(1 + κ)` is `(1 − κ²)/(4κ)`. -/
lemma amplitude_of_ratio {κ : ℝ} (h0 : 0 < κ) :
    (1 - κ) / (1 + κ) / (1 - ((1 - κ) / (1 + κ)) ^ 2) = (1 - κ ^ 2) / (4 * κ) := by
  have hp : (1 + κ) ≠ 0 := by positivity
  have h4 : (4 * κ) ≠ 0 := by positivity
  have hden : (1 : ℝ) - ((1 - κ) / (1 + κ)) ^ 2 = 4 * κ / (1 + κ) ^ 2 := by
    field_simp
    ring
  rw [hden]
  field_simp
  ring

/-- **The fixed point.** The amplitude returns the ratio exactly at `κ = 1/√5`. -/
theorem amplitude_fixed_point {κ : ℝ} (h0 : 0 < κ) :
    (1 - κ) / (1 + κ) / (1 - ((1 - κ) / (1 + κ)) ^ 2) = κ ↔ κ = 1 / √5 := by
  have h5 := sqrt_five_sq
  have hpos := sqrt_five_pos
  rw [amplitude_of_ratio h0, div_eq_iff (by positivity : (4 * κ) ≠ 0)]
  constructor
  · intro h
    have hk : (κ * √5) ^ 2 = 1 := by
      have : 5 * κ ^ 2 = 1 := by linarith
      calc (κ * √5) ^ 2 = κ ^ 2 * (√5) ^ 2 := by ring
        _ = 1 := by rw [h5]; linarith
    have hk1 : κ * √5 = 1 := by
      have hnn : 0 ≤ κ * √5 := by positivity
      nlinarith
    rw [eq_div_iff hpos.ne']
    exact hk1
  · intro h
    rw [h]
    field_simp
    linear_combination (1 : ℝ) * h5

/-! ## The φ box: the reflected form as physical minus internal

The golden fold of the rh-lean repository (`RH.Window.zeta_ne_zero_of_golden_fold`, `RH.GoldenFold.LinearGoldenFold`;
Tom: "we use that phi box in our work") writes a form as `‖A g‖² − ‖K (A g)‖²` with `A` linear into a physical
space and `K` an internal map contracted by `φ⁻¹`, so that the form is at least `(1 − φ⁻²)‖A g‖² = φ⁻¹‖A g‖²`. The
tree kernel is an instance: the reflected form of `f` minus its reflected form against the one-step translate is
physical minus internal, the internal map is multiplication by `√u`, and at the golden weight the contraction is
exactly `φ⁻¹` and the gap exactly `φ⁻¹`. -/

/-- **The reflected kernel does not see the tilt.** It depends on the two words only through their depths, not
through the branches they follow. -/
theorem kernel_reflect_tilt (C u : ℝ) {v v' w w' : List (Fin q)} (hv : v.length = v'.length)
    (hw : w.length = w'.length) :
    kernel C u (reflect (future v)) (future w) = kernel C u (reflect (future v')) (future w') := by
  rw [kernel_reflect_future, kernel_reflect_future, hv, hw]

/-- **Tilts are null.** A combination whose depth-weighted sum vanishes, for instance the difference of two
vertices at the same depth on different branches, has zero reflected form. -/
theorem reflection_null (C u : ℝ) (S : Finset (List (Fin q))) (f : List (Fin q) → ℂ)
    (hf : ∑ v ∈ S, f v * (u : ℂ) ^ v.length = 0) :
    ∑ v ∈ S, ∑ w ∈ S,
        (starRingEnd ℂ) (f v) * ((kernel C u (reflect (future v)) (future w) : ℝ) : ℂ) * f w = 0 := by
  rw [reflection_positive, hf]
  simp

/-- The physical amplitude of `f`: a linear functional. -/
def physical (C u : ℝ) (S : Finset (List (Fin q))) : (List (Fin q) → ℂ) →ₗ[ℂ] ℂ :=
  ((Real.sqrt (C * u) : ℝ) : ℂ) • ∑ v ∈ S, ((u : ℂ) ^ v.length) • LinearMap.proj v

lemma physical_apply (C u : ℝ) (S : Finset (List (Fin q))) (f : List (Fin q) → ℂ) :
    physical C u S f = ((Real.sqrt (C * u) : ℝ) : ℂ) * ∑ v ∈ S, f v * (u : ℂ) ^ v.length := by
  simp only [physical, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.proj_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun v _ => mul_comm _ _

/-- The internal map: multiplication by `√u`. -/
def internal (u : ℝ) : ℂ →ₗ[ℂ] ℂ := ((Real.sqrt u : ℝ) : ℂ) • LinearMap.id

lemma norm_internal (u : ℝ) (z : ℂ) : ‖internal u z‖ = Real.sqrt u * ‖z‖ := by
  simp [internal, abs_of_nonneg (Real.sqrt_nonneg u)]

lemma norm_sq_physical {C u : ℝ} (hC : 0 ≤ C) (hu : 0 ≤ u) (S : Finset (List (Fin q)))
    (f : List (Fin q) → ℂ) :
    ‖physical C u S f‖ ^ 2 = C * u * Complex.normSq (∑ v ∈ S, f v * (u : ℂ) ^ v.length) := by
  rw [physical_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (mul_nonneg hC hu), Complex.sq_norm]

/-- **The tree's fold.** The reflected form of `f` minus its reflected form against the one-step translate is
`‖A f‖² − ‖K (A f)‖²`, with `A = physical` linear and `K = internal` multiplication by `√u`. -/
theorem tree_fold {C u : ℝ} (hC : 0 ≤ C) (hu : 0 ≤ u) (c : Fin q) (S : Finset (List (Fin q)))
    (f : List (Fin q) → ℂ) :
    (∑ v ∈ S, ∑ w ∈ S,
        (starRingEnd ℂ) (f v) * ((kernel C u (reflect (future v)) (future w) : ℝ) : ℂ) * f w)
      - ∑ v ∈ S, ∑ w ∈ S,
        (starRingEnd ℂ) (f v) * ((kernel C u (reflect (future v)) (future (shift c w)) : ℝ) : ℂ) * f w
      = ((‖physical C u S f‖ ^ 2 - ‖internal u (physical C u S f)‖ ^ 2 : ℝ) : ℂ) := by
  have h1 := transfer_eigenvalue C u c 1 S f f
  simp only [Function.iterate_one, pow_one] at h1
  rw [h1, reflection_positive, norm_internal, mul_pow, Real.sq_sqrt hu, norm_sq_physical hC hu]
  push_cast
  ring

lemma sqrt_goldenWeight : Real.sqrt goldenWeight = Real.goldenRatio⁻¹ := by
  rw [goldenWeight, ← inv_pow, Real.sqrt_sq (inv_nonneg.mpr Real.goldenRatio_pos.le)]

lemma one_sub_goldenWeight : 1 - goldenWeight = Real.goldenRatio⁻¹ := by
  rw [goldenWeight_eq_sqrt, Real.inv_goldenRatio, Real.goldenConj]
  ring

lemma inv_goldenRatio_sq : Real.goldenRatio⁻¹ ^ 2 = goldenWeight := by
  rw [goldenWeight, inv_pow]

/-- **The golden tree kernel is a φ box.** At the golden weight the internal map contracts by exactly `φ⁻¹`, and
physical minus internal is exactly `φ⁻¹` times physical: the gap `1 − φ⁻² = φ⁻¹` of the golden fold. -/
theorem golden_fold (S : Finset (List (Fin q))) (f : List (Fin q) → ℂ) :
    (∀ z : ℂ, ‖internal goldenWeight z‖ = Real.goldenRatio⁻¹ * ‖z‖) ∧
      ‖physical (1 / √5) goldenWeight S f‖ ^ 2
          - ‖internal goldenWeight (physical (1 / √5) goldenWeight S f)‖ ^ 2
        = Real.goldenRatio⁻¹ * ‖physical (1 / √5) goldenWeight S f‖ ^ 2 := by
  refine ⟨fun z => by rw [norm_internal, sqrt_goldenWeight], ?_⟩
  rw [norm_internal, sqrt_goldenWeight, mul_pow, inv_goldenRatio_sq, ← one_sub_goldenWeight]
  ring

/-- **The golden weight is where the contraction equals the gap**: `√u = 1 − u` exactly at `u = φ⁻²`. This is the
statement that the golden orbit has local weight one (`√λ/|1 − λ| = 1` only at `λ = φ⁻²`). -/
theorem sqrt_eq_one_sub_iff {u : ℝ} (h0 : 0 < u) : Real.sqrt u = 1 - u ↔ u = goldenWeight := by
  have hg : Real.goldenRatio⁻¹ ^ 2 + Real.goldenRatio⁻¹ - 1 = 0 := by
    rw [inv_goldenRatio_sq, ← one_sub_goldenWeight]
    ring
  have hgpos : 0 < Real.goldenRatio⁻¹ := inv_pos.mpr Real.goldenRatio_pos
  constructor
  · intro h
    have hs : 0 < Real.sqrt u := Real.sqrt_pos.mpr h0
    have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt h0.le
    have hquad : Real.sqrt u ^ 2 + Real.sqrt u - 1 = 0 := by rw [hsq, h]; ring
    have hprod : (Real.sqrt u - Real.goldenRatio⁻¹) * (Real.sqrt u + Real.goldenRatio⁻¹ + 1) = 0 := by
      linear_combination hquad - hg
    rcases mul_eq_zero.mp hprod with h1 | h1
    · have h2 : Real.sqrt u = Real.goldenRatio⁻¹ := by linarith
      rw [← hsq, h2, inv_goldenRatio_sq]
    · linarith
  · intro h
    rw [h, sqrt_goldenWeight, one_sub_goldenWeight]

/-! ### The golden orbit and its tilt -/

/-- The golden class: the integer matrix of trace `3` and determinant `1`, the square of `[[1,1],[1,0]]`. -/
def goldenClass : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 1]

lemma goldenClass_trace : goldenClass.trace = 3 := by
  simp [goldenClass, Matrix.trace, Fin.sum_univ_two]
  norm_num

lemma goldenClass_det : goldenClass.det = 1 := by
  simp [goldenClass, Matrix.det_fin_two]
  norm_num

/-- The physical direction, of slope `1/φ`, is stretched by `φ²`. -/
lemma goldenClass_physical :
    goldenClass.mulVec ![Real.goldenRatio, 1] = (Real.goldenRatio ^ 2) • ![Real.goldenRatio, 1] := by
  have hφ := Real.goldenRatio_sq
  ext i
  fin_cases i
  · simp [goldenClass, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (-1 : ℝ) * hφ
  · simp [goldenClass, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The internal direction, perpendicular to the physical one, is shrunk by the golden weight `φ⁻²`. -/
lemma goldenClass_internal :
    goldenClass.mulVec ![1, -Real.goldenRatio] = goldenWeight • ![1, -Real.goldenRatio] := by
  have hφ := Real.goldenRatio_sq
  ext i
  fin_cases i
  · simp [goldenClass, Matrix.mulVec, dotProduct, Fin.sum_univ_two, goldenWeight_eq]
    ring
  · simp [goldenClass, Matrix.mulVec, dotProduct, Fin.sum_univ_two, goldenWeight_eq]
    linear_combination (-1 : ℝ) * hφ

/-- The two directions are perpendicular: the tilt of the cut. -/
lemma tilt_orthogonal : ![Real.goldenRatio, 1] ⬝ᵥ ![1, -Real.goldenRatio] = 0 := by
  simp [dotProduct, Fin.sum_univ_two]

/-- Twice the tilt `arctan(1/φ)` has tangent `2`: the phase `(1 + 2i)/√5` of the golden Kerr cell
(`RH.KerrComplexTime.golden_phase` in the rh-lean repository). -/
lemma double_tilt : 2 * Real.goldenRatio⁻¹ / (1 - Real.goldenRatio⁻¹ ^ 2) = 2 := by
  have hgpos : Real.goldenRatio⁻¹ ≠ 0 := (inv_pos.mpr Real.goldenRatio_pos).ne'
  rw [inv_goldenRatio_sq, one_sub_goldenWeight]
  field_simp

/-! ### The golden point as a tree eigenvalue -/

/-- The spectral parameter of the golden point on the 4-regular tree: `σ = 2 log φ / log 3`. -/
def goldenSigma : ℝ := 2 * Real.log Real.goldenRatio / Real.log 3

lemma three_rpow_goldenSigma : (3 : ℝ) ^ goldenSigma = Real.goldenRatio ^ 2 := by
  have hl3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h : Real.log 3 * goldenSigma = Real.log (Real.goldenRatio ^ 2) := by
    rw [goldenSigma, Real.log_pow]
    field_simp
    push_cast
    ring
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), h, Real.exp_log (pow_pos Real.goldenRatio_pos 2)]

/-- **The golden point is the tree eigenvalue `3^σ + 3^{1−σ}` at `σ = 2 log φ / log 3`.** On the `(q+1)`-regular
tree an eigenfunction of real spectral parameter `σ` has eigenvalue `q^σ + q^{1−σ}` (`RH.WalkAngle` in the rh-lean
repository): `σ = 1/2` is the balance point `2√q`, `σ = 1` the photon `q + 1`. -/
theorem golden_spectral_parameter :
    (3 : ℝ) ^ goldenSigma + (3 : ℝ) ^ (1 - goldenSigma) = 6 - √5 := by
  have h5 := sqrt_five_sq
  have hpos := sqrt_five_pos
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_one, three_rpow_goldenSigma, goldenRatio_sq_eq]
  have hne : (3 + √5) / 2 ≠ 0 := by positivity
  have h3 : 3 / ((3 + √5) / 2) = (9 - 3 * √5) / 2 := by
    rw [div_eq_iff hne]
    linear_combination (3 / 4 : ℝ) * h5
  rw [h3]
  ring

lemma goldenSigma_lt_one : goldenSigma < 1 := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h : 2 * Real.log Real.goldenRatio = Real.log (Real.goldenRatio ^ 2) := by
    rw [Real.log_pow]
    push_cast
    ring
  rw [goldenSigma, div_lt_one hl3, h]
  apply Real.log_lt_log (pow_pos Real.goldenRatio_pos 2)
  rw [goldenRatio_sq_eq]
  nlinarith [sqrt_five_sq, sqrt_five_pos]

lemma half_lt_goldenSigma : 1 / 2 < goldenSigma := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h : 4 * Real.log Real.goldenRatio = Real.log ((Real.goldenRatio ^ 2) ^ 2) := by
    rw [Real.log_pow, Real.log_pow]
    push_cast
    ring
  have h3 : Real.log 3 < 4 * Real.log Real.goldenRatio := by
    rw [h]
    apply Real.log_lt_log (by norm_num)
    rw [goldenRatio_sq_eq]
    nlinarith [sqrt_five_sq, sqrt_five_pos]
  rw [goldenSigma, lt_div_iff₀ hl3]
  linarith

lemma goldenRatio_pow_sixteen : Real.goldenRatio ^ 16 = (2207 + 987 * √5) / 2 := by
  have h5 := sqrt_five_sq
  have h4 : Real.goldenRatio ^ 4 = (7 + 3 * √5) / 2 := by
    have e : Real.goldenRatio ^ 4 = (Real.goldenRatio ^ 2) ^ 2 := by ring
    rw [e, goldenRatio_sq_eq]
    linear_combination (1 / 4 : ℝ) * h5
  have h8 : Real.goldenRatio ^ 8 = (47 + 21 * √5) / 2 := by
    have e : Real.goldenRatio ^ 8 = (Real.goldenRatio ^ 4) ^ 2 := by ring
    rw [e, h4]
    linear_combination (9 / 4 : ℝ) * h5
  have e : Real.goldenRatio ^ 16 = (Real.goldenRatio ^ 8) ^ 2 := by ring
  rw [e, h8]
  linear_combination (441 / 4 : ℝ) * h5

/-- **The golden point lies above `7/8`.** `σ = 2 log φ/log 3 > 7/8`, because `φ¹⁶ = (2207 + 987√5)/2 > 3⁷ = 2187`.
The value is `0.876036`; `7/8` is its continued-fraction convergent `[0; 1, 7]`. In the Riemann record `7/8` is the
edge of OpenAI's zero-free region (`ζ(s) ≠ 0` for `Re s > 7/8`, lowered there to `0.87495702`); no statement here
links the two. -/
theorem seven_eighths_lt_goldenSigma : 7 / 8 < goldenSigma := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hs : (2.2 : ℝ) < √5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h : Real.log ((3 : ℝ) ^ 7) < Real.log (Real.goldenRatio ^ 16) := by
    apply Real.log_lt_log (by norm_num)
    rw [goldenRatio_pow_sixteen]
    linarith
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  rw [goldenSigma, lt_div_iff₀ hl3]
  linarith

/-! ## The ray correlator as a transfer operator -/

open Polynomial in
/-- The moment functional of a geometric sequence is evaluation at the ratio. -/
lemma momentFunctional_geometric (C u : ℝ) (p : Polynomial ℝ) :
    momentFunctional (fun n => C * u ^ n) p = C * p.eval u := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, Polynomial.eval_add]
    ring
  | monomial n a =>
    rw [momentFunctional_monomial, Polynomial.eval_monomial]
    ring

open scoped InnerProductSpace in
/-- **The transfer operator of the ray correlator.** For `C, u ≥ 0` there are a real Hilbert space, a vector `v`
and a self-adjoint operator `T` with `‖T‖ ≤ u` whose matrix elements `⟪Tᵐ v, Tⁿ v⟫` are the kernel between the root
and the vertex `m + n` steps along a ray. This is `exists_moment_operator` applied to the ray correlator. -/
theorem exists_ray_transfer {C u : ℝ} (hC : 0 ≤ C) (hu : 0 ≤ u) (c : Fin q) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H) (v : H)
      (T : H →L[ℝ] H),
      IsSelfAdjoint T ∧ ‖T‖ ≤ u ∧ (∀ s ∈ spectrum ℝ T, |s| ≤ u) ∧
        ∀ m n : ℕ, ⟪(T ^ m) v, (T ^ n) v⟫_ℝ
          = kernel C u (future []) (future ((shift c)^[m + n] [])) := by
  obtain ⟨H, i1, i2, i3, v, T, hT, hn, hs, hm⟩ :=
    exists_moment_operator (fun n => C * u ^ n) u hu
      (fun p => by
        rw [momentFunctional_geometric, Polynomial.eval_mul]
        exact mul_nonneg hC (mul_self_nonneg _))
      (fun p => by
        rw [momentFunctional_geometric, momentFunctional_geometric]
        simp only [Polynomial.eval_mul, Polynomial.eval_X]
        exact le_of_eq (by ring))
  exact ⟨H, i1, i2, i3, v, T, hT, hn, hs, fun m n => by rw [hm, ray_correlator]⟩

open scoped InnerProductSpace in
/-- **The golden transfer operator.** On the golden kernel the transfer operator of a ray has norm at most
`φ⁻²`: the gap is at least `2 log φ` per step. -/
theorem exists_golden_transfer (c : Fin q) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H) (v : H)
      (T : H →L[ℝ] H),
      IsSelfAdjoint T ∧ ‖T‖ ≤ (Real.goldenRatio ^ 2)⁻¹ ∧
        ∀ m n : ℕ, ⟪(T ^ m) v, (T ^ n) v⟫_ℝ
          = kernel (1 / √5) goldenWeight (future []) (future ((shift c)^[m + n] [])) := by
  obtain ⟨H, i1, i2, i3, v, T, hT, hn, -, hm⟩ :=
    exists_ray_transfer (C := 1 / √5) (u := goldenWeight) (by positivity) goldenWeight_pos.le c
  exact ⟨H, i1, i2, i3, v, T, hT, hn, hm⟩

end YangMills.GoldenTree
