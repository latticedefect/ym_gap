import YMGap.HalfBlock
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Group

/-!
# A half-step block map for gauge fields on `ℤ⁴` (2026-11-15)

`YMGap/HalfBlock.lean` records that the scalar block `q · ℤ⁴` of the submission is two half-steps, `α` and then its
conjugate, for a quaternion `α` of norm `q`. This file defines a block map for one half-step and proves what a
block map must satisfy.

## The construction

A gauge field on `ℤ⁴` puts a group element on every link `x → x + e_μ`. The **half-step by `α`** makes a gauge field
on the coarse lattice `α ℤ⁴`: the coarse link from `α y` to `α (y + e_μ)` is the parallel transport of the fine field
along a staircase path from `α y`, by the displacement `α e_μ` (`halfBlock`).

## What is proved

* `Transporter a b F`: `F` is a function of the field that transforms like a parallel transport from `a` to `b`
  under every gauge transformation. Links, products, inverses and transports along paths are transporters.
* **`halfBlock_transporter`**: the coarse link `(y, μ)` of the half-step is a transporter from `α y` to
  `α (y + e_μ)`.
* **`halfBlock_gauge`**: the half-step commutes with gauge transformations: blocking a transformed field gives the
  blocked field transformed by the restriction of the transformation to the coarse sites.
* **`two_halfBlocks`**: the half-step by `α` followed by the half-step by its conjugate has coarse links that are
  transporters from `q y` to `q (y + e_μ)`, `q` the norm of `α`: it is a block map onto the scalar sublattice
  `q · ℤ⁴`, the coarse lattice of the submission's step at block side `q`.
* `straight_transporter`, **`two_halfBlocks_loop`**: the submission's kind of coarse link, the straight transport of
  `q` fine links, joins the same two points; the two differ by a transporter from `q y` to itself, a closed-loop
  variable. `Transporter.class_invariant`: class functions of such variables are gauge invariant.

## What is not here

* **No measure and no noise.** The map is deterministic. The submission's kernel averages over frames and adds
  noise around the straight transport, which its estimates need; nothing of that kind is built for the half-step.
* **No periodic lattice.** On the submission's cubic tori a half-step does not land on a cubic torus: the coarse
  torus is `ℤ⁴/β ℤ⁴` for a quaternion `β`. The family of such tori is where the level enters; it is not set up.
* **No contraction.** Nothing here says the half-step contracts anything. The thesis's bound is for functions on the
  classes of lattices, and no statement carries it to functions of gauge fields.
* The two-half-step link is not the submission's link: it follows a different path between the same points.
-/

set_option autoImplicit false

namespace YangMills.HalfBlock

/-- The unit vectors of `ℤ⁴`: the quaternions `1, i, j, k`. -/
def e : Fin 4 → Q4
  | 0 => (1, 0, 0, 0)
  | 1 => (0, 1, 0, 0)
  | 2 => (0, 0, 1, 0)
  | 3 => (0, 0, 0, 1)

/-- Multiplication of a lattice point by an integer. -/
def scale (n : ℤ) (x : Q4) : Q4 := (n * x.1, n * x.2.1, n * x.2.2.1, n * x.2.2.2)

theorem mul_add' (a x y : Q4) : mul a (x + y) = mul a x + mul a y := by
  simp only [mul, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- `α (ᾱ x) = N(α) x`. -/
theorem mul_conj_mul (a x : Q4) : mul a (mul (conj a) x) = scale (normSq a) x := by
  simp only [mul, conj, normSq, scale, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

section gauge

variable {G : Type*} [Group G]

/-- A gauge field on `ℤ⁴`: a group element on every link `x → x + e μ`. -/
abbrev Config (G : Type*) := Q4 → Fin 4 → G

/-- The gauge transformation by `g`. -/
def gauge (g : Q4 → G) (U : Config G) : Config G := fun x μ => g x * U x μ * (g (x + e μ))⁻¹

/-- **A parallel transporter from `a` to `b`**: a function of the field that picks up `g a` on the left and
`(g b)⁻¹` on the right under the gauge transformation `g`. -/
def Transporter (a b : Q4) (F : Config G → G) : Prop :=
  ∀ (g : Q4 → G) (U : Config G), F (gauge g U) = g a * F U * (g b)⁻¹

namespace Transporter

variable {a b c : Q4} {F F' : Config G → G}

lemma of_eq {a' b' : Q4} (h : Transporter a b F) (ha : a = a') (hb : b = b') : Transporter a' b' F := by
  subst ha
  subst hb
  exact h

lemma link (x : Q4) (μ : Fin 4) : Transporter x (x + e μ) (fun U : Config G => U x μ) := fun _ _ => rfl

lemma one (a : Q4) : Transporter a a (fun _ : Config G => (1 : G)) := by
  intro g U
  group

protected lemma mul (h : Transporter a b F) (h' : Transporter b c F') :
    Transporter a c (fun U => F U * F' U) := by
  intro g U
  show F (gauge g U) * F' (gauge g U) = _
  rw [h g U, h' g U]
  group

protected lemma inv (h : Transporter a b F) : Transporter b a (fun U => (F U)⁻¹) := by
  intro g U
  show (F (gauge g U))⁻¹ = _
  rw [h g U]
  group

/-- Two transporters between the same points differ by a closed-loop variable. -/
lemma loop (h : Transporter a b F) (h' : Transporter a b F') :
    Transporter a a (fun U => F U * (F' U)⁻¹) :=
  h.mul h'.inv

/-- A class function of a closed-loop variable is gauge invariant. -/
lemma class_invariant {X : Type*} (h : Transporter a a F) (f : G → X) (hf : ∀ x k : G, f (k * x * k⁻¹) = f x)
    (g : Q4 → G) (U : Config G) : f (F (gauge g U)) = f (F U) := by
  rw [h g U, hf]

end Transporter

/-! ### Paths -/

/-- A step: a direction and a sign (`true` forward). -/
abbrev Step := Fin 4 × Bool

/-- Where a step from `x` ends. -/
def stepEnd (x : Q4) (s : Step) : Q4 := if s.2 then x + e s.1 else x - e s.1

/-- The group element of a step from `x`: the link, or the inverse of the link behind. -/
def stepVar (U : Config G) (x : Q4) (s : Step) : G := if s.2 then U x s.1 else (U (x - e s.1) s.1)⁻¹

/-- Where a path from `x` ends. -/
def pathEnd : Q4 → List Step → Q4
  | x, [] => x
  | x, s :: p => pathEnd (stepEnd x s) p

/-- The parallel transport along a path from `x`. -/
def transport (U : Config G) : Q4 → List Step → G
  | _, [] => 1
  | x, s :: p => stepVar U x s * transport U (stepEnd x s) p

lemma stepVar_transporter (x : Q4) (s : Step) :
    Transporter x (stepEnd x s) (fun U : Config G => stepVar U x s) := by
  obtain ⟨μ, b⟩ := s
  cases b
  · have h := (Transporter.link (G := G) (x - e μ) μ).inv
    rw [sub_add_cancel] at h
    simpa [stepVar, stepEnd] using h
  · simpa [stepVar, stepEnd] using Transporter.link (G := G) x μ

/-- **The transport along a path is a transporter between its ends.** -/
lemma transport_transporter (x : Q4) (p : List Step) :
    Transporter x (pathEnd x p) (fun U : Config G => transport U x p) := by
  induction p generalizing x with
  | nil => exact Transporter.one x
  | cons s p ih =>
    show Transporter x (pathEnd (stepEnd x s) p) (fun U => stepVar U x s * transport U (stepEnd x s) p)
    exact (stepVar_transporter x s).mul (ih _)

lemma pathEnd_append (x : Q4) (p p' : List Step) : pathEnd x (p ++ p') = pathEnd (pathEnd x p) p' := by
  induction p generalizing x with
  | nil => rfl
  | cons s p ih => exact ih _

lemma pathEnd_replicate_true (x : Q4) (μ : Fin 4) (n : ℕ) :
    pathEnd x (List.replicate n (μ, true)) = x + (n : ℤ) • e μ := by
  induction n generalizing x with
  | zero => simp [pathEnd]
  | succ n ih =>
    rw [List.replicate_succ]
    show pathEnd (stepEnd x (μ, true)) (List.replicate n (μ, true)) = _
    rw [ih]
    simp only [stepEnd, if_true]
    push_cast
    rw [add_smul, one_smul]
    abel

lemma pathEnd_replicate_false (x : Q4) (μ : Fin 4) (n : ℕ) :
    pathEnd x (List.replicate n (μ, false)) = x - (n : ℤ) • e μ := by
  induction n generalizing x with
  | zero => simp [pathEnd]
  | succ n ih =>
    rw [List.replicate_succ]
    show pathEnd (stepEnd x (μ, false)) (List.replicate n (μ, false)) = _
    rw [ih]
    simp only [stepEnd, Bool.false_eq_true, if_false]
    push_cast
    rw [add_smul, one_smul]
    abel

/-- `|k|` steps along the axis `μ`, forward if `k ≥ 0`. -/
def axisPath (μ : Fin 4) (k : ℤ) : List Step := List.replicate k.natAbs (μ, decide (0 ≤ k))

lemma pathEnd_axisPath (x : Q4) (μ : Fin 4) (k : ℤ) : pathEnd x (axisPath μ k) = x + k • e μ := by
  unfold axisPath
  rcases le_or_gt 0 k with h | h
  · rw [decide_eq_true h, pathEnd_replicate_true, Int.natAbs_of_nonneg h]
  · have hk : (k.natAbs : ℤ) = -k := by omega
    rw [decide_eq_false (not_le.mpr h), pathEnd_replicate_false, hk, neg_smul, sub_neg_eq_add]

/-- The staircase path with displacement `v`: along the four axes in turn. -/
def stair (v : Q4) : List Step :=
  axisPath 0 v.1 ++ (axisPath 1 v.2.1 ++ (axisPath 2 v.2.2.1 ++ axisPath 3 v.2.2.2))

lemma pathEnd_stair (x v : Q4) : pathEnd x (stair v) = x + v := by
  simp only [stair, pathEnd_append, pathEnd_axisPath]
  obtain ⟨x0, x1, x2, x3⟩ := x
  obtain ⟨a, b, c, d⟩ := v
  simp [e]

/-! ### The half-step -/

/-- **The half-step block map by `α`.** The coarse link `(y, μ)` is the transport of the fine field along the
staircase from `α y` by `α e μ`. -/
def halfBlock (α : Q4) (U : Config G) : Config G := fun y μ => transport U (mul α y) (stair (mul α (e μ)))

/-- **A coarse link of the half-step is a transporter from `α y` to `α (y + e μ)`.** -/
theorem halfBlock_transporter (α y : Q4) (μ : Fin 4) :
    Transporter (mul α y) (mul α (y + e μ)) (fun U : Config G => halfBlock α U y μ) :=
  (transport_transporter (G := G) (mul α y) (stair (mul α (e μ)))).of_eq rfl
    (by rw [pathEnd_stair, mul_add'])

/-- **The half-step commutes with gauge transformations.** -/
theorem halfBlock_gauge (α : Q4) (g : Q4 → G) (U : Config G) :
    halfBlock α (gauge g U) = gauge (fun y => g (mul α y)) (halfBlock α U) := by
  funext y μ
  exact halfBlock_transporter α y μ g U

/-- A transporter of the coarse field, read as a function of the fine field, is a transporter between the images
of its ends. -/
theorem Transporter.block (α : Q4) {a b : Q4} {F : Config G → G} (hF : Transporter a b F) :
    Transporter (mul α a) (mul α b) (fun U => F (halfBlock α U)) := by
  intro g U
  show F (halfBlock α (gauge g U)) = _
  rw [halfBlock_gauge]
  exact hF _ _

/-- **Two half-steps are a block step onto the scalar sublattice.** The half-step by `α` followed by the half-step
by its conjugate has coarse links that are transporters from `q y` to `q (y + e μ)`, `q` the norm of `α`. -/
theorem two_halfBlocks (α y : Q4) (μ : Fin 4) :
    Transporter (scale (normSq α) y) (scale (normSq α) (y + e μ))
      (fun U : Config G => halfBlock (conj α) (halfBlock α U) y μ) :=
  ((halfBlock_transporter (G := G) (conj α) y μ).block α).of_eq (mul_conj_mul α y) (mul_conj_mul α (y + e μ))

/-! ### The submission's kind of coarse link -/

/-- The straight coarse link at block side `n`: the transport of `n` fine links along the axis from `n y`. -/
def straight (n : ℤ) (U : Config G) (y : Q4) (μ : Fin 4) : G := transport U (scale n y) (axisPath μ n)

lemma scale_add_e (n : ℤ) (y : Q4) (μ : Fin 4) : scale n y + n • e μ = scale n (y + e μ) := by
  obtain ⟨y0, y1, y2, y3⟩ := y
  fin_cases μ <;> simp [scale, e, mul_add]

theorem straight_transporter (n : ℤ) (y : Q4) (μ : Fin 4) :
    Transporter (scale n y) (scale n (y + e μ)) (fun U : Config G => straight n U y μ) :=
  (transport_transporter (G := G) (scale n y) (axisPath μ n)).of_eq rfl
    (by rw [pathEnd_axisPath, scale_add_e])

/-- **The two-half-step link and the straight link differ by a closed-loop variable** at `q y`. -/
theorem two_halfBlocks_loop (α y : Q4) (μ : Fin 4) :
    Transporter (scale (normSq α) y) (scale (normSq α) y)
      (fun U : Config G =>
        halfBlock (conj α) (halfBlock α U) y μ * (straight (normSq α) U y μ)⁻¹) :=
  (two_halfBlocks (G := G) α y μ).loop (straight_transporter (normSq α) y μ)

end gauge

end YangMills.HalfBlock
