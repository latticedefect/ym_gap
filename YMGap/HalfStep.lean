import YMGap.HalfBlockKernel

/-!
# The half-step onto any sublattice, on the torus, and what it forgets (2026-11-16)

Tom: "All, 1a first" (items 2a, 2b and 2e of the list of 2026-11-16).

`YMGap/HalfBlockKernel.lean` has the half-step by a quaternion `α` on `ℤ⁴`: the coarse link from `α y` to
`α (y + e_μ)` is the transport of the fine field along a staircase. Its header lists as not done: a half-step for
the other lattices, the periodic lattice, and whether two half-steps give the submission's step. This file does the
first two and answers the third in the negative for the staircase.

## What is here

* **Links read by a path** (`stepLink`, `pathLinks`): **`transport_congr`**, the transport along a path reads only
  the links of the path; `pathLinks_add`, translating the start translates the links.
* **The half-step onto any sublattice** (2a). A sublattice is given by the images `M μ` of the four unit vectors;
  `lin M y = Σ y_μ M μ`. `halfStep M`: the coarse link `(y, μ)` is the transport along the staircase from `lin M y`
  by `M μ`. **`halfStep_transporter`**, **`halfStep_gauge`**: it commutes with gauge transformations;
  `two_halfSteps`: two half-steps are a block map onto the sublattice of the composite basis.
  `halfBlock_eq_halfStep`: the quaternion half-step is the case `M μ = α e_μ` (`lin_mul`).
* **The torus** (2b). `Periodic Λ U`: the field is unchanged by the translations in `Λ`. **`halfStep_periodic`**:
  the half-step of a field periodic under `Λ` is periodic under `{y | lin M y ∈ Λ}`. **`coarsePeriod_mul`**: for
  `N(α) = q` and the cubic fine period `qk · ℤ⁴`, the coarse period is `k ᾱ ℤ⁴`. **`coarsePeriod_not_cubic`**: for
  `α = 1 + i + j` it is not `m · ℤ⁴` for any `m`: a half-step does not land on a cubic torus.
* **What a half-step forgets** (2e). For `α₃ = 1 + i + j` (norm `3`), the fine link from `e₀` to `2e₀` lies on
  the submission's straight coarse link from `0` to `3e₀` and on no staircase of the half-step
  (`halfBlock_α₃_indicator`). **`straight_not_determined`**: for a group with an element `g ≠ 1`, no function of the
  half-step's coarse field gives the straight coarse link; **`straight_not_determined_two`**: nor does any function
  of two half-steps (`α₃`, then `ᾱ₃`), which land on `3ℤ⁴`, the coarse lattice of the submission's step at `L = 3`.

## What it means for the factorisation the mechanisms note asked for

The note (§3.25) asked for a half-step kernel such that the half-step by `α` followed by the half-step by `ᾱ` is
the submission's step at `L = q`. The submission's coarse link is built from the straight transport of `L` fine
links (framed, with noise around it). By `straight_not_determined_two` the straight transport is not a function of
the two staircase half-steps. So the staircase half-step cannot be composed into the submission's step. That their
noise density depends on the straight transport in a way no frame removes is not formalised here; what is proved is
that the input it is built from is lost.

## What is not here

* A measure. The noise kernel is `YMGap/HalfStepNoise.lean`; Haar measure carried to Haar measure is
  `YMGap/HalfStepHaar.lean`.
* The lattices of the fifteen classes at level 167 and their half-steps as integer matrices `M` (from the Brandt
  module); `halfStep` takes any `M`, and none of those is entered here.
* Any contraction.
-/

set_option autoImplicit false

namespace YangMills.HalfBlock

section gauge

variable {G : Type*} [Group G]

/-! ### The links read by a path -/

/-- The link read by a step from `x`: the link itself going forward, the link behind going back. -/
def stepLink (x : Q4) (s : Step) : Q4 × Fin 4 := if s.2 then (x, s.1) else (x - e s.1, s.1)

lemma stepVar_eq_link (U : Config G) (x : Q4) (s : Step) :
    stepVar U x s =
      if s.2 then U (stepLink x s).1 (stepLink x s).2 else (U (stepLink x s).1 (stepLink x s).2)⁻¹ := by
  obtain ⟨μ, b⟩ := s
  cases b <;> simp [stepVar, stepLink]

/-- The links read by a path from `x`, in order. -/
def pathLinks : Q4 → List Step → List (Q4 × Fin 4)
  | _, [] => []
  | x, s :: p => stepLink x s :: pathLinks (stepEnd x s) p

/-- **The transport along a path reads only the links of the path.** -/
lemma transport_congr {U U' : Config G} (x : Q4) (p : List Step)
    (h : ∀ l ∈ pathLinks x p, U l.1 l.2 = U' l.1 l.2) : transport U x p = transport U' x p := by
  induction p generalizing x with
  | nil => rfl
  | cons s p ih =>
    simp only [transport]
    have h1 : stepVar U x s = stepVar U' x s := by
      have hl := h (stepLink x s) (by simp [pathLinks])
      rw [stepVar_eq_link, stepVar_eq_link, hl]
    rw [h1, ih (stepEnd x s) fun l hl => h l (by simp [pathLinks, hl])]

lemma stepEnd_add (x w : Q4) (s : Step) : stepEnd (x + w) s = stepEnd x s + w := by
  unfold stepEnd
  split_ifs <;> abel

lemma stepLink_add (x w : Q4) (s : Step) :
    stepLink (x + w) s = ((stepLink x s).1 + w, (stepLink x s).2) := by
  unfold stepLink
  split_ifs
  · rfl
  · simp only [Prod.mk.injEq, and_true]
    abel

/-- Translating the start of a path translates the links it reads. -/
lemma pathLinks_add (x w : Q4) (p : List Step) :
    pathLinks (x + w) p = (pathLinks x p).map fun l => (l.1 + w, l.2) := by
  induction p generalizing x with
  | nil => rfl
  | cons s p ih =>
    simp only [pathLinks, List.map_cons]
    rw [stepLink_add, stepEnd_add, ih]

/-! ### The half-step onto any sublattice (2a) -/

/-- The point with coordinates `y` in the basis `M`: `Σ_μ y_μ M μ`. -/
def lin (M : Fin 4 → Q4) (y : Q4) : Q4 :=
  y.1 • M 0 + y.2.1 • M 1 + y.2.2.1 • M 2 + y.2.2.2 • M 3

lemma lin_add (M : Fin 4 → Q4) (y y' : Q4) : lin M (y + y') = lin M y + lin M y' := by
  simp only [lin, Prod.fst_add, Prod.snd_add, add_smul]
  abel

lemma lin_e (M : Fin 4 → Q4) (μ : Fin 4) : lin M (e μ) = M μ := by
  fin_cases μ <;> simp [lin, e]

/-- **The half-step onto the sublattice spanned by `M`.** The coarse link `(y, μ)` is the transport of the fine field
along the staircase from `lin M y` by `M μ`. -/
def halfStep (M : Fin 4 → Q4) (U : Config G) : Config G :=
  fun y μ => transport U (lin M y) (stair (M μ))

/-- **A coarse link of the half-step is a transporter from `lin M y` to `lin M (y + e μ)`.** -/
theorem halfStep_transporter (M : Fin 4 → Q4) (y : Q4) (μ : Fin 4) :
    Transporter (lin M y) (lin M (y + e μ)) (fun U : Config G => halfStep M U y μ) :=
  (transport_transporter (G := G) (lin M y) (stair (M μ))).of_eq rfl
    (by rw [pathEnd_stair, lin_add, lin_e])

/-- **The half-step commutes with gauge transformations.** -/
theorem halfStep_gauge (M : Fin 4 → Q4) (g : Q4 → G) (U : Config G) :
    halfStep M (gauge g U) = gauge (fun y => g (lin M y)) (halfStep M U) := by
  funext y μ
  exact halfStep_transporter M y μ g U

/-- A transporter of the coarse field, read on the fine field, is a transporter between the images of its ends. -/
theorem Transporter.halfStep (M : Fin 4 → Q4) {a b : Q4} {F : Config G → G} (hF : Transporter a b F) :
    Transporter (lin M a) (lin M b) (fun U => F (YangMills.HalfBlock.halfStep M U)) := by
  intro g U
  show F (YangMills.HalfBlock.halfStep M (gauge g U)) = _
  rw [halfStep_gauge]
  exact hF _ _

/-- **Two half-steps are a block map onto the sublattice of the composite basis.** -/
theorem two_halfSteps (M M' : Fin 4 → Q4) (y : Q4) (μ : Fin 4) :
    Transporter (lin M (lin M' y)) (lin M (lin M' (y + e μ)))
      (fun U : Config G => halfStep M' (halfStep M U) y μ) :=
  (halfStep_transporter (G := G) M' y μ).halfStep M

/-- The basis `α e_μ` spans `α ℤ⁴`: `lin (α e) y = α y`. -/
lemma lin_mul (α y : Q4) : lin (fun μ => mul α (e μ)) y = mul α y := by
  obtain ⟨y0, y1, y2, y3⟩ := y
  obtain ⟨a0, a1, a2, a3⟩ := α
  simp only [lin, mul, e, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- **The quaternion half-step of `HalfBlockKernel.lean` is the half-step onto the basis `α e_μ`.** -/
theorem halfBlock_eq_halfStep (α : Q4) (U : Config G) :
    halfBlock α U = halfStep (fun μ => mul α (e μ)) U := by
  funext y μ
  simp only [halfBlock, halfStep, lin_mul]

/-! ### The torus (2b) -/

/-- A field unchanged by the translations in `Λ`. -/
def Periodic (Λ : Set Q4) (U : Config G) : Prop := ∀ x μ, ∀ v ∈ Λ, U (x + v) μ = U x μ

/-- The transport of a periodic field does not see a translation of the start by a period. -/
lemma transport_periodic {Λ : Set Q4} {U : Config G} (hU : Periodic Λ U) (x : Q4) (p : List Step) {v : Q4}
    (hv : v ∈ Λ) : transport U (x + v) p = transport U x p := by
  induction p generalizing x with
  | nil => rfl
  | cons s p ih =>
    simp only [transport]
    rw [stepEnd_add, ih]
    congr 1
    obtain ⟨μ, b⟩ := s
    cases b
    · simp only [stepVar, Bool.false_eq_true, if_false]
      rw [show x + v - e μ = (x - e μ) + v by abel, hU _ _ _ hv]
    · simp only [stepVar, if_true]
      rw [hU _ _ _ hv]

/-- **The half-step of a periodic field is periodic**, under the translations `y` with `lin M y` a period. -/
theorem halfStep_periodic {Λ : Set Q4} {U : Config G} (hU : Periodic Λ U) (M : Fin 4 → Q4) :
    Periodic {y | lin M y ∈ Λ} (halfStep M U) := by
  intro y μ v hv
  simp only [halfStep]
  rw [lin_add]
  exact transport_periodic hU _ _ hv

end gauge

/-- The cubic period `L · ℤ⁴`. -/
def cubic (L : ℤ) : Set Q4 := {x | ∃ z, x = scale L z}

lemma mul_scale (a : Q4) (n : ℤ) (x : Q4) : mul a (scale n x) = scale n (mul a x) := by
  simp only [mul, scale, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

lemma scale_scale (m n : ℤ) (x : Q4) : scale m (scale n x) = scale (m * n) x := by
  simp only [scale, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

lemma conj_mul_mul' (a x : Q4) : mul (conj a) (mul a x) = scale (normSq a) x := by
  rw [conj_mul_mul]
  rfl

lemma scale_cancel {q : ℤ} (hq : q ≠ 0) {x y : Q4} (h : scale q x = scale q y) : x = y := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  obtain ⟨y0, y1, y2, y3⟩ := y
  simp only [scale, Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  simp only [Prod.mk.injEq]
  exact ⟨mul_left_cancel₀ hq h0, mul_left_cancel₀ hq h1, mul_left_cancel₀ hq h2, mul_left_cancel₀ hq h3⟩

/-- **The coarse period of a quaternion half-step.** For `N(α) = q ≠ 0` and the fine period `qk · ℤ⁴`, the coarse
field is periodic under `k ᾱ ℤ⁴` and nothing more: `α y ∈ qk ℤ⁴ ↔ y ∈ k ᾱ ℤ⁴`. -/
theorem coarsePeriod_mul (α : Q4) (k : ℤ) (hq : normSq α ≠ 0) :
    {y | lin (fun μ => mul α (e μ)) y ∈ cubic (normSq α * k)} = {y | ∃ z, y = scale k (mul (conj α) z)} := by
  ext y
  simp only [Set.mem_setOf_eq, lin_mul, cubic]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have h := congrArg (mul (conj α)) hz
    rw [conj_mul_mul', mul_scale, ← scale_scale] at h
    exact scale_cancel hq h
  · rintro ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    rw [mul_scale, mul_conj_mul, scale_scale, mul_comm]

/-- `α₃ = 1 + i + j`, of norm `3`. -/
def α₃ : Q4 := (1, 1, 1, 0)

lemma normSq_α₃ : normSq α₃ = 3 := by decide

/-- `α₃ y` is never `e₀` or `2 e₀`: applying `ᾱ₃` would give `3y = ᾱ₃` or `2ᾱ₃`. -/
lemma mul_α₃_ne (y : Q4) : mul α₃ y ≠ (1, 0, 0, 0) ∧ mul α₃ y ≠ (2, 0, 0, 0) := by
  have key : ∀ v : Q4, mul α₃ y = v → scale 3 y = mul (conj α₃) v := fun v hv => by
    rw [← hv, conj_mul_mul', normSq_α₃]
  obtain ⟨y0, y1, y2, y3⟩ := y
  constructor
  · intro h
    have h' := key _ h
    simp only [scale, mul, conj, α₃, Prod.mk.injEq] at h'
    omega
  · intro h
    have h' := key _ h
    simp only [scale, mul, conj, α₃, Prod.mk.injEq] at h'
    omega

/-- **For `α = 1 + i + j` the coarse torus is not cubic**: `ᾱ ℤ⁴` is not `m ℤ⁴` for any `m`. -/
theorem coarsePeriod_not_cubic (m : ℤ) : {y : Q4 | ∃ z, y = scale 1 (mul (conj α₃) z)} ≠ cubic m := by
  intro h
  -- `ᾱ₃` is in the left side, so `m` divides its first coordinate `1`
  have h1 : conj α₃ ∈ cubic m := by
    rw [← h]
    exact ⟨(1, 0, 0, 0), by simp [scale, mul, conj, α₃]⟩
  obtain ⟨z, hz⟩ := h1
  have hm : m * z.1 = 1 := by
    have := congrArg Prod.fst hz
    simp only [conj, α₃, scale] at this
    linarith
  have hm1 : m = 1 ∨ m = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hm
  -- then `e₀` is in `m ℤ⁴`, so it would be `ᾱ₃ w`, and `α₃ e₀ = 3 w`
  have he : ((1, 0, 0, 0) : Q4) ∈ cubic m := by
    rcases hm1 with rfl | rfl
    · exact ⟨(1, 0, 0, 0), by simp [scale]⟩
    · exact ⟨(-1, 0, 0, 0), by simp [scale]⟩
  rw [← h] at he
  obtain ⟨w, hw⟩ := he
  have h3 := congrArg (mul α₃) hw
  rw [show scale 1 (mul (conj α₃) w) = mul (conj α₃) w by simp [scale], mul_conj_mul, normSq_α₃] at h3
  obtain ⟨w0, w1, w2, w3⟩ := w
  simp only [scale, mul, α₃, Prod.mk.injEq] at h3
  omega

/-! ### What a half-step forgets (2e) -/

section forget

variable {G : Type*} [Group G]

/-- The links read by the four staircases of `α₃`, from the origin. -/
lemma pathLinks_α₃ :
    pathLinks 0 (stair (mul α₃ (e 0))) = [((0, 0, 0, 0), 0), ((1, 0, 0, 0), 1), ((1, 1, 0, 0), 2)] ∧
    pathLinks 0 (stair (mul α₃ (e 1))) = [((-1, 0, 0, 0), 0), ((-1, 0, 0, 0), 1), ((-1, 1, 0, -1), 3)] ∧
    pathLinks 0 (stair (mul α₃ (e 2))) = [((-1, 0, 0, 0), 0), ((-1, 0, 0, 0), 2), ((-1, 0, 1, 0), 3)] ∧
    pathLinks 0 (stair (mul α₃ (e 3))) = [((0, 0, 0, 0), 1), ((0, 1, -1, 0), 2), ((0, 1, -1, 0), 3)] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- The field equal to `g` on the fine link from `e₀` to `2e₀` and to `1` elsewhere. -/
def spike (g : G) : Config G := fun x ν => if x = (1, 0, 0, 0) ∧ ν = 0 then g else 1

/-- **No staircase of the half-step by `α₃` reads the link from `e₀` to `2e₀`**: the half-step of the spike is the
half-step of the trivial field. -/
theorem halfBlock_α₃_indicator (g : G) : halfBlock α₃ (spike g) = halfBlock α₃ (fun _ _ => (1 : G)) := by
  funext y μ
  simp only [halfBlock]
  apply transport_congr
  intro l hl
  rw [show mul α₃ y = 0 + mul α₃ y by simp, pathLinks_add] at hl
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
  simp only [spike]
  rw [if_neg]
  rintro ⟨h1, h2⟩
  obtain ⟨n0, n2⟩ := mul_α₃_ne y
  obtain ⟨p0, p1, p2, p3⟩ := pathLinks_α₃
  fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hc
  · rw [p0] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact n0 (by rw [← h1]; exact (zero_add (mul α₃ y)).symm)
    · simp at h2
    · simp at h2
  · rw [p1] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · apply n2
      have : ((-1, 0, 0, 0) : Q4) + mul α₃ y = (1, 0, 0, 0) := h1
      calc mul α₃ y = ((-1, 0, 0, 0) : Q4) + mul α₃ y + (1, 0, 0, 0) := by abel
        _ = (2, 0, 0, 0) := by rw [this]; rfl
    · simp at h2
    · simp at h2
  · rw [p2] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · apply n2
      have : ((-1, 0, 0, 0) : Q4) + mul α₃ y = (1, 0, 0, 0) := h1
      calc mul α₃ y = ((-1, 0, 0, 0) : Q4) + mul α₃ y + (1, 0, 0, 0) := by abel
        _ = (2, 0, 0, 0) := by rw [this]; rfl
    · simp at h2
    · simp at h2
  · rw [p3] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> simp at h2

lemma straight_spike (g : G) : straight 3 (spike g) 0 0 = g := by
  simp [straight, transport, axisPath, stepVar, stepEnd, spike, scale, e]

lemma straight_one : straight 3 (fun _ _ => (1 : G)) 0 0 = 1 := by
  simp [straight, transport, axisPath, stepVar]

/-- **The half-step forgets the submission's coarse link.** For a group with an element `g ≠ 1`, no function of the
coarse field of the half-step by `α₃ = 1 + i + j` gives the straight transport of three fine links from `0` to
`3e₀`, the coarse link of the submission's step at `L = 3`. -/
theorem straight_not_determined {g : G} (hg : g ≠ 1) :
    ¬ ∃ Fn : Config G → G, ∀ U, straight 3 U 0 0 = Fn (halfBlock α₃ U) := by
  rintro ⟨Fn, hFn⟩
  apply hg
  rw [← straight_spike g, hFn, halfBlock_α₃_indicator, ← hFn, straight_one]

/-- **Nor do two half-steps.** The half-step by `α₃` and then by `ᾱ₃` lands on `3 ℤ⁴`, the coarse lattice of the
submission's step at `L = 3` (`two_halfBlocks`); still no function of its coarse field gives the straight link. -/
theorem straight_not_determined_two {g : G} (hg : g ≠ 1) :
    ¬ ∃ Fn : Config G → G, ∀ U, straight 3 U 0 0 = Fn (halfBlock (conj α₃) (halfBlock α₃ U)) := by
  rintro ⟨Fn, hFn⟩
  exact straight_not_determined hg ⟨fun V => Fn (halfBlock (conj α₃) V), hFn⟩

end forget

end YangMills.HalfBlock
