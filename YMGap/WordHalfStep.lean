import Mathlib
import YMGap.WordHolonomy
import YMGap.HalfStepHaar

/-!
# A word across the half-step between the lattice classes (2026-11-17)

Tom, 2026-11-17: "Yes, the half-step" (to the question whether to carry the word across the half-step between
the classes next).

`YMGap/WordHolonomy.lean` carries a word of the Wilson theory by its holonomy through the kinetic step of one
slice. `YMGap/ClassHolonomy.lean` has the half-step between the lattice classes with one holonomy on each class.
A half-step reads a link of the coarser lattice as a path of links of the finer one (`HalfBlockKernel.lean`,
`HalfStep.lean`). This file joins the two: a word of the coarser lattice, read on the finer one, is the word made
of the paths of its links, and it has the same holonomy.

## What is here

* **The fine word.** `rev γ` (the word backwards), `hol_rev`. For `paths c` the path of the coarse link `c`:
  `fineWord paths γ` replaces every oriented link of `γ` by its path, `block paths X` is the coarse field whose link
  `c` is the holonomy of `X` along `paths c`. **`hol_block`**: `hol γ (block paths X) = hol (fineWord paths γ) X`.
  `length_fineWord`: its length is the sum of the lengths of the paths.
* **On `ℤ⁴`.** `pathWord x p`, the word of a path; **`transport_eq_hol`**: the transport along a path is the
  holonomy of its word. `stairWord M c`, the staircase of the coarse link `c`; **`halfStepF_eq_block`**: the
  half-step of `HalfStepHaar.lean` is a half-step by paths; **`hol_halfStepF`**: a word on the half-stepped field has
  the holonomy of the fine word made of the staircases of its links.
* **The plaquettes of the half-step by `1 + i + j`.** `fineWord_plaquette`: translating a plaquette translates its
  fine word. **`plaquette_α₃`**: in four of the six planes (the three that contain the direction `0`, and `(1, 3)`)
  every coarse plaquette is a fine loop of twelve links, all different. In the other two the staircase loop uses
  one link twice, in opposite directions: **`plaquette_α₃_12`** (it leaves and returns by the same link) and
  **`plaquette_α₃_23`** (it goes along a link and straight back), each with ten other links, all different (at the
  origin). `hol_backtrack`, `hol_ends`, `hol_ends_class`: such a link drops out of the holonomy, exactly in the
  second case and up to a conjugation in the first.
* **The kinetic step of the finer slice on a coarse word** (a finite family of fine links, any `paths`), for a
  coarse word whose fine word uses every link once. **`prodStep_block_word`**: on `φ ∘ hol γ ∘ block` it is the
  one-link step on `φ`, once for each link of the fine word. `integral_block_word`: the holonomy of the coarse word
  is Haar distributed. `block_word_sq_le`: for `φ` of mean zero the square norm contracts by
  `((1 − e^{−2β}/linkZ β)²)^{|fine word|}`.
* **Tools.** `nstepK β k φ = K^k φ / linkZ^k`; `integral_nstepK` (it keeps the mean), **`nstepK_dev_sq_le`** (the
  deviation from the mean contracts by `ℓ^k`, `ℓ = 1 − e^{−2β}/linkZ β`). `prodStep_avg`: the kinetic step of an
  average is the average of the kinetic steps. **`avg_words_sq_le`**: the square norm of an average of functions of
  the holonomies of several words is at most the square of the mean of their means plus the average of their
  variances.
* **Over the classes.** `WordFamily F L`: for every class `i` a finite set `L i` of links; the half-step `s` of a
  lattice of class `i` lands on the class `target i s` (counted by the table of `F`) and reads every link there as
  a path `path i s c` of links of `L i`. For words `γ j` on the classes, `fine γ i s` is the fine word on the class
  `i` of the word of the class the half-step `s` lands on. `step`: the average over the half-steps of an observable
  of the coarser fields read on the half-stepped field; `fieldStep`: `step` followed by the normalised kinetic step
  of the links of the class.
  * **`fieldStep_word`**: on the words `f j ∘ hol (γ j)`,
    `fieldStep i X = (1/(q+1)) Σ_s (K^{n_s} f_{target i s} / linkZ^{n_s}) (hol (fine γ i s) X)`, `n_s` the length of
    the fine word.
  * **`integral_fieldStep_word`**: the class means of the result are one step of the walk of the family on the
    class means of `f`.
  * **`fieldStep_word_sq_le`**: with the bound of Ramanujan and Deligne, for `f` of mean zero over the classes and
    the holonomy, `Σ_i m_i ∫ (fieldStep i)² ≤ 4q/(q+1)² · between f + ((1 − e^{−2β}/linkZ β)²)^n · within f`, `n`
    any lower bound of the lengths of the fine words. `between` and `within` are those of `ClassHolonomy.lean`: this
    is `ClassHolonomy.holonomyStep_sq_le` with a gauge field on a lattice of every class in place of one group
    element, and the exponent `n`.
  * `fieldStep_word_contracts`: one rate `max (4q/(q+1)²) (1 − e^{−2β}/linkZ β)²` against `sqNorm f`;
    `sqNorm_word`: `sqNorm f` is the square norm of the words as observables of the fields.
    `level167_two_word`, `level167_three_word`: at level 167 with `8/9` and `3/4`, no hypothesis on the bound.
  * `oneLink`, **`oneLink_fieldStep`**: with one link on every class, `fieldStep` on the words is
    `ClassHolonomy.holonomyStep`.

## What is not here

* **The spatial coupling.** Only the kinetic step acts. With the potential the step of a word is not a function of
  the holonomy alone (as in `WordHolonomy.lean`).
* **A member of `WordFamily` with lattices.** `oneLink` is the only member constructed. The lattices of the fifteen
  classes at level 167 and their half-steps are not entered. On `ℤ⁴` (one class) the identity of the holonomies and
  the links of the plaquettes are proved, but `ℤ⁴` has infinitely many links and the kinetic step of this file is
  for a finite family; the half-step between finite tori is not set up.
* **Every link once, for the staircase.** The kinetic statements ask that the fine word use every link once. For
  the staircase half-step by `1 + i + j` that fails in the planes `(1, 2)` and `(2, 3)`. There the plaquette is a
  function of a loop of ten different links only for functions invariant under conjugation (plane `(1, 2)`), or
  after dropping the link (plane `(2, 3)`); the kinetic statements are not restated for these two planes, and the
  two shapes are proved at the origin (they carry to every site by `fineWord_plaquette`, not written out).
* **The cancellation between half-steps inside a class.** Different half-steps give different fine words on the
  same lattice. The part within the classes is bounded by convexity over the half-steps; the bound of Ramanujan and
  Deligne acts on the class means only.
* **The loss form.** `fieldStep` takes words of the classes it lands on to averages of words of the class it
  leaves; it is not a symmetric operator on one space, and the loss inequality of `ClassHolonomy.holonomyStep_loss_le`
  is not obtained for it.
* **The second step.** After one step the observable on a class is an average of `q + 1` words; the next step is
  the same computation on each of them and is not written.
* Anything on `WordLossContraction`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.WordHalfStep

open MeasureTheory YM Function
open YangMills.LatticeLetter YangMills.KineticDoeblin YangMills.SliceTensor YangMills.WordHolonomy
open YangMills.ClassHolonomy
open scoped BigOperators

variable (G : Gauge)

/-! ### The normalised `k`-fold one-link step -/

/-- The normalised `k`-fold one-link step: `K^k φ / linkZ^k`. -/
def nstepK (β : ℝ) (k : ℕ) (φ : G.El → ℝ) (y : G.El) : ℝ := (linkStep G β)^[k] φ y / linkZ G β ^ k

lemma continuous_nstepK (β : ℝ) {φ : G.El → ℝ} (hφ : Continuous φ) (k : ℕ) : Continuous (nstepK G β k φ) :=
  (continuous_iterate G β hφ k).div_const _

/-- It keeps the mean. -/
lemma integral_nstepK {β : ℝ} (hβ : 0 ≤ β) {φ : G.El → ℝ} (hφ : Continuous φ) (k : ℕ) :
    ∫ y, nstepK G β k φ y ∂G.probHaar = ∫ y, φ y ∂G.probHaar := by
  unfold nstepK
  rw [integral_div, integral_iterate G β hφ k]
  exact mul_div_cancel_left₀ _ (pow_pos (linkZ_pos G hβ) k).ne'

lemma iterate_sub_const (β : ℝ) {φ : G.El → ℝ} (hφ : Continuous φ) (b : ℝ) (k : ℕ) (x : G.El) :
    (linkStep G β)^[k] (fun y => φ y - b) x = (linkStep G β)^[k] φ x - linkZ G β ^ k * b := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have e : (linkStep G β)^[k] (fun y => φ y - b) = fun y => (linkStep G β)^[k] φ y - linkZ G β ^ k * b :=
      funext ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e,
      linkStep_sub_const G β (continuous_iterate G β hφ k)]
    ring

/-- The normalised step of a function minus a constant. -/
lemma nstepK_sub_const {β : ℝ} (hβ : 0 ≤ β) {φ : G.El → ℝ} (hφ : Continuous φ) (b : ℝ) (k : ℕ) (y : G.El) :
    nstepK G β k (fun z => φ z - b) y = nstepK G β k φ y - b := by
  unfold nstepK
  rw [iterate_sub_const G β hφ b k y]
  have h := (pow_pos (linkZ_pos G hβ) k).ne'
  field_simp

/-- On a function of mean zero it contracts the square norm by `((1 − e^{−2β}/linkZ β)²)^k`. -/
lemma nstepK_sq_le {β : ℝ} (hβ : 0 ≤ β) {φ : G.El → ℝ} (hφ : Continuous φ)
    (h0 : ∫ g, φ g ∂G.probHaar = 0) (k : ℕ) :
    ∫ g, nstepK G β k φ g ^ 2 ∂G.probHaar
      ≤ ((1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2) ^ k * ∫ g, φ g ^ 2 ∂G.probHaar := by
  have hZ := linkZ_pos G hβ
  have e1 : ∫ g, nstepK G β k φ g ^ 2 ∂G.probHaar
      = (∫ g, ((linkStep G β)^[k] φ g) ^ 2 ∂G.probHaar) / (linkZ G β ^ k) ^ 2 := by
    rw [← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    show ((linkStep G β)^[k] φ g / linkZ G β ^ k) ^ 2 = _
    rw [div_pow]
  rw [e1, div_le_iff₀ (pow_pos (pow_pos hZ k) 2)]
  have h := iterate_sq_le G hβ hφ h0 k
  have e3 : ((1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2) ^ k * (∫ g, φ g ^ 2 ∂G.probHaar)
        * (linkZ G β ^ k) ^ 2
      = ((linkZ G β - Real.exp (-(2 * β))) ^ 2) ^ k * ∫ g, φ g ^ 2 ∂G.probHaar := by
    have e4 : linkZ G β - Real.exp (-(2 * β)) = (1 - Real.exp (-(2 * β)) / linkZ G β) * linkZ G β := by
      field_simp
    rw [e4]
    generalize (1 - Real.exp (-(2 * β)) / linkZ G β) = ℓ
    ring
  rw [e3]
  exact h

/-- **The normalised `k`-fold step keeps the mean and contracts the deviation from it by `ℓ^k`**,
`ℓ = 1 − e^{−2β}/linkZ β`. -/
theorem nstepK_dev_sq_le {β : ℝ} (hβ : 0 ≤ β) {φ : G.El → ℝ} (hφ : Continuous φ) (k : ℕ) :
    ∫ y, (nstepK G β k φ y - ∫ z, nstepK G β k φ z ∂G.probHaar) ^ 2 ∂G.probHaar
      ≤ ((1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2) ^ k
          * ∫ y, (φ y - ∫ z, φ z ∂G.probHaar) ^ 2 ∂G.probHaar := by
  rw [integral_nstepK G hβ hφ k]
  obtain ⟨b, hb⟩ : ∃ b, b = ∫ z, φ z ∂G.probHaar := ⟨_, rfl⟩
  rw [← hb]
  have hc : Continuous fun y => φ y - b := hφ.sub continuous_const
  have hm : ∫ y, (φ y - b) ∂G.probHaar = 0 := by
    rw [integral_sub (integrable_of_continuous G hφ) (integrable_const _), integral_const_prob, ← hb]
    ring
  have h := nstepK_sq_le G hβ hc hm k
  have e : (fun y => nstepK G β k (fun z => φ z - b) y ^ 2) = fun y => (nstepK G β k φ y - b) ^ 2 :=
    funext fun y => by rw [nstepK_sub_const G hβ hφ b k y]
  rw [e] at h
  exact h

/-! ### Words: the reverse, and the fine word of a coarse word -/

section words

variable {ι κ : Type*}

lemma hol_nil (X : ι → G.El) : hol G ([] : List (ι × Bool)) X = 1 := rfl

lemma hol_singleton (p : ι × Bool) (X : ι → G.El) : hol G [p] X = val G X p := by
  rw [hol_cons, hol_nil, mul_one]

/-- The reverse of a word: its links in the opposite order, with the opposite orientations. -/
def rev (γ : List (ι × Bool)) : List (ι × Bool) := (γ.map fun p => (p.1, !p.2)).reverse

lemma rev_cons (p : ι × Bool) (γ : List (ι × Bool)) : rev (p :: γ) = rev γ ++ [(p.1, !p.2)] := by
  simp [rev]

lemma length_rev (γ : List (ι × Bool)) : (rev γ).length = γ.length := by
  simp [rev]

lemma val_flip (X : ι → G.El) (p : ι × Bool) : val G X (p.1, !p.2) = (val G X p)⁻¹ := by
  obtain ⟨v, s⟩ := p
  cases s
  · show X v = ((X v)⁻¹)⁻¹
    rw [inv_inv]
  · rfl

/-- **The holonomy of the reversed word is the inverse.** -/
theorem hol_rev (γ : List (ι × Bool)) (X : ι → G.El) : hol G (rev γ) X = (hol G γ X)⁻¹ := by
  induction γ with
  | nil =>
    show hol G ([] : List (ι × Bool)) X = (hol G ([] : List (ι × Bool)) X)⁻¹
    rw [hol_nil, inv_one]
  | cons p γ ih => rw [rev_cons, hol_append, ih, hol_singleton, val_flip, hol_cons, mul_inv_rev]

/-- **A link followed by itself backwards drops out of the holonomy.** -/
theorem hol_backtrack (γ₁ γ₂ : List (ι × Bool)) (p : ι × Bool) (X : ι → G.El) :
    hol G (γ₁ ++ p :: (p.1, !p.2) :: γ₂) X = hol G (γ₁ ++ γ₂) X := by
  rw [hol_append, hol_cons, hol_cons, val_flip, hol_append, ← mul_assoc (val G X p), mul_inv_cancel,
    one_mul]

/-- **A word that leaves and returns by the same link has the holonomy of its middle, conjugated.** -/
theorem hol_ends (γ : List (ι × Bool)) (p : ι × Bool) (X : ι → G.El) :
    hol G ((p.1, !p.2) :: γ ++ [p]) X = (val G X p)⁻¹ * hol G γ X * val G X p := by
  rw [List.cons_append, hol_cons, hol_append, hol_singleton, val_flip, mul_assoc]

/-- So a function invariant under conjugation reads the middle alone. -/
theorem hol_ends_class {φ : G.El → ℝ} (hcl : ∀ a y : G.El, φ (a * y * a⁻¹) = φ y) (γ : List (ι × Bool))
    (p : ι × Bool) (X : ι → G.El) :
    φ (hol G ((p.1, !p.2) :: γ ++ [p]) X) = φ (hol G γ X) := by
  have h := hcl (val G X p)⁻¹ (hol G γ X)
  rw [inv_inv] at h
  rw [hol_ends, h]

/-- The fine word of an oriented coarse link: its path, or the reverse of its path. -/
def expand (paths : κ → List (ι × Bool)) (c : κ × Bool) : List (ι × Bool) :=
  if c.2 then paths c.1 else rev (paths c.1)

/-- **The fine word of a coarse word**: every oriented link replaced by its path. -/
def fineWord (paths : κ → List (ι × Bool)) (γ : List (κ × Bool)) : List (ι × Bool) :=
  γ.flatMap (expand paths)

lemma fineWord_cons (paths : κ → List (ι × Bool)) (c : κ × Bool) (γ : List (κ × Bool)) :
    fineWord paths (c :: γ) = expand paths c ++ fineWord paths γ := rfl

lemma length_expand (paths : κ → List (ι × Bool)) (c : κ × Bool) :
    (expand paths c).length = (paths c.1).length := by
  unfold expand
  split_ifs
  · rfl
  · exact length_rev _

/-- The length of the fine word is the sum of the lengths of the paths of its links. -/
lemma length_fineWord (paths : κ → List (ι × Bool)) (γ : List (κ × Bool)) :
    (fineWord paths γ).length = (γ.map fun c => (paths c.1).length).sum := by
  unfold fineWord
  rw [List.length_flatMap]
  congr 1
  exact List.map_congr_left fun c _ => length_expand paths c

/-- **The half-step by paths**: the coarse link `c` is the holonomy of the fine field along `paths c`. -/
def block (paths : κ → List (ι × Bool)) (X : ι → G.El) : κ → G.El := fun c => hol G (paths c) X

lemma val_block (paths : κ → List (ι × Bool)) (X : ι → G.El) (c : κ × Bool) :
    val G (block G paths X) c = hol G (expand paths c) X := by
  obtain ⟨c, s⟩ := c
  cases s
  · show (hol G (paths c) X)⁻¹ = hol G (rev (paths c)) X
    rw [hol_rev]
  · rfl

/-- **The holonomy of a coarse word on the half-stepped field is the holonomy of its fine word on the fine
field.** -/
theorem hol_block (paths : κ → List (ι × Bool)) (γ : List (κ × Bool)) (X : ι → G.El) :
    hol G γ (block G paths X) = hol G (fineWord paths γ) X := by
  induction γ with
  | nil => rfl
  | cons c γ ih => rw [hol_cons, ih, val_block, fineWord_cons, hol_append]

end words

/-! ### On `ℤ⁴`: the half-step of `HalfStepHaar.lean` is a half-step by paths -/

section lattice

open YangMills.HalfBlock

/-- The word of a path on `ℤ⁴`: the links it reads, with their orientations. -/
def pathWord : Q4 → List HalfBlock.Step → List ((Q4 × Fin 4) × Bool)
  | _, [] => []
  | x, s :: p => (stepLink x s, s.2) :: pathWord (stepEnd x s) p

/-- **The transport along a path is the holonomy of its word.** -/
theorem transport_eq_hol (U : LinkField G.El) (x : Q4) (p : List HalfBlock.Step) :
    transport (cur U) x p = hol G (pathWord x p) U := by
  induction p generalizing x with
  | nil => rfl
  | cons s p ih =>
    show stepVar (cur U) x s * transport (cur U) (stepEnd x s) p
      = hol G ((stepLink x s, s.2) :: pathWord (stepEnd x s) p) U
    rw [hol_cons, ih, stepVar_eq_link]
    rfl

/-- The staircase of the coarse link `c` of the half-step onto `M`, as a word of fine links. -/
def stairWord (M : Fin 4 → Q4) (c : Q4 × Fin 4) : List ((Q4 × Fin 4) × Bool) :=
  pathWord (lin M c.1) (stair (M c.2))

/-- **The half-step on `ℤ⁴` is a half-step by paths**, the staircases. -/
theorem halfStepF_eq_block (M : Fin 4 → Q4) (U : LinkField G.El) :
    halfStepF M U = block G (stairWord M) U := by
  funext c
  exact transport_eq_hol G U (lin M c.1) (stair (M c.2))

/-- **A word on the half-stepped field of `ℤ⁴` has the holonomy of the fine word made of the staircases of its
links.** -/
theorem hol_halfStepF (M : Fin 4 → Q4) (γ : List ((Q4 × Fin 4) × Bool)) (U : LinkField G.El) :
    hol G γ (halfStepF M U) = hol G (fineWord (stairWord M) γ) U := by
  rw [halfStepF_eq_block, hol_block]

/-! #### Translations, and the plaquettes of the half-step by `1 + i + j` -/

/-- A fine oriented link translated by `w`. -/
def shift (w : Q4) (p : (Q4 × Fin 4) × Bool) : (Q4 × Fin 4) × Bool := ((p.1.1 + w, p.1.2), p.2)

lemma pathWord_add (x w : Q4) (p : List HalfBlock.Step) : pathWord (x + w) p = (pathWord x p).map (shift w) := by
  induction p generalizing x with
  | nil => rfl
  | cons s p ih =>
    simp only [pathWord, List.map_cons]
    rw [stepLink_add, stepEnd_add, ih]
    rfl

lemma rev_map_shift (w : Q4) (γ : List ((Q4 × Fin 4) × Bool)) :
    rev (γ.map (shift w)) = (rev γ).map (shift w) := by
  unfold rev
  rw [List.map_map, List.map_reverse, List.map_map]
  rfl

lemma stairWord_add (M : Fin 4 → Q4) (y z : Q4) (μ : Fin 4) :
    stairWord M (y + z, μ) = (stairWord M (z, μ)).map (shift (lin M y)) := by
  show pathWord (lin M (y + z)) (stair (M μ)) = (pathWord (lin M z) (stair (M μ))).map (shift (lin M y))
  rw [lin_add, add_comm (lin M y), pathWord_add]

/-- A coarse oriented link translated by `y`. -/
def cshift (y : Q4) (c : (Q4 × Fin 4) × Bool) : (Q4 × Fin 4) × Bool := ((y + c.1.1, c.1.2), c.2)

lemma expand_cshift (M : Fin 4 → Q4) (y : Q4) (c : (Q4 × Fin 4) × Bool) :
    expand (stairWord M) (cshift y c) = (expand (stairWord M) c).map (shift (lin M y)) := by
  obtain ⟨⟨z, μ⟩, s⟩ := c
  cases s
  · show rev (stairWord M (y + z, μ)) = (rev (stairWord M (z, μ))).map (shift (lin M y))
    rw [stairWord_add, rev_map_shift]
  · exact stairWord_add M y z μ

/-- Translating a coarse word translates its fine word. -/
lemma fineWord_cshift (M : Fin 4 → Q4) (y : Q4) (γ : List ((Q4 × Fin 4) × Bool)) :
    fineWord (stairWord M) (γ.map (cshift y)) = (fineWord (stairWord M) γ).map (shift (lin M y)) := by
  induction γ with
  | nil => rfl
  | cons c γ ih => rw [List.map_cons, fineWord_cons, fineWord_cons, List.map_append, ih, expand_cshift]

/-- The four oriented links of the plaquette at `y` in the directions `μ`, `ν`. -/
def plaquette (y : Q4) (μ ν : Fin 4) : List ((Q4 × Fin 4) × Bool) :=
  [((y, μ), true), ((y + e μ, ν), true), ((y + e ν, μ), false), ((y, ν), false)]

lemma plaquette_eq_map (y : Q4) (μ ν : Fin 4) : plaquette y μ ν = (plaquette 0 μ ν).map (cshift y) := by
  simp [plaquette, cshift]

/-- The staircases of the quaternion half-step by `α`, without the basis. -/
def quatWord (α : Q4) (c : Q4 × Fin 4) : List ((Q4 × Fin 4) × Bool) :=
  pathWord (mul α c.1) (stair (mul α (e c.2)))

lemma stairWord_mul (α : Q4) : stairWord (fun κ => mul α (e κ)) = quatWord α := by
  funext c
  show pathWord (lin (fun κ => mul α (e κ)) c.1) (stair (mul α (e c.2))) = _
  rw [lin_mul]
  rfl

/-- **Translating a plaquette translates its fine word**: what holds for the fine word of a plaquette at the origin
holds at every coarse site. -/
theorem fineWord_plaquette (M : Fin 4 → Q4) (y : Q4) (μ ν : Fin 4) :
    fineWord (stairWord M) (plaquette y μ ν)
      = (fineWord (stairWord M) (plaquette 0 μ ν)).map (shift (lin M y)) := by
  rw [plaquette_eq_map, fineWord_cshift]

set_option maxRecDepth 100000 in
/-- At the origin, for `α₃ = 1 + i + j`, in the four planes that contain the direction `0` or are the plane
`(1, 3)`: the fine word of the plaquette has twelve links, all different. -/
lemma plaquette_α₃_origin : ∀ μ ν : Fin 4, μ ≠ ν →
    (μ = 0 ∨ ν = 0 ∨ (μ = 1 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 1)) →
    (fineWord (quatWord α₃) (plaquette 0 μ ν)).length = 12 ∧
      ((fineWord (quatWord α₃) (plaquette 0 μ ν)).map Prod.fst).Nodup := by
  decide +kernel

/-- **For the half-step by `1 + i + j`, in four of the six planes every coarse plaquette is a fine loop of twelve
links, all different**: the three planes that contain the direction `0`, and the plane `(1, 3)`; at every coarse
site. -/
theorem plaquette_α₃ (y : Q4) (μ ν : Fin 4) (h : μ ≠ ν)
    (hp : μ = 0 ∨ ν = 0 ∨ (μ = 1 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 1)) :
    (fineWord (stairWord fun κ => mul α₃ (e κ)) (plaquette y μ ν)).length = 12 ∧
      ((fineWord (stairWord fun κ => mul α₃ (e κ)) (plaquette y μ ν)).map Prod.fst).Nodup := by
  obtain ⟨h1, h2⟩ := plaquette_α₃_origin μ ν h hp
  rw [← stairWord_mul] at h1 h2
  rw [fineWord_plaquette]
  refine ⟨by rw [List.length_map]; exact h1, ?_⟩
  rw [List.map_map]
  have e1 : (Prod.fst ∘ shift (lin (fun κ => mul α₃ (e κ)) y))
      = (fun l : Q4 × Fin 4 => (l.1 + lin (fun κ => mul α₃ (e κ)) y, l.2)) ∘ Prod.fst := rfl
  rw [e1, ← List.map_map]
  refine h2.map ?_
  intro l l' hl
  simp only [Prod.mk.injEq, add_left_inj] at hl
  exact Prod.ext hl.1 hl.2

set_option maxRecDepth 100000 in
/-- **In the plane `(1, 2)` the staircase loop of `1 + i + j` leaves and returns by the same link**: its fine
word is that link backwards, ten other links, all different, and that link forwards. (The staircases of
`α₃ e₁` and `α₃ e₂` both begin with a step back along the direction `0`.) -/
theorem plaquette_α₃_12 :
    ∃ w : List ((Q4 × Fin 4) × Bool),
      fineWord (quatWord α₃) (plaquette 0 1 2)
          = (((-1, 0, 0, 0), 0), false) :: w ++ [(((-1, 0, 0, 0), 0), true)]
        ∧ w.length = 10 ∧ (w.map Prod.fst).Nodup
        ∧ (((-1, 0, 0, 0), 0) : Q4 × Fin 4) ∉ w.map Prod.fst :=
  ⟨((fineWord (quatWord α₃) (plaquette 0 1 2)).drop 1).take 10, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
/-- **In the plane `(2, 3)` the staircase loop of `1 + i + j` goes along a link and straight back**: its fine
word is ten links, all different, with that link forwards and then backwards in the middle. (The staircases of
`α₃ e₂` and `α₃ e₃` both end with a step forward along the direction `3`.) -/
theorem plaquette_α₃_23 :
    ∃ w₁ w₂ : List ((Q4 × Fin 4) × Bool),
      fineWord (quatWord α₃) (plaquette 0 2 3)
          = w₁ ++ (((-1, 1, 0, 1), 3), true) :: (((-1, 1, 0, 1), 3), false) :: w₂
        ∧ (w₁ ++ w₂).length = 10 ∧ ((w₁ ++ w₂).map Prod.fst).Nodup
        ∧ (((-1, 1, 0, 1), 3) : Q4 × Fin 4) ∉ (w₁ ++ w₂).map Prod.fst :=
  ⟨(fineWord (quatWord α₃) (plaquette 0 2 3)).take 5, (fineWord (quatWord α₃) (plaquette 0 2 3)).drop 7,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end lattice

/-! ### The kinetic step of the finer slice on a coarse word -/

section step

variable {ι κ : Type*} [Fintype ι]

lemma integral_const_law (c : ℝ) : ∫ _X : ι → G.El, c ∂(law G ι) = c := by
  rw [integral_const]
  simp

variable [DecidableEq ι]

/-- The holonomy of a non-empty word is Haar distributed (`WordHolonomy.integral_word`, for a word given as
non-empty). -/
theorem integral_word_ne {ψ : G.El → ℝ} (hψ : Continuous ψ) (γ : List (ι × Bool)) (hne : γ ≠ [])
    (hγ : (γ.map Prod.fst).Nodup) :
    ∫ X, ψ (hol G γ X) ∂(law G ι) = ∫ g, ψ g ∂G.probHaar := by
  obtain ⟨p, γ', rfl⟩ := List.exists_cons_of_ne_nil hne
  exact integral_word G hψ p γ' hγ

/-- **The kinetic step of the finer slice on a coarse word.** For a coarse word `γ` whose fine word uses every
link once and every continuous `φ`: on `φ ∘ hol γ ∘ block` the kinetic step is the one-link step on `φ`, once for
each link of the fine word. -/
theorem prodStep_block_word (β : ℝ) {φ : G.El → ℝ} (hφ : Continuous φ) (paths : κ → List (ι × Bool))
    (γ : List (κ × Bool)) (hγ : ((fineWord paths γ).map Prod.fst).Nodup) (X : ι → G.El) :
    prodStep G β (fun Y => φ (hol G γ (block G paths Y))) X
      = linkZ G β ^ (Fintype.card ι - (fineWord paths γ).length)
          * (linkStep G β)^[(fineWord paths γ).length] φ (hol G γ (block G paths X)) := by
  have e : (fun Y : ι → G.El => φ (hol G γ (block G paths Y)))
      = fun Y => φ (hol G (fineWord paths γ) Y) :=
    funext fun Y => congrArg φ (hol_block G paths γ Y)
  rw [e, hol_block]
  exact prodStep_word G β hφ _ hγ X

/-- **The holonomy of a coarse word on the half-stepped field is Haar distributed**, when its fine word is not
empty and uses every link once. -/
theorem integral_block_word {ψ : G.El → ℝ} (hψ : Continuous ψ) (paths : κ → List (ι × Bool))
    (γ : List (κ × Bool)) (hne : fineWord paths γ ≠ [])
    (hγ : ((fineWord paths γ).map Prod.fst).Nodup) :
    ∫ X, ψ (hol G γ (block G paths X)) ∂(law G ι) = ∫ g, ψ g ∂G.probHaar := by
  have e : (fun X : ι → G.El => ψ (hol G γ (block G paths X)))
      = fun X => ψ (hol G (fineWord paths γ) X) :=
    funext fun X => congrArg ψ (hol_block G paths γ X)
  rw [e]
  exact integral_word_ne G hψ _ hne hγ

/-- **A coarse word of mean zero contracts under the kinetic step of the finer slice by
`((1 − e^{−2β}/linkZ β)²)^{|fine word|}`.** -/
theorem block_word_sq_le {β : ℝ} (hβ : 0 ≤ β) {φ : G.El → ℝ} (hφ : Continuous φ)
    (h0 : ∫ g, φ g ∂G.probHaar = 0) (paths : κ → List (ι × Bool)) (γ : List (κ × Bool))
    (hne : fineWord paths γ ≠ []) (hγ : ((fineWord paths γ).map Prod.fst).Nodup) :
    ∫ X, (prodStep G β (fun Y => φ (hol G γ (block G paths Y))) X / linkZ G β ^ Fintype.card ι) ^ 2
        ∂(law G ι)
      ≤ ((1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2) ^ (fineWord paths γ).length
          * ∫ X, φ (hol G γ (block G paths X)) ^ 2 ∂(law G ι) := by
  have e : (fun Y : ι → G.El => φ (hol G γ (block G paths Y)))
      = fun Y => φ (hol G (fineWord paths γ) Y) :=
    funext fun Y => congrArg φ (hol_block G paths γ Y)
  have e2 : (fun X : ι → G.El => φ (hol G γ (block G paths X)) ^ 2)
      = fun X => φ (hol G (fineWord paths γ) X) ^ 2 :=
    funext fun X => by rw [hol_block]
  rw [e, e2]
  obtain ⟨p, γ', hp⟩ := List.exists_cons_of_ne_nil hne
  rw [hp] at hγ ⊢
  exact word_sq_le G hβ hφ h0 p γ' hγ

/-! ### Averages of words -/

/-- The value at a configuration, as a linear map on the continuous functions. -/
def evalL (X : ι → G.El) : Fn G ι →ₗ[ℝ] ℝ where
  toFun := fun f => f X
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- **The kinetic step of an average is the average of the kinetic steps.** -/
lemma prodStep_avg {S : Type*} [Fintype S] (β c : ℝ) (h : S → (ι → G.El) → ℝ)
    (hh : ∀ s, Continuous (h s)) (X : ι → G.El) :
    prodStep G β (fun Y => (∑ s, h s Y) / c) X = (∑ s, prodStep G β (h s) X) / c := by
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : Fn G ι, Ψ = c⁻¹ • ∑ s, Fn.mk G (h s) (hh s) := ⟨_, rfl⟩
  have hval : ∀ Y, Ψ Y = (∑ s, h s Y) / c := by
    intro Y
    rw [hΨ]
    show c⁻¹ * (∑ s, Fn.mk G (h s) (hh s)) Y = _
    have e : (∑ s, Fn.mk G (h s) (hh s)) Y = ∑ s, h s Y := map_sum (evalL G Y) _ _
    rw [e, div_eq_inv_mul]
  have e1 : (fun Y => (∑ s, h s Y) / c) = ⇑Ψ := funext fun Y => (hval Y).symm
  rw [e1, ← prodOp_apply G β Ψ X, hΨ, map_smul, map_sum]
  show c⁻¹ * (∑ s, prodOp G β (Fn.mk G (h s) (hh s))) X = _
  have e2 : (∑ s, prodOp G β (Fn.mk G (h s) (hh s))) X = ∑ s, prodOp G β (Fn.mk G (h s) (hh s)) X :=
    map_sum (evalL G X) _ _
  rw [e2, div_eq_inv_mul]
  congr 1
  exact Finset.sum_congr rfl fun s _ => prodOp_apply G β _ X

/-- **The square norm of an average of words.** For words `w s` that are not empty and use every link once, and
continuous `g s` on the group: the square norm of the average of the `g s ∘ hol (w s)` is at most the square of the
mean of their means plus the average of their variances. (`c` is the number of words.) -/
theorem avg_words_sq_le {S : Type*} [Fintype S] {c : ℝ} (hc : 0 < c) (hS : (Fintype.card S : ℝ) = c)
    (w : S → List (ι × Bool)) (hne : ∀ s, w s ≠ []) (hw : ∀ s, ((w s).map Prod.fst).Nodup)
    (g : S → G.El → ℝ) (hg : ∀ s, Continuous (g s)) :
    ∫ X, ((∑ s, g s (hol G (w s) X)) / c) ^ 2 ∂(law G ι)
      ≤ ((∑ s, ∫ y, g s y ∂G.probHaar) / c) ^ 2
        + (∑ s, ∫ y, (g s y - ∫ z, g s z ∂G.probHaar) ^ 2 ∂G.probHaar) / c := by
  obtain ⟨b, hb⟩ : ∃ b : S → ℝ, b = fun s => ∫ y, g s y ∂G.probHaar := ⟨_, rfl⟩
  have hbs : ∀ s, ∫ y, g s y ∂G.probHaar = b s := fun s => by rw [hb]
  simp_rw [hbs]
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (∑ s, b s) / c := ⟨_, rfl⟩
  rw [← hm]
  -- the deviations from the means
  have hrc : ∀ s, Continuous fun y => g s y - b s := fun s => (hg s).sub continuous_const
  have hr0 : ∀ s, ∫ y, (g s y - b s) ∂G.probHaar = 0 := fun s => by
    rw [integral_sub (integrable_of_continuous G (hg s)) (integrable_const _), integral_const_prob, hbs]
    ring
  obtain ⟨R, hR⟩ : ∃ R : (ι → G.El) → ℝ,
      R = fun X => (∑ s, (g s (hol G (w s) X) - b s)) / c := ⟨_, rfl⟩
  have hRc : Continuous R := by
    rw [hR]
    exact (continuous_finsetSum _ fun s _ =>
      ((hg s).comp (continuous_hol G (w s))).sub continuous_const).div_const _
  have hpt : ∀ X, (∑ s, g s (hol G (w s) X)) / c = m + R X := by
    intro X
    rw [hR, hm]
    show (∑ s, g s (hol G (w s) X)) / c = (∑ s, b s) / c + (∑ s, (g s (hol G (w s) X) - b s)) / c
    rw [Finset.sum_sub_distrib]
    ring
  -- the mean of the deviation vanishes
  have hRint : ∫ X, R X ∂(law G ι) = 0 := by
    have hi : ∀ s ∈ (Finset.univ : Finset S),
        Integrable (fun X => g s (hol G (w s) X) - b s) (law G ι) :=
      fun s _ => integrable_compact (law G ι) ((hrc s).comp (continuous_hol G (w s)))
    have hz : ∀ s ∈ (Finset.univ : Finset S), ∫ X, (g s (hol G (w s) X) - b s) ∂(law G ι) = 0 :=
      fun s _ => (integral_word_ne G (hrc s) (w s) (hne s) (hw s)).trans (hr0 s)
    rw [hR]
    show ∫ X, (∑ s, (g s (hol G (w s) X) - b s)) / c ∂(law G ι) = 0
    rw [integral_div, integral_finsetSum _ hi, Finset.sum_eq_zero hz, zero_div]
  -- the square of the deviation: convexity over the words
  have hRsq : ∫ X, R X ^ 2 ∂(law G ι) ≤ (∑ s, ∫ y, (g s y - b s) ^ 2 ∂G.probHaar) / c := by
    have hptR : ∀ X, R X ^ 2 ≤ (∑ s, (g s (hol G (w s) X) - b s) ^ 2) / c := by
      intro X
      have hcs : (∑ s, (g s (hol G (w s) X) - b s)) ^ 2
          ≤ c * ∑ s, (g s (hol G (w s) X) - b s) ^ 2 := by
        have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset S))
          (f := fun s => g s (hol G (w s) X) - b s)
        rw [Finset.card_univ, hS] at h
        exact h
      have e : (∑ s, (g s (hol G (w s) X) - b s) ^ 2) / c
          = c * (∑ s, (g s (hol G (w s) X) - b s) ^ 2) / c ^ 2 := by
        field_simp
      rw [hR]
      show ((∑ s, (g s (hol G (w s) X) - b s)) / c) ^ 2 ≤ _
      rw [div_pow, e]
      exact div_le_div_of_nonneg_right hcs (pow_pos hc 2).le
    have hi2 : ∀ s ∈ (Finset.univ : Finset S),
        Integrable (fun X => (g s (hol G (w s) X) - b s) ^ 2) (law G ι) :=
      fun s _ => integrable_compact (law G ι) (((hrc s).comp (continuous_hol G (w s))).pow 2)
    calc ∫ X, R X ^ 2 ∂(law G ι)
        ≤ ∫ X, (∑ s, (g s (hol G (w s) X) - b s) ^ 2) / c ∂(law G ι) :=
          integral_mono (integrable_compact _ (hRc.pow 2))
            (integrable_compact _ ((continuous_finsetSum _ fun s _ =>
              ((hrc s).comp (continuous_hol G (w s))).pow 2).div_const _)) hptR
      _ = (∑ s, ∫ X, (g s (hol G (w s) X) - b s) ^ 2 ∂(law G ι)) / c := by
          rw [integral_div, integral_finsetSum _ hi2]
      _ = (∑ s, ∫ y, (g s y - b s) ^ 2 ∂G.probHaar) / c := by
          congr 1
          refine Finset.sum_congr rfl fun s _ => ?_
          exact integral_word_ne G (ψ := fun y => (g s y - b s) ^ 2) ((hrc s).pow 2) (w s) (hne s) (hw s)
  -- the square of the average
  have hi1 : Integrable (fun X => R X ^ 2) (law G ι) := integrable_compact _ (hRc.pow 2)
  have hi3 : Integrable (fun X => 2 * m * R X) (law G ι) := (integrable_compact _ hRc).const_mul _
  have e : ∫ X, ((∑ s, g s (hol G (w s) X)) / c) ^ 2 ∂(law G ι) = m ^ 2 + ∫ X, R X ^ 2 ∂(law G ι) := by
    have e1 : (fun X => ((∑ s, g s (hol G (w s) X)) / c) ^ 2)
        = (fun X => R X ^ 2) + (fun X => 2 * m * R X) + fun _ => m ^ 2 := by
      funext X
      simp only [Pi.add_apply]
      rw [hpt X]
      ring
    rw [e1, integral_add' (hi1.add hi3) (integrable_const _), integral_add' hi1 hi3, integral_const_mul,
      hRint, integral_const_law]
    ring
  rw [e]
  linarith [hRsq]

end step

/-! ### Over the lattice classes -/

section family

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : HalfStepFamily ι)

/-- **Links over the lattice classes, with half-steps by paths.** For every class `i` a set `L i` of links (the
links of a lattice of that class). The half-step `s` of a lattice of class `i` lands on a lattice of class
`target i s`, counted by the table of `F`, and reads every link `c` there as a path `path i s c` of links of
`L i`. -/
structure WordFamily (L : ι → Type*) where
  target : ι → Fin (F.q + 1) → ι
  /-- The half-steps are counted by the family's table. -/
  count_eq : ∀ i j, (Finset.univ.filter fun s => target i s = j).card = F.count i j
  path : ∀ i s, L (target i s) → List (L i × Bool)

namespace WordFamily

variable {F} {L : ι → Type*} (W : WordFamily F L)

/-- A sum over the half-steps of a function of the class they land on, by the table. -/
lemma sum_target (i : ι) (g : ι → ℝ) : ∑ s, g (W.target i s) = ∑ j, (F.count i j : ℝ) * g j := by
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := W.target i) (f := fun s => g (W.target i s))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : ∀ s ∈ Finset.univ.filter (fun s => W.target i s = j), g (W.target i s) = g j :=
    fun s hs => by rw [(Finset.mem_filter.mp hs).2]
  rw [Finset.sum_congr rfl h, Finset.sum_const, W.count_eq i j, nsmul_eq_mul]

/-- The average over the half-steps of an observable of the class is a step of the walk of the family. -/
lemma avg_target (i : ι) (g : ι → ℝ) : (∑ s, g (W.target i s)) / ((F.q : ℝ) + 1) = F.walk.step g i := by
  rw [W.sum_target, F.walk_step]

/-- The fine word, on a lattice of class `i`, of the word of the class the half-step `s` lands on. -/
def fine (γ : ∀ j, List (L j × Bool)) (i : ι) (s : Fin (F.q + 1)) : List (L i × Bool) :=
  fineWord (W.path i s) (γ (W.target i s))

/-- **The half-step on observables of the fields**: the average, over the `q + 1` half-steps, of the observable of
the coarser field read on the half-stepped field. -/
def step (Φ : ∀ j, (L j → G.El) → ℝ) (i : ι) (X : L i → G.El) : ℝ :=
  (∑ s, Φ (W.target i s) (block G (W.path i s) X)) / ((F.q : ℝ) + 1)

variable [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]

/-- **The half-step followed by the kinetic step** of the links of the class, normalised by its mass. -/
def fieldStep (β : ℝ) (Φ : ∀ j, (L j → G.El) → ℝ) (i : ι) (X : L i → G.El) : ℝ :=
  prodStep G β (W.step G Φ i) X / linkZ G β ^ Fintype.card (L i)

/-- **The step of a family of words.** For words `γ j` on the classes whose fine words use every link once, and
continuous `f j` on the group: the half-step followed by the kinetic step takes the words `f j ∘ hol (γ j)` to the
average over the half-steps of `(K^{n} f_{target} / linkZ^{n}) ∘ hol (fine word)`, `n` the length of the fine
word. -/
theorem fieldStep_word {β : ℝ} (hβ : 0 ≤ β) {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j))
    (γ : ∀ j, List (L j × Bool)) (hγ : ∀ i s, ((W.fine γ i s).map Prod.fst).Nodup) (i : ι)
    (X : L i → G.El) :
    W.fieldStep G β (fun j Y => f j (hol G (γ j) Y)) i X
      = (∑ s, nstepK G β (W.fine γ i s).length (f (W.target i s)) (hol G (W.fine γ i s) X))
          / ((F.q : ℝ) + 1) := by
  have hZ := linkZ_pos G hβ
  have hstep : W.step G (fun j Y => f j (hol G (γ j) Y)) i
      = fun Y => (∑ s, f (W.target i s) (hol G (W.fine γ i s) Y)) / ((F.q : ℝ) + 1) := by
    funext Y
    show (∑ s, f (W.target i s) (hol G (γ (W.target i s)) (block G (W.path i s) Y))) / ((F.q : ℝ) + 1)
      = _
    congr 1
    exact Finset.sum_congr rfl fun s _ =>
      congrArg (f (W.target i s)) (hol_block G (W.path i s) (γ (W.target i s)) Y)
  have hsum : prodStep G β (fun Y => (∑ s, f (W.target i s) (hol G (W.fine γ i s) Y)) / ((F.q : ℝ) + 1)) X
      = (∑ s, prodStep G β (fun Y => f (W.target i s) (hol G (W.fine γ i s) Y)) X) / ((F.q : ℝ) + 1) :=
    prodStep_avg G β ((F.q : ℝ) + 1) (fun s Y => f (W.target i s) (hol G (W.fine γ i s) Y))
      (fun s => (hf _).comp (continuous_hol G _)) X
  have hterm : ∀ s, prodStep G β (fun Y => f (W.target i s) (hol G (W.fine γ i s) Y)) X
        / linkZ G β ^ Fintype.card (L i)
      = nstepK G β (W.fine γ i s).length (f (W.target i s)) (hol G (W.fine γ i s) X) := by
    intro s
    have hlen : (W.fine γ i s).length ≤ Fintype.card (L i) := by
      have h := List.Nodup.length_le_card (hγ i s)
      rwa [List.length_map] at h
    have e : linkZ G β ^ Fintype.card (L i)
        = linkZ G β ^ (Fintype.card (L i) - (W.fine γ i s).length) * linkZ G β ^ (W.fine γ i s).length := by
      rw [← pow_add, Nat.sub_add_cancel hlen]
    have h1 : linkZ G β ^ (Fintype.card (L i) - (W.fine γ i s).length) ≠ 0 := (pow_pos hZ _).ne'
    have h2 : linkZ G β ^ (W.fine γ i s).length ≠ 0 := (pow_pos hZ _).ne'
    rw [prodStep_word G β (hf _) _ (hγ i s) X, e]
    unfold nstepK
    field_simp
  show prodStep G β (W.step G (fun j Y => f j (hol G (γ j) Y)) i) X / linkZ G β ^ Fintype.card (L i) = _
  rw [hstep, hsum, div_right_comm, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun s _ => hterm s

/-- **The class means of the step of a family of words are one step of the walk of the family** on the class
means. -/
theorem integral_fieldStep_word {β : ℝ} (hβ : 0 ≤ β) {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j))
    (γ : ∀ j, List (L j × Bool)) (hγ : ∀ i s, ((W.fine γ i s).map Prod.fst).Nodup)
    (hne : ∀ i s, W.fine γ i s ≠ []) (i : ι) :
    ∫ X, W.fieldStep G β (fun j Y => f j (hol G (γ j) Y)) i X ∂(law G (L i))
      = F.walk.step (classMean G f) i := by
  have hc : ∀ s, Continuous fun X : L i → G.El =>
      nstepK G β (W.fine γ i s).length (f (W.target i s)) (hol G (W.fine γ i s) X) :=
    fun s => (continuous_nstepK G β (hf _) _).comp (continuous_hol G _)
  have hi : ∀ s ∈ (Finset.univ : Finset (Fin (F.q + 1))), Integrable (fun X : L i → G.El =>
      nstepK G β (W.fine γ i s).length (f (W.target i s)) (hol G (W.fine γ i s) X)) (law G (L i)) :=
    fun s _ => integrable_compact (law G (L i)) (hc s)
  have hs : ∀ s ∈ (Finset.univ : Finset (Fin (F.q + 1))),
      ∫ X, nstepK G β (W.fine γ i s).length (f (W.target i s)) (hol G (W.fine γ i s) X) ∂(law G (L i))
        = classMean G f (W.target i s) := fun s _ =>
    (integral_word_ne G (continuous_nstepK G β (hf _) _) (W.fine γ i s) (hne i s) (hγ i s)).trans
      (integral_nstepK G hβ (hf _) _)
  have e : (fun X => W.fieldStep G β (fun j Y => f j (hol G (γ j) Y)) i X)
      = fun X => (∑ s, nstepK G β (W.fine γ i s).length (f (W.target i s)) (hol G (W.fine γ i s) X))
          / ((F.q : ℝ) + 1) :=
    funext fun X => W.fieldStep_word G hβ hf γ hγ i X
  rw [e, integral_div, integral_finsetSum _ hi, Finset.sum_congr rfl hs]
  exact W.avg_target i (classMean G f)

/-- **The step of a family of words contracts both parts.** With the bound of Ramanujan and Deligne, for words
whose fine words are not empty and use every link once, and continuous `f` whose mean over the classes and the
holonomy vanishes: the part between the classes contracts by `4q/(q+1)²` and the part within the classes by
`((1 − e^{−2β}/linkZ β)²)^n`, for `n` a lower bound of the lengths of the fine words. -/
theorem fieldStep_word_sq_le {β : ℝ} (hβ : 0 ≤ β) (hR : F.Ramanujan) {f : ι → G.El → ℝ}
    (hf : ∀ j, Continuous (f j)) (γ : ∀ j, List (L j × Bool))
    (hγ : ∀ i s, ((W.fine γ i s).map Prod.fst).Nodup) (hne : ∀ i s, W.fine γ i s ≠ [])
    {n : ℕ} (hn : ∀ i s, n ≤ (W.fine γ i s).length)
    (h0 : ∑ j, F.mass j * classMean G f j = 0) :
    ∑ i, F.mass i * ∫ X, W.fieldStep G β (fun j Y => f j (hol G (γ j) Y)) i X ^ 2 ∂(law G (L i))
      ≤ F.kappa * between G F f
        + ((1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2) ^ n * within G F f := by
  obtain ⟨hℓ0, hℓ1⟩ := ell_mem G hβ
  have hq : (0 : ℝ) < (F.q : ℝ) + 1 := by positivity
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2 := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; exact sq_nonneg _
  have hr1 : r ≤ 1 := by rw [hr]; exact pow_le_one₀ hℓ0 hℓ1.le
  rw [← hr]
  obtain ⟨N, hN⟩ : ∃ N : ι → ℝ, N = fun j => ∫ g, (f j g - classMean G f j) ^ 2 ∂G.probHaar := ⟨_, rfl⟩
  -- one class
  have hcls : ∀ i, ∫ X, W.fieldStep G β (fun j Y => f j (hol G (γ j) Y)) i X ^ 2 ∂(law G (L i))
      ≤ F.walk.step (classMean G f) i ^ 2 + r ^ n * F.walk.step N i := by
    intro i
    have h := avg_words_sq_le G (S := Fin (F.q + 1)) hq (by simp)
      (fun s : Fin (F.q + 1) => W.fine γ i s) (hne i) (hγ i)
      (fun s : Fin (F.q + 1) => nstepK G β (W.fine γ i s).length (f (W.target i s)))
      (fun s => continuous_nstepK G β (hf _) _)
    beta_reduce at h
    have e1 : (∑ s, ∫ y, nstepK G β (W.fine γ i s).length (f (W.target i s)) y ∂G.probHaar)
          / ((F.q : ℝ) + 1)
        = F.walk.step (classMean G f) i := by
      rw [← W.avg_target i (classMean G f)]
      congr 1
      exact Finset.sum_congr rfl fun s _ => integral_nstepK G hβ (hf _) _
    have e2 : (∑ s, ∫ y, (nstepK G β (W.fine γ i s).length (f (W.target i s)) y
            - ∫ z, nstepK G β (W.fine γ i s).length (f (W.target i s)) z ∂G.probHaar) ^ 2 ∂G.probHaar)
          / ((F.q : ℝ) + 1)
        ≤ r ^ n * F.walk.step N i := by
      rw [← W.avg_target i N, ← mul_div_assoc, Finset.mul_sum]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ => ?_) hq.le
      have h1 := nstepK_dev_sq_le G hβ (hf (W.target i s)) (W.fine γ i s).length
      rw [← hr] at h1
      refine h1.trans ?_
      rw [hN]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr0 hr1 (hn i s))
        (integral_nonneg fun _ => sq_nonneg _)
    have hint : ∫ X, W.fieldStep G β (fun j Y => f j (hol G (γ j) Y)) i X ^ 2 ∂(law G (L i))
        = ∫ X, ((∑ s, nstepK G β (W.fine γ i s).length (f (W.target i s)) (hol G (W.fine γ i s) X))
            / ((F.q : ℝ) + 1)) ^ 2 ∂(law G (L i)) :=
      integral_congr_ae (Filter.Eventually.of_forall fun X => by
        show W.fieldStep G β (fun j Y => f j (hol G (γ j) Y)) i X ^ 2 = _
        rw [W.fieldStep_word G hβ hf γ hγ i X])
    rw [e1] at h
    rw [hint]
    linarith [h, e2]
  -- the sum over the classes
  have hsum : ∑ i, F.mass i * ∫ X, W.fieldStep G β (fun j Y => f j (hol G (γ j) Y)) i X ^ 2 ∂(law G (L i))
      ≤ ∑ i, F.mass i * F.walk.step (classMean G f) i ^ 2 + r ^ n * ∑ i, F.mass i * F.walk.step N i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (mul_le_mul_of_nonneg_left (hcls i) (F.mass_pos i).le).trans (le_of_eq ?_)
    ring
  -- between: the bound of Ramanujan and Deligne
  have hbet : ∑ i, F.mass i * F.walk.step (classMean G f) i ^ 2 ≤ F.kappa * between G F f := by
    have hc := F.contracts hR (classMean G f) h0
    have a1 : F.walk.ip (F.walk.step (classMean G f)) (F.walk.step (classMean G f))
        = ∑ i, F.mass i * F.walk.step (classMean G f) i ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [sq]; rfl
    have a2 : F.walk.ip (classMean G f) (classMean G f) = between G F f :=
      Finset.sum_congr rfl fun i _ => by rw [sq]; rfl
    rw [a1, a2] at hc
    exact hc
  -- within: the weights are stationary
  have hwit : ∑ i, F.mass i * F.walk.step N i = within G F f := by
    have h : ∑ i, F.mass i * F.walk.step N i = ∑ i, F.mass i * N i := F.walk.wsum_step N
    rw [h, hN]
    rfl
  rw [hwit] at hsum
  exact hsum.trans (add_le_add hbet le_rfl)

/-- **One rate for the step of a family of words.** With the bound, for `f` of mean zero the square norm of the
step is at most `max (4q/(q+1)²) (1 − e^{−2β}/linkZ β)²` times the square norm of `f`. -/
theorem fieldStep_word_contracts {β : ℝ} (hβ : 0 ≤ β) (hR : F.Ramanujan) {f : ι → G.El → ℝ}
    (hf : ∀ j, Continuous (f j)) (γ : ∀ j, List (L j × Bool))
    (hγ : ∀ i s, ((W.fine γ i s).map Prod.fst).Nodup) (hne : ∀ i s, W.fine γ i s ≠ [])
    (h0 : ∑ j, F.mass j * classMean G f j = 0) :
    ∑ i, F.mass i * ∫ X, W.fieldStep G β (fun j Y => f j (hol G (γ j) Y)) i X ^ 2 ∂(law G (L i))
      ≤ max F.kappa ((1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2) * sqNorm G F f := by
  have h := W.fieldStep_word_sq_le G hβ hR hf γ hγ hne (n := 1)
    (fun i s => Nat.succ_le_of_lt (List.length_pos_of_ne_nil (hne i s))) h0
  rw [pow_one] at h
  rw [sqNorm_eq G F hf, mul_add]
  exact h.trans (add_le_add
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (between_nonneg G F f))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (within_nonneg G F f)))

end WordFamily

omit [DecidableEq ι] in
/-- **The square norm of a family of functions of the holonomy is the square norm of the words** as observables
of the fields, for words that are not empty and use every link once. -/
theorem sqNorm_word {L : ι → Type*} [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] {f : ι → G.El → ℝ}
    (hf : ∀ j, Continuous (f j)) (γ : ∀ j, List (L j × Bool)) (hne : ∀ j, γ j ≠ [])
    (hγ : ∀ j, ((γ j).map Prod.fst).Nodup) :
    ∑ j, F.mass j * ∫ X, f j (hol G (γ j) X) ^ 2 ∂(law G (L j)) = sqNorm G F f := by
  unfold sqNorm
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact integral_word_ne G (ψ := fun g => f j g ^ 2) ((hf j).pow 2) (γ j) (hne j) (hγ j)

/-! ### One link on every class: the half-step with a holonomy -/

/-- **One link on every class**: each half-step reads the link of the class it lands on as the link of the class
it leaves. -/
def oneLink (target : ι → Fin (F.q + 1) → ι)
    (count_eq : ∀ i j, (Finset.univ.filter fun s => target i s = j).card = F.count i j) :
    WordFamily F (fun _ : ι => Unit) where
  target := target
  count_eq := count_eq
  path := fun _ _ _ => [((), true)]

/-- **With one link on every class, the step of the words is the half-step with a holonomy** of
`YMGap/ClassHolonomy.lean`. -/
theorem oneLink_fieldStep (target : ι → Fin (F.q + 1) → ι)
    (count_eq : ∀ i j, (Finset.univ.filter fun s => target i s = j).card = F.count i j)
    {β : ℝ} (hβ : 0 ≤ β) {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j)) (i : ι) (X : Unit → G.El) :
    (oneLink F target count_eq).fieldStep G β (fun j Y => f j (hol G [((), true)] Y)) i X
      = holonomyStep G F β f i (X ()) := by
  have hstep : holonomyStep G F β f i (X ())
      = F.walk.step (fun j => linkStep G β (f j) (X ()) / linkZ G β) i :=
    holonomyStep_eq_sum G F β hf i (X ())
  rw [hstep, ← (oneLink F target count_eq).avg_target i (fun j => linkStep G β (f j) (X ()) / linkZ G β),
    (oneLink F target count_eq).fieldStep_word G hβ hf (fun _ => [((), true)])
      (fun i s => by show (List.map Prod.fst [(((), true) : Unit × Bool)]).Nodup; simp) i X]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  show nstepK G β 1 (f (target i s)) (hol G [((), true)] X) = linkStep G β (f (target i s)) (X ()) / linkZ G β
  rw [hol_singleton]
  unfold nstepK
  rw [Function.iterate_one, pow_one]
  rfl

/-! ### Level 167 -/

/-- **At level 167, norm 2: the step of a family of words over the fifteen classes contracts** by
`max (8/9) (1 − e^{−2β}/linkZ β)²`. No hypothesis on the bound. -/
theorem level167_two_word {L : Fin 15 → Type*} [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
    (W : WordFamily level167_two L) {β : ℝ} (hβ : 0 ≤ β) {f : Fin 15 → G.El → ℝ}
    (hf : ∀ j, Continuous (f j)) (γ : ∀ j, List (L j × Bool))
    (hγ : ∀ i s, ((W.fine γ i s).map Prod.fst).Nodup) (hne : ∀ i s, W.fine γ i s ≠ [])
    (h0 : ∑ j, level167_two.mass j * classMean G f j = 0) :
    ∑ i, level167_two.mass i
        * ∫ X, W.fieldStep G β (fun j Y => f j (hol G (γ j) Y)) i X ^ 2 ∂(law G (L i))
      ≤ max (8 / 9) ((1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2) * sqNorm G level167_two f := by
  have h := W.fieldStep_word_contracts G hβ level167_two_ramanujan hf γ hγ hne h0
  have e : level167_two.kappa = 8 / 9 := by
    unfold HalfStepFamily.kappa
    simp [level167_two]
    norm_num
  rwa [e] at h

/-- **At level 167, norm 3**: the same with `3/4`. No hypothesis on the bound. -/
theorem level167_three_word {L : Fin 15 → Type*} [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
    (W : WordFamily level167_three L) {β : ℝ} (hβ : 0 ≤ β) {f : Fin 15 → G.El → ℝ}
    (hf : ∀ j, Continuous (f j)) (γ : ∀ j, List (L j × Bool))
    (hγ : ∀ i s, ((W.fine γ i s).map Prod.fst).Nodup) (hne : ∀ i s, W.fine γ i s ≠ [])
    (h0 : ∑ j, level167_three.mass j * classMean G f j = 0) :
    ∑ i, level167_three.mass i
        * ∫ X, W.fieldStep G β (fun j Y => f j (hol G (γ j) Y)) i X ^ 2 ∂(law G (L i))
      ≤ max (3 / 4) ((1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2) * sqNorm G level167_three f := by
  have h := W.fieldStep_word_contracts G hβ level167_three_ramanujan hf γ hγ hne h0
  have e : level167_three.kappa = 3 / 4 := by
    unfold HalfStepFamily.kappa
    simp [level167_three]
    norm_num
  rwa [e] at h

end family

end YangMills.WordHalfStep
