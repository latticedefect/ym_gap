import YMGap.Z2FluxFano
import YM.Labels.Action

/-!
# Their letters carry bits: the reflection word of a plaquette letter, for every gauge group (2026-11-19)

## Where this comes from

Tom, 2026-11-19: "the code is letter the calender is time, and the words is that ordering"; "CAN YOU try and make
that connections"; to the choice "letters = bits, general group": "prove it"; "so its the strong force that glues the
plaquets together"; "isn't this already done?".

What was done: `TwistFano` sends a coordinate plane `{μ, ν}` to its two axes in `𝔽₂⁴` (`axesVec`), the six planes and
the four axes are the seven nonzero even vectors, the Fano plane (`line_iff_sum`); `Z2FluxFano` reads the same vector
off a face type (`faceVec`). What was not done: that **their letters** carry these vectors. Their letters are
polynomials (`YM.Labels.Pol`) in the coordinates of the radial Taylor jets of the gauge potential (`Taylor G j`).
This file proves that the jets of order zero are the plaquette components of the field strength, coloured in the Lie
algebra, and that their reflections act on each one by its plane's vector.

## What is here

* `refl s`: the reflection of the axes `s ∈ 𝔽₂⁴`, `diag(±1)` in their `Ortho`.
* **`plaquette_letter`**: for every gauge group `G`, every jet `A` of order zero and every plane `{μ, ν}`, the
  plaquette component `F_{μν} = A_μ(e_ν)` of the reflected jet is `(−1)^{s·(e_μ + e_ν)} F_{μν}`: the reflections act
  on it by the character of `axesVec μ ν`. With `faceVec` (**`plaquette_letter_face`**) the plaquette letter of type `q`
  carries the word `faceVec q`, a point of the Fano plane.
* **`order_zero_is_plaquettes`**: a jet of order zero is its six plaquette components (`A_μ(e_ν)` for `μ < ν`,
  values in the Lie algebra `G.Color`): linear, `A_μ(e_μ) = 0` and `A_μ(e_ν) = −A_ν(e_μ)` (`radial_antisymm`), so
  `Taylor G 0 → (PlaqAxes → G.Color)` is injective. The letters of order zero are the plaquettes, each a full colour
  multiplet.
* **`colour_glues`**: a gauge rotation (`Taylor.paint`, the adjoint action on the colour) commutes with every
  reflection: colour acts inside each word and never changes it. The colour indices are what a gauge-invariant letter
  contracts; the bits are the planes'.
* **`word_mul`**: their reflections act on letters by algebra maps (`rotated`), so a product of letters with words
  `w`, `w′` has the word `w + w′`: the word of a product of plaquette letters is the sum of the plaquettes' vectors,
  in the even code. **`triple_invariant_iff`**: three plaquette letters multiply to a word fixed by every reflection
  exactly when their planes add to zero (a triangle, a line of the Fano plane); two planes add to all four axes `ℓ`
  exactly when they are complementary (`Z2FluxFano.add_eq_ell_iff`), the word of `F_{01}F_{23}`, the pseudoscalar.

## What it does not do

The coordinates of their letters are in a chosen basis (`Module.finBasis`), so a basis letter need not be a
reflection eigenvector; the statements are about the plaquette components and about eigenvectors. The jets of higher
order carry words too (a monomial `x^α` in `A_μ` has `e_μ + α mod 2`), not written here. Nothing here is on the route
to the sorry.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.LetterBits

open YM YM.Labels YM.Lattice YangMills.Z2Poisson
open YangMills.TwistFano (V4 axesVec ell)

/-- The sign of a bit, as a real number. -/
lemma sgn_sq (b : ZMod 2) : sgn b * sgn b = 1 := by
  rcases zmod2_cases b with rfl | rfl <;> norm_num [sgn]

lemma star_sgn (b : ZMod 2) : star (sgn b) = sgn b := rfl

/-- **The reflection of the axes `s`**: `diag((−1)^{s_μ})`. -/
def refl (s : V4) : Ortho :=
  ⟨Matrix.diagonal fun μ => sgn (s μ), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    simp only [Pi.star_apply, star_sgn, sgn_sq]
    exact Matrix.diagonal_one⟩

lemma refl_inv (s : V4) : (refl s)⁻¹ = refl s := by
  apply Subtype.ext
  show star (Matrix.diagonal fun μ => sgn (s μ)) = Matrix.diagonal fun μ => sgn (s μ)
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  congr 1

/-- The unit vector of the axis `ν` in their `E4`. -/
def ev (ν : Axis) : E4 := EuclideanSpace.single ν 1

lemma move_refl_ev (s : V4) (ν : Axis) : Ortho.move (refl s) (ev ν) = sgn (s ν) • ev ν := by
  ext k
  rw [Ortho.move, M4.at_coord]
  simp only [refl, Matrix.diagonal_apply, ev, PiLp.single_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · by_cases h : k = ν
    · subst h; simp
    · simp [h]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- `sgn(s_μ) sgn(s_ν)` is the character of the plane's vector. -/
lemma sgn_axesVec (s : V4) (μ ν : Axis) : sgn (s μ) * sgn (s ν) = sgn (axesVec μ ν ⬝ᵥ s) := by
  have : axesVec μ ν ⬝ᵥ s = s μ + s ν := by
    simp only [axesVec, dotProduct, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [this, sgn_add]

/-- **The plaquette letter carries its plane's word.** For every gauge group, every jet of order zero, every plane
`{μ, ν}` and every reflection `s`, `F_{μν}(turn (refl s) A) = (−1)^{s·(e_μ + e_ν)} F_{μν}(A)`. -/
theorem plaquette_letter {G : Gauge} (A : Taylor G 0) (s : V4) (μ ν : Axis) :
    Taylor.value (Taylor.turn (refl s) A) μ (ev ν) = sgn (axesVec μ ν ⬝ᵥ s) • Taylor.value A μ (ev ν) := by
  rw [Taylor.turn_value, refl_inv, move_refl_ev]
  rw [Finset.sum_eq_single μ]
  · rw [Taylor.value_hom, pow_one, smul_smul, ← sgn_axesVec]
    simp [refl, Matrix.diagonal_apply]
  · intro k _ hk
    simp [refl, Matrix.diagonal_apply, Ne.symm hk]
  · simp

/-- The same, for a face type of `Z2Torus`: the plaquette letter of type `q` carries `faceVec q`. -/
theorem plaquette_letter_face {G : Gauge} (A : Taylor G 0) (s : V4) (q : PlaqAxes) :
    Taylor.value (Taylor.turn (refl s) A) q.val.1 (ev q.val.2)
      = sgn (Z2FluxFano.faceVec q ⬝ᵥ s) • Taylor.value A q.val.1 (ev q.val.2) :=
  plaquette_letter A s _ _

/-! ## The letters of order zero are the plaquettes -/

lemma value_add {G : Gauge} (A : Taylor G 0) (μ : Axis) (x y : E4) :
    Taylor.value A μ (x + y) = Taylor.value A μ x + Taylor.value A μ y := by
  unfold Taylor.value Tensor.diagonal
  have h := ContinuousMultilinearMap.map_update_add (A.val μ) (fun _ => x) 0 x y
  have ex : Function.update (fun _ : Fin (0 + 1) => x) 0 (x + y) = fun _ => x + y := by
    funext i; fin_cases i; simp
  have ey : Function.update (fun _ : Fin (0 + 1) => x) 0 y = fun _ => y := by
    funext i; fin_cases i; simp
  have exx : Function.update (fun _ : Fin (0 + 1) => x) 0 x = fun _ => x := by
    funext i; fin_cases i; simp
  rw [ex, ey, exx] at h
  exact h

lemma value_smul' {G : Gauge} (A : Taylor G 0) (μ : Axis) (t : ℝ) (x : E4) :
    Taylor.value A μ (t • x) = t • Taylor.value A μ x := by
  rw [Taylor.value_hom, pow_one]

/-- **The radial gauge makes the jet of order zero antisymmetric.** -/
theorem radial_antisymm {G : Gauge} (A : Taylor G 0) (μ ν : Axis) :
    Taylor.value A μ (ev ν) = -Taylor.value A ν (ev μ) := by
  have hz : ∀ z : E4, ∑ i, z i • Taylor.value A i z = 0 := fun z => Taylor.radial_value A z
  have hdiag : ∀ μ, Taylor.value A μ (ev μ) = 0 := by
    intro μ
    have h := hz (ev μ)
    rw [Finset.sum_eq_single μ] at h
    · simpa [ev] using h
    · intro b _ hb; simp [ev, PiLp.single_apply, hb]
    · simp
  by_cases hμν : μ = ν
  · subst hμν; rw [hdiag, neg_zero]
  have h := hz (ev μ + ev ν)
  simp only [value_add] at h
  have hsplit : ∀ i, (ev μ + ev ν) i = (if i = μ then 1 else 0) + (if i = ν then 1 else 0) := by
    intro i; simp [ev, PiLp.single_apply]
  simp only [hsplit, add_smul, ite_smul, one_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  rw [hdiag μ, hdiag ν] at h
  have : Taylor.value A μ (ev ν) + Taylor.value A ν (ev μ) = 0 := by
    have := h; simpa [add_comm, add_left_comm, add_assoc] using this
  exact eq_neg_of_add_eq_zero_left this

/-- **A jet of order zero is its six plaquette components.** -/
theorem order_zero_is_plaquettes {G : Gauge} (A B : Taylor G 0)
    (h : ∀ q : PlaqAxes, Taylor.value A q.val.1 (ev q.val.2) = Taylor.value B q.val.1 (ev q.val.2)) : A = B := by
  have hall : ∀ μ ν, Taylor.value A μ (ev ν) = Taylor.value B μ (ev ν) := by
    intro μ ν
    rcases lt_trichotomy μ ν with hlt | heq | hgt
    · exact h ⟨(μ, ν), hlt⟩
    · subst heq
      rw [radial_antisymm A μ μ, radial_antisymm B μ μ] at *
      have h1 := radial_antisymm A μ μ
      have h2 := radial_antisymm B μ μ
      have hA : Taylor.value A μ (ev μ) = 0 := by
        have := h1; rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ] at this
        exact (smul_eq_zero.mp this).resolve_left (by norm_num)
      have hB : Taylor.value B μ (ev μ) = 0 := by
        have := h2; rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ] at this
        exact (smul_eq_zero.mp this).resolve_left (by norm_num)
      rw [hA, hB]
    · rw [radial_antisymm A μ ν, radial_antisymm B μ ν, h ⟨(ν, μ), hgt⟩]
  apply Taylor.value_ext
  funext μ x
  have hx : x = ∑ ν, x ν • ev ν := by
    ext k; simp [ev, PiLp.single_apply, Pi.single_apply]
  have hlin : ∀ (C : Taylor G 0) (s : Finset Axis), Taylor.value C μ (∑ ν ∈ s, x ν • ev ν)
      = ∑ ν ∈ s, x ν • Taylor.value C μ (ev ν) := by
    intro C s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have := value_smul' C μ 0 0
      simpa using this
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, value_add, value_smul', ih]
  rw [hx, hlin A, hlin B]
  exact Finset.sum_congr rfl fun ν _ => by rw [hall]

/-! ## Colour glues, the bits are the planes' -/

/-- **Colour commutes with every reflection**: a gauge rotation acts inside each word. -/
theorem colour_glues {G : Gauge} {j : ℕ} (u : G.El) (g : Ortho) (A : Taylor G j) :
    Taylor.paint u (Taylor.turn g A) = Taylor.turn g (Taylor.paint u A) := by
  apply Taylor.value_ext
  funext i x
  rw [Taylor.paint_value, Taylor.turn_value, Taylor.turn_value, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, Taylor.paint_value]

/-! ## Words add -/

/-- **The word of a product is the sum of the words**: for letters that are eigenvectors of the reflection `s` with
the characters of `w` and `w′`, their product has the character of `w + w′`. -/
theorem word_mul {G : Gauge} (s : V4) (p q : Pol G) (w w' : V4)
    (hp : rotated (refl s) p = (sgn (w ⬝ᵥ s) : ℂ) • p) (hq : rotated (refl s) q = (sgn (w' ⬝ᵥ s) : ℂ) • q) :
    rotated (refl s) (p * q) = (sgn ((w + w') ⬝ᵥ s) : ℂ) • (p * q) := by
  rw [map_mul, hp, hq, add_dotProduct, sgn_add, Complex.ofReal_mul, smul_mul_smul_comm]

/-- **Three plaquette letters make a word fixed by every reflection exactly when their planes close.** -/
theorem triple_invariant_iff (q q' q'' : PlaqAxes) :
    (∀ s : V4, sgn ((Z2FluxFano.faceVec q + Z2FluxFano.faceVec q' + Z2FluxFano.faceVec q'') ⬝ᵥ s) = 1) ↔
      Z2FluxFano.faceVec q + Z2FluxFano.faceVec q' + Z2FluxFano.faceVec q'' = 0 := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨t, ht⟩ := Function.ne_iff.mp hne
    have := h (Pi.single t 1)
    rw [dotProduct_single, mul_one] at this
    rcases zmod2_cases ((Z2FluxFano.faceVec q + Z2FluxFano.faceVec q' + Z2FluxFano.faceVec q'') t) with h0 | h1
    · exact ht h0
    · rw [h1, sgn_one] at this; norm_num at this
  · intro h s; rw [h, zero_dotProduct, sgn_zero]

end YangMills.LetterBits
