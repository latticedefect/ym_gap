import YMGap.Level23

/-!
# The 2-isogeny walk at 23 is a theta series (2026-11-19)

## Where this comes from

Tom, 2026-11-19: "Through the theta series" (for the arrow from the codes to the classes at 23); "you have LMFDB we
know the structure the physical can you just pull and map everything out"; to putting the identity in Lean: "Yes, in
Lean". `scratch_theta23/` (the LMFDB pull and `map23.sage`) found that the six lattices of the genus `4.4.529.2.0`
are the right orders of the three supersingular curves mod 23 and the three lattices joining them, and that their
theta coefficients divided by the units are the Brandt matrices. `Level23.brandt23` was built from the modular
polynomial `Φ₂` (`fibrePoly_phiTwo_ssJ23`): the 2-isogenies. This file joins the two by the kernel.

## What is here

* `qf`, `G1 … G6`: the quadratic forms of LMFDB's Gram matrices of `4.4.529.2.0.1 … .6`.
* `len_G1 … len_G6`: `|x|² ≤ 2 Q(x)`, each by a sum of squares (Sage, `scratch_theta23/box_cert.sage`);
  `box_of_len`: so every vector of norm at most six lies in `[−3, 3]⁴`.
* `emb`, `boxCount`, **`theta_eq_boxCount`**: the theta coefficient `#{x ∈ ℤ⁴ : Q(x) = n}` (a `Set.ncard`) is the
  count in the box, for `n ≤ 6`.
* `latOf` (the order of each curve on the diagonal, the joining lattice off it) and `units` (`|Aut E| = 6, 4, 2` for
  `j = 0, 1728, 19`). **`theta_brandt23`**: `B₂(23) i j · units j` is the number of vectors of norm four in the
  lattice of `(i, j)`. **`theta_units`**: the units are the vectors of norm two of the orders. So the 2-isogeny walk
  is a theta coefficient of six explicit lattices.
* `brandt23three`, **`theta_brandt23three`**: the norm-six coefficient gives `B₃(23)`; **`B2_mul_B3`**: the two walks
  commute; **`B3_charpoly`**: `(B₃ − 4)(B₃² − 5) = 0`, so off the constants `B₃` is `±√5`.

With `GolayTuryn` and the sealed rh-lean `TwoSheets.golay_theta_eq_leech`, the bits, the Leech theta and the walk at
23 are each a theta series. The links between them that are not in Lean are Wilton's congruence
`Δ ≡ η(z)η(23z)` mod 23 and the reduction of the CM curves of ℚ(√−23) onto the supersingular ones (both checked on
the data in `scratch_theta23/map23.out`).

## What is not here

* That the six Gram matrices are the norm forms of the ideals of the maximal order of discriminant 23: this file uses
  LMFDB's lattices and proves the counts, not their origin.
* Anything about the transfer step of their theory: this is the class side.
-/

set_option autoImplicit false

namespace YangMills.ThetaBrandt23

open YangMills.Level23

/-! ## The six lattices of the genus `4.4.529.2.0` (LMFDB) -/

/-- The quadratic form of a Gram matrix: `Q(x) = Σᵢⱼ xᵢ Gᵢⱼ xⱼ` (LMFDB's norm). -/
def qf (G : Fin 4 → Fin 4 → ℤ) (x : Fin 4 → ℤ) : ℤ := ∑ i, ∑ j, x i * G i j * x j

/-- `4.4.529.2.0.1`: the right order of the curve `j = 0`. -/
def G1 : Fin 4 → Fin 4 → ℤ := ![![2, -1, 1, 1], ![-1, 2, 0, 0], ![1, 0, 16, -7], ![1, 0, -7, 16]]
/-- `4.4.529.2.0.2`: the right order of the curve `j = 1728`. -/
def G2 : Fin 4 → Fin 4 → ℤ := ![![2, 0, 1, 0], ![0, 2, 0, 1], ![1, 0, 12, 0], ![0, 1, 0, 12]]
/-- `4.4.529.2.0.3`: the lattice joining `j = 0` and `j = 1728`. -/
def G3 : Fin 4 → Fin 4 → ℤ := ![![6, -3, 0, 2], ![-3, 6, 2, -2], ![0, 2, 6, -3], ![2, -2, -3, 6]]
/-- `4.4.529.2.0.4`: the lattice joining `j = 0` and `j = 19`. -/
def G4 : Fin 4 → Fin 4 → ℤ := ![![4, 2, -1, -1], ![2, 4, 0, -1], ![-1, 0, 8, 4], ![-1, -1, 4, 8]]
/-- `4.4.529.2.0.5`: the lattice joining `j = 1728` and `j = 19`. -/
def G5 : Fin 4 → Fin 4 → ℤ := ![![4, 0, 0, 1], ![0, 4, 1, 0], ![0, 1, 6, 0], ![1, 0, 0, 6]]
/-- `4.4.529.2.0.6`: the right order of the curve `j = 19`. -/
def G6 : Fin 4 → Fin 4 → ℤ := ![![2, 0, 0, 1], ![0, 4, -1, 0], ![0, -1, 6, 0], ![1, 0, 0, 12]]

/-! ## Every vector of norm at most six lies in the box `[−3, 3]⁴` -/

/-- From `|x|² ≤ 2 Q(x)`: a vector of norm at most six has every coordinate in `[−3, 3]`. -/
theorem box_of_len {G : Fin 4 → Fin 4 → ℤ}
    (h : ∀ x : Fin 4 → ℤ, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ 2 * qf G x) (x : Fin 4 → ℤ)
    (hx : qf G x ≤ 6) (i : Fin 4) : -3 ≤ x i ∧ x i ≤ 3 := by
  have hl := h x
  have h0 := sq_nonneg (x 0); have h1 := sq_nonneg (x 1); have h2 := sq_nonneg (x 2); have h3 := sq_nonneg (x 3)
  have hi : x i ^ 2 ≤ 12 := by fin_cases i <;> simp <;> nlinarith
  constructor <;> nlinarith [sq_nonneg (x i + 3), sq_nonneg (x i - 3)]

-- The certificates: `2Q(x) − |x|² = Σ wₖ ℓₖ(x)²` with `wₖ > 0` (Sage, `scratch_theta23/box_cert.sage`).

theorem len_G1 (x : Fin 4 → ℤ) : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ 2 * qf G1 x := by
  simp [qf, G1, Fin.sum_univ_four]
  nlinarith [sq_nonneg (3 * x 0 - 2 * x 1 + 2 * x 2 + 2 * x 3), sq_nonneg (5 * x 1 + 4 * x 2 + 4 * x 3),
    sq_nonneg (143 * x 2 - 82 * x 3), sq_nonneg (x 3)]

theorem len_G2 (x : Fin 4 → ℤ) : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ 2 * qf G2 x := by
  simp [qf, G2, Fin.sum_univ_four]
  nlinarith [sq_nonneg (3 * x 0 + 2 * x 2), sq_nonneg (3 * x 1 + 2 * x 3), sq_nonneg (x 2), sq_nonneg (x 3)]

theorem len_G3 (x : Fin 4 → ℤ) : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ 2 * qf G3 x := by
  simp [qf, G3, Fin.sum_univ_four]
  nlinarith [sq_nonneg (11 * x 0 - 6 * x 1 + 4 * x 3), sq_nonneg (85 * x 1 + 44 * x 2 - 20 * x 3),
    sq_nonneg (759 * x 2 - 430 * x 3), sq_nonneg (x 3)]

theorem len_G4 (x : Fin 4 → ℤ) : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ 2 * qf G4 x := by
  simp [qf, G4, Fin.sum_univ_four]
  nlinarith [sq_nonneg (7 * x 0 + 4 * x 1 - 2 * x 2 - 2 * x 3), sq_nonneg (33 * x 1 + 8 * x 2 - 6 * x 3),
    sq_nonneg (467 * x 2 + 252 * x 3), sq_nonneg (x 3)]

theorem len_G5 (x : Fin 4 → ℤ) : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ 2 * qf G5 x := by
  simp [qf, G5, Fin.sum_univ_four]
  nlinarith [sq_nonneg (7 * x 0 + 2 * x 3), sq_nonneg (7 * x 1 + 2 * x 2), sq_nonneg (x 2), sq_nonneg (x 3)]

theorem len_G6 (x : Fin 4 → ℤ) : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ 2 * qf G6 x := by
  simp [qf, G6, Fin.sum_univ_four]
  nlinarith [sq_nonneg (3 * x 0 + 2 * x 3), sq_nonneg (7 * x 1 - 2 * x 2), sq_nonneg (x 2), sq_nonneg (x 3)]

/-! ## The counts in the box, and the theta coefficients -/

/-- The box `[−3, 3]⁴`, as `Fin 7` shifted by three. -/
def emb (y : Fin 4 → Fin 7) : Fin 4 → ℤ := fun i => ((y i : ℕ) : ℤ) - 3

theorem emb_injective : Function.Injective emb := by
  intro y y' h
  funext i
  have := congrFun h i
  simp only [emb, sub_left_inj, Nat.cast_inj] at this
  exact Fin.ext this

theorem exists_emb (x : Fin 4 → ℤ) (hx : ∀ i, -3 ≤ x i ∧ x i ≤ 3) : ∃ y, emb y = x := by
  refine ⟨fun i => ⟨(x i + 3).toNat, by have := hx i; omega⟩, ?_⟩
  funext i
  have := hx i
  simp only [emb]
  omega

/-- The number of vectors of norm `n` in the box. -/
def boxCount (G : Fin 4 → Fin 4 → ℤ) (n : ℤ) : ℕ :=
  (Finset.univ.filter fun y : Fin 4 → Fin 7 => qf G (emb y) = n).card

/-- **The theta coefficient is the box count**, for a lattice with `|x|² ≤ 2Q(x)` and a norm at most six: the
number of vectors `x ∈ ℤ⁴` with `Q(x) = n`. -/
theorem theta_eq_boxCount {G : Fin 4 → Fin 4 → ℤ}
    (h : ∀ x : Fin 4 → ℤ, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ 2 * qf G x) {n : ℤ} (hn : n ≤ 6) :
    Set.ncard {x : Fin 4 → ℤ | qf G x = n} = boxCount G n := by
  have hset : {x : Fin 4 → ℤ | qf G x = n} = emb '' {y | qf G (emb y) = n} := by
    ext x
    constructor
    · intro hx
      have hx' : qf G x = n := hx
      obtain ⟨y, rfl⟩ := exists_emb x (box_of_len h x (hx' ▸ hn))
      exact ⟨y, hx', rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
  rw [hset, Set.ncard_image_of_injective _ emb_injective, boxCount, ← Set.ncard_coe_finset]
  congr 1
  ext y
  simp

/-! ## The walk -/

/-- The lattice of the pair of classes `(i, j)`, in the order `ssJ23 = (0, 1728, 19)`: the right order of the class
on the diagonal, the joining lattice off it. -/
def latOf : Fin 3 → Fin 3 → (Fin 4 → Fin 4 → ℤ) := ![![G1, G3, G4], ![G3, G2, G5], ![G4, G5, G6]]

/-- The units of the three right orders: `|Aut E| = 6, 4, 2` for `j = 0, 1728, 19`. -/
def units : Fin 3 → ℕ := ![6, 4, 2]

theorem len_latOf (i j : Fin 3) (x : Fin 4 → ℤ) :
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ 2 * qf (latOf i j) x := by
  fin_cases i <;> fin_cases j
  · exact len_G1 x
  · exact len_G3 x
  · exact len_G4 x
  · exact len_G3 x
  · exact len_G2 x
  · exact len_G5 x
  · exact len_G4 x
  · exact len_G5 x
  · exact len_G6 x

/-- The counts in the box at norm 4 (the kernel's). -/
theorem boxCount_four : ∀ i j, brandt23 i j * units j = boxCount (latOf i j) 4 := by
  decide +kernel

/-- **The 2-isogeny walk at 23 is the norm-4 theta coefficient of the six lattices.** For the classes `i, j` (in the
order `0, 1728, 19`), `B₂(23) i j · |O_j^×|` is the number of `x ∈ ℤ⁴` of norm four in the lattice of the pair. -/
theorem theta_brandt23 (i j : Fin 3) :
    brandt23 i j * units j = Set.ncard {x : Fin 4 → ℤ | qf (latOf i j) x = 4} := by
  rw [theta_eq_boxCount (len_latOf i j) (by norm_num)]
  exact boxCount_four i j

/-- The counts in the box at norm 2 on the diagonal (the kernel's). -/
theorem boxCount_two : ∀ i, units i = boxCount (latOf i i) 2 := by
  decide +kernel

/-- **The units of the three curves are the vectors of norm two of their orders**: `6, 4, 2`. -/
theorem theta_units (i : Fin 3) : units i = Set.ncard {x : Fin 4 → ℤ | qf (latOf i i) x = 2} := by
  rw [theta_eq_boxCount (len_latOf i i) (by norm_num)]
  exact boxCount_two i

/-- `B₃(23)`, read off the theta series at norm six. -/
def brandt23three : Fin 3 → Fin 3 → ℕ := ![![1, 3, 0], ![2, 0, 2], ![0, 1, 3]]

/-- The counts in the box at norm 6 (the kernel's). -/
theorem boxCount_six : ∀ i j, brandt23three i j * units j = boxCount (latOf i j) 6 := by
  decide +kernel

/-- **The 3-isogeny walk at 23 is the norm-6 theta coefficient.** -/
theorem theta_brandt23three (i j : Fin 3) :
    brandt23three i j * units j = Set.ncard {x : Fin 4 → ℤ | qf (latOf i j) x = 6} := by
  rw [theta_eq_boxCount (len_latOf i j) (by norm_num)]
  exact boxCount_six i j

/-- The two walks as integer matrices. -/
def B2 : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => (brandt23 i j : ℤ)
def B3 : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => (brandt23three i j : ℤ)

/-- **The two walks commute.** -/
theorem B2_mul_B3 : B2 * B3 = B3 * B2 := by decide

/-- **`B₃` is `4` on the constants and `±√5` off them**: `(B₃ − 4)(B₃² − 5) = 0`. -/
theorem B3_charpoly : (B3 - 4) * (B3 * B3 - 5) = 0 := by decide

end YangMills.ThetaBrandt23
