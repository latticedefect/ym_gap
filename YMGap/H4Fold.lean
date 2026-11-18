import Mathlib
import YMGap.E8Block
import YMGap.E8Names
import YMGap.HalfStepLetters
import YMGap.GoldenTree
import YMGap.GoldenCurve

/-!
# The fold of `E₈` onto `H₄`: eight letters into four, nothing lost, and the two shells one icosian step apart
(2026-11-18)

Tom, 2026-11-18: "read …/E8toH4fold.pdf and apply to ym theire letters words compression"; "more and more this
seems its about channels and compressing words into letters but still having the information avaliable" (same
day, earlier); "Yes, into Lean".

## Where it comes from

J. G. Moxness, *The 3D Visualization of E8 using an H4 Folding Matrix* (2014), rh-lean
`literature/papers/E8toH4fold.pdf`, eq. (1): an `8 × 8` symmetric matrix with entries `0, ±1, ±ϕ, ϕ², Φ`
(`Φ = φ` the golden ratio, `ϕ = φ − 1 = 1/φ`). Its first four rows send the 240 roots of `E₈` to the vertices of a
600-cell and of a second 600-cell scaled by `φ`. Here `fold` is that matrix, the roots are those of
`E8Names.rows`, and `E8Block.Ico` (quaternions over `ℤ[φ]`, the icosian coordinates) is where the image lands.

## What is here

* **The matrix.** `fold_symm`. `fold_mul_foldInv`, `foldInv_mul_fold`: an explicit inverse, `¼` times the same
  pattern with `φ` in place of `ϕ`. **The paper says the rows are not independent; they are**: the determinant is
  not zero. **`fold_eigen`**: eight eigenvectors, `(u, u)` with eigenvalues `2, 2, 2, −2` and `(w, −w)` with
  `2ϕ, 2ϕ, 2ϕ, −2ϕ`, the paper's eq. (5) (one minus sign in each block, its "space-time signature"); so the
  determinant is `2⁸ ϕ⁴`, which is not computed here as `Matrix.det`. `top_bottom`: the rows 5–8 are **not**
  the partner projection: against the rows 1–4 they give `2ϕ` on the diagonal. `top_twin`: the partner is
  `twin`, the rows 1–4 with `ϕ ↦ −φ` (the Galois conjugate), orthogonal to them.
* **The fold in icosian coordinates.** `foldIco v`: the rows 1–4 on a doubled vector of `ℤ⁸`, as a point of
  `ℤ[φ]⁴`. **`fold_top`**: the real rows are its coordinates `aᵢ + bᵢ φ`; **`twin_coord`**: the twin rows are
  `aᵢ + bᵢ ψ`. **`par_foldIco`**, **`perp_foldIco`**: `E8Block.Ico.par` is the square length of the fold and
  `Ico.perp` that of its twin.
* **Nothing lost.** `unfoldIco`, **`unfold_fold`**: twice the vector is read back from the four golden
  coordinates. **`fold_top_injective`**: the four real coordinates of the fold determine the vector of `ℤ⁸`
  (because `φ` is irrational, `golden_int_eq`). Eight integer letters are compressed into four golden ones and
  the word can be read back.
* **The 240 roots.** **`images_nodup`**: their images are 240 different points. **`shells`**,
  `shell_counts`: 120 with `(A, B) = (16, 0)` and 120 with `(32, −16)`: square lengths `16` and `16ϕ²`
  (`par_big`, `par_small`), radii in the ratio `φ`. **`small_eq_down_big`**: the small shell is exactly the big
  one stepped down by `E8Block.Ico.down`, multiplication by `φ⁻¹`; **`shell_ratio`**, with `Ico.par_up`. The two
  600-cells of the fold are two levels of the icosian step of `E8Block.lean`.
* **The units.** `big_halves`: halved, the big shell is 120 points of reduced norm exactly `4`: the doubled unit
  icosians. **`cell24H4_hurwitz`**: the appendix's `24cellH4` lands on the big shell with rational coordinates,
  and halved it is exactly the doubled Hurwitz units of `HurwitzOrder` (`Hur.halfSteps 1`), the units of
  `HalfStepLetters`. **`H4_shells`**: `H4` is those 24 on the big shell and `snub24H4`, 96, on the small one;
  `H4F` the other way round. So the appendix's `H4`, `H4F` are not the two shells.
* **The letters of the 600-cell.** `icoTr n`: the sum over the 120 unit icosians of the character of spin `n/2`
  (`HalfStepLetters.symTr`, over `ℤ[√5]`; the trace of a doubled unit `2(a₀ + b₀φ)` is `(2a₀ + b₀) + b₀√5`).
  **`ico_design`**: zero for `n = 1, …, 11`; **`ico_spin_six`**: `120 · 2¹²` at `n = 12`, so the letter of
  spin 6 is `1/13`; zero again at `13, 14, 15`. **`tetra_vs_ico`**: the 24 Hurwitz units see spin 3
  (`HalfStepLetters`: `heckeTr 6 1 = 24`), the 600-cell does not. These are Klein's degrees 6 and 12 of the
  tetrahedral and icosahedral groups.
* **The thesis's fold against eq. (1)** (Ch 4 §4.5.2b, `esR`; Tom, 2026-11-18: "compare the thesis fold matrix
  with eq 1"). **`esR_eq_fold`**: the thesis's `R` is `φ` times the rows 1–4 of eq. (1), its rows and columns
  permuted and signed (`rowPerm`, `rowSign`, `colPerm`, `colSign`); **`esRbar_eq_twin`**: its conjugate `R̄` is
  `ψ` times the twin, with the same permutations. **`esR_mulVec`**, **`esR_sq`**: `R` after the signed permutation
  `esPerm` is `φ` times the fold, square lengths `φ²` times, so the thesis's shells `4φ², 4` are Moxness's big and
  small shells; `esPerm_roots`: the signed permutation is a symmetry of `E₈`. The thesis (§4.5.2b, receipt 56 and
  `review_checks_2026-09-25/sol_projection_exact.sage`) compared eq. (1) with `R̄`, found different row planes in
  the same coordinates and left a lattice symmetry relating them to be constructed: the partner of eq. (1) is `R`,
  not `R̄`, and the symmetry is this signed permutation. (`R̄` too is reached from eq. (1) by a signed permutation,
  but with an icosian rotation of the four-space in place of a signed one: `scratch_fold_compare/compare.json`.)
* **The quarter turn.** `quarter`: a quarter turn in each of four coordinate planes, `quarter_quarter` (twice it
  is `−1`), a symmetry of `E₈` (`quarter_roots`). **`twin_quarter`**: the twin after the quarter turn is the fold
  rotated by `U3`, an icosahedral rotation scaled by `φ` (`U3_orth`): the Galois partner of the fold's plane is the
  quarter turn of it. **`quarter_AB`**, **`quarter_par`**: for every vector, `|fold (quarter v)|² = ϕ² |twin v|²`;
  **`quarter_shells`**: on the 240 roots the quarter turn exchanges the two shells, an isometry of `E₈` from one
  600-cell onto the other.
* **The paper's projection and the twin** (Tom, 2026-11-18: "can you read the paper it came from as well and the
  connection to e8"; "Yes, into Lean"). The paper draws its Fig. 1, the Petrie projection of `E₈`, on
  `X, Y, Z = H4fold⁻¹ (x, y, z)` (eq. (3)), with `x, y, z` the Van Oss basis of the 600-cell in the coordinates 5–8
  (eq. (2); `vanOssX`, `vanOssY`, `vanOssZ`). **`eq3_X`, `eq3_Y`, `eq3_Z`**: `foldInv` on eq. (2), in closed form; they
  give the printed decimals of eq. (3) except one, **`eq3_Y_fifth`**: the fifth entry of `Y` is `0`, printed `1/4`.
  **`eq3_orth`**: the three are orthogonal; **`eq3_printed_not_orth`**: with the printed `1/4`, `X · Y ≠ 0`.
  **`foldInv_bottom`**: the rows 5–8 of `foldInv` are `twin / 4`, so (**`vanOss_twin`**) a vector of the coordinates
  5–8 pulled back by `foldInv` reads the twin, the Galois partner: Fig. 1 is a projection of the twin, not of the
  fold. On the twin the shells change places (**`perp_big`**, **`perp_small`**: `16` and `16φ²`), and
  **`twin_small`**: the small shell is the big one times `−φ` (on the fold, times `φ⁻¹`). **`vanOss_small`**: so in
  the paper's projection every point of the small shell is `−φ` times a point of the big one.
* **The golden unit: the fold's step, the Hecke step at 167, the golden tree** (Tom, 2026-11-18: "any releationship
  to a hodge solution or heck freuqnecies and the tree we have"; "Yes, (a) and (b)"). **`golden_unit_roots`**:
  `t² + t = 1` has the roots `ϕ` and `−φ`. **`icoCoord_down`**, **`icoConj_down`**, **`down_golden`**,
  `down_golden_int`: `Ico.down`, the fold's step from the big shell to the small, multiplies the golden coordinates
  by `ϕ` and the conjugate ones by `−φ`, and satisfies `D² + D = 1`. **`hecke167_golden`**: the half-steps `B₂`, `B₃`
  at level 167 on the flip-odd observables satisfy the same `B² + B = 1` (`Flip167`), and
  **`frobenius167_golden`**: the two Frobenius traces at 2 of the genus-two curve of `GoldenCurve` are the same two
  roots. **`par_down`**, `perp_down`, **`par_down_iter`**: a step down the ladder multiplies `par` by the golden
  tree's weight `u = φ⁻²` (`GoldenTree.goldenWeight`, `goldenWeight_eq_ϕ_sq`) and `perp` by `u⁻¹`; `n` steps by
  `uⁿ`, the factor of `n` steps of the tree's transfer. **`shell_goldenWeight`**: the two 600-cells are one step of
  the tree apart. `tree_three_term`: the tree's `uⁿ` satisfies the recursion of `E8Block.Ico.three_term`. These join
  the numbers; no map between the fold, the classes at 167 and the tree is built.

## What this settles and what it does not

Settled: the fold of the paper is invertible, keeps every root apart and every vector of `ℤ⁸` recoverable from
its four golden coordinates; its two shells are one step of the icosian ladder of `E8Block`; the rational part of
the big shell is the Hurwitz units of `HurwitzOrder`; the 600-cell, as a weight on the gauge group, has zero
letters (as traces) up to spin `11/2`. The thesis's Elser–Sloane `R` is the same fold, at scale `φ`, after a
signed permutation of the coordinates; the Galois partner of the fold is its quarter turn, which exchanges the two
shells. The paper's projection basis is `foldInv` on the 600-cell's Van Oss basis, with one entry misprinted, and it
projects the twin, on which the small shell is `−φ` times the big. That the 240 roots then fall on eight rings of thirty
(the picture of Fig. 1) is seen in the browser (`dag/viewer/code.html`), not proved here.

Not settled. The letters are traces of the averaged characters; that the averages are the zero operator (as
`HalfStepOperators.design` proves for the half-steps of norms 1–3) needs the 120 units to be a group, which is
not proved here (rh-lean `golden_icosian/IcosianGroup.lean`). No kinetic step with this weight is built on the
submission's objects, and nothing here is a step on `WordLossContraction`. The compression proved is of lattice
vectors, by the irrationality of `φ`; a gauge field's holonomy (`WordHalfStep.hol_halfStepF`) is a different
compression, and the two are not joined.
-/

namespace YangMills.H4Fold

open Matrix
open scoped goldenRatio
open YangMills.E8Block YangMills.E8Names YangMills.HurwitzOrder YangMills.HalfStepLetters

/-! ## The matrix -/

/-- The small golden ratio of the paper, `ϕ = φ − 1 = 1/φ`. -/
noncomputable def ϕ : ℝ := φ - 1

theorem s5_sq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem s5_cube : (√5 : ℝ) ^ 3 = 5 * √5 := by rw [pow_succ, s5_sq]

theorem ϕ_mul_φ : ϕ * φ = 1 := by
  rw [ϕ]; linear_combination Real.goldenRatio_sq

theorem ϕ_sq : ϕ ^ 2 = 1 - ϕ := by
  rw [ϕ]; linear_combination Real.goldenRatio_sq

/-- **The folding matrix of eq. (1).** -/
noncomputable def fold : Matrix (Fin 8) (Fin 8) ℝ :=
  !![φ, 0, 0, 0, ϕ ^ 2, 0, 0, 0;
     0, ϕ, 1, 0, 0, -ϕ, 1, 0;
     0, 1, 0, ϕ, 0, 1, 0, -ϕ;
     0, 0, ϕ, 1, 0, 0, -ϕ, 1;
     ϕ ^ 2, 0, 0, 0, φ, 0, 0, 0;
     0, -ϕ, 1, 0, 0, ϕ, 1, 0;
     0, 1, 0, -ϕ, 0, 1, 0, ϕ;
     0, 0, -ϕ, 1, 0, 0, ϕ, 1]

/-- Its inverse: `¼` times the same pattern, with `φ` in place of `ϕ` (`1 ± φ` in the corners). -/
noncomputable def foldInv : Matrix (Fin 8) (Fin 8) ℝ :=
  (1 / 4 : ℝ) • !![1 + φ, 0, 0, 0, 1 - φ, 0, 0, 0;
     0, φ, 1, 0, 0, -φ, 1, 0;
     0, 1, 0, φ, 0, 1, 0, -φ;
     0, 0, φ, 1, 0, 0, -φ, 1;
     1 - φ, 0, 0, 0, 1 + φ, 0, 0, 0;
     0, -φ, 1, 0, 0, φ, 1, 0;
     0, 1, 0, -φ, 0, 1, 0, φ;
     0, 0, -φ, 1, 0, 0, φ, 1]

theorem fold_symm : fold.transpose = fold := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fold]

/-- **The fold is invertible** (against the paper's remark that its rows are not independent). -/
theorem fold_mul_foldInv : fold * foldInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_eight, fold, foldInv, ϕ, Real.goldenRatio] <;>
    ring_nf <;> (try simp only [s5_sq, s5_cube]) <;> (try ring_nf)

theorem foldInv_mul_fold : foldInv * fold = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_eight, fold, foldInv, ϕ, Real.goldenRatio] <;>
    ring_nf <;> (try simp only [s5_sq, s5_cube]) <;> (try ring_nf)

/-- **Eight eigenvectors** (eq. (5)): `2, 2, 2, −2` on vectors `(u, u)`, `2ϕ, 2ϕ, 2ϕ, −2ϕ` on vectors `(w, −w)`. -/
theorem fold_eigen :
    fold *ᵥ ![1, 0, 0, 0, 1, 0, 0, 0] = (2 : ℝ) • ![1, 0, 0, 0, 1, 0, 0, 0] ∧
    fold *ᵥ ![0, 1, 1, 0, 0, 1, 1, 0] = (2 : ℝ) • ![0, 1, 1, 0, 0, 1, 1, 0] ∧
    fold *ᵥ ![0, 0, 0, 1, 0, 0, 0, 1] = (2 : ℝ) • ![0, 0, 0, 1, 0, 0, 0, 1] ∧
    fold *ᵥ ![0, 1, -1, 0, 0, 1, -1, 0] = (-2 : ℝ) • ![0, 1, -1, 0, 0, 1, -1, 0] ∧
    fold *ᵥ ![1, 0, 0, 0, -1, 0, 0, 0] = (2 * ϕ) • ![1, 0, 0, 0, -1, 0, 0, 0] ∧
    fold *ᵥ ![0, 1, 0, 0, 0, -1, 0, 0] = (2 * ϕ) • ![0, 1, 0, 0, 0, -1, 0, 0] ∧
    fold *ᵥ ![0, 0, 1, 1, 0, 0, -1, -1] = (2 * ϕ) • ![0, 0, 1, 1, 0, 0, -1, -1] ∧
    fold *ᵥ ![0, 0, 1, -1, 0, 0, -1, 1] = (-2 * ϕ) • ![0, 0, 1, -1, 0, 0, -1, 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, fold, ϕ, Real.goldenRatio] <;>
    ring_nf <;> (try simp only [s5_sq]) <;> (try ring_nf)

/-- **The rows 5–8 are not the partner of the rows 1–4**: the products are `2ϕ` on the diagonal. -/
theorem top_bottom (i j : Fin 4) :
    ∑ k, fold (Fin.castAdd 4 i) k * fold (Fin.natAdd 4 j) k = if i = j then 2 * ϕ else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_eight, fold, ϕ, Real.goldenRatio] <;>
    ring_nf <;> (try simp only [s5_sq, s5_cube]) <;> (try ring_nf)

/-- The rows 1–4 with `ϕ ↦ −φ`, the Galois conjugate. -/
noncomputable def twin : Matrix (Fin 4) (Fin 8) ℝ :=
  !![1 - φ, 0, 0, 0, 1 + φ, 0, 0, 0;
     0, -φ, 1, 0, 0, φ, 1, 0;
     0, 1, 0, -φ, 0, 1, 0, φ;
     0, 0, -φ, 1, 0, 0, φ, 1]

/-- **The twin rows are orthogonal to the rows 1–4**: the partner projection. -/
theorem top_twin (i j : Fin 4) : ∑ k, fold (Fin.castAdd 4 i) k * twin j k = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_eight, fold, twin, ϕ, Real.goldenRatio] <;>
    ring_nf <;> (try simp only [s5_sq, s5_cube]) <;> (try ring_nf)

/-! ## The fold in icosian coordinates -/

/-- The rows 1–4 on a vector of `ℤ⁸`, as a point of `ℤ[φ]⁴`: coordinate `i` is `cᵢ + dᵢ ϕ = (cᵢ − dᵢ) + dᵢ φ`. -/
def foldIco (v : Fin 8 → ℤ) : Ico :=
  ⟨2 * v 4, v 2 + v 6 - (v 1 - v 5), v 1 + v 5 - (v 3 - v 7), v 3 + v 7 - (v 2 - v 6),
    v 0 - v 4, v 1 - v 5, v 3 - v 7, v 2 - v 6⟩

/-- The real coordinates of a point of `ℤ[φ]⁴`. -/
noncomputable def icoCoord (x : Ico) : Fin 4 → ℝ :=
  ![x.a0 + x.b0 * φ, x.a1 + x.b1 * φ, x.a2 + x.b2 * φ, x.a3 + x.b3 * φ]

/-- **The real rows 1–4 are the golden coordinates of `foldIco`.** -/
theorem fold_top (v : Fin 8 → ℤ) (i : Fin 4) :
    (fold *ᵥ fun j => (v j : ℝ)) (Fin.castAdd 4 i) = icoCoord (foldIco v) i := by
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, fold, foldIco, icoCoord, ϕ, Real.goldenRatio] <;>
    ring_nf <;> (try simp only [s5_sq]) <;> (try ring_nf)

/-- **The twin rows are the conjugate coordinates.** -/
theorem twin_coord (v : Fin 8 → ℤ) (i : Fin 4) :
    (twin *ᵥ fun j => (v j : ℝ)) i =
      ![((foldIco v).a0 : ℝ) + (foldIco v).b0 * ψ, (foldIco v).a1 + (foldIco v).b1 * ψ,
        (foldIco v).a2 + (foldIco v).b2 * ψ, (foldIco v).a3 + (foldIco v).b3 * ψ] i := by
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, twin, foldIco, Real.goldenRatio, Real.goldenConj] <;>
    ring_nf

/-- **`Ico.par` is the square length of the fold.** -/
theorem par_foldIco (v : Fin 8 → ℤ) :
    Ico.par (foldIco v) = ∑ i : Fin 4, ((fold *ᵥ fun j => (v j : ℝ)) (Fin.castAdd 4 i)) ^ 2 := by
  rw [Ico.par_eq_sum_sq]
  simp only [fold_top, Fin.sum_univ_four, icoCoord]
  simp

/-- **`Ico.perp` is the square length of the twin.** -/
theorem perp_foldIco (v : Fin 8 → ℤ) :
    Ico.perp (foldIco v) = ∑ i : Fin 4, ((twin *ᵥ fun j => (v j : ℝ)) i) ^ 2 := by
  rw [Ico.perp_eq_sum_sq]
  simp only [twin_coord, Fin.sum_univ_four]
  simp

/-! ## Nothing lost -/

/-- The decoder: from the eight integers of `foldIco v`, twice `v`. -/
def unfoldIco (x : Ico) : Fin 8 → ℤ :=
  ![(x.a0 + x.b0) + x.b0, (x.a2 + x.b2) + x.b1, (x.a1 + x.b1) + x.b3, (x.a3 + x.b3) + x.b2,
    (x.a0 + x.b0) - x.b0, (x.a2 + x.b2) - x.b1, (x.a1 + x.b1) - x.b3, (x.a3 + x.b3) - x.b2]

/-- **The decoder reads back twice the vector.** -/
theorem unfold_fold (v : Fin 8 → ℤ) : unfoldIco (foldIco v) = 2 • v := by
  funext j; fin_cases j <;> simp [unfoldIco, foldIco] <;> ring

theorem foldIco_injective : Function.Injective foldIco := by
  intro v w h
  have h2 := congrArg unfoldIco h
  rw [unfold_fold, unfold_fold] at h2
  funext j
  have := congrFun h2 j
  simp only [Pi.smul_apply, nsmul_eq_mul] at this
  push_cast at this
  omega

/-- `a + bφ` determines the integers `a, b`: `φ` is irrational. -/
theorem golden_int_eq {a b c d : ℤ} (h : (a : ℝ) + b * φ = c + d * φ) : a = c ∧ b = d := by
  by_cases hbd : b = d
  · subst hbd
    exact ⟨by exact_mod_cast (by linarith : (a : ℝ) = c), rfl⟩
  · exfalso
    have hm : (b - d : ℤ) ≠ 0 := sub_ne_zero.mpr hbd
    have key : ((b - d : ℤ) : ℝ) * φ = ((c - a : ℤ) : ℝ) := by push_cast; linarith
    exact (Real.goldenRatio_irrational.intCast_mul hm).ne_int (c - a) key

/-- **The four real coordinates of the fold determine the vector of `ℤ⁸`.** -/
theorem fold_top_injective (v w : Fin 8 → ℤ)
    (h : ∀ i : Fin 4, (fold *ᵥ fun j => (v j : ℝ)) (Fin.castAdd 4 i) =
      (fold *ᵥ fun j => (w j : ℝ)) (Fin.castAdd 4 i)) : v = w := by
  apply foldIco_injective
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [fold_top, icoCoord] at h0 h1 h2 h3
  simp at h0 h1 h2 h3
  obtain ⟨e0, f0⟩ := golden_int_eq h0
  obtain ⟨e1, f1⟩ := golden_int_eq h1
  obtain ⟨e2, f2⟩ := golden_int_eq h2
  obtain ⟨e3, f3⟩ := golden_int_eq h3
  exact Ico.ext e0 e1 e2 e3 f0 f1 f2 f3

/-! ## The 240 roots -/

/-- A list of eight integers as a vector. -/
def toV (l : List ℤ) : Fin 8 → ℤ := fun i => l.getD i.val 0

/-- The eight integers of a point of `ℤ[φ]⁴`. -/
def icoList (x : Ico) : List ℤ := [x.a0, x.a1, x.a2, x.a3, x.b0, x.b1, x.b2, x.b3]

theorem icoList_inj {x y : Ico} (h : icoList x = icoList y) : x = y := by
  simp only [icoList, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact Ico.ext h0 h1 h2 h3 h4 h5 h6 h7

/-- The fold of a row (its doubled vector). -/
def image (r : Row) : Ico := foldIco (toV r.v)

/-- The 240 roots. -/
def rootRows : List Row := rows.filter isRoot

/-- The big shell: `A = 16`. -/
def big : List Row := rootRows.filter fun r => Ico.A (image r) == 16

/-- The small shell: `A = 32`. -/
def small : List Row := rootRows.filter fun r => Ico.A (image r) == 32

/-- **The fold keeps the 240 roots apart.** -/
theorem images_nodup : (rootRows.map fun r => icoList (image r)).Nodup := by decide +kernel

/-- **Two shells.** -/
theorem shells :
    ∀ r ∈ rootRows, (Ico.A (image r) = 16 ∧ Ico.B (image r) = 0) ∨ (Ico.A (image r) = 32 ∧ Ico.B (image r) = -16) := by
  decide +kernel

theorem shell_counts : big.length = 120 ∧ small.length = 120 := by decide +kernel

/-- **The small shell is the big shell stepped down by `φ⁻¹`.** -/
theorem small_eq_down_big :
    (∀ r ∈ small, ∃ s ∈ big, icoList (image r) = icoList (Ico.down (image s))) ∧
      ∀ s ∈ big, ∃ r ∈ small, icoList (image r) = icoList (Ico.down (image s)) := by decide +kernel

/-- **The radii are in the ratio `φ`**: each point of the small shell, stepped up, is a point of the big one, with
`φ²` times its square length. -/
theorem shell_ratio : ∀ r ∈ small, ∃ s ∈ big, Ico.par (image s) = φ ^ 2 * Ico.par (image r) := by
  intro r hr
  obtain ⟨s, hs, e⟩ := small_eq_down_big.1 r hr
  refine ⟨s, hs, ?_⟩
  rw [icoList_inj e, ← Ico.par_up, Ico.up_down]

private theorem big_AB : ∀ s ∈ big, Ico.A (image s) = 16 ∧ Ico.B (image s) = 0 := by decide +kernel

private theorem small_AB : ∀ r ∈ small, Ico.A (image r) = 32 ∧ Ico.B (image r) = -16 := by decide +kernel

theorem par_big : ∀ s ∈ big, Ico.par (image s) = 16 := by
  intro s hs
  obtain ⟨hA, hB⟩ := big_AB s hs
  simp [Ico.par, hA, hB]

theorem par_small : ∀ r ∈ small, Ico.par (image r) = 16 * ϕ ^ 2 := by
  intro r hr
  obtain ⟨hA, hB⟩ := small_AB r hr
  rw [Ico.par, hA, hB, ϕ_sq, ϕ]
  push_cast
  ring

/-! ## The units -/

/-- Half of a point with even coordinates. -/
def halfIco (x : Ico) : Ico := ⟨x.a0 / 2, x.a1 / 2, x.a2 / 2, x.a3 / 2, x.b0 / 2, x.b1 / 2, x.b2 / 2, x.b3 / 2⟩

/-- **Halved, the big shell is the doubled unit icosians**: reduced norm exactly 4. -/
theorem big_halves :
    ∀ s ∈ big, (∀ c ∈ icoList (image s), c % 2 = 0) ∧ Ico.A (halfIco (image s)) = 4 ∧
      Ico.B (halfIco (image s)) = 0 := by decide +kernel

/-- The rational part of a point, as an integer quaternion. -/
def ratQ4 (x : Ico) : HalfBlock.Q4 := (x.a0, x.a1, x.a2, x.a3)

/-- **The appendix's `24cellH4` is the Hurwitz units**: on the big shell, with rational coordinates, and halved
they are exactly the doubled Hurwitz units of `HurwitzOrder`. -/
theorem cell24H4_hurwitz :
    (∀ r ∈ named .cell24H4, Ico.A (image r) = 16 ∧ (image r).b0 = 0 ∧ (image r).b1 = 0 ∧ (image r).b2 = 0 ∧
        (image r).b3 = 0 ∧ ∃ u ∈ Hur.halfSteps 1, Hur.double u = ratQ4 (halfIco (image r))) ∧
      ∀ u ∈ Hur.halfSteps 1, ∃ r ∈ named .cell24H4, Hur.double u = ratQ4 (halfIco (image r)) := by
  decide +kernel

/-- **`H4` and `H4F` against the shells**: `H4` is the 24 of `24cellH4` on the big shell and the 96 of
`snub24H4` on the small one; `H4F` is 96 on the big shell and 24 on the small. -/
theorem H4_shells :
    ((named .H4).filter fun r => Ico.A (image r) == 16).length = 24 ∧
      ((named .H4).filter fun r => Ico.A (image r) == 32).length = 96 ∧
      ((named .H4F).filter fun r => Ico.A (image r) == 16).length = 96 ∧
      ((named .H4F).filter fun r => Ico.A (image r) == 32).length = 24 ∧
      (∀ r ∈ named .cell24H4, Ico.A (image r) = 16) ∧ (∀ r ∈ named .snub24H4, Ico.A (image r) = 32) := by
  decide +kernel

/-! ## The letters of the 600-cell -/

/-- The 120 doubled unit icosians: the big shell, halved. -/
def units600 : List Ico := big.map fun s => halfIco (image s)

/-- The trace of a doubled unit `2(a₀ + b₀ φ)`, in `ℤ[√5]`: `(2a₀ + b₀) + b₀ √5`. -/
def tr2 (u : Ico) : ℤ√5 := ⟨2 * u.a0 + u.b0, u.b0⟩

/-- The sum over the 120 units of the character of spin `n/2`, scaled by `2ⁿ` (the units are doubled, of
determinant 4). -/
def icoTr (n : ℕ) : ℤ√5 := (units600.map fun u => symTr n (tr2 u) 4).sum

theorem ico_count : icoTr 0 = 120 := by decide +kernel

/-- **Up to spin `11/2` the 600-cell has letter zero.** -/
theorem ico_design : ∀ n ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], icoTr n = 0 := by decide +kernel

/-- **At spin 6 the first letter**: `120 · 2¹²`, one invariant (letter `1/13`). -/
theorem ico_spin_six : icoTr 12 = 491520 := by decide +kernel

theorem ico_after : ∀ n ∈ [13, 14, 15], icoTr n = 0 := by decide +kernel

/-- **The 24-cell sees spin 3, the 600-cell does not.** -/
theorem tetra_vs_ico : heckeTr 6 1 = 24 ∧ icoTr 6 = 0 := by decide +kernel

/-! ## The thesis's fold (Ch 4 §4.5.2b) against eq. (1), and the quarter turn -/

/-- **The thesis's Elser–Sloane matrix** `R` (Ch 4 §4.5.2b, eq. (elser-sloane-rotation-matrix); Richter 2013,
Dechant 2013), its entry `1/φ` written `ϕ` (`ϕ_mul_φ`). -/
noncomputable def esR : Matrix (Fin 4) (Fin 8) ℝ :=
  !![1, φ, 0, -1, φ, 0, 0, 0;
     φ, 0, 1, φ, 0, -1, 0, 0;
     0, 1, φ, 0, -1, φ, 0, 0;
     0, 0, 0, 0, 0, 0, φ ^ 2, ϕ]

/-- Its coefficient conjugate `R̄` (`√5 ↦ −√5`: `φ ↦ ψ`, `1/φ ↦ 1/ψ = −φ`), the thesis's `\bar R`. -/
noncomputable def esRbar : Matrix (Fin 4) (Fin 8) ℝ :=
  !![1, ψ, 0, -1, ψ, 0, 0, 0;
     ψ, 0, 1, ψ, 0, -1, 0, 0;
     0, 1, ψ, 0, -1, ψ, 0, 0;
     0, 0, 0, 0, 0, 0, ψ ^ 2, -φ]

/-- The rows of eq. (1) the rows of `R` read. -/
def rowPerm : Fin 4 → Fin 4 := ![1, 2, 3, 0]

def rowSign : Fin 4 → ℤ := ![-1, -1, -1, 1]

/-- The coordinates of eq. (1) the coordinates of `R` read. -/
def colPerm : Fin 8 → Fin 8 := ![1, 2, 3, 5, 6, 7, 0, 4]

/-- Six minus signs: an even number, so the signed permutation is in the Weyl group of `D₈`. -/
def colSign : Fin 8 → ℤ := ![-1, -1, -1, -1, -1, -1, 1, 1]

/-- **The thesis's `R` is `φ` times Moxness's fold**, its rows and columns permuted and their signs changed:
`R i j = ± φ · fold (rowPerm i) (colPerm j)`. Multiplication by `φ` turns the entries `1, ϕ, ϕ², φ` of eq. (1)
into the entries `φ, 1, 1/φ, φ²` of `R`. -/
theorem esR_eq_fold (i : Fin 4) (j : Fin 8) :
    esR i j = φ * rowSign i * colSign j * fold (Fin.castAdd 4 (rowPerm i)) (colPerm j) := by
  fin_cases i <;> fin_cases j <;>
    simp [esR, fold, rowPerm, rowSign, colPerm, colSign, ϕ, Real.goldenRatio] <;>
    ring_nf <;> (try simp only [s5_sq, s5_cube]) <;> (try ring_nf)

/-- **and the thesis's `R̄` is `ψ` times the twin**, with the same permutations and signs. -/
theorem esRbar_eq_twin (i : Fin 4) (j : Fin 8) :
    esRbar i j = ψ * rowSign i * colSign j * twin (rowPerm i) (colPerm j) := by
  fin_cases i <;> fin_cases j <;>
    simp [esRbar, twin, rowPerm, rowSign, colPerm, colSign, Real.goldenRatio, Real.goldenConj] <;>
    ring_nf <;> (try simp only [s5_sq]) <;> (try ring_nf)

/-- The signed permutation of the coordinates. -/
def esPerm {α : Type*} [Ring α] (v : Fin 8 → α) : Fin 8 → α := fun j => (colSign j : α) * v (colPerm j)

/-- **The same fold**: `R` applied after the signed permutation is `φ` times the fold, its four coordinates
permuted and signed. -/
theorem esR_mulVec (v : Fin 8 → ℝ) (i : Fin 4) :
    (esR *ᵥ esPerm v) i = φ * rowSign i * (fold *ᵥ v) (Fin.castAdd 4 (rowPerm i)) := by
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, esR, fold, esPerm, rowPerm, rowSign, colPerm, colSign,
      ϕ, Real.goldenRatio] <;>
    ring_nf <;> (try simp only [s5_sq, s5_cube]) <;> (try ring_nf)

/-- **The square lengths are `φ²` times those of the fold.** On the doubled roots the fold's shells are `16` and
`16ϕ²` (`par_big`, `par_small`), so the thesis's shells `4φ²` and `4` (undoubled) are Moxness's big and small
shells, in that order. -/
theorem esR_sq (v : Fin 8 → ℝ) :
    ∑ i : Fin 4, ((esR *ᵥ esPerm v) i) ^ 2 = φ ^ 2 * ∑ i : Fin 4, ((fold *ᵥ v) (Fin.castAdd 4 i)) ^ 2 := by
  simp only [Fin.sum_univ_four, esR_mulVec]
  simp [rowPerm, rowSign]
  ring_nf
  simp only [s5_sq]
  ring

/-- **The signed permutation is a symmetry of `E₈`**: it sends each of the 240 roots to a root. -/
theorem esPerm_roots : ∀ r ∈ rootRows, (List.finRange 8).map (esPerm (toV r.v)) ∈ rootRows.map Row.v := by
  decide +kernel

/-- **The quarter turn**: a quarter turn in each of the coordinate planes `(0, 4)`, `(1, 2)`, `(3, 5)`, `(6, 7)`.
Four minus signs: a signed permutation of the Weyl group of `D₈`. -/
def quarter (v : Fin 8 → ℤ) : Fin 8 → ℤ := ![-v 4, -v 2, v 1, -v 5, v 0, v 3, v 7, -v 6]

/-- Twice it is `−1`: a complex structure on `ℤ⁸`. -/
theorem quarter_quarter (v : Fin 8 → ℤ) : quarter (quarter v) = -v := by
  funext j; fin_cases j <;> simp [quarter]

theorem quarter_roots : ∀ r ∈ rootRows, (List.finRange 8).map (quarter (toV r.v)) ∈ rootRows.map Row.v := by
  decide +kernel

/-- An icosahedral rotation of the four-space, scaled by `φ`: `U₃ U₃ᵀ = φ²` (`U3_orth`). -/
noncomputable def U3 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![φ, 0, 0, 0;
     0, φ / 2, 1 / 2, φ ^ 2 / 2;
     0, -(φ ^ 2 / 2), φ / 2, 1 / 2;
     0, -(1 / 2), -(φ ^ 2 / 2), φ / 2]

theorem U3_orth : U3 * U3.transpose = φ ^ 2 • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, U3, Real.goldenRatio] <;>
    ring_nf <;> (try simp only [s5_sq]) <;> (try ring_nf)

/-- **The twin is the fold after the quarter turn**, up to the rotation `U3`: the plane of the twin (the Galois
partner, the perpendicular space) is the quarter turn of the plane of the fold. -/
theorem twin_quarter (v : Fin 8 → ℤ) (i : Fin 4) :
    (twin *ᵥ fun j => (quarter v j : ℝ)) i =
      (U3 *ᵥ fun k => (fold *ᵥ fun j => (v j : ℝ)) (Fin.castAdd 4 k)) i := by
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, Fin.sum_univ_four, twin, fold, U3, quarter, ϕ,
      Real.goldenRatio] <;>
    ring_nf <;> (try simp only [s5_sq, s5_cube]) <;> (try ring_nf)

/-- **The quarter turn on the reduced norm**: `A + Bφ` goes to `(2A + 3B) − (A + 2B) φ`, for every vector. -/
theorem quarter_AB (v : Fin 8 → ℤ) :
    Ico.A (foldIco (quarter v)) = 2 * Ico.A (foldIco v) + 3 * Ico.B (foldIco v) ∧
      Ico.B (foldIco (quarter v)) = -Ico.A (foldIco v) - 2 * Ico.B (foldIco v) := by
  constructor <;> simp [Ico.A, Ico.B, foldIco, quarter] <;> ring

/-- **The quarter turn carries the Galois conjugate square length onto the square length**, up to the unit `ϕ²`:
`|fold (quarter v)|² = ϕ² |twin v|²` for every `v` of `ℤ⁸`. The conjugation `√5 ↦ −√5` of the shell values is
done by a symmetry of the lattice. -/
theorem quarter_par (v : Fin 8 → ℤ) : Ico.par (foldIco (quarter v)) = ϕ ^ 2 * Ico.perp (foldIco v) := by
  obtain ⟨hA, hB⟩ := quarter_AB v
  rw [Ico.par, Ico.perp, hA, hB, ϕ]
  push_cast
  simp only [Real.goldenRatio, Real.goldenConj]
  ring_nf
  simp only [s5_sq, s5_cube]
  ring

/-- **The quarter turn exchanges the two shells** on the 240 roots: the big shell goes onto the small one and the
small onto the big (an isometry of `E₈` between them, not the scaling by `φ` of `small_eq_down_big`). -/
theorem quarter_shells :
    ∀ r ∈ rootRows, (Ico.A (foldIco (quarter (toV r.v))) = 32 ↔ Ico.A (image r) = 16) := by
  decide +kernel

/-! ## The paper's projection (eqs. (2)–(3)) and the twin -/

/-- **The rows 5–8 of `foldInv` are the twin rows divided by four.** -/
theorem foldInv_bottom (i : Fin 4) (j : Fin 8) : foldInv (Fin.natAdd 4 i) j = twin i j / 4 := by
  fin_cases i <;> fin_cases j <;> simp [foldInv, twin] <;> ring

/-- So the coordinates 5–8 of `foldInv v` are those of the twin of `v`, divided by four. -/
theorem foldInv_mulVec_bottom (v : Fin 8 → ℝ) (i : Fin 4) :
    (foldInv *ᵥ v) (Fin.natAdd 4 i) = (twin *ᵥ v) i / 4 := by
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, foldInv, twin] <;> ring

/-- **A vector of the coordinates 5–8, pulled back by `foldInv`, reads the twin**: for
`x = (0, 0, 0, 0, a, b, c, d)`, `(foldInv x) · v = (a, b, c, d) · (twin v) / 4`. -/
theorem vanOss_twin (a b c d : ℝ) (v : Fin 8 → ℝ) :
    (foldInv *ᵥ ![0, 0, 0, 0, a, b, c, d]) ⬝ᵥ v =
      (a * (twin *ᵥ v) 0 + b * (twin *ᵥ v) 1 + c * (twin *ᵥ v) 2 + d * (twin *ᵥ v) 3) / 4 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, foldInv, twin]
  ring

theorem s5_four : (√5 : ℝ) ^ 4 = 25 := by rw [show (√5 : ℝ) ^ 4 = ((√5) ^ 2) ^ 2 by ring, s5_sq]; norm_num

/-- The paper's eq. (2), first vector: the Van Oss (Petrie) basis of the 600-cell, put in the coordinates 5–8,
`x = (0, 0, 0, 0, −2Φ sin(2π/60), 0, 1, 0)` (the PDF's text layer garbles `2Φ sin` as "Φ2Sin"). -/
noncomputable def vanOssX : Fin 8 → ℝ := ![0, 0, 0, 0, -(2 * φ * Real.sin (2 * Real.pi / 60)), 0, 1, 0]

/-- Eq. (2), second vector: `y = (0, 0, 0, 0, 0, 2Φ sin(2π/30), 0, 2 sin(2π/15))`. -/
noncomputable def vanOssY : Fin 8 → ℝ :=
  ![0, 0, 0, 0, 0, 2 * φ * Real.sin (2 * Real.pi / 30), 0, 2 * Real.sin (2 * Real.pi / 15)]

/-- Eq. (2), third vector (the one the paper adds for 3D): `z = (0, 0, 0, 0, 1, 0, 2Φ sin(2π/60), 0)`. -/
noncomputable def vanOssZ : Fin 8 → ℝ := ![0, 0, 0, 0, 1, 0, 2 * φ * Real.sin (2 * Real.pi / 60), 0]

theorem foldInv_x (s : ℝ) : foldInv *ᵥ ![0, 0, 0, 0, -(2 * φ * s), 0, 1, 0] =
    ![s / 2, 1 / 4, 0, -(φ / 4), -(φ ^ 3 * s / 2), 1 / 4, 0, φ / 4] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, foldInv, Real.goldenRatio] <;>
    ring_nf <;> (try simp only [s5_sq, s5_cube]) <;> (try ring_nf)

theorem foldInv_y (t u : ℝ) : foldInv *ᵥ ![0, 0, 0, 0, 0, 2 * φ * t, 0, 2 * u] =
    ![0, -(φ ^ 2 * t / 2), φ * (t - u) / 2, u / 2, 0, φ ^ 2 * t / 2, φ * (t + u) / 2, u / 2] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, foldInv, Real.goldenRatio] <;>
    ring_nf <;> (try simp only [s5_sq]) <;> (try ring_nf)

theorem foldInv_z (s : ℝ) : foldInv *ᵥ ![0, 0, 0, 0, 1, 0, 2 * φ * s, 0] =
    ![(1 - φ) / 4, φ * s / 2, 0, -(φ ^ 2 * s / 2), φ ^ 2 / 4, φ * s / 2, 0, φ ^ 2 * s / 2] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, foldInv, Real.goldenRatio] <;>
    ring_nf <;> (try simp only [s5_sq]) <;> (try ring_nf)

/-- **Eq. (3), `X = H4fold⁻¹ x`**, in closed form: `(sin(2π/60)/2, 1/4, 0, −φ/4, −φ³ sin(2π/60)/2, 1/4, 0, φ/4)`.
The paper prints `0.0522642, 1/4, 0, −0.404508, −0.221395, 1/4, 0, 0.404508`. -/
theorem eq3_X : foldInv *ᵥ vanOssX = ![Real.sin (2 * Real.pi / 60) / 2, 1 / 4, 0, -(φ / 4),
    -(φ ^ 3 * Real.sin (2 * Real.pi / 60) / 2), 1 / 4, 0, φ / 4] := foldInv_x _

/-- **Eq. (3), `Y = H4fold⁻¹ y`.** The paper prints `0, −0.27216, −0.160853, 0.203368, 1/4, 0.27216, 0.497261,
0.203368`: every entry but the fifth, which is `0` (`eq3_Y_fifth`). -/
theorem eq3_Y : foldInv *ᵥ vanOssY = ![0, -(φ ^ 2 * Real.sin (2 * Real.pi / 30) / 2),
    φ * (Real.sin (2 * Real.pi / 30) - Real.sin (2 * Real.pi / 15)) / 2, Real.sin (2 * Real.pi / 15) / 2, 0,
    φ ^ 2 * Real.sin (2 * Real.pi / 30) / 2, φ * (Real.sin (2 * Real.pi / 30) + Real.sin (2 * Real.pi / 15)) / 2,
    Real.sin (2 * Real.pi / 15) / 2] := foldInv_y _ _

/-- **Eq. (3), `Z = H4fold⁻¹ z`.** The paper prints `−0.154508, 0.0845653, 0, −0.13683, 0.654508, 0.0845653, 0,
0.13683`. -/
theorem eq3_Z : foldInv *ᵥ vanOssZ = ![(1 - φ) / 4, φ * Real.sin (2 * Real.pi / 60) / 2, 0,
    -(φ ^ 2 * Real.sin (2 * Real.pi / 60) / 2), φ ^ 2 / 4, φ * Real.sin (2 * Real.pi / 60) / 2, 0,
    φ ^ 2 * Real.sin (2 * Real.pi / 60) / 2] := foldInv_z _

/-- **The fifth entry of `Y` is zero**, not the `1/4` printed in eq. (3). -/
theorem eq3_Y_fifth : (foldInv *ᵥ vanOssY) 4 = 0 := by rw [eq3_Y]; simp

/-- **The basis of eq. (3) is orthogonal.** -/
theorem eq3_orth :
    (foldInv *ᵥ vanOssX) ⬝ᵥ (foldInv *ᵥ vanOssY) = 0 ∧ (foldInv *ᵥ vanOssX) ⬝ᵥ (foldInv *ᵥ vanOssZ) = 0 ∧
      (foldInv *ᵥ vanOssY) ⬝ᵥ (foldInv *ᵥ vanOssZ) = 0 := by
  rw [eq3_X, eq3_Y, eq3_Z]
  refine ⟨?_, ?_, ?_⟩ <;> simp [dotProduct, Fin.sum_univ_eight, Real.goldenRatio] <;> ring_nf <;>
    (try simp only [s5_sq, s5_cube, s5_four]) <;> (try ring_nf)

theorem sin_sixty_pos : 0 < Real.sin (2 * Real.pi / 60) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

/-- **With the printed `1/4`, `X` and `Y` are not orthogonal**: their product is `−φ³ sin(2π/60)/8`. -/
theorem eq3_printed_not_orth :
    (foldInv *ᵥ vanOssX) ⬝ᵥ Function.update (foldInv *ᵥ vanOssY) 4 (1 / 4) ≠ 0 := by
  have key : (foldInv *ᵥ vanOssX) ⬝ᵥ Function.update (foldInv *ᵥ vanOssY) 4 (1 / 4) =
      -(φ ^ 3 * Real.sin (2 * Real.pi / 60) / 8) := by
    have h := eq3_orth.1
    rw [eq3_X, eq3_Y] at h ⊢
    simp [dotProduct, Fin.sum_univ_eight, Function.update_apply] at h ⊢
    linarith
  rw [key]
  have := sin_sixty_pos
  have := Real.goldenRatio_pos
  exact neg_ne_zero.mpr (by positivity)

/-- **On the twin the two shells change places**: `Ico.perp`, the square length of the twin, is `16` on the big
shell, -/
theorem perp_big : ∀ s ∈ big, Ico.perp (image s) = 16 := by
  intro s hs
  obtain ⟨hA, hB⟩ := big_AB s hs
  simp [Ico.perp, hA, hB]

/-- and `16φ²` on the small one (against `par_big`, `par_small`: `16` and `16ϕ²`). -/
theorem perp_small : ∀ r ∈ small, Ico.perp (image r) = 16 * φ ^ 2 := by
  intro r hr
  obtain ⟨hA, hB⟩ := small_AB r hr
  rw [Ico.perp, hA, hB]
  push_cast
  simp only [Real.goldenRatio, Real.goldenConj]
  ring_nf
  simp only [s5_sq]
  ring

/-- **On the twin the small shell is the big one times `−φ`**, both ways. On the fold it is the big one times `φ⁻¹`
(`small_eq_down_big`): `Ico.down` is multiplication by `φ − 1`, whose Galois conjugate is `ψ − 1 = −φ`. -/
theorem twin_small :
    (∀ r ∈ small, ∃ s ∈ big, ∀ i,
        (twin *ᵥ fun j => (toV r.v j : ℝ)) i = -φ * (twin *ᵥ fun j => (toV s.v j : ℝ)) i) ∧
      ∀ s ∈ big, ∃ r ∈ small, ∀ i,
        (twin *ᵥ fun j => (toV r.v j : ℝ)) i = -φ * (twin *ᵥ fun j => (toV s.v j : ℝ)) i := by
  have step : ∀ r s : Row, icoList (image r) = icoList (Ico.down (image s)) →
      ∀ i, (twin *ᵥ fun j => (toV r.v j : ℝ)) i = -φ * (twin *ᵥ fun j => (toV s.v j : ℝ)) i := by
    intro r s e i
    have h : foldIco (toV r.v) = Ico.down (foldIco (toV s.v)) := icoList_inj e
    rw [twin_coord, twin_coord, h]
    fin_cases i <;> simp [Ico.down, Real.goldenRatio, Real.goldenConj] <;> ring_nf <;>
      (try simp only [s5_sq]) <;> (try ring_nf)
  refine ⟨fun r hr => ?_, fun s hs => ?_⟩
  · obtain ⟨s, hs, e⟩ := small_eq_down_big.1 r hr
    exact ⟨s, hs, step r s e⟩
  · obtain ⟨r, hr, e⟩ := small_eq_down_big.2 s hs
    exact ⟨r, hr, step r s e⟩

/-- **So in the paper's projection the small shell is the big one times `−φ`**: on any vector of the coordinates
5–8 pulled back by `foldInv` (each of eq. (3)'s `X, Y, Z` is one, `eq3_X`, `eq3_Y`, `eq3_Z`), every point of the small
shell projects to `−φ` times a point of the big shell. This is why, in the paper's Fig. 1, the rings of the small shell
are `φ` times those of the big; that the 240 roots fall on eight rings of thirty is not proved here. -/
theorem vanOss_small :
    ∀ r ∈ small, ∃ s ∈ big, ∀ a b c d : ℝ,
      (foldInv *ᵥ ![0, 0, 0, 0, a, b, c, d]) ⬝ᵥ (fun j => (toV r.v j : ℝ)) =
        -φ * ((foldInv *ᵥ ![0, 0, 0, 0, a, b, c, d]) ⬝ᵥ (fun j => (toV s.v j : ℝ))) := by
  intro r hr
  obtain ⟨s, hs, h⟩ := twin_small.1 r hr
  refine ⟨s, hs, fun a b c d => ?_⟩
  rw [vanOss_twin, vanOss_twin, h 0, h 1, h 2, h 3]
  ring

/-! ## The golden unit: the fold's step, the Hecke step at 167, the golden tree

Tom, 2026-11-18: "any releationship to a hodge solution or heck freuqnecies and the tree we have"; "Yes, (a) and
(b)". -/

/-- The conjugate coordinates of a point of `ℤ[φ]⁴`, `aᵢ + bᵢψ` (those of `twin_coord`). -/
noncomputable def icoConj (x : Ico) : Fin 4 → ℝ :=
  ![x.a0 + x.b0 * ψ, x.a1 + x.b1 * ψ, x.a2 + x.b2 * ψ, x.a3 + x.b3 * ψ]

/-- **The golden unit**: `t² + t = 1` has exactly the two roots `ϕ = 1/φ` and `−φ`. -/
theorem golden_unit_roots (t : ℝ) : t ^ 2 + t = 1 ↔ t = ϕ ∨ t = -φ := by
  constructor
  · intro h
    have h0 : (t - ϕ) * (t + φ) = 0 := by rw [ϕ]; linear_combination h - Real.goldenRatio_sq
    rcases mul_eq_zero.mp h0 with h2 | h2
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl)
    · rw [ϕ]; linear_combination Real.goldenRatio_sq
    · linear_combination Real.goldenRatio_sq

/-- `Ico.down` multiplies the golden coordinates by `ϕ`, -/
theorem icoCoord_down (x : Ico) (i : Fin 4) : icoCoord (Ico.down x) i = ϕ * icoCoord x i := by
  fin_cases i <;> simp [icoCoord, Ico.down, ϕ, Real.goldenRatio] <;> ring_nf <;> (try simp only [s5_sq]) <;>
    (try ring_nf)

/-- and the conjugate coordinates by `−φ`: the two roots of `t² + t = 1`. -/
theorem icoConj_down (x : Ico) (i : Fin 4) : icoConj (Ico.down x) i = -φ * icoConj x i := by
  fin_cases i <;> simp [icoConj, Ico.down, Real.goldenRatio, Real.goldenConj] <;> ring_nf <;>
    (try simp only [s5_sq]) <;> (try ring_nf)

/-- **(a) The fold's step satisfies `D² + D = 1`**, on the golden and on the conjugate coordinates, -/
theorem down_golden (x : Ico) (i : Fin 4) :
    icoCoord (Ico.down (Ico.down x)) i + icoCoord (Ico.down x) i = icoCoord x i ∧
      icoConj (Ico.down (Ico.down x)) i + icoConj (Ico.down x) i = icoConj x i := by
  rw [icoCoord_down, icoCoord_down, icoConj_down, icoConj_down]
  have h1 := (golden_unit_roots ϕ).2 (Or.inl rfl)
  have h2 := (golden_unit_roots (-φ)).2 (Or.inr rfl)
  exact ⟨by linear_combination (icoCoord x i) * h1, by linear_combination (icoConj x i) * h2⟩

/-- and on the eight integers: `down (down x) + down x = x`. -/
theorem down_golden_int (x : Ico) :
    List.zipWith (· + ·) (icoList (Ico.down (Ico.down x))) (icoList (Ico.down x)) = icoList x := by
  simp [icoList, Ico.down]

/-- **(a) The Hecke half-steps at 167 satisfy the same polynomial**: on the observables of the fifteen classes odd
under the flip, with `B = (q + 1) P` the half-step, `B² + B = 1` at `q = 2` and at `q = 3` (`Flip167.golden_two`,
`golden_three`). So their eigenvalues are `ϕ` and `−φ` (`golden_unit_roots`): the factors by which the fold's step
moves the golden and the conjugate coordinates (`icoCoord_down`, `icoConj_down`). -/
theorem hecke167_golden {u : Fin 15 → ℝ} (hu : Flip167.FlipOdd u) (i : Fin 15) :
    9 * level167_two.walk.step (level167_two.walk.step u) i + 3 * level167_two.walk.step u i = u i ∧
      16 * level167_three.walk.step (level167_three.walk.step u) i + 4 * level167_three.walk.step u i = u i := by
  rw [Flip167.golden_two hu i, Flip167.golden_three hu i]
  constructor <;> ring

/-- **(a) and the two Frobenius traces at 2 of the curve of `GoldenCurve`** are the roots of `t² + t − 1`, the same
two numbers (`GoldenCurve.sumTwo_eq`, `prodTwo_eq`). -/
theorem frobenius167_golden (t : ℝ) :
    t ^ 2 - (GoldenCurve.sumTwo : ℝ) * t + (GoldenCurve.prodTwo : ℝ) = 0 ↔ t = ϕ ∨ t = -φ := by
  rw [GoldenCurve.sumTwo_eq, GoldenCurve.prodTwo_eq, ← golden_unit_roots]
  push_cast
  constructor <;> intro h <;> linarith

/-- The golden tree's weight is `ϕ²`. -/
theorem goldenWeight_eq_ϕ_sq : GoldenTree.goldenWeight = ϕ ^ 2 := by
  rw [GoldenTree.goldenWeight]
  exact (eq_inv_of_mul_eq_one_left (by rw [← mul_pow, ϕ_mul_φ, one_pow])).symm

/-- **(b) A step down the icosian ladder is a step of the golden tree**: `par`, the square length on the fold's side,
is multiplied by the golden tree's weight `u = φ⁻²` (`GoldenTree.goldenWeight`), -/
theorem par_down (x : Ico) : (Ico.down x).par = GoldenTree.goldenWeight * x.par := by
  have h := Ico.par_up (Ico.down x)
  rw [Ico.up_down] at h
  have hφ : (φ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 Real.goldenRatio_ne_zero
  rw [GoldenTree.goldenWeight, h, ← mul_assoc, inv_mul_cancel₀ hφ, one_mul]

/-- and the conjugate square length by `u⁻¹`; their product is kept. -/
theorem perp_down (x : Ico) : (Ico.down x).perp = GoldenTree.goldenWeight⁻¹ * x.perp := by
  have h := Ico.perp_up (Ico.down x)
  rw [Ico.up_down] at h
  have hψ : (φ ^ 2 * ψ ^ 2 : ℝ) = 1 := by rw [← mul_pow, Real.goldenRatio_mul_goldenConj]; norm_num
  rw [GoldenTree.goldenWeight, inv_inv, h, ← mul_assoc, hψ, one_mul]

/-- **(b) `n` steps down are `n` steps of the tree**: `par (downⁿ x) = uⁿ par x`, the factor by which the golden
tree's transfer moves the reflected form `n` steps deeper (`GoldenTree.transfer_eigenvalue`). -/
theorem par_down_iter (n : ℕ) (x : Ico) : (Ico.down^[n] x).par = GoldenTree.goldenWeight ^ n * x.par := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', par_down, ih]; ring

/-- **(b) The fold's two 600-cells are one step of the golden tree apart**: each point of the small shell has `u`
times the square length of a point of the big shell, and the ratio is `u` for every pair. -/
theorem shell_goldenWeight :
    (∀ r ∈ small, ∃ s ∈ big, Ico.par (image r) = GoldenTree.goldenWeight * Ico.par (image s)) ∧
      ∀ r ∈ small, ∀ s ∈ big, Ico.par (image r) / Ico.par (image s) = GoldenTree.goldenWeight := by
  refine ⟨fun r hr => ?_, fun r hr s hs => ?_⟩
  · obtain ⟨s, hs, e⟩ := small_eq_down_big.1 r hr
    exact ⟨s, hs, by rw [icoList_inj e, par_down]⟩
  · rw [par_small r hr, par_big s hs, goldenWeight_eq_ϕ_sq]
    ring

/-- **(b) The tree's ray correlator `uⁿ` satisfies the recursion of `Ico.three_term`**:
`u^{n+2} + uⁿ = 3 u^{n+1}`, from `u + u⁻¹ = 3` (`GoldenTree.golden_trace`). -/
theorem tree_three_term (n : ℕ) :
    GoldenTree.goldenWeight ^ (n + 2) + GoldenTree.goldenWeight ^ n = 3 * GoldenTree.goldenWeight ^ (n + 1) := by
  have h := GoldenTree.golden_trace
  have hu : GoldenTree.goldenWeight ≠ 0 := by
    rw [GoldenTree.goldenWeight]; exact inv_ne_zero (pow_ne_zero 2 Real.goldenRatio_ne_zero)
  have h2 : GoldenTree.goldenWeight ^ 2 + 1 = 3 * GoldenTree.goldenWeight := by
    field_simp at h; linear_combination h
  calc GoldenTree.goldenWeight ^ (n + 2) + GoldenTree.goldenWeight ^ n
      = GoldenTree.goldenWeight ^ n * (GoldenTree.goldenWeight ^ 2 + 1) := by ring
    _ = 3 * GoldenTree.goldenWeight ^ (n + 1) := by rw [h2]; ring

end YangMills.H4Fold
