import YMGap.CubeBridge
import YMGap.ChessRoute
import YMGap.GoldenCubeGap

/-!
# The transfer form split by a commuting projection, with the cube-fixed states labelled (2026-11-20)

## Where this comes from

`CubeBridge` asks the ratio only on the states that the top row of a transfer form reaches (`CubeRep`,
`FamilyCubeSliceGap`). Its header records what was missing: a transfer form on a spectrum adapted to the cube, with the
A₁g states labelled. Their transfer form (`TransferTrace.QuadPairs.toPairRep`) diagonalises one quadrature matrix `H`
of `heat` in an arbitrary eigenbasis (`eigenvectorUnitary`), so a degenerate eigenvalue may mix sectors and no state is
cube-fixed by construction. `SectorSum` met the same problem for the twists by giving each sector its own spectrum and
its own top. Here the sectors keep **one** spectrum and **one** top, as `CubeRep` needs.

## The mechanism

A projection `P` (`P* = P`, `P² = P`) that commutes with `H` and with the insertion `A` splits the quadrature pair into
two blocks: `H P, A P` and `H(1 − P), A(1 − P)`. Each block is positive semidefinite and is diagonalised on its own;
the spectrum is the union of the two (on `Bool × Fin d`, then on `Fin`), with one top. Then:

* the traces of the union are the traces of `H` (`trace_blocks_pow`), so it is a spectrum of their Wilson traces;
* the transfer form of the union is the normalised trace `tr(A* Hᵘ A Hᵛ)/z` (`trace_blocks_pair`, `form_eq`), so it
  is a transfer form of the same pairs;
* the weights between the blocks are `0`, so the top row reaches only its own block (`reach`);
* the excited part obeys line A's bound with the same right side (`thermal_sq_le`), so line A's chessboard input
  carries over unchanged (`CubeChess.thermal_le`).

For `P` the average of the permutation matrices of a finite group acting on the quadrature's indices with `H`, `A`
invariant (`avgProj`), every state of the `P`-block with nonzero eigenvalue has an eigenvector fixed by every move
(`fixed_of_labelled`); the states of zero eigenvalue have ratio `0`. When the vacuum lies in the `P`-block (ties go to
it, `top_true`), the labelled states are exactly the `P`-block.

## What is here

* Ring lemmas: `proj_pow_mul`, **`proj_pair`**; matrix: `Proj`, `trace_blocks_pow`, **`trace_blocks_pair`**,
  `trace_blocks_chess`.
* The group average: `moveMat`, `avgMat`, **`avgProj`** (`moveMat_mul_avgMat`, `avgMat_idem`, `star_avgMat`,
  `avgMat_comm`).
* `CubeQuad` (quadrature pairs with a commuting projection), `blockSpec`, `wB`, **`form_eq`**, `S'`, `w'`,
  **`CubeQuad.toCubeRep`** (an instance of `CubeBridge.CubeRep`, labels: the top's block), **`top_true`**,
  **`labelled_iff`**, **`fixed_of_labelled`**, `labelRatio_of_zero`, **`ratio_of_sliceRatio`** (line A's full ratio
  gives the ratio on the labels), **`thermal_sq_le`**.
* `CubeChess` (with the chessboard data), **`CubeChess.thermal_le`**, `ChessPairs.toCubeChess` (`P = 1`).
* The door: `LatticeCubeChess`, `CubeTransferGapFamily`, **`cubeSliceGapFamily_of_cubeTransfer`**,
  **`latticeCubeGapAbove_of_cubeTransfer`** (rate explicit), `CubeTransferGapAt`,
  **`jointExistenceWithGapAt_of_cubeTransferAt`**, `FamilyCubeTransferGap`,
  **`jointExistenceWithGap_of_cubeTransfer`**, **`cubeTransferGapAt_of_startAt`** (line A's start gives it, `P = 1`).
* The exponent: **`latticeCubeGapAbove_golden`** (`n` rungs per unit time on the labels → `LatticeCubeGapAbove` at
  `φ⁻ⁿ`), **`gapAboveOn_golden`** (`MixedCubeGap` at `φ⁻ⁿ`, `ℓ = 1/2`), **`cubeGap_golden`** (`CubeGap` at
  `φ^{−n/2}`), **`word_golden`** (every word, `φ^{−n/48}` per half unit on the square norm),
  **`diagonalDecay_golden`** (rate `n log φ / 48`).

## What it gives

`CubeTransferGapFamily` asks the ratio only on the states of the top's block of a quadrature pair with a commuting
projection. With `P = 1` it is line A's ratio (`cubeTransferGapAt_of_startAt`); with `P` the average of a group acting on
the indices it is the ratio on the states fixed by the group (`fixed_of_labelled`), nothing on the others.

## Not here

* **The quadrature with the cube acting on its indices.** Their quadrature (`Quad.shrink`) is a `Classical.choose`;
  nothing relates its tiles to a cube move. A quadrature whose indices the cube permutes, with `H` and `A` invariant,
  is what `avgProj` needs. `CubeTransferQuad` builds the symmetrised quadrature of a kernel on a space with a finite
  group of measure-preserving moves and proves its traces converge; what remains is the cube acting on their slice
  space with `heat` and the orbit slab invariant (see there).
* The ratio on the cube-fixed states along the family: the open mathematics.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.CubeTransfer

open YM YM.Spec Filter Matrix
open YangMills.TraceConcentration YangMills.TimeDefectRoute YangMills.TransferTrace YangMills.CubeBridge
  YangMills.CubeLattice YangMills.CubeSector YangMills.CubeGap YangMills.ChessThermal YangMills.ChessRoute YangMills.SliceGaussLaw
open scoped Topology NNReal ComplexOrder

/-! ## Ring lemmas: a projection commuting with the transfer step -/

section ring

variable {R : Type*} [Ring R]

/-- `P (H P)ᵘ = Hᵘ P` for a projection `P` commuting with `H`. -/
lemma proj_pow_mul {P H : R} (hPH : P * H = H * P) (hPP : P * P = P) (u : ℕ) :
    P * (H * P) ^ u = H ^ u * P := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [pow_succ (H * P), pow_succ H, ← mul_assoc, ih]
    calc H ^ u * P * (H * P) = H ^ u * (P * H) * P := by simp only [mul_assoc]
      _ = H ^ u * (H * P) * P := by rw [hPH]
      _ = H ^ u * H * P := by simp only [mul_assoc, hPP]

/-- `(H P)ᴺ = Hᴺ P` for `N ≥ 1`. -/
lemma proj_pow {P H : R} (hPH : P * H = H * P) (hPP : P * P = P) (N : ℕ) (hN : 0 < N) :
    (H * P) ^ N = H ^ N * P := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_lt hN
  rw [show 0 + M + 1 = M + 1 by omega, pow_succ', mul_assoc, proj_pow_mul hPH hPP, ← mul_assoc, ← pow_succ']

/-- **The pair on a block**: `(A* P)(H P)ᵘ(A P)(H P)ᵛ = A* Hᵘ A Hᵛ P` for a projection `P` commuting with `H`, `A`
and `A*`. -/
lemma proj_pair {P H A As : R} (hPH : P * H = H * P) (hPA : P * A = A * P) (hPP : P * P = P) (u v : ℕ) :
    (As * P) * (H * P) ^ u * (A * P) * (H * P) ^ v = As * H ^ u * A * H ^ v * P := by
  have hc : Commute P (H ^ v) := (show Commute P H from hPH).pow_right v
  calc (As * P) * (H * P) ^ u * (A * P) * (H * P) ^ v
      = As * (P * (H * P) ^ u) * (A * P) * (H * P) ^ v := by simp only [mul_assoc]
    _ = As * (H ^ u * P) * (A * P) * (H * P) ^ v := by rw [proj_pow_mul hPH hPP]
    _ = As * H ^ u * (P * A) * (P * (H * P) ^ v) := by simp only [mul_assoc]
    _ = As * H ^ u * (A * P) * (H ^ v * P) := by rw [hPA, proj_pow_mul hPH hPP]
    _ = As * H ^ u * A * (P * H ^ v) * P := by simp only [mul_assoc]
    _ = As * H ^ u * A * H ^ v * P := by rw [hc.eq]; simp only [mul_assoc, hPP]

/-- The complement of a projection is a projection. -/
lemma compl_idem {P : R} (hPP : P * P = P) : (1 - P) * (1 - P) = 1 - P := by
  rw [sub_mul, one_mul, mul_sub, mul_one, hPP, sub_self, sub_zero]

lemma compl_comm {P H : R} (hPH : P * H = H * P) : (1 - P) * H = H * (1 - P) := by
  rw [sub_mul, mul_sub, one_mul, mul_one, hPH]

end ring

/-! ## Matrices: the two blocks of a commuting projection -/

section matrices

variable {d : ℕ}

/-- **A projection commuting with the transfer matrix and the insertion**: `P* = P`, `P² = P`, `P H = H P`,
`P A = A P`. -/
structure Proj (H A : Matrix (Fin d) (Fin d) ℂ) where
  P : Matrix (Fin d) (Fin d) ℂ
  self_adj : star P = P
  idem : P * P = P
  comm_H : P * H = H * P
  comm_A : P * A = A * P

namespace Proj

variable {H A : Matrix (Fin d) (Fin d) ℂ} (Pj : Proj H A)

/-- The two blocks: `P` (`true`) and `1 − P` (`false`). -/
def blk (b : Bool) : Matrix (Fin d) (Fin d) ℂ := if b then Pj.P else 1 - Pj.P

lemma blk_self_adj (b : Bool) : star (Pj.blk b) = Pj.blk b := by
  cases b
  · simp only [blk, Bool.false_eq_true, if_false, star_sub, star_one, Pj.self_adj]
  · simp only [blk, if_true, Pj.self_adj]

lemma blk_idem (b : Bool) : Pj.blk b * Pj.blk b = Pj.blk b := by
  cases b
  · simp only [blk, Bool.false_eq_true, if_false]; exact compl_idem Pj.idem
  · simp only [blk, if_true]; exact Pj.idem

lemma blk_comm_H (b : Bool) : Pj.blk b * H = H * Pj.blk b := by
  cases b
  · simp only [blk, Bool.false_eq_true, if_false]; exact compl_comm Pj.comm_H
  · simp only [blk, if_true]; exact Pj.comm_H

lemma blk_comm_A (b : Bool) : Pj.blk b * A = A * Pj.blk b := by
  cases b
  · simp only [blk, Bool.false_eq_true, if_false]; exact compl_comm Pj.comm_A
  · simp only [blk, if_true]; exact Pj.comm_A

/-- `star (A Pb) = A* Pb`. -/
lemma star_blk_A (b : Bool) : star (A * Pj.blk b) = star A * Pj.blk b := by
  have h1 : star (A * Pj.blk b) = Pj.blk b * star A := by rw [star_mul, Pj.blk_self_adj]
  have h2 : star (Pj.blk b * A) = star A * Pj.blk b := by rw [star_mul, Pj.blk_self_adj]
  rw [h1, ← h2, Pj.blk_comm_A, star_mul, Pj.blk_self_adj]

/-- A block of a positive semidefinite `H` is positive semidefinite: `H Pb = Pb* H Pb`. -/
lemma blk_psd (hH : H.PosSemidef) (b : Bool) : (H * Pj.blk b).PosSemidef := by
  have e : H * Pj.blk b = (Pj.blk b)ᴴ * H * Pj.blk b := by
    rw [← Matrix.star_eq_conjTranspose, Pj.blk_self_adj, Pj.blk_comm_H, Matrix.mul_assoc, Pj.blk_idem]
  rw [e]
  exact hH.conjTranspose_mul_mul_same _

lemma sum_blk (M : Matrix (Fin d) (Fin d) ℂ) : trace (M * Pj.blk true) + trace (M * Pj.blk false) = trace M := by
  simp only [blk, if_true, Bool.false_eq_true, if_false]
  rw [← trace_add, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]

/-- **The traces of the blocks add up to the traces of `H`** (`N ≥ 1`). -/
theorem trace_blocks_pow (N : ℕ) (hN : 0 < N) :
    trace ((H * Pj.blk true) ^ N) + trace ((H * Pj.blk false) ^ N) = trace (H ^ N) := by
  rw [proj_pow (Pj.blk_comm_H true) (Pj.blk_idem true) N hN,
    proj_pow (Pj.blk_comm_H false) (Pj.blk_idem false) N hN, Pj.sum_blk]

/-- **The pairs of the blocks add up to the pair**: `Σ_b tr((A Pb)*(H Pb)ᵘ(A Pb)(H Pb)ᵛ) = tr(A* Hᵘ A Hᵛ)`. -/
theorem trace_blocks_pair (u v : ℕ) :
    trace (star (A * Pj.blk true) * (H * Pj.blk true) ^ u * (A * Pj.blk true) * (H * Pj.blk true) ^ v)
      + trace (star (A * Pj.blk false) * (H * Pj.blk false) ^ u * (A * Pj.blk false) * (H * Pj.blk false) ^ v)
      = trace (star A * H ^ u * A * H ^ v) := by
  rw [Pj.star_blk_A, Pj.star_blk_A, proj_pair (Pj.blk_comm_H true) (Pj.blk_comm_A true) (Pj.blk_idem true),
    proj_pair (Pj.blk_comm_H false) (Pj.blk_comm_A false) (Pj.blk_idem false), Pj.sum_blk]

/-- **The chessboard traces of the blocks add up**: `Σ_b tr(((A Pb)*(A Pb))²) = tr((A*A)²)`. -/
theorem trace_blocks_chess :
    trace (star (A * Pj.blk true) * (A * Pj.blk true) * (star (A * Pj.blk true) * (A * Pj.blk true)))
      + trace (star (A * Pj.blk false) * (A * Pj.blk false) * (star (A * Pj.blk false) * (A * Pj.blk false)))
      = trace (star A * A * (star A * A)) := by
  have key : ∀ b, star (A * Pj.blk b) * (A * Pj.blk b) * (star (A * Pj.blk b) * (A * Pj.blk b))
      = star A * A * (star A * A) * Pj.blk b := by
    intro b
    have hAs : Pj.blk b * star A = star A * Pj.blk b := by
      have := Pj.star_blk_A b
      rw [star_mul, Pj.blk_self_adj] at this
      exact this
    have hg : star A * Pj.blk b * (A * Pj.blk b) = star A * A * Pj.blk b := by
      calc star A * Pj.blk b * (A * Pj.blk b) = star A * ((Pj.blk b * A) * Pj.blk b) := by
            simp only [Matrix.mul_assoc]
        _ = star A * ((A * Pj.blk b) * Pj.blk b) := by rw [Pj.blk_comm_A]
        _ = star A * A * Pj.blk b := by simp only [Matrix.mul_assoc, Pj.blk_idem]
    rw [Pj.star_blk_A, hg]
    calc star A * A * Pj.blk b * (star A * A * Pj.blk b)
        = star A * A * ((Pj.blk b * star A) * (A * Pj.blk b)) := by simp only [Matrix.mul_assoc]
      _ = star A * A * (star A * Pj.blk b * (A * Pj.blk b)) := by rw [hAs]
      _ = star A * A * (star A * A * Pj.blk b) := by rw [hg]
      _ = star A * A * (star A * A) * Pj.blk b := by simp only [Matrix.mul_assoc]
  rw [key, key, Pj.sum_blk]

/-- `P (H P) = H P`: the image of `H P` is in the range of `P`. -/
lemma blk_mul_block (b : Bool) : Pj.blk b * (H * Pj.blk b) = H * Pj.blk b := by
  rw [← Matrix.mul_assoc, Pj.blk_comm_H, Matrix.mul_assoc, Pj.blk_idem]

/-- The trivial projection `P = 1`. -/
def one (H A : Matrix (Fin d) (Fin d) ℂ) : Proj H A where
  P := 1
  self_adj := star_one _
  idem := Matrix.one_mul 1
  comm_H := by rw [Matrix.one_mul, Matrix.mul_one]
  comm_A := by rw [Matrix.one_mul, Matrix.mul_one]

end Proj

end matrices

/-! ## The average over a finite group acting on the indices -/

section group

variable {d : ℕ} {Γ : Type*} [Group Γ] [MulAction Γ (Fin d)]

/-- The permutation matrix of a move: `M_g e_j = e_{g j}`. -/
def moveMat (g : Γ) : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => if g • j = i then 1 else 0

lemma moveMat_mul (g h : Γ) : (moveMat g : Matrix (Fin d) (Fin d) ℂ) * moveMat h = moveMat (g * h) := by
  ext i j
  simp only [moveMat, Matrix.mul_apply, Matrix.of_apply, mul_smul]
  rw [Finset.sum_eq_single (h • j)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

lemma star_moveMat (g : Γ) : star (moveMat g : Matrix (Fin d) (Fin d) ℂ) = moveMat g⁻¹ := by
  ext i j
  simp only [moveMat, Matrix.star_apply, Matrix.of_apply]
  have e : (g • i = j) ↔ (g⁻¹ • j = i) := by
    rw [inv_smul_eq_iff]; exact eq_comm
  by_cases h : g • i = j
  · rw [if_pos h, if_pos (e.mp h), star_one]
  · rw [if_neg h, if_neg (fun h' => h (e.mpr h')), star_zero]

/-- A matrix invariant under the moves commutes with them. -/
lemma moveMat_comm {H : Matrix (Fin d) (Fin d) ℂ} (hH : ∀ (g : Γ) i j, H (g • i) (g • j) = H i j) (g : Γ) :
    moveMat g * H = H * moveMat g := by
  ext i j
  simp only [moveMat, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (g⁻¹ • i), Finset.sum_eq_single (g • j)]
  · rw [smul_inv_smul, if_pos rfl, if_pos rfl, one_mul, mul_one, ← hH g (g⁻¹ • i) j, smul_inv_smul]
  · intro b _ hb; rw [if_neg (Ne.symm hb), mul_zero]
  · simp
  · intro b _ hb
    have : g • b ≠ i := fun h => hb (by rw [← h, inv_smul_smul])
    rw [if_neg this, zero_mul]
  · simp

variable [Fintype Γ]

/-- **The average of the moves.** -/
def avgMat : Matrix (Fin d) (Fin d) ℂ := ((Fintype.card Γ : ℂ))⁻¹ • ∑ g : Γ, moveMat g

lemma moveMat_mul_avgMat (g : Γ) : moveMat g * (avgMat (Γ := Γ) (d := d)) = avgMat (Γ := Γ) := by
  unfold avgMat
  rw [Matrix.mul_smul, Finset.mul_sum]
  congr 1
  simp_rw [moveMat_mul]
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun h => (moveMat h : Matrix (Fin d) (Fin d) ℂ))

lemma avgMat_idem : (avgMat (Γ := Γ) (d := d)) * avgMat (Γ := Γ) = avgMat (Γ := Γ) := by
  rw [show (avgMat (Γ := Γ) (d := d)) * avgMat (Γ := Γ)
      = (((Fintype.card Γ : ℂ))⁻¹ • ∑ g : Γ, moveMat g) * avgMat (Γ := Γ) from rfl]
  rw [Matrix.smul_mul, Finset.sum_mul]
  simp_rw [moveMat_mul_avgMat]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hc : ((Fintype.card Γ : ℂ))⁻¹ * (Fintype.card Γ : ℂ) = 1 :=
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [hc, one_smul]

lemma star_avgMat : star (avgMat (Γ := Γ) (d := d)) = avgMat (Γ := Γ) := by
  unfold avgMat
  rw [star_smul, star_sum, star_inv₀, star_natCast]
  simp_rw [star_moveMat]
  congr 1
  exact Equiv.sum_comp (Equiv.inv Γ) (fun h => (moveMat h : Matrix (Fin d) (Fin d) ℂ))

lemma avgMat_comm {H : Matrix (Fin d) (Fin d) ℂ} (hH : ∀ (g : Γ) i j, H (g • i) (g • j) = H i j) :
    (avgMat (Γ := Γ)) * H = H * avgMat (Γ := Γ) := by
  unfold avgMat
  rw [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
  simp_rw [moveMat_comm hH]

/-- **The projection onto the states fixed by the group**, for `H`, `A` invariant under the moves. -/
def avgProj (Γ : Type*) [Group Γ] [Fintype Γ] [MulAction Γ (Fin d)] {H A : Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ (g : Γ) i j, H (g • i) (g • j) = H i j) (hA : ∀ (g : Γ) i j, A (g • i) (g • j) = A i j) : Proj H A where
  P := avgMat (Γ := Γ)
  self_adj := star_avgMat
  idem := avgMat_idem
  comm_H := avgMat_comm hH
  comm_A := avgMat_comm hA

/-- A vector fixed by the average is fixed by every move. -/
lemma moveMat_mulVec_of_fixed {u : Fin d → ℂ} (hu : (avgMat (Γ := Γ)) *ᵥ u = u) (g : Γ) :
    (moveMat g : Matrix (Fin d) (Fin d) ℂ) *ᵥ u = u := by
  rw [← hu, Matrix.mulVec_mulVec, moveMat_mul_avgMat]

end group

/-! ## Quadrature pairs with a commuting projection, and their block spectrum -/

/-- **Quadrature pairs with a commuting projection at each step.** -/
structure CubeQuad (G : YM.Gauge) (β : ℝ) (n : YM.Lattice.Side) (k : ℕ) (P0 P1 P2 : ℝ)
    extends QuadPairs G β n k P0 P1 P2 where
  proj : ∀ j, Proj (H j) (A j)

namespace CubeQuad

variable {G : YM.Gauge} {β : ℝ} {n : YM.Lattice.Side} {k : ℕ} {P0 P1 P2 : ℝ} (Q : CubeQuad G β n k P0 P1 P2)

/-- The block `b` of the transfer matrix. -/
def Hb (j : ℕ) (b : Bool) : Matrix (Fin (Q.d j)) (Fin (Q.d j)) ℂ := Q.H j * (Q.proj j).blk b

/-- The block `b` of the insertion. -/
def Ab (j : ℕ) (b : Bool) : Matrix (Fin (Q.d j)) (Fin (Q.d j)) ℂ := Q.A j * (Q.proj j).blk b

lemma psdb (j : ℕ) (b : Bool) : (Q.Hb j b).PosSemidef := (Q.proj j).blk_psd (Q.psd j) b

/-- The eigenvalues of the two blocks, on `Bool × Fin d`. -/
def lamB (j : ℕ) (x : Bool × Fin (Q.d j)) : ℝ := (Q.psdb j x.1).1.eigenvalues x.2

lemma lamB_nonneg (j : ℕ) (x : Bool × Fin (Q.d j)) : 0 ≤ Q.lamB j x := (Q.psdb j x.1).eigenvalues_nonneg x.2

lemma sum_lamB_pow (j N : ℕ) (hN : 0 < N) : ∑ x, Q.lamB j x ^ N = (trace (Q.H j ^ N)).re := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [lamB]
  rw [← trace_pow _ (Q.psdb j true).1 N, ← trace_pow _ (Q.psdb j false).1 N, ← Complex.add_re]
  unfold Hb
  rw [(Q.proj j).trace_blocks_pow N hN]

lemma nonempty (j : ℕ) : (Finset.univ : Finset (Bool × Fin (Q.d j))).Nonempty := by
  obtain ⟨i, -⟩ := univ_nonempty_of_trace (Q.trpos j)
  exact ⟨(true, i), Finset.mem_univ _⟩

/-- **The top of the block spectrum**: in the `P`-block when the `P`-block attains the largest eigenvalue (ties go to
the `P`-block), else a largest one. -/
def topB (j : ℕ) : Bool × Fin (Q.d j) :=
  if h : ∃ i : Fin (Q.d j), ∀ x, Q.lamB j x ≤ Q.lamB j (true, i) then (true, Classical.choose h)
  else Classical.choose (Finset.exists_max_image Finset.univ (Q.lamB j) (Q.nonempty j))

lemma le_topB (j : ℕ) (x : Bool × Fin (Q.d j)) : Q.lamB j x ≤ Q.lamB j (Q.topB j) := by
  unfold topB
  split_ifs with h
  · exact Classical.choose_spec h x
  · exact (Classical.choose_spec (Finset.exists_max_image Finset.univ (Q.lamB j) (Q.nonempty j))).2 x
      (Finset.mem_univ x)

/-- **The vacuum in the `P`-block**: if the `P`-block attains the largest eigenvalue, the top is in it. -/
theorem top_true (j : ℕ) (h : ∃ i : Fin (Q.d j), ∀ x, Q.lamB j x ≤ Q.lamB j (true, i)) : (Q.topB j).1 = true := by
  unfold topB
  rw [dif_pos h]

lemma topB_pos (j : ℕ) : 0 < Q.lamB j (Q.topB j) := by
  by_contra hle
  replace hle := not_lt.mp hle
  have h1 := Q.sum_lamB_pow j 1 one_pos
  simp only [pow_one] at h1
  have : ∑ x, Q.lamB j x ≤ 0 := Finset.sum_nonpos fun x _ => (Q.le_topB j x).trans hle
  have h2 := Q.trpos j
  linarith

/-- **The block spectrum**: the eigenvalues of the two blocks, one top. -/
def blockSpec (j : ℕ) : Spectrum (Bool × Fin (Q.d j)) where
  lam := Q.lamB j
  nonneg := Q.lamB_nonneg j
  top := Q.topB j
  top_pos := Q.topB_pos j
  le_top := Q.le_topB j

/-- **The block weights**: `|B^b_{nm}|² λ_top^{R+2k}/z` inside a block, `B^b` the insertion's block in the eigenbasis
of the block `b`; `0` between the blocks. -/
def wB (j : ℕ) (x y : Bool × Fin (Q.d j)) : ℝ :=
  if x.1 = y.1 then
    ‖conjB (Q.psdb j x.1).1 (Q.Ab j x.1) y.2 x.2‖ ^ 2 * (Q.blockSpec j).lam (Q.blockSpec j).top ^ (Q.R + 2 * k)
      / Q.z j
  else 0

lemma wB_nonneg (j : ℕ) (x y : Bool × Fin (Q.d j)) : 0 ≤ Q.wB j x y := by
  unfold wB
  split_ifs
  · exact div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (Q.blockSpec j).top_pos.le _)) (Q.z_pos j).le
  · exact le_rfl

/-- One block's part of the transfer form is its normalised trace. -/
lemma block_form (j : ℕ) (b : Bool) {u v : ℕ} (huv : u + v = Q.R + 2 * k) :
    ∑ a : Fin (Q.d j), ∑ c : Fin (Q.d j),
        ‖conjB (Q.psdb j b).1 (Q.Ab j b) c a‖ ^ 2 * (Q.blockSpec j).lam (Q.blockSpec j).top ^ (Q.R + 2 * k)
          / Q.z j * (mu (Q.blockSpec j) (b, c) ^ u * mu (Q.blockSpec j) (b, a) ^ v)
      = (trace (star (Q.Ab j b) * Q.Hb j b ^ u * Q.Ab j b * Q.Hb j b ^ v)).re / Q.z j := by
  rw [re_trace_pair (Q.Hb j b) (Q.psdb j b).1 (Q.Ab j b) u v, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  have ht : (Q.blockSpec j).lam (Q.blockSpec j).top ≠ 0 := (Q.blockSpec j).top_pos.ne'
  have hz : Q.z j ≠ 0 := (Q.z_pos j).ne'
  unfold mu
  rw [← huv, div_pow, div_pow, pow_add]
  change ‖conjB (Q.psdb j b).1 (Q.Ab j b) c a‖ ^ 2 * ((Q.blockSpec j).lam (Q.blockSpec j).top ^ u *
      (Q.blockSpec j).lam (Q.blockSpec j).top ^ v) / Q.z j *
      ((Q.psdb j b).1.eigenvalues c ^ u / (Q.blockSpec j).lam (Q.blockSpec j).top ^ u *
        ((Q.psdb j b).1.eigenvalues a ^ v / (Q.blockSpec j).lam (Q.blockSpec j).top ^ v)) =
    ‖conjB (Q.psdb j b).1 (Q.Ab j b) c a‖ ^ 2 *
      ((Q.psdb j b).1.eigenvalues c ^ u * (Q.psdb j b).1.eigenvalues a ^ v) / Q.z j
  field_simp

/-- **The transfer form of the block spectrum is the normalised trace** of the pair, `u + v = R + 2k`. -/
theorem form_eq (j : ℕ) {u v : ℕ} (huv : u + v = Q.R + 2 * k) :
    form (Q.blockSpec j) (Q.wB j) u v = (trace (star (Q.A j) * Q.H j ^ u * Q.A j * Q.H j ^ v)).re / Q.z j := by
  have hpt : ∀ x y : Bool × Fin (Q.d j), Q.wB j x y * (mu (Q.blockSpec j) y ^ u * mu (Q.blockSpec j) x ^ v)
      = if x.1 = y.1 then ‖conjB (Q.psdb j x.1).1 (Q.Ab j x.1) y.2 x.2‖ ^ 2
          * (Q.blockSpec j).lam (Q.blockSpec j).top ^ (Q.R + 2 * k) / Q.z j
          * (mu (Q.blockSpec j) (x.1, y.2) ^ u * mu (Q.blockSpec j) x ^ v) else 0 := by
    intro x y
    unfold wB
    split_ifs with h
    · rcases y with ⟨b', c⟩
      simp only at h
      subst h
      rfl
    · rw [zero_mul]
  unfold form
  simp_rw [hpt]
  have hin : ∀ x : Bool × Fin (Q.d j), (∑ y : Bool × Fin (Q.d j), if x.1 = y.1 then
      ‖conjB (Q.psdb j x.1).1 (Q.Ab j x.1) y.2 x.2‖ ^ 2 * (Q.blockSpec j).lam (Q.blockSpec j).top ^ (Q.R + 2 * k)
        / Q.z j * (mu (Q.blockSpec j) (x.1, y.2) ^ u * mu (Q.blockSpec j) x ^ v) else 0)
      = ∑ c : Fin (Q.d j), ‖conjB (Q.psdb j x.1).1 (Q.Ab j x.1) c x.2‖ ^ 2
          * (Q.blockSpec j).lam (Q.blockSpec j).top ^ (Q.R + 2 * k) / Q.z j
          * (mu (Q.blockSpec j) (x.1, c) ^ u * mu (Q.blockSpec j) x ^ v) := by
    intro x
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    rcases x with ⟨b, a⟩
    cases b <;> simp
  simp_rw [hin]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Q.block_form j true huv, Q.block_form j false huv, ← add_div,
    ← Complex.add_re]
  unfold Ab Hb
  rw [(Q.proj j).trace_blocks_pair]

/-! ### On `Fin`: an instance of `CubeBridge.CubeRep` -/

/-- The number of states of the block spectrum. -/
def d' (j : ℕ) : ℕ := Fintype.card (Bool × Fin (Q.d j))

/-- The states on `Fin`. -/
def idx (j : ℕ) : Fin (Q.d' j) ≃ Bool × Fin (Q.d j) := (Fintype.equivFin _).symm

/-- **The block spectrum on `Fin`.** -/
def S' (j : ℕ) : Spectrum (Fin (Q.d' j)) where
  lam := fun i => Q.lamB j (Q.idx j i)
  nonneg := fun i => Q.lamB_nonneg j _
  top := (Q.idx j).symm (Q.topB j)
  top_pos := by simp only [Equiv.apply_symm_apply]; exact Q.topB_pos j
  le_top := fun i => by simp only [Equiv.apply_symm_apply]; exact Q.le_topB j _

/-- The block weights on `Fin`. -/
def w' (j : ℕ) (m m' : Fin (Q.d' j)) : ℝ := Q.wB j (Q.idx j m) (Q.idx j m')

lemma S'_top (j : ℕ) : Q.idx j (Q.S' j).top = Q.topB j := Equiv.apply_symm_apply _ _

lemma mu_S' (j : ℕ) (i : Fin (Q.d' j)) : mu (Q.S' j) i = mu (Q.blockSpec j) (Q.idx j i) := by
  unfold mu
  change Q.lamB j (Q.idx j i) / Q.lamB j (Q.idx j (Q.S' j).top) = Q.lamB j (Q.idx j i) / Q.lamB j (Q.topB j)
  rw [S'_top]

lemma form_S' (j : ℕ) (u v : ℕ) : form (Q.S' j) (Q.w' j) u v = form (Q.blockSpec j) (Q.wB j) u v := by
  unfold form
  simp_rw [mu_S']
  unfold w'
  rw [← Equiv.sum_comp (Q.idx j)]
  refine Finset.sum_congr rfl fun m _ => ?_
  exact Equiv.sum_comp (Q.idx j) (fun y => Q.wB j (Q.idx j m) y *
    (mu (Q.blockSpec j) y ^ u * mu (Q.blockSpec j) (Q.idx j m) ^ v))

lemma Z_S' (j N : ℕ) (hN : 0 < N) : (Q.S' j).Z N = (trace (Q.H j ^ N)).re := by
  unfold Spectrum.Z
  change ∑ i, Q.lamB j (Q.idx j i) ^ N = _
  rw [Equiv.sum_comp (Q.idx j) (fun x => Q.lamB j x ^ N), Q.sum_lamB_pow j N hN]

/-- **The transfer form of the block spectrum**: a transfer form of the same pairs. -/
def toPairRep' : PairRep G β n k P0 P1 P2 where
  d := Q.d'
  S := Q.S'
  traces := fun N hN => (Q.traces N hN).congr fun j => (Q.Z_S' j N hN).symm
  R := Q.R
  w := Q.w'
  w_nonneg := fun j m m' => Q.wB_nonneg j _ _
  tend0 := Q.tend0.congr fun j => by rw [form_S', Q.form_eq j (by ring)]
  tend1 := Q.tend1.congr fun j => by rw [form_S', Q.form_eq j (by ring)]
  tend2 := Q.tend2.congr fun j => by rw [form_S', Q.form_eq j (by ring)]

/-- The labelled states: those of the top's block. -/
def labelled (j : ℕ) (m : Fin (Q.d' j)) : Prop := (Q.idx j m).1 = (Q.topB j).1

/-- **The top row reaches only the top's block**: the weights between the blocks are `0`. -/
lemma reach (j : ℕ) (m : Fin (Q.d' j)) (h : Q.w' j (Q.S' j).top m ≠ 0) : Q.labelled j m := by
  unfold w' at h
  rw [S'_top] at h
  unfold wB at h
  unfold labelled
  split_ifs at h with hb
  · exact hb.symm
  · exact absurd rfl h

/-- **The cube-adapted transfer form**: an instance of `CubeBridge.CubeRep`, labelled by the top's block. -/
def toCubeRep : CubeRep G β n k P0 P1 P2 :=
  { Q.toPairRep' with
    A := Q.labelled
    reach := Q.reach }

/-- **With the vacuum in the `P`-block, the labelled states are the `P`-block.** -/
theorem labelled_iff (j : ℕ) (h : ∃ i : Fin (Q.d j), ∀ x, Q.lamB j x ≤ Q.lamB j (true, i)) (m : Fin (Q.d' j)) :
    Q.labelled j m ↔ (Q.idx j m).1 = true := by
  unfold labelled
  rw [Q.top_true j h]

/-- **A labelled state of the `P`-block with nonzero eigenvalue has its eigenvector in the range of `P`.** -/
theorem fixed_of_P (j : ℕ) (a : Fin (Q.d j)) (ha : Q.lamB j (true, a) ≠ 0) :
    (Q.proj j).P *ᵥ ⇑((Q.psdb j true).1.eigenvectorBasis a) = ⇑((Q.psdb j true).1.eigenvectorBasis a) := by
  set u := ⇑((Q.psdb j true).1.eigenvectorBasis a)
  have he : Q.Hb j true *ᵥ u = (Q.psdb j true).1.eigenvalues a • u := (Q.psdb j true).1.mulVec_eigenvectorBasis a
  have hP : (Q.proj j).P *ᵥ (Q.Hb j true *ᵥ u) = Q.Hb j true *ᵥ u := by
    rw [Matrix.mulVec_mulVec]
    have := (Q.proj j).blk_mul_block true
    simp only [Proj.blk, if_true] at this
    unfold Hb Proj.blk
    rw [if_pos rfl, this]
  rw [he, Matrix.mulVec_smul] at hP
  exact smul_right_injective _ ha hP

/-- A labelled state of zero eigenvalue has ratio `0`. -/
lemma labelRatio_of_zero (j : ℕ) (i : Fin (Q.d' j)) (h : Q.lamB j (Q.idx j i) = 0) {r : ℝ} (hr : 0 ≤ r) :
    (Q.S' j).lam i / (Q.S' j).lam (Q.S' j).top ≤ r := by
  change Q.lamB j (Q.idx j i) / _ ≤ r
  rw [h, zero_div]; exact hr

/-- **Line A's full ratio gives the ratio on the labelled states**: the block spectrum is a spectrum of the Wilson
traces, so `SliceRatio` applies to it. -/
theorem ratio_of_sliceRatio {r : ℝ} (h : SliceRatio G β n r) : ∀ᶠ j in atTop, Q.toCubeRep.ratio r j :=
  (h Q.d' Q.S' Q.toPairRep'.traces).mono fun _ hj i _ hi => hj i hi

/-- **The excited part of the block spectrum obeys line A's bound, with the same right side**:
`Θ_j² ≤ (re tr((A_j*A_j)²)/z_j) · (Z_j(2P)/z_j) · (p_j e^{p_j})`, `Z_j`, `p_j` those of `H_j` (`P = R + 2k`). -/
theorem thermal_sq_le (j : ℕ) :
    Q.toCubeRep.toPairRep.thermal j ^ 2 ≤
      ((trace (star (Q.A j) * Q.A j * (star (Q.A j) * Q.A j))).re / Q.z j)
        * ((Q.S' j).Z (2 * (Q.R + 2 * k)) / Q.z j)
        * ((Q.S' j).p (2 * (Q.R + 2 * k)) * Real.exp ((Q.S' j).p (2 * (Q.R + 2 * k)))) := by
  have hz := Q.z_pos j
  have h1 : Q.toCubeRep.toPairRep.thermal j ^ 2
      ≤ (∑ m, (∑ m', Q.w' j m m') ^ 2) * (Q.S' j).s (2 * (Q.R + 2 * k)) :=
    thermalPart_sq_le (Q.S' j) (Q.w' j) k Q.R
  set L := (Q.S' j).lam (Q.S' j).top ^ (Q.R + 2 * k) / Q.z j with hL
  have htopL : (Q.blockSpec j).lam (Q.blockSpec j).top = (Q.S' j).lam (Q.S' j).top := by
    change Q.lamB j (Q.topB j) = Q.lamB j (Q.idx j (Q.S' j).top); rw [S'_top]
  have hrow : ∀ x : Bool × Fin (Q.d j), ∑ y, Q.wB j x y = (∑ c, ‖conjB (Q.psdb j x.1).1 (Q.Ab j x.1) c x.2‖ ^ 2) * L := by
    intro x
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_mul]
    rcases x with ⟨b, a⟩
    cases b <;> simp [wB, hL, htopL, div_eq_mul_inv, mul_assoc]
  have hrow' : ∑ m, (∑ m', Q.w' j m m') ^ 2
      = L ^ 2 * ∑ b : Bool, ∑ a : Fin (Q.d j), (∑ c, ‖conjB (Q.psdb j b).1 (Q.Ab j b) c a‖ ^ 2) ^ 2 := by
    unfold w'
    have e1 : ∀ m, ∑ m', Q.wB j (Q.idx j m) (Q.idx j m') = ∑ y, Q.wB j (Q.idx j m) y :=
      fun m => Equiv.sum_comp (Q.idx j) _
    simp_rw [e1]
    rw [Equiv.sum_comp (Q.idx j) (fun x => (∑ y, Q.wB j x y) ^ 2), ← Fintype.sum_prod_type', Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hrow]; ring
  have hT : ∑ b : Bool, ∑ a : Fin (Q.d j), (∑ c, ‖conjB (Q.psdb j b).1 (Q.Ab j b) c a‖ ^ 2) ^ 2
      ≤ (trace (star (Q.A j) * Q.A j * (star (Q.A j) * Q.A j))).re := by
    have hb : ∀ b, ∑ a : Fin (Q.d j), (∑ c, ‖conjB (Q.psdb j b).1 (Q.Ab j b) c a‖ ^ 2) ^ 2
        ≤ (trace (star (Q.Ab j b) * Q.Ab j b * (star (Q.Ab j b) * Q.Ab j b))).re := by
      intro b
      have h := gram_diag_sq_le (conjB (Q.psdb j b).1 (Q.Ab j b))
      rwa [trace_conjB_sq] at h
    rw [Fintype.sum_bool]
    refine (add_le_add (hb true) (hb false)).trans (le_of_eq ?_)
    rw [← Complex.add_re]
    unfold Ab
    rw [(Q.proj j).trace_blocks_chess]
  have hT0 : 0 ≤ (trace (star (Q.A j) * Q.A j * (star (Q.A j) * Q.A j))).re :=
    le_trans (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun a _ => sq_nonneg _) hT
  have hL2 : ((Q.S' j).lam (Q.S' j).top ^ (Q.R + 2 * k)) ^ 2 ≤ (Q.S' j).Z (2 * (Q.R + 2 * k)) := by
    have h := (Q.S' j).top_pow_le_Z (2 * (Q.R + 2 * k))
    rwa [show (Q.S' j).lam (Q.S' j).top ^ (2 * (Q.R + 2 * k))
      = ((Q.S' j).lam (Q.S' j).top ^ (Q.R + 2 * k)) ^ 2 from by rw [← pow_mul, mul_comm]] at h
  have hs := (Q.S' j).s_le (2 * (Q.R + 2 * k))
  have hs0 := (Q.S' j).s_nonneg (2 * (Q.R + 2 * k))
  have hZ0 : 0 ≤ (Q.S' j).Z (2 * (Q.R + 2 * k)) / Q.z j := div_nonneg ((Q.S' j).Z_pos _).le hz.le
  calc Q.toCubeRep.toPairRep.thermal j ^ 2
      ≤ (∑ m, (∑ m', Q.w' j m m') ^ 2) * (Q.S' j).s (2 * (Q.R + 2 * k)) := h1
    _ = L ^ 2 * (∑ b : Bool, ∑ a : Fin (Q.d j), (∑ c, ‖conjB (Q.psdb j b).1 (Q.Ab j b) c a‖ ^ 2) ^ 2)
          * (Q.S' j).s (2 * (Q.R + 2 * k)) := by rw [hrow']
    _ ≤ L ^ 2 * (trace (star (Q.A j) * Q.A j * (star (Q.A j) * Q.A j))).re
          * (Q.S' j).s (2 * (Q.R + 2 * k)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT (sq_nonneg _)) hs0
    _ = ((trace (star (Q.A j) * Q.A j * (star (Q.A j) * Q.A j))).re / Q.z j)
          * (((Q.S' j).lam (Q.S' j).top ^ (Q.R + 2 * k)) ^ 2 / Q.z j)
          * (Q.S' j).s (2 * (Q.R + 2 * k)) := by
        rw [hL]; field_simp
    _ ≤ ((trace (star (Q.A j) * Q.A j * (star (Q.A j) * Q.A j))).re / Q.z j)
          * ((Q.S' j).Z (2 * (Q.R + 2 * k)) / Q.z j)
          * ((Q.S' j).p (2 * (Q.R + 2 * k)) * Real.exp ((Q.S' j).p (2 * (Q.R + 2 * k)))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL2 hz.le)
          (div_nonneg hT0 hz.le)) hs hs0 (mul_nonneg (div_nonneg hT0 hz.le) hZ0)

end CubeQuad

/-- **The group-fixed states**: for the projection `avgProj Γ`, a labelled state of the `P`-block with nonzero
eigenvalue has an eigenvector fixed by every move of `Γ`. -/
theorem fixed_of_labelled {G : YM.Gauge} {β : ℝ} {n : YM.Lattice.Side} {k : ℕ} {P0 P1 P2 : ℝ}
    (Q : CubeQuad G β n k P0 P1 P2) (Γ : Type*) [Group Γ] [Fintype Γ] (j : ℕ) [MulAction Γ (Fin (Q.d j))]
    (hP : (Q.proj j).P = avgMat (Γ := Γ)) (a : Fin (Q.d j)) (ha : Q.lamB j (true, a) ≠ 0) (g : Γ) :
    moveMat g *ᵥ ⇑((Q.psdb j true).1.eigenvectorBasis a) = ⇑((Q.psdb j true).1.eigenvectorBasis a) := by
  have h := Q.fixed_of_P j a ha
  rw [hP] at h
  exact moveMat_mulVec_of_fixed h g

/-! ## With the chessboard data -/

/-- **Chessboard pairs with a commuting projection.** -/
structure CubeChess (G : YM.Gauge) (β : ℝ) (n : YM.Lattice.Side) (k : ℕ) (P0 P1 P2 Ch : ℝ)
    extends ChessPairs G β n k P0 P1 P2 Ch where
  proj : ∀ j, Proj (H j) (A j)

namespace CubeChess

variable {G : YM.Gauge} {β : ℝ} {n : YM.Lattice.Side} {k : ℕ} {P0 P1 P2 Ch : ℝ}

/-- The quadrature pairs with their projection. -/
def toCubeQuad (Q : CubeChess G β n k P0 P1 P2 Ch) : CubeQuad G β n k P0 P1 P2 :=
  { Q.toQuadPairs with proj := Q.proj }

/-- **The excited part of the cube-adapted form is at most the square root of the chessboard limit times `D e^D`**
(line A's `ChessPairs.thermal_le`, on the block spectrum). -/
theorem thermal_le (Q : CubeChess G β n k P0 P1 P2 Ch) (hβ : 0 ≤ β) {ε : ℝ} (hε : 0 < ε)
    (hlt : Ch * (SliceDoubling.defect (G := G) (n := n) YM.timeAxis β n.val
        * Real.exp (SliceDoubling.defect (G := G) (n := n) YM.timeAxis β n.val)) < ε ^ 2) :
    ∀ᶠ j in atTop, Q.toCubeQuad.toCubeRep.toPairRep.thermal j ≤ ε := by
  have hn : 0 < n.val := n.pos
  have hpos1 := SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ hn
  have hpos2 := SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ (show 0 < 2 * n.val by omega)
  have ht1 : Tendsto (fun j => (Q.toCubeQuad.S' j).Z n.val) atTop
      (𝓝 (periodZ (G := G) (n := n) YM.timeAxis β n.val).re) :=
    Q.toCubeQuad.toPairRep'.traces n.val hn
  have ht2 : Tendsto (fun j => (Q.toCubeQuad.S' j).Z (2 * n.val)) atTop
      (𝓝 (periodZ (G := G) (n := n) YM.timeAxis β (2 * n.val)).re) :=
    Q.toCubeQuad.toPairRep'.traces (2 * n.val) (by omega)
  have hp : Tendsto (fun j => (Q.toCubeQuad.S' j).p n.val) atTop
      (𝓝 (SliceDoubling.defect (G := G) (n := n) YM.timeAxis β n.val)) := by
    have h := ((ht1.log hpos1.ne').const_mul 2).sub (ht2.log hpos2.ne')
    simpa [Spectrum.p, SliceDoubling.defect] using h
  have hmid : Tendsto (fun j => (Q.toCubeQuad.S' j).Z n.val / Q.z j) atTop (𝓝 1) := by
    refine Q.unit.congr fun j => ?_
    rw [Q.toCubeQuad.Z_S' j n.val hn]; rfl
  have hX := (Q.chess.mul hmid).mul (hp.mul hp.rexp)
  rw [mul_one] at hX
  filter_upwards [hX.eventually (gt_mem_nhds hlt)] with j hj
  have hsq := Q.toCubeQuad.thermal_sq_le j
  have hper : 2 * (Q.toCubeQuad.R + 2 * k) = n.val := Q.period
  rw [hper] at hsq
  have h0 : 0 ≤ Q.toCubeQuad.toCubeRep.toPairRep.thermal j :=
    thermalPart_nonneg _ _ (fun m m' => Q.toCubeQuad.wB_nonneg j _ _) _ _
  exact le_of_lt (lt_of_pow_lt_pow_left₀ 2 hε.le (hsq.trans_lt hj))

end CubeChess

/-- **Line A's chessboard pairs with the trivial projection** (`P = 1`: every state in one block). -/
def _root_.YangMills.ChessThermal.ChessPairs.toCubeChess {G : YM.Gauge} {β : ℝ} {n : YM.Lattice.Side} {k : ℕ}
    {P0 P1 P2 Ch : ℝ} (Q : ChessPairs G β n k P0 P1 P2 Ch) : CubeChess G β n k P0 P1 P2 Ch :=
  { Q with proj := fun j => Proj.one (Q.H j) (Q.A j) }

/-! ## The door -/

/-- Cube-adapted chessboard pairs of the reflected pairs of the 48 images of `(W, c)` at the lattice `x`, with the
chessboard expectation of the orbit family. -/
abbrev LatticeCubeChess {G : YM.Gauge} (C : YM.Family G) (x : ℕ × ℕ) {m : ℕ}
    (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) : Type :=
  CubeChess G (C.beta x.1 x.2) (C.side x.1 x.2) (C.S.denominator x.1).val
    (pairRe C x (orbitTests W) (orbitTests W) (orbitCoeffs c))
    (pairRe C x (orbitTests W) (fun j => shiftTest (half + half) (orbitTests W j)) (orbitCoeffs c))
    (pairRe C x (orbitTests W) (fun j => shiftTest (half + half + (half + half)) (orbitTests W j)) (orbitCoeffs c))
    (chess C (orbitTests W) (orbitCoeffs c) x.1 x.2)

/-- **The ratio on the labelled states of a cube-adapted form, at the rate `Δ`**: for the 48 images of every family of
tests, at all large lattices, cube-adapted chessboard pairs whose ratio on the labelled states (the top's block) is
eventually at most `e^{−Δa}`. -/
def CubeTransferGapFamily {G : YM.Gauge} (C : YM.Family G) (o : Extraction.Order) (Δ : ℝ) : Prop :=
  ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ),
    ∀ᶠ x in o.fuse, ∃ Q : LatticeCubeChess C x W c,
      ∀ᶠ j in atTop, Q.toCubeQuad.toCubeRep.ratio (Real.exp (-(Δ * C.S.a x.1))) j

/-- The thermal part vanishes along the family when the chessboard expectation times `D e^D` does. -/
lemma thermal_of_chessDefect {G : YM.Gauge} (C : YM.Family G) (o : Extraction.Order)
    (hβ : ∀ x : ℕ × ℕ, 0 ≤ C.beta x.1 x.2)
    (hch : ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (ε : ℝ), 0 < ε →
      ∀ᶠ x in o.fuse, chess C W c x.1 x.2 * (periodDefect C x * Real.exp (periodDefect C x)) < ε)
    {m : ℕ} (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in o.fuse, ∀ Q : LatticeCubeChess C x W c, ∀ᶠ j in atTop, Q.toCubeQuad.toCubeRep.toPairRep.thermal j ≤ ε := by
  filter_upwards [hch (orbitN m) (orbitTests W) (orbitCoeffs c) (ε ^ 2) (by positivity)] with x hx Q
  exact Q.thermal_le (hβ x) hε hx

/-- **The gap on the labelled states from the cube-adapted form**: the ratio on the labelled states at rate `Δ` and the
chessboard expectation times `D e^D` vanishing give `CubeBridge.CubeSliceGapFamily`, with the same `Δ`. -/
theorem cubeSliceGapFamily_of_cubeTransfer {G : YM.Gauge} (C : YM.Family G) (o : Extraction.Order) {Δ : ℝ}
    (hΔ : 0 < Δ) (hβ : ∀ x : ℕ × ℕ, 0 ≤ C.beta x.1 x.2)
    (hch : ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (ε : ℝ), 0 < ε →
      ∀ᶠ x in o.fuse, chess C W c x.1 x.2 * (periodDefect C x * Real.exp (periodDefect C x)) < ε)
    (h : CubeTransferGapFamily C o Δ) : CubeSliceGapFamily C o := by
  refine ⟨Δ, hΔ, fun m W c ε hε => ?_⟩
  filter_upwards [h m W c, thermal_of_chessDefect C o hβ hch W c hε] with x hx hth
  obtain ⟨Q, hQ⟩ := hx
  exact ⟨Q.toCubeQuad.toCubeRep, hQ, hth Q⟩

/-- **The lattice form of the cube-invariant gap at an explicit rate**: the ratio `e^{−Δa}` on the labelled states
gives `LatticeCubeGapAbove` at the time `ℓ + ℓ = 1` with `κ = e^{−Δ}`. -/
theorem latticeCubeGapAbove_of_cubeTransfer {G : YM.Gauge} (C : YM.Family G) (o : Extraction.Order) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hβ : ∀ x : ℕ × ℕ, 0 ≤ C.beta x.1 x.2)
    (hch : ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (ε : ℝ), 0 < ε →
      ∀ᶠ x in o.fuse, chess C W c x.1 x.2 * (periodDefect C x * Real.exp (periodDefect C x)) < ε)
    (h : CubeTransferGapFamily C o Δ) : LatticeCubeGapAbove C o (half + half) (Real.exp (-Δ)) := by
  intro m W c ε hε
  filter_upwards [h m W c, thermal_of_chessDefect C o hβ hch W c (show 0 < 4 * ε by positivity)] with x hx hth
  obtain ⟨Q, hr⟩ := hx
  have hk : Real.exp (-(Δ * C.S.a x.1)) ^ (C.S.denominator x.1).val = Real.exp (-Δ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    have hd : ((C.S.denominator x.1).val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (C.S.denominator x.1).ne_zero
    show ((C.S.denominator x.1).val : ℝ) * -(Δ * ((C.S.denominator x.1).val : ℝ)⁻¹) = -Δ
    field_simp
  exact Q.toCubeQuad.toCubeRep.gap hr hk.le (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)) (hth Q)

/-- **The input at one group**: at the families their construction returns (kernel penalty one), the time defect
vanishes and the cube-adapted form has a ratio on its labelled states at some rate `Δ > 0`. -/
def CubeTransferGapAt (g : GaugeGroup) : Prop :=
  ∀ C : YM.Family g.core, C.Makes → C.path.levels.clock.kernel.penalty = 1 →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ x in o.fuse, periodDefect C x < ε) ∧
        ∃ Δ : ℝ, 0 < Δ ∧ CubeTransferGapFamily C o Δ

/-- **`CubeBridge.CubeSliceGapAt` from the cube-adapted form at one group** (the chessboard bound `familyChessBound`
carries the time defect to the excited part). -/
theorem cubeSliceGapAt_of_cubeTransferAt (g : GaugeGroup) (hg : g.IsSimple) (h : CubeTransferGapAt g) :
    CubeSliceGapAt g := by
  intro C hmakes hpen o S F
  obtain ⟨hD, Δ, hΔ, hfam⟩ := h C hmakes hpen o S F
  exact cubeSliceGapFamily_of_cubeTransfer C o hΔ (fun x => beta_nonneg hmakes x.1 x.2)
    (PenaltyOne.chessDefectAt hg C hmakes o S F hD) hfam

/-- **The door at one group.** -/
theorem jointExistenceWithGapAt_of_cubeTransferAt (g : GaugeGroup) (hg : g.IsSimple) (h : CubeTransferGapAt g) :
    ConnectedStart.JointExistenceWithGapAt g :=
  jointExistenceWithGapAt_of_cubeSliceGapAt g hg (cubeSliceGapAt_of_cubeTransferAt g hg h)

/-- **The cube-adapted gap at every simple group (open).** -/
def FamilyCubeTransferGap : Prop := ∀ g : GaugeGroup, g.IsSimple → CubeTransferGapAt g

/-- **The door**: through `CubeBridge.jointExistenceWithGap_of_cubeSliceGap`. -/
theorem jointExistenceWithGap_of_cubeTransfer (h : FamilyCubeTransferGap) : JointExistenceWithGap :=
  jointExistenceWithGap_of_cubeSliceGap fun g hg => cubeSliceGapAt_of_cubeTransferAt g hg (h g hg)

/-- **Line A's start gives the input**, with the trivial projection (every state labelled): so the door asks no more
than line A. -/
theorem cubeTransferGapAt_of_startAt (g : GaugeGroup) (_hg : g.IsSimple) (h : ConnectedStart.StartAt g) :
    CubeTransferGapAt g := by
  intro C hmakes hpen o S F
  have hT := h C hmakes hpen o S F
  have hO := PenaltyOne.ownStartAt_of_torusStartAt C _ ((CentrelessDoors.torusStartAt_iff_const C _).mpr hT)
  have hR := PenaltyOne.periodRateAt_of_ownStartAt C hmakes _ hO
  obtain ⟨Δ, hΔ, hfam⟩ := PenaltyOne.sliceGapAt_of_periodRateAt C hmakes _ hR
  refine ⟨PenaltyOne.periodDefectAt_of_periodRateAt C _ hR, Δ, hΔ, fun m W c => ?_⟩
  filter_upwards [hfam, quarterSlab C hmakes o (orbitTests W) (orbitCoeffs c)] with x hx hq
  obtain ⟨D, b, R, hper, h4, h0, h1, h2, hch⟩ := hq
  let B := brickChess D (beta_nonneg hmakes x.1 x.2) b hper h4
  let B' : LatticeCubeChess C x W c :=
    { (B.toQuadPairs.recast h0 h1 h2) with
      period := B.period
      chess := hch ▸ B.chess
      unit := B.unit
      proj := fun j => Proj.one (B.H j) (B.A j) }
  exact ⟨B', B'.toCubeQuad.ratio_of_sliceRatio hx⟩

/-! ## The exponent: rungs of the golden ladder through the cube-adapted form -/

open YM.Word YangMills.GoldenCubeGap YangMills.BraidTime YangMills.BraidLadder YangMills.H4Fold
open scoped goldenRatio

/-- `e^{−(n log φ) a} = φ^{−n a}`: the ratio per lattice step of `n` rungs per unit time. -/
lemma exp_rate_eq_rung (n a : ℝ) : Real.exp (-(n * Real.log φ * a)) = rungFactor (n * a) := by
  unfold rungFactor; congr 1; ring

/-- **`n` rungs per unit time on the labelled states → `φ⁻ⁿ` on the lattice form at time `1`.** A ratio
`φ^{−n a}` per lattice step (rate `Δ = n log φ`) gives `LatticeCubeGapAbove` at `ℓ + ℓ = 1`, `κ = φ⁻ⁿ`. The
exponent is unchanged. -/
theorem latticeCubeGapAbove_golden {G : YM.Gauge} (C : YM.Family G) (o : Extraction.Order) {n : ℝ} (hn : 0 ≤ n)
    (hβ : ∀ x : ℕ × ℕ, 0 ≤ C.beta x.1 x.2)
    (hch : ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (ε : ℝ), 0 < ε →
      ∀ᶠ x in o.fuse, chess C W c x.1 x.2 * (periodDefect C x * Real.exp (periodDefect C x)) < ε)
    (h : CubeTransferGapFamily C o (n * Real.log φ)) : LatticeCubeGapAbove C o (half + half) (rungFactor n) := by
  have := latticeCubeGapAbove_of_cubeTransfer C o (mul_nonneg hn log_φ_pos.le) hβ hch h
  rwa [show Real.exp (-(n * Real.log φ)) = rungFactor n from rfl] at this

section final

variable {g : GaugeGroup} {C : Family g.core} {p : Extraction.Order} {S : Table C.book} (F : Final C p S)

/-- **`n` rungs on the labelled states → `φ⁻ⁿ` on the mixed cube-invariant sector at `ℓ = 1/2`** (the explicit witness
of `MixedCubeGap`). The exponent is unchanged. -/
theorem gapAboveOn_golden (hm : C.Makes) {n : ℝ} (hn : 0 ≤ n)
    (hch : ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (ε : ℝ), 0 < ε →
      ∀ᶠ x in p.fuse, chess C W c x.1 x.2 * (periodDefect C x * Real.exp (periodDefect C x)) < ε)
    (h : CubeTransferGapFamily C p (n * Real.log φ)) :
    GapAboveOn F.α.room (CubeFixed F.α.room F.room.kernel.spin) half (rungFactor n) :=
  (latticeCubeGapAbove_iff F).mp
    (latticeCubeGapAbove_golden C p hn (fun x => beta_nonneg hm x.1 x.2) hch h)

/-- `√(φ⁻ⁿ) = φ^{−n/2}`. -/
lemma sqrt_rungFactor (n : ℝ) : Real.sqrt (rungFactor n) = rungFactor (n / 2) := by
  unfold rungFactor
  rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
  congr 1; ring

/-- **`n` rungs on the labelled states → `φ^{−n/2}` on the cube-invariant sector of the selected phase** (`CubeGap`
at `ℓ = 1/2`): the square root of `CubeSector` halves the exponent. -/
theorem cubeGap_golden (hm : C.Makes) {n : ℝ} (hn : 0 < n)
    (hch : ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (ε : ℝ), 0 < ε →
      ∀ᶠ x in p.fuse, chess C W c x.1 x.2 * (periodDefect C x * Real.exp (periodDefect C x)) < ε)
    (h : CubeTransferGapFamily C p (n * Real.log φ)) :
    CubeGap F.α.leaps (F.phase.phase.states F.α.atPoint).spin half (rungFactor (n / 2)) := by
  have h1 := cubeGap_of_gapAboveOn F (by unfold half; positivity) (rungFactor_pos n) (rungFactor_lt_one hn)
    (gapAboveOn_golden F hm hn.le hch h)
  rwa [sqrt_rungFactor] at h1

/-- **`n` rungs on the labelled states → `φ^{−n/48}` per half unit of time on the square norm of every word** of the
selected phase off the vacuum (`GoldenCubeGap.golden_word_bound` at `n/2`: `(n/2)/24 = n/48`). -/
theorem word_golden (hm : C.Makes) {n : ℝ} (hn : 0 < n)
    (hch : ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (ε : ℝ), 0 < ε →
      ∀ᶠ x in p.fuse, chess C W c x.1 x.2 * (periodDefect C x * Real.exp (periodDefect C x)) < ε)
    (h : CubeTransferGapFamily C p (n * Real.log φ)) {w : C.book.Word} (hw : Positive w timeAxis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, ‖F.α.leaps.flow.E (N • half) (F.α.leaps.GNS.plant ⟨w, hw⟩)‖ ^ 2
      ≤ ‖inner ℂ F.α.leaps.omega (F.α.leaps.GNS.plant ⟨w, hw⟩)‖ ^ 2 + rungFactor (n / 48) ^ N * K := by
  have h1 := golden_word_bound F (n / 2) (cubeGap_golden F hm hn hch h) hw
  rwa [show n / 2 / 24 = n / 48 by ring] at h1

/-- **`n` rungs on the labelled states → decay of every word of the selected phase at the rate `n log φ / 48`**
(`golden_diagonalDecay` at `n/2`, `ℓ = 1/2`: `(n/2) log φ/(48 · 1/2)`). -/
theorem diagonalDecay_golden (Q : YM.OPE.Orbits.Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)
    (hm : C.Makes) {n : ℝ} (hn : 0 < n)
    (hch : ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (ε : ℝ), 0 < ε →
      ∀ᶠ x in p.fuse, chess C W c x.1 x.2 * (periodDefect C x * Real.exp (periodDefect C x)) < ε)
    (h : CubeTransferGapFamily C p (n * Real.log φ)) :
    (hierarchy F Q).DiagonalDecay starTag (n * Real.log φ / 48) := by
  have h1 := golden_diagonalDecay F Q (by unfold half; positivity) (by positivity : 0 < n / 2)
    (cubeGap_golden F hm hn hch h)
  have e : n / 2 * Real.log φ / (48 * ((half : ℝ≥0) : ℝ)) = n * Real.log φ / 48 := by
    unfold half; push_cast; ring
  rwa [e] at h1

end final

end YangMills.CubeTransfer
