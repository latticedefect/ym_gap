import YMGap.ProofPath

/-!
# The bosonic triality's colour block against `ProofPath.colourCycle` (scratch, 2026-11-21)

Moxness (2014), eq. (13) (PDF numbering; eq. (10) of the text copy), "rotating through red, green, and blue", acts on
the colour axes 6, 7, 8 (`r, g, b`) by the block, times three, `[[−2, −1, 2], [2, −1, −1], [−1, 2, −1]]`
(`printed3`; `E8Matrices.colour_blocks` checks it is rows and columns 6–8 of `E8Matrices.bos3`). `ProofPath.colourCycle`
is a third of a turn about `[111]` in their cube group, `0 ↦ 1 ↦ 2 ↦ 0` on the space axes, time fixed.

* **The match is exact for the permutation part** (`recon_eq_colourCycle`, `recon_act`): the colour block of the
  reconstruction `E8Matrices.bosA` (and `bosI`), the permutation `6 → 7 → 8 → 6`, is `colourCycle` on the axes
  `0, 1, 2` read as `6, 7, 8`, as an identity of index maps and of linear maps (in the convention of `YM.Signed.act`,
  where the entry on axis `k` moves to axis `perm k`).
* **The printed block is not a permutation** (`printed_eq`): it is `3P − J` (the cycle composed with the projection
  off `(1,1,1)`) with the `(6,6)` entry one lower. It does not act as the cube cycle even on the colour plane
  `x₀ + x₁ + x₂ = 0` (`printed_not_cycle`, witness the gluon direction `(1, −1, 0)`); with the `(6,6)` entry
  corrected it does (`corrected_on_plane`).

So the identity holds for our reconstruction and for the permutation part of the print, not for the printed
matrix itself.
-/

namespace YangMills.E8ColourMatch

open YangMills.ProofPath

/-- The colour block of `E8Matrices.bosA` and `E8Matrices.bosI` (`E8Matrices.colour_blocks`): row `j`, column `k`,
for the axes `6 + j`, `6 + k`. -/
def recon : Fin 3 → Fin 3 → ℤ := ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]

/-- The colour block of eq. (13), times three, as printed. -/
def printed3 : Fin 3 → Fin 3 → ℤ := ![![-2, -1, 2], ![2, -1, -1], ![-1, 2, -1]]

/-- The printed block with its `(6,6)` entry `−1` instead of `−2`. -/
def corrected3 : Fin 3 → Fin 3 → ℤ := ![![-1, -1, 2], ![2, -1, -1], ![-1, 2, -1]]

/-- **The index maps agree**: the 1 of the reconstruction's column `k` is in row `j` exactly when the cube group's
colour cycle sends the axis `k` to the axis `j`. -/
theorem recon_eq_colourCycle :
    ∀ j k : Fin 3, recon j k = if colourCycle.perm k.castSucc = j.castSucc then 1 else 0 := by
  decide

theorem cyclePerm_symm : ∀ i : Fin 4, cyclePerm.symm i = ![2, 0, 1, 3] i := by decide

/-- **As linear maps**: the reconstruction's colour block is `colourCycle.act` on the three space axes. -/
theorem recon_act (x : Fin 4 → ℤ) :
    ∀ j : Fin 3, ∑ k, recon j k * x k.castSucc = colourCycle.act x j.castSucc := by
  intro j
  fin_cases j <;> simp [recon, Fin.sum_univ_three, YM.Signed.act, colourCycle, cyclePerm_symm]

/-- **The printed block is `3P − J`, less one at `(6,6)`.** -/
theorem printed_eq :
    (∀ j k : Fin 3, corrected3 j k = 3 * recon j k - 1) ∧
      ∀ j k : Fin 3, printed3 j k = corrected3 j k - if j = 0 ∧ k = 0 then 1 else 0 := by
  decide

/-- **The print is not the cube cycle on the gluon direction `(1, −1, 0)`**: its `r` component is `−1/3`, the
cycle's `0`. -/
theorem printed_not_cycle :
    (∑ k, printed3 0 k * (![1, -1, 0, 0] : Fin 4 → ℤ) k.castSucc) ≠
      3 * colourCycle.act (![1, -1, 0, 0] : Fin 4 → ℤ) (0 : Fin 3).castSucc := by
  simp [printed3, Fin.sum_univ_three, YM.Signed.act, colourCycle, cyclePerm_symm]

/-- **Corrected, it is three times the cube cycle on the colour plane.** -/
theorem corrected_on_plane (x : Fin 4 → ℤ) (hx : x 0 + x 1 + x 2 = 0) :
    ∀ j : Fin 3, ∑ k, corrected3 j k * x k.castSucc = 3 * colourCycle.act x j.castSucc := by
  intro j
  fin_cases j <;> simp [corrected3, Fin.sum_univ_three, YM.Signed.act, colourCycle, cyclePerm_symm] <;> omega

end YangMills.E8ColourMatch

#print axioms YangMills.E8ColourMatch.recon_eq_colourCycle
#print axioms YangMills.E8ColourMatch.recon_act
#print axioms YangMills.E8ColourMatch.printed_eq
#print axioms YangMills.E8ColourMatch.printed_not_cycle
#print axioms YangMills.E8ColourMatch.corrected_on_plane
