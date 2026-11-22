import Mathlib
import YMGap.E8Names

/-!
# The matrices, the codes and the particles of Moxness's paper (2014), checked on `E8Names.rows`

Scratch (2026-11-21). Tom asked for "all the codes from the e8 paper", "all the particles". `YMGap/E8Names.lean`
carries appendix B of J. G. Moxness, *The 3D Visualization of E8 using an H4 Folding Matrix* (2014), rh-lean
`literature/papers/E8toH4fold.pdf`, without its particle column and without the matrices of §III. They are here.

**Equation numbers.** The PDF numbers the equations of §III and §V three higher than the text copy
`thesis_final/Refs/papers/moxness2014.md`: PDF (10) = text (7), the 3-bit structure; (11) = (8), the physics rotation;
(12) = (9), the fermionic triality; (13) = (10), the bosonic triality; (14) = (11), the basis vectors; (17) = (14) and
(18) = (15), the sign masks; (19) = (16), the example particle. The PDF's numbers are used below. Every matrix was read
from the page rendered at 200 dpi (`pdftoppm -r 200 -f 7 -l 10`) and agrees with the PDF's text layer
(`pdftotext -layout`).

## What is here, and what it settles

* **The fermionic triality (12)** (`ferm2`, twice the printed matrix). It is orthogonal of order three
  (`ferm2_orth`, `ferm2_cube`) and permutes the 240 roots (`ferm_even`, **`ferm_roots`**). Read as `M · v` (the
  matrix on the column vector), it carries **every one of the 192 fermion rows to the same particle one generation
  on**: the generation bits go `1 → 2 → 3 → 1` and the bits `a, p, s₁s₀, c₁c₀` are kept (**`ferm_generations`**),
  and the printed symbol is the same symbol with the next generation's name, bar, charge, colour, shade and spin kept
  (**`ferm_symbols`**). The 48 bosons go to bosons (`ferm_bosons`). The paper's sentence ("applying it again gives
  the 3rd generation, a 3rd time returns to the 1st") holds as stated. Read as `v · M` the generations run backwards
  (`ferm_generations_transpose`).
* **The bosonic triality (13), as printed, is not a symmetry** (`bos3`, three times the printed matrix). Its fifth
  row is zero, so it kills `e₅` (`bos3_kills_e5`); it is not of order three (`bos3_not_order_three`); exactly 26 of
  the 240 roots go to roots (`bos3_root_count`); witness: row 1 goes to a vector with an entry `1/3`
  (`bos3_witness`). **What it is** (`bos3_eq`): the reconstruction `bosA = diag(A, 1, P)` (the printed upper block
  `A`, a 1 on `e₅`, and the cyclic permutation `P` of the colour axes 6 → 7 → 8 → 6) composed with the projection
  that kills `e₅` and the colour-singlet direction `(1,1,1)` on the axes 6, 7, 8, plus one entry: the printed
  `(6,6)` entry is `−2/3` where that product has `−1/3`. `bosA` (ours, not the paper's) is of order three, orthogonal,
  and permutes the 240 roots (`bosA_cube`, `bosA_orth`, `bosA_roots`); it cycles the colour bits `r → g → b → r` of
  all 144 quark rows (`bosA_quark_colours`); it does not keep their other bits (the receipt `explore.py`, not
  checked here, finds the `p` or spin bits changed on 108 of them). The pure colour cycle
  `bosI = diag(1, 1, 1, 1, 1, P)` (also ours) keeps every other bit of the quarks and fixes the leptons
  (`bosI_quarks`, `bosI_leptons`). The paper's "86 = 22 bosonic + 64 fermionic triangles" (Fig. 12): the 64 is the
  192 fermions in orbits of three (`ferm_generations` with `ferm2_cube`); the 22 is not reproduced (in `explore.py`,
  not checked here, the bosons fall into 12 orbits of three under (12), 16 under `bosA`, 8 under `bosI`).
* **The physics rotation (11)** (`physR`, over `ℝ`, entries as printed) is orthogonal (**`physR_orth`**). It is a
  change of coordinates, not a symmetry, and does **not** map the roots to roots (the task's guess; the paper does not
  claim it): row 184 (`e₃ − e₄`, doubled `(0,0,2,−2,0,0,0,0)`) goes to a vector whose third entry is `2√2`, which is
  no entry of any row (**`phys_not_root`**).
* **The basis vectors (14)** (`basisH`, `basisV`; the stray comma in `H` read as a typo): orthogonal, of equal square
  norm `14 − 20/√3` (`basis_orth`, `basis_norms`, `basis_norm_value`).
* **The 3-bit structure (10)** (`threeBit = 4·g₀ + 2·p + a`): the eight simple-root rows `206, 194, 184, 176, 1, 169,
  170, 166` are the rows of eq. (7) (`simple_rows_srm`) and carry the 3-bits `3, 2, 3, 3, 6, 1, 1, 1` of Fig. 7
  (**`simple_threeBits`**); `g₀ = 1` exactly on the 128 half-integer roots, the fermions of generations 1 and 3, and
  the 64 integer fermions are generation 2 (`g0_iff_half`, `D8_split_gen`); on the fermions `p = 1` exactly for the
  `ν`/up-type names (`p_iff_upType`); `a` is the bar (`bar_eq_abit`).
* **The sign masks (17), (18)** (`smTable`, `sm2fpi`): the 64 masks are `0, …, 63` once each (`smTable_partition`);
  **every one of the 480 masks of appendix B is `smTable[sm2fpi[fpi]][pos(p, s₁s₀)]`, inverted (`127 − m`) exactly
  when `a = 1`** (**`masks_predicted`**): the four bits `a, p, s₁, s₀` choose the 16 masks, as §V says. The paper's
  two examples (`fpi = 1 → 5th group`, `fpi = 11 → sm2fpi = 1`) hold (`sm2fpi_examples`).
* **Eq. (19) and Fig. 13 point at two different rows** (`fig13_row`): the octonion of Fig. 13 (`fpi = 11`, mask
  `00H`) is in appendix B only at row 224 (a `d` quark, colour bits `10`), whose quantum bits in the appendix's order
  `apggsscc` are `00010010`; eq. (19) reads the same string `00010010` in the order `apccssgg`, which is row 177 (the
  `s` quark it names), whose octonions are `fpi = 17, 19`.
* **The charge formula** `Q = v·(0,0,0,−3,0,1,1,1)/3` (`charge6 v = 6Q` on doubled `v`). On the 240 roots it takes
  the values `0, ±1/3, ±2/3, ±1` **and `±4/3`** (`charge_values`): the paper's list fails on six roots, rows
  `78, 79, 80` (`+4/3`) and `177, 178, 179` (`−4/3`), all generation 2 (`charge_out_of_range`); on generations 0, 1
  and 3 it stays within `|Q| ≤ 1` (`charge_gen013`). Negation negates it, and the printed superscript too
  (`neg_symbols`). **Against the printed superscripts** it agrees on all 64 generation-1 rows (`charge_gen1`) but
  disagrees on 30 of the 48 generation-0 roots, 32 of the 64 generation-2 rows and 26 of the 64 generation-3 rows
  (`charge_mismatch_counts`): the paper's "accurate results for the generation 0 bosons and 1st and 3rd generation
  fermions" fails for generations 0 and 3; witness row 13, printed `τ̄⁺`, formula `0` (`charge_tau_witness`).
* **The particle symbols** (`symbols`, 256, aligned with `rows`, `symbols_length`): name, bar, charge superscript
  (in thirds), colour letter, shade, spin hat and hand, as printed in appendix B. Checks against the text: rows 1 and
  256 are `ν_e`, `ν̄_e` with `∧R`, rows 128 and 129 are `ν_τ`, `ν̄_τ` with `∧R` (`sym_ends`, `sym_middle`); the
  simple-root rows carry the labels of Fig. 7 (`sym_simple`); row 177 is `s`, `−1/3`, `∨L` (`sym_177`). Internal
  checks on all 256: the bar is the `a` bit (`bar_eq_abit`); the spin is the bits `s₁s₀` in the order
  `∨L, ∧R, ∧L, ∨R` (`spin_of_bits`); the colour letter is fixed by `c₁c₀` and `p` (`colour_of_bits`); the
  generation is the name's family (`gen_of_name`); negation keeps the symbol with the bar toggled and the charge
  negated, and changes the quantum bits only in `a` (`neg_symbols`).

## Sources of the symbol column

Every field but the overbar is the PDF's text layer (`scratch_e8_appendix/appendix_b.txt`), parsed by
`scratch_e8_matrices/symbols.py`; the overbar is not in the text layer and was read by eye from the pages rendered at
400 dpi, one cropped cell per row. The reading agrees with the `a` bit on all 256 rows (`bar_eq_abit`), which the
transcription did not use.

Not settled: any physics. Lisi's assignments are taken as printed; nothing here bears on the Yang–Mills construction.
-/

namespace YangMills.E8Matrices

open YangMills.E8Names

/-! ## Matrices as lists of rows -/

/-- A matrix (a list of rows) on a column vector. -/
def mulVec (M : List (List ℤ)) (v : List ℤ) : List ℤ :=
  M.map fun row => ((row.zip v).map fun p => p.1 * p.2).sum

/-- The `j`-th column. -/
def mcol (B : List (List ℤ)) (j : ℕ) : List ℤ := B.map fun row => row.getD j 0

/-- The product of two `8 × 8` matrices. -/
def mm (A B : List (List ℤ)) : List (List ℤ) :=
  A.map fun row => (List.range 8).map fun j => ((row.zip (mcol B j)).map fun p => p.1 * p.2).sum

/-- The transpose. -/
def tr (A : List (List ℤ)) : List (List ℤ) := (List.range 8).map (mcol A)

/-- The diagonal matrix with entries `d`. -/
def diagM (d : List ℤ) : List (List ℤ) :=
  (List.range 8).map fun i => (List.range 8).map fun j => if i = j then d.getD i 0 else 0

/-- `k` times the identity. -/
def scalar (k : ℤ) : List (List ℤ) := diagM (List.replicate 8 k)

/-- The sum of two matrices. -/
def madd (A B : List (List ℤ)) : List (List ℤ) := (A.zip B).map fun p => (p.1.zip p.2).map fun q => q.1 + q.2

/-- The doubled vectors of the 240 roots. -/
def rootVecs : List (List ℤ) := (rows.filter isRoot).map Row.v

/-- Every entry divisible by `k`. -/
def divAll (k : ℤ) (w : List ℤ) : Bool := w.all fun x => x % k == 0

/-- A row with nothing in it, for `getD`. -/
def row0 : Row := ⟨0, 0, 0, [], [], 0, [], [], []⟩

/-- The row numbered `n` (from 1). -/
def rowAt (n : ℕ) : Row := rows.getD (n - 1) row0

theorem rowAt_seq : (List.range' 1 256).all (fun n => (rowAt n).seq == n) = true := by decide +kernel

/-! ## The quantum bits

`E8Names.Row.qbits` is the column `0apggsscc` of appendix B: the flip bit (always 0 there), the antiparticle bit
`a`, the type bit `p`, the generation `g₁g₀`, the spin `s₁s₀`, the colour `c₁c₀`. -/

def abit (r : Row) : ℕ := r.qbits / 128 % 2
def pbit (r : Row) : ℕ := r.qbits / 64 % 2
def gen (r : Row) : ℕ := r.qbits / 16 % 4
def g0 (r : Row) : ℕ := r.qbits / 16 % 2
def spin (r : Row) : ℕ := r.qbits / 4 % 4
def colour (r : Row) : ℕ := r.qbits % 4

/-- The same bits in the order `apccssgg` of eq. (19). -/
def apccssgg (r : Row) : ℕ := 128 * abit r + 64 * pbit r + 16 * colour r + 4 * spin r + gen r

/-! ## The particle symbols of appendix B -/

/-- The printed names. `ex1`, `ex2`: the excluded `Ex₁`, `Ex₂`; `phixn`: `Φxₙ`; `eSphi`, `eTphi`: `e_Sφ`,
`e_Tφ`; `gRGbar`: `g^{r ḡ}` and so on. -/
inductive PName
  | nuE | nuMu | nuTau | e | mu | tau | u | d | c | s | t | b
  | ex1 | ex2 | phix1 | phix2 | phix3 | eSphi | eTphi | omegaL | omegaR | W | B | gRGbar | gRBbar | gGBbar
  deriving DecidableEq, Repr, Inhabited

/-- The colour letter under the name (the display colour of the paper's figures): `w y r g b o c m`, none for
the excluded rows. -/
inductive Colour | cw | cy | cr | cg | cb | co | cc | cm | cnone
  deriving DecidableEq, Repr, Inhabited

/-- The shade letter after the colour: light, dark, medium. -/
inductive Shade | sl | sd | sm | snone
  deriving DecidableEq, Repr, Inhabited

/-- The spin hat: `∧` or `∨`. -/
inductive Hat | up | down
  deriving DecidableEq, Repr, Inhabited

inductive Hand | L | R
  deriving DecidableEq, Repr, Inhabited

/-- One printed symbol: the name, the bar over it, the charge superscript in thirds (`+` is `3`, `−1/3` is `−1`),
the colour and shade letters, the spin. -/
structure Sym where
  name : PName
  bar : Bool
  q3 : ℤ
  col : Colour
  shade : Shade
  hat : Hat
  hand : Hand
  deriving DecidableEq, Repr, Inhabited

-- BEGIN GENERATED symbols
/-- The particle symbols of appendix B, row by row. -/
def symbols : List Sym := [
  ⟨.nuE, false, 0, .cw, .sl, .up, .R⟩, ⟨.ex1, true, 0, .cnone, .snone, .down, .L⟩, ⟨.ex1, true, 0, .cnone, .snone, .up, .R⟩, ⟨.ex1, true, 0, .cnone, .snone, .up, .L⟩,
  ⟨.ex1, true, 0, .cnone, .snone, .down, .R⟩, ⟨.ex2, true, 0, .cnone, .snone, .down, .L⟩, ⟨.ex2, true, 0, .cnone, .snone, .up, .R⟩, ⟨.ex2, true, 0, .cnone, .snone, .up, .L⟩,
  ⟨.ex2, true, 0, .cnone, .snone, .down, .R⟩, ⟨.nuE, false, 0, .cw, .sd, .down, .L⟩, ⟨.nuE, false, 0, .cw, .sm, .down, .R⟩, ⟨.e, false, -3, .cy, .sm, .down, .R⟩,
  ⟨.tau, true, 3, .cy, .sd, .down, .L⟩, ⟨.b, true, 1, .co, .sd, .down, .L⟩, ⟨.b, true, 1, .cc, .sd, .down, .L⟩, ⟨.b, true, 1, .cm, .sd, .down, .L⟩,
  ⟨.nuE, false, 0, .cw, .sm, .up, .L⟩, ⟨.e, false, -3, .cy, .sm, .up, .L⟩, ⟨.tau, true, 3, .cy, .sl, .up, .R⟩, ⟨.b, true, 1, .co, .sl, .up, .R⟩,
  ⟨.b, true, 1, .cc, .sl, .up, .R⟩, ⟨.b, true, 1, .cm, .sl, .up, .R⟩, ⟨.e, false, -3, .cy, .sl, .up, .R⟩, ⟨.tau, true, 3, .cy, .sm, .up, .L⟩,
  ⟨.b, true, 1, .co, .sm, .up, .L⟩, ⟨.b, true, 1, .cc, .sm, .up, .L⟩, ⟨.b, true, 1, .cm, .sm, .up, .L⟩, ⟨.tau, true, 3, .cy, .sm, .down, .R⟩,
  ⟨.b, true, 1, .co, .sm, .down, .R⟩, ⟨.b, true, 1, .cc, .sm, .down, .R⟩, ⟨.b, true, 1, .cm, .sm, .down, .R⟩, ⟨.d, true, 1, .co, .sd, .down, .L⟩,
  ⟨.d, true, 1, .cc, .sd, .down, .L⟩, ⟨.d, true, 1, .cm, .sd, .down, .L⟩, ⟨.u, false, 2, .cb, .sl, .up, .R⟩, ⟨.u, false, 2, .cg, .sl, .up, .R⟩,
  ⟨.u, false, 2, .cr, .sl, .up, .R⟩, ⟨.W, true, 0, .cb, .sm, .down, .R⟩, ⟨.eSphi, true, 0, .cr, .sm, .up, .L⟩, ⟨.eSphi, true, 0, .cb, .sd, .down, .L⟩,
  ⟨.nuMu, true, 0, .cw, .sm, .up, .L⟩, ⟨.s, false, -1, .co, .sm, .down, .R⟩, ⟨.s, false, -1, .cc, .sm, .down, .R⟩, ⟨.s, false, -1, .cm, .sm, .down, .R⟩,
  ⟨.c, true, -2, .cb, .sm, .up, .L⟩, ⟨.c, true, -2, .cg, .sm, .up, .L⟩, ⟨.c, true, -2, .cr, .sm, .up, .L⟩, ⟨.mu, false, -3, .cy, .sm, .down, .R⟩,
  ⟨.eTphi, false, 0, .cb, .sl, .up, .R⟩, ⟨.eTphi, true, 0, .cg, .sd, .down, .L⟩, ⟨.omegaR, false, 0, .cg, .sm, .down, .R⟩, ⟨.eTphi, true, 0, .cg, .sl, .up, .R⟩,
  ⟨.eSphi, true, 0, .cr, .sd, .down, .L⟩, ⟨.mu, true, 3, .cy, .sm, .up, .L⟩, ⟨.c, false, 2, .cr, .sm, .down, .R⟩, ⟨.c, false, 2, .cg, .sm, .down, .R⟩,
  ⟨.c, false, 2, .cb, .sm, .down, .R⟩, ⟨.s, true, 1, .cm, .sm, .up, .L⟩, ⟨.s, true, 1, .cc, .sm, .up, .L⟩, ⟨.s, true, 1, .co, .sm, .up, .L⟩,
  ⟨.nuMu, false, 0, .cw, .sm, .down, .R⟩, ⟨.eSphi, true, 0, .cr, .sl, .up, .R⟩, ⟨.eTphi, true, 0, .cg, .sm, .up, .L⟩, ⟨.omegaL, true, 0, .cr, .sm, .down, .R⟩,
  ⟨.mu, true, 3, .cy, .sl, .up, .R⟩, ⟨.c, false, 2, .cr, .sd, .down, .L⟩, ⟨.c, false, 2, .cg, .sd, .down, .L⟩, ⟨.c, false, 2, .cb, .sd, .down, .L⟩,
  ⟨.s, true, 1, .cm, .sl, .up, .R⟩, ⟨.s, true, 1, .cc, .sl, .up, .R⟩, ⟨.s, true, 1, .co, .sl, .up, .R⟩, ⟨.nuMu, false, 0, .cw, .sd, .down, .L⟩,
  ⟨.B, false, 0, .cb, .sm, .up, .L⟩, ⟨.mu, true, 3, .cy, .sd, .down, .L⟩, ⟨.c, false, 2, .cr, .sl, .up, .R⟩, ⟨.c, false, 2, .cg, .sl, .up, .R⟩,
  ⟨.c, false, 2, .cb, .sl, .up, .R⟩, ⟨.s, true, 1, .cm, .sd, .down, .L⟩, ⟨.s, true, 1, .cc, .sd, .down, .L⟩, ⟨.s, true, 1, .co, .sd, .down, .L⟩,
  ⟨.nuMu, false, 0, .cw, .sl, .up, .R⟩, ⟨.phix1, true, 0, .co, .sm, .up, .L⟩, ⟨.phix2, true, 0, .cc, .sm, .up, .L⟩, ⟨.phix3, true, 0, .cm, .sm, .up, .L⟩,
  ⟨.phix3, false, 0, .cm, .sd, .down, .L⟩, ⟨.phix2, false, 0, .cc, .sd, .down, .L⟩, ⟨.phix1, false, 0, .co, .sd, .down, .L⟩, ⟨.phix3, false, 0, .cm, .sl, .up, .R⟩,
  ⟨.phix2, false, 0, .cc, .sl, .up, .R⟩, ⟨.gRGbar, false, 0, .cm, .sm, .down, .R⟩, ⟨.gRBbar, false, 0, .cc, .sm, .down, .R⟩, ⟨.phix1, false, 0, .co, .sl, .up, .R⟩,
  ⟨.gGBbar, false, 0, .co, .sm, .down, .R⟩, ⟨.e, false, -3, .cy, .sd, .down, .L⟩, ⟨.nuTau, true, 0, .cw, .sm, .up, .L⟩, ⟨.t, true, -2, .cr, .sm, .up, .L⟩,
  ⟨.t, true, -2, .cg, .sm, .up, .L⟩, ⟨.t, true, -2, .cb, .sm, .up, .L⟩, ⟨.nuTau, true, 0, .cw, .sm, .down, .R⟩, ⟨.t, true, -2, .cr, .sm, .down, .R⟩,
  ⟨.t, true, -2, .cg, .sm, .down, .R⟩, ⟨.t, true, -2, .cb, .sm, .down, .R⟩, ⟨.d, true, 1, .co, .sl, .up, .R⟩, ⟨.d, true, 1, .cc, .sl, .up, .R⟩,
  ⟨.d, true, 1, .cm, .sl, .up, .R⟩, ⟨.u, false, 2, .cb, .sd, .down, .L⟩, ⟨.u, false, 2, .cg, .sd, .down, .L⟩, ⟨.u, false, 2, .cr, .sd, .down, .L⟩,
  ⟨.nuTau, true, 0, .cw, .sd, .down, .L⟩, ⟨.t, true, -2, .cr, .sd, .down, .L⟩, ⟨.t, true, -2, .cg, .sd, .down, .L⟩, ⟨.t, true, -2, .cb, .sd, .down, .L⟩,
  ⟨.d, true, 1, .co, .sm, .up, .L⟩, ⟨.d, true, 1, .cc, .sm, .up, .L⟩, ⟨.d, true, 1, .cm, .sm, .up, .L⟩, ⟨.u, false, 2, .cb, .sm, .down, .R⟩,
  ⟨.u, false, 2, .cg, .sm, .down, .R⟩, ⟨.u, false, 2, .cr, .sm, .down, .R⟩, ⟨.u, true, -2, .cr, .sm, .up, .L⟩, ⟨.u, true, -2, .cg, .sm, .up, .L⟩,
  ⟨.u, true, -2, .cb, .sm, .up, .L⟩, ⟨.d, false, -1, .cm, .sm, .down, .R⟩, ⟨.d, false, -1, .cc, .sm, .down, .R⟩, ⟨.d, false, -1, .co, .sm, .down, .R⟩,
  ⟨.t, false, 2, .cb, .sl, .up, .R⟩, ⟨.t, false, 2, .cg, .sl, .up, .R⟩, ⟨.t, false, 2, .cr, .sl, .up, .R⟩, ⟨.nuTau, false, 0, .cw, .sl, .up, .R⟩,
  ⟨.nuTau, true, 0, .cw, .sl, .up, .R⟩, ⟨.t, true, -2, .cr, .sl, .up, .R⟩, ⟨.t, true, -2, .cg, .sl, .up, .R⟩, ⟨.t, true, -2, .cb, .sl, .up, .R⟩,
  ⟨.d, true, 1, .co, .sm, .down, .R⟩, ⟨.d, true, 1, .cc, .sm, .down, .R⟩, ⟨.d, true, 1, .cm, .sm, .down, .R⟩, ⟨.u, false, 2, .cb, .sm, .up, .L⟩,
  ⟨.u, false, 2, .cg, .sm, .up, .L⟩, ⟨.u, false, 2, .cr, .sm, .up, .L⟩, ⟨.u, true, -2, .cr, .sm, .down, .R⟩, ⟨.u, true, -2, .cg, .sm, .down, .R⟩,
  ⟨.u, true, -2, .cb, .sm, .down, .R⟩, ⟨.d, false, -1, .cm, .sm, .up, .L⟩, ⟨.d, false, -1, .cc, .sm, .up, .L⟩, ⟨.d, false, -1, .co, .sm, .up, .L⟩,
  ⟨.t, false, 2, .cb, .sd, .down, .L⟩, ⟨.t, false, 2, .cg, .sd, .down, .L⟩, ⟨.t, false, 2, .cr, .sd, .down, .L⟩, ⟨.nuTau, false, 0, .cw, .sd, .down, .L⟩,
  ⟨.u, true, -2, .cr, .sd, .down, .L⟩, ⟨.u, true, -2, .cg, .sd, .down, .L⟩, ⟨.u, true, -2, .cb, .sd, .down, .L⟩, ⟨.d, false, -1, .cm, .sl, .up, .R⟩,
  ⟨.d, false, -1, .cc, .sl, .up, .R⟩, ⟨.d, false, -1, .co, .sl, .up, .R⟩, ⟨.t, false, 2, .cb, .sm, .down, .R⟩, ⟨.t, false, 2, .cg, .sm, .down, .R⟩,
  ⟨.t, false, 2, .cr, .sm, .down, .R⟩, ⟨.nuTau, false, 0, .cw, .sm, .down, .R⟩, ⟨.t, false, 2, .cb, .sm, .up, .L⟩, ⟨.t, false, 2, .cg, .sm, .up, .L⟩,
  ⟨.t, false, 2, .cr, .sm, .up, .L⟩, ⟨.nuTau, false, 0, .cw, .sm, .up, .L⟩, ⟨.e, true, 3, .cy, .sd, .down, .L⟩, ⟨.gGBbar, true, 0, .co, .sm, .down, .R⟩,
  ⟨.phix1, true, 0, .co, .sl, .up, .R⟩, ⟨.gRBbar, true, 0, .cc, .sm, .down, .R⟩, ⟨.gRGbar, true, 0, .cm, .sm, .down, .R⟩, ⟨.phix2, true, 0, .cc, .sl, .up, .R⟩,
  ⟨.phix3, true, 0, .cm, .sl, .up, .R⟩, ⟨.phix1, true, 0, .co, .sd, .down, .L⟩, ⟨.phix2, true, 0, .cc, .sd, .down, .L⟩, ⟨.phix3, true, 0, .cm, .sd, .down, .L⟩,
  ⟨.phix3, false, 0, .cm, .sm, .up, .L⟩, ⟨.phix2, false, 0, .cc, .sm, .up, .L⟩, ⟨.phix1, false, 0, .co, .sm, .up, .L⟩, ⟨.nuMu, true, 0, .cw, .sl, .up, .R⟩,
  ⟨.s, false, -1, .co, .sd, .down, .L⟩, ⟨.s, false, -1, .cc, .sd, .down, .L⟩, ⟨.s, false, -1, .cm, .sd, .down, .L⟩, ⟨.c, true, -2, .cb, .sl, .up, .R⟩,
  ⟨.c, true, -2, .cg, .sl, .up, .R⟩, ⟨.c, true, -2, .cr, .sl, .up, .R⟩, ⟨.mu, false, -3, .cy, .sd, .down, .L⟩, ⟨.B, true, 0, .cb, .sm, .up, .L⟩,
  ⟨.nuMu, true, 0, .cw, .sd, .down, .L⟩, ⟨.s, false, -1, .co, .sl, .up, .R⟩, ⟨.s, false, -1, .cc, .sl, .up, .R⟩, ⟨.s, false, -1, .cm, .sl, .up, .R⟩,
  ⟨.c, true, -2, .cb, .sd, .down, .L⟩, ⟨.c, true, -2, .cg, .sd, .down, .L⟩, ⟨.c, true, -2, .cr, .sd, .down, .L⟩, ⟨.mu, false, -3, .cy, .sl, .up, .R⟩,
  ⟨.omegaL, false, 0, .cr, .sm, .down, .R⟩, ⟨.eTphi, false, 0, .cg, .sm, .up, .L⟩, ⟨.eSphi, false, 0, .cr, .sl, .up, .R⟩, ⟨.nuMu, true, 0, .cw, .sm, .down, .R⟩,
  ⟨.s, false, -1, .co, .sm, .up, .L⟩, ⟨.s, false, -1, .cc, .sm, .up, .L⟩, ⟨.s, false, -1, .cm, .sm, .up, .L⟩, ⟨.c, true, -2, .cb, .sm, .down, .R⟩,
  ⟨.c, true, -2, .cg, .sm, .down, .R⟩, ⟨.c, true, -2, .cr, .sm, .down, .R⟩, ⟨.mu, false, -3, .cy, .sm, .up, .L⟩, ⟨.eSphi, false, 0, .cr, .sd, .down, .L⟩,
  ⟨.eTphi, false, 0, .cg, .sl, .up, .R⟩, ⟨.omegaR, true, 0, .cg, .sm, .down, .R⟩, ⟨.eTphi, false, 0, .cg, .sd, .down, .L⟩, ⟨.eTphi, true, 0, .cb, .sl, .up, .R⟩,
  ⟨.mu, true, 3, .cy, .sm, .down, .R⟩, ⟨.c, false, 2, .cr, .sm, .up, .L⟩, ⟨.c, false, 2, .cg, .sm, .up, .L⟩, ⟨.c, false, 2, .cb, .sm, .up, .L⟩,
  ⟨.s, true, 1, .cm, .sm, .down, .R⟩, ⟨.s, true, 1, .cc, .sm, .down, .R⟩, ⟨.s, true, 1, .co, .sm, .down, .R⟩, ⟨.nuMu, false, 0, .cw, .sm, .up, .L⟩,
  ⟨.eSphi, false, 0, .cb, .sd, .down, .L⟩, ⟨.eSphi, false, 0, .cr, .sm, .up, .L⟩, ⟨.W, false, 0, .cb, .sm, .down, .R⟩, ⟨.u, true, -2, .cr, .sl, .up, .R⟩,
  ⟨.u, true, -2, .cg, .sl, .up, .R⟩, ⟨.u, true, -2, .cb, .sl, .up, .R⟩, ⟨.d, false, -1, .cm, .sd, .down, .L⟩, ⟨.d, false, -1, .cc, .sd, .down, .L⟩,
  ⟨.d, false, -1, .co, .sd, .down, .L⟩, ⟨.b, false, -1, .cm, .sm, .down, .R⟩, ⟨.b, false, -1, .cc, .sm, .down, .R⟩, ⟨.b, false, -1, .co, .sm, .down, .R⟩,
  ⟨.tau, false, -3, .cy, .sm, .down, .R⟩, ⟨.b, false, -1, .cm, .sm, .up, .L⟩, ⟨.b, false, -1, .cc, .sm, .up, .L⟩, ⟨.b, false, -1, .co, .sm, .up, .L⟩,
  ⟨.tau, false, -3, .cy, .sm, .up, .L⟩, ⟨.e, true, 3, .cy, .sl, .up, .R⟩, ⟨.b, false, -1, .cm, .sl, .up, .R⟩, ⟨.b, false, -1, .cc, .sl, .up, .R⟩,
  ⟨.b, false, -1, .co, .sl, .up, .R⟩, ⟨.tau, false, -3, .cy, .sl, .up, .R⟩, ⟨.e, true, 3, .cy, .sm, .up, .L⟩, ⟨.nuE, true, 0, .cw, .sm, .up, .L⟩,
  ⟨.b, false, -1, .cm, .sd, .down, .L⟩, ⟨.b, false, -1, .cc, .sd, .down, .L⟩, ⟨.b, false, -1, .co, .sd, .down, .L⟩, ⟨.tau, false, -3, .cy, .sd, .down, .L⟩,
  ⟨.e, true, 3, .cy, .sm, .down, .R⟩, ⟨.nuE, true, 0, .cw, .sm, .down, .R⟩, ⟨.nuE, true, 0, .cw, .sd, .down, .L⟩, ⟨.ex2, false, 0, .cnone, .snone, .down, .R⟩,
  ⟨.ex2, false, 0, .cnone, .snone, .up, .L⟩, ⟨.ex2, false, 0, .cnone, .snone, .up, .R⟩, ⟨.ex2, false, 0, .cnone, .snone, .down, .L⟩, ⟨.ex1, false, 0, .cnone, .snone, .down, .R⟩,
  ⟨.ex1, false, 0, .cnone, .snone, .up, .L⟩, ⟨.ex1, false, 0, .cnone, .snone, .up, .R⟩, ⟨.ex1, false, 0, .cnone, .snone, .down, .L⟩, ⟨.nuE, true, 0, .cw, .sl, .up, .R⟩]
-- END GENERATED symbols

theorem symbols_length : symbols.length = 256 := by decide +kernel

/-- The symbol of the row numbered `n`. -/
def symAt (n : ℕ) : Sym := symbols.getD (n - 1) default

/-- The rows with their symbols. -/
def rs : List (Row × Sym) := rows.zip symbols

/-- **The first and last rows are the `∧R` electron neutrinos `ν_e`, `ν̄_e`** (§II). -/
theorem sym_ends :
    symAt 1 = ⟨.nuE, false, 0, .cw, .sl, .up, .R⟩ ∧ symAt 256 = ⟨.nuE, true, 0, .cw, .sl, .up, .R⟩ := by
  decide +kernel

/-- **Rows 128 and 129 are the `∧R` tau neutrinos `ν_τ`, `ν̄_τ`** (§II). -/
theorem sym_middle :
    symAt 128 = ⟨.nuTau, false, 0, .cw, .sl, .up, .R⟩ ∧ symAt 129 = ⟨.nuTau, true, 0, .cw, .sl, .up, .R⟩ := by
  decide +kernel

/-- The simple-root rows, nodes 1–8 of Fig. 7. -/
def simpleRootSeqs : List ℕ := [206, 194, 184, 176, 1, 169, 170, 166]

/-- They are the simple roots of eq. (7) (`E8Names.srm`), in order. -/
theorem simple_rows_srm : simpleRootSeqs.map (fun n => (rowAt n).v) = srm := by decide +kernel

/-- **The labels of Fig. 7**: `ω̄_R ∨R`, `e_Tφ ∧L`, `B̄ ∧L`, `ν̄_μ ∧R`, `ν_e ∧R`, `x̄₃Φ ∧R`, `x̄₁Φ ∨L`,
`ḡ^{r b̄} ∨R`, all of charge 0. -/
theorem sym_simple :
    simpleRootSeqs.map (fun n => ((symAt n).name, (symAt n).bar, (symAt n).q3, (symAt n).hat, (symAt n).hand)) =
      [(.omegaR, true, 0, .down, .R), (.eTphi, false, 0, .up, .L), (.B, true, 0, .up, .L),
        (.nuMu, true, 0, .up, .R), (.nuE, false, 0, .up, .R), (.phix3, true, 0, .up, .R),
        (.phix1, true, 0, .down, .L), (.gRBbar, true, 0, .down, .R)] := by
  decide +kernel

/-- Row 177, the particle of eq. (19): `s`, charge `−1/3`, `∨L`. -/
theorem sym_177 : symAt 177 = ⟨.s, false, -1, .co, .sd, .down, .L⟩ := by decide +kernel

/-- **The bar is the antiparticle bit `a`**, on all 256 rows. -/
theorem bar_eq_abit : ∀ p ∈ rs, p.2.bar = (abit p.1 == 1) := by decide +kernel

/-- The spin of the bits `s₁s₀`: `∨L, ∧R, ∧L, ∨R` (§III). -/
def spinOf : ℕ → Hat × Hand
  | 0 => (.down, .L)
  | 1 => (.up, .R)
  | 2 => (.up, .L)
  | _ => (.down, .R)

theorem spin_of_bits : ∀ p ∈ rs, (p.2.hat, p.2.hand) = spinOf (spin p.1) := by decide +kernel

/-- The colour letter of the bits `c₁c₀` and `p`. -/
def colourOf (c p : ℕ) : Colour :=
  match c, p with
  | 0, 1 => .cw | 0, _ => .cy | 1, 1 => .cr | 1, _ => .co | 2, 1 => .cg | 2, _ => .cc | _, 1 => .cb | _, _ => .cm

theorem colour_of_bits :
    ∀ p ∈ rs, p.2.col = (if has p.1 .ortho8 then .cnone else colourOf (colour p.1) (pbit p.1)) := by
  decide +kernel

/-- The generation of a name (0 for the bosons and the excluded). -/
def family : PName → ℕ
  | .nuE | .e | .u | .d => 1
  | .nuMu | .mu | .c | .s => 2
  | .nuTau | .tau | .t | .b => 3
  | _ => 0

theorem gen_of_name : ∀ p ∈ rs, gen p.1 = family p.2.name := by decide +kernel

/-- The `ν` and up-type names. -/
def upType : PName → Bool
  | .nuE | .nuMu | .nuTau | .u | .c | .t => true
  | _ => false

/-- **On the 192 fermions `p = 1` exactly for `ν` and up-type** (eq. (10): `p` is `e/d` or `ν/u`). -/
theorem p_iff_upType : ∀ p ∈ rs, isRoot p.1 = true → gen p.1 ≠ 0 → (pbit p.1 == 1) = upType p.2.name := by
  decide +kernel

/-- **Negation is the antiparticle**: the row of `−v` has the same symbol with the bar toggled and the charge
superscript negated, and its quantum bits differ from those of `v` in the bit `a` alone. -/
theorem neg_symbols :
    ∀ p ∈ rs, ∃ q ∈ rs, q.1.v = p.1.v.map (- ·) ∧ q.2 = { p.2 with bar := !p.2.bar, q3 := -p.2.q3 } ∧
      q.1.qbits = p.1.qbits ^^^ 128 := by
  decide +kernel

/-! ## The 3-bit structure, eq. (10) -/

/-- `3bit = 4 g₀ + 2 p + a`. -/
def threeBit (r : Row) : ℕ := 4 * g0 r + 2 * pbit r + abit r

/-- **The 3-bits of Fig. 7.** -/
theorem simple_threeBits : simpleRootSeqs.map (fun n => threeBit (rowAt n)) = [3, 2, 3, 3, 6, 1, 1, 1] := by
  decide +kernel

/-- **`g₀` is the half-integer roots**: boson or generation 2 when `g₀ = 0`, generation 1 or 3 when `g₀ = 1`. -/
theorem g0_iff_half : ∀ r ∈ rows, (g0 r == 1) = isHalf r.v := by decide +kernel

/-- The 112 integer roots: 48 bosons and the 64 fermions of generation 2 (§II). -/
theorem D8_split_gen :
    (rows.filter fun r => isRoot r && isD8 r.v && gen r == 0).length = 48 ∧
      (rows.filter fun r => isRoot r && isD8 r.v && gen r == 2).length = 64 ∧
        (rows.filter fun r => isHalf r.v && gen r == 1).length = 64 ∧
          (rows.filter fun r => isHalf r.v && gen r == 3).length = 64 := by
  decide +kernel

/-! ## The fermionic triality, eq. (12) -/

/-- Eq. (12), times two. -/
def ferm2 : List (List ℤ) :=
  [[-1, 1, 1, -1, 0, 0, 0, 0], [-1, 1, -1, 1, 0, 0, 0, 0], [-1, -1, 1, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, -1, -1, -1], [0, 0, 0, 0, 1, 1, -1, -1], [0, 0, 0, 0, 1, -1, 1, -1],
    [0, 0, 0, 0, 1, -1, -1, 1]]

/-- The fermionic triality on a doubled vector (`M · v`). -/
def fermImg (v : List ℤ) : List ℤ := (mulVec ferm2 v).map (· / 2)

/-- The other convention, `v · M`. -/
def fermImgT (v : List ℤ) : List ℤ := (mulVec (tr ferm2) v).map (· / 2)

theorem ferm2_orth : mm ferm2 (tr ferm2) = scalar 4 := by decide +kernel

/-- **Order three.** -/
theorem ferm2_cube : mm (mm ferm2 ferm2) ferm2 = scalar 8 := by decide +kernel

theorem ferm_even : ∀ v ∈ rootVecs, divAll 2 (mulVec ferm2 v) = true := by decide +kernel

/-- **The fermionic triality permutes the 240 roots.** -/
theorem ferm_roots : (rootVecs.map fermImg).Perm rootVecs := by decide +kernel

/-- **The generations go round** (`M · v`): every fermion row goes to the row of the next generation with the
same bits `a, p, s₁s₀, c₁c₀`. -/
theorem ferm_generations :
    ∀ r ∈ rows, isRoot r = true → gen r ≠ 0 →
      ∃ r' ∈ rows, r'.v = fermImg r.v ∧ gen r' = gen r % 3 + 1 ∧ abit r' = abit r ∧ pbit r' = pbit r ∧
        spin r' = spin r ∧ colour r' = colour r := by
  decide +kernel

/-- The next generation's name. -/
def nextName : PName → PName
  | .nuE => .nuMu | .nuMu => .nuTau | .nuTau => .nuE
  | .e => .mu | .mu => .tau | .tau => .e
  | .u => .c | .c => .t | .t => .u
  | .d => .s | .s => .b | .b => .d
  | n => n

/-- **On the printed symbols**: the same symbol, the next generation's name. -/
theorem ferm_symbols :
    ∀ p ∈ rs, isRoot p.1 = true → gen p.1 ≠ 0 →
      ∃ q ∈ rs, q.1.v = fermImg p.1.v ∧ q.2 = { p.2 with name := nextName p.2.name } := by
  decide +kernel

theorem ferm_bosons : ∀ r ∈ rows, isRoot r = true → gen r = 0 → ∃ r' ∈ rows, r'.v = fermImg r.v ∧ gen r' = 0 := by
  decide +kernel

/-- With `v · M` the generations run backwards, `1 → 3 → 2 → 1`. -/
theorem ferm_generations_transpose :
    ∀ r ∈ rows, isRoot r = true → gen r ≠ 0 → ∃ r' ∈ rows, r'.v = fermImgT r.v ∧ gen r' = (gen r + 1) % 3 + 1 := by
  decide +kernel

/-! ## The bosonic triality, eq. (13) -/

/-- Eq. (13), times three, as printed (its fifth row is zero). -/
def bos3 : List (List ℤ) :=
  [[3, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -3, 0, 0, 0, 0], [0, 3, 0, 0, 0, 0, 0, 0], [0, 0, -3, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, -2, -1, 2], [0, 0, 0, 0, 0, 2, -1, -1], [0, 0, 0, 0, 0, -1, 2, -1]]

/-- **Singular**: it kills `e₅`. -/
theorem bos3_kills_e5 : mulVec bos3 [0, 0, 0, 0, 1, 0, 0, 0] = [0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel

theorem bos3_not_order_three : mm (mm bos3 bos3) bos3 ≠ scalar 27 := by decide +kernel

/-- Row 1 (all `−½`) goes to `(−1, 1, −1, 1, 0, 1/3, 0, 0)` (doubled): not a root. -/
theorem bos3_witness :
    mulVec bos3 (rowAt 1).v = [-3, 3, -3, 3, 0, 1, 0, 0] ∧ divAll 3 (mulVec bos3 (rowAt 1).v) = false := by
  decide +kernel

/-- **26 of the 240 roots go to roots.** -/
theorem bos3_root_count :
    (rootVecs.filter fun v => divAll 3 (mulVec bos3 v) && rootVecs.contains ((mulVec bos3 v).map (· / 3))).length =
      26 := by
  decide +kernel

/-- The reconstruction (ours): the printed upper block, a 1 on `e₅`, the colour cycle `6 → 7 → 8 → 6`. -/
def bosA : List (List ℤ) :=
  [[1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0]]

/-- The pure colour cycle (ours). -/
def bosI : List (List ℤ) :=
  [[1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0]]

/-- Three times the projection killing `e₅` and `(0,0,0,0,0,1,1,1)`. -/
def proj3 : List (List ℤ) :=
  [[3, 0, 0, 0, 0, 0, 0, 0], [0, 3, 0, 0, 0, 0, 0, 0], [0, 0, 3, 0, 0, 0, 0, 0], [0, 0, 0, 3, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 2, -1, -1], [0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, -1, -1, 2]]

/-- The one entry where the print differs from that product: `(6,6)`. -/
def typo : List (List ℤ) := (List.range 8).map fun i => (List.range 8).map fun j => if i = 5 ∧ j = 5 then -1 else 0

/-- **What the printed matrix is**: `3 · (13) = bosA · (3 · projection) + typo`. -/
theorem bos3_eq : bos3 = madd (mm bosA proj3) typo := by decide +kernel

/-- The colour blocks (rows and columns 6–8) of `bosA`, `bosI` and the print, for `E8ColourMatch.lean`. -/
theorem colour_blocks :
    (bosA.drop 5).map (·.drop 5) = [[0, 0, 1], [1, 0, 0], [0, 1, 0]] ∧
      (bosI.drop 5).map (·.drop 5) = [[0, 0, 1], [1, 0, 0], [0, 1, 0]] ∧
        (bos3.drop 5).map (·.drop 5) = [[-2, -1, 2], [2, -1, -1], [-1, 2, -1]] := by
  decide +kernel

theorem bosA_cube : mm (mm bosA bosA) bosA = scalar 1 := by decide +kernel
theorem bosA_orth : mm bosA (tr bosA) = scalar 1 := by decide +kernel
theorem bosA_roots : (rootVecs.map (mulVec bosA)).Perm rootVecs := by decide +kernel

/-- `bosA` cycles the colour bits of the 144 quarks, `r → g → b → r`. -/
theorem bosA_quark_colours :
    ∀ r ∈ rows, isRoot r = true → gen r ≠ 0 → colour r ≠ 0 →
      ∃ r' ∈ rows, r'.v = mulVec bosA r.v ∧ colour r' = colour r % 3 + 1 := by
  decide +kernel

theorem bosI_cube : mm (mm bosI bosI) bosI = scalar 1 := by decide +kernel
theorem bosI_roots : (rootVecs.map (mulVec bosI)).Perm rootVecs := by decide +kernel

/-- **The pure colour cycle**: each quark to the same quark in the next colour, every other bit kept. -/
theorem bosI_quarks :
    ∀ r ∈ rows, isRoot r = true → gen r ≠ 0 → colour r ≠ 0 →
      ∃ r' ∈ rows, r'.v = mulVec bosI r.v ∧ colour r' = colour r % 3 + 1 ∧ abit r' = abit r ∧
        pbit r' = pbit r ∧ gen r' = gen r ∧ spin r' = spin r := by
  decide +kernel

theorem bosI_leptons : ∀ r ∈ rows, isRoot r = true → gen r ≠ 0 → colour r = 0 → mulVec bosI r.v = r.v := by
  decide +kernel

/-! ## The physics rotation, eq. (11), and the basis vectors, eq. (14) -/

/-- Eq. (11), as printed. -/
noncomputable def physR : Matrix (Fin 8) (Fin 8) ℝ :=
  !![1, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 1 / Real.sqrt 2, -1 / Real.sqrt 2, 0, 0, 0, 0;
     0, 0, 1 / Real.sqrt 2, 1 / Real.sqrt 2, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3;
     0, 0, 0, 0, 0, -1 / Real.sqrt 2, 1 / Real.sqrt 2, 0;
     0, 0, 0, 0, 0, -1 / Real.sqrt 6, -1 / Real.sqrt 6, Real.sqrt (2 / 3)]

/-- **The physics rotation is orthogonal.** -/
theorem physR_orth : physR * physR.transpose = 1 := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have h3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  have s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have r6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have r23 : Real.sqrt (2 / 3) = Real.sqrt 2 / Real.sqrt 3 := Real.sqrt_div' 2 (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_eight, physR, r6, r23] <;>
    field_simp <;> nlinarith [s2, s3]

/-- A doubled vector as a real vector. -/
def vecR (v : List ℤ) : Fin 8 → ℝ := fun i => ((v.getD i 0 : ℤ) : ℝ)

theorem row184_v : (rowAt 184).v = [0, 0, 2, -2, 0, 0, 0, 0] := by decide +kernel

theorem phys_row184 : (Matrix.mulVec physR (vecR (rowAt 184).v)) 2 = 2 * Real.sqrt 2 := by
  rw [row184_v]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, physR, vecR]
  field_simp
  nlinarith [hs]

/-- **The physics rotation does not map roots to roots**: the image of row 184 is no row's vector (its third
entry is `2√2`). -/
theorem phys_not_root : ∀ r ∈ rows, Matrix.mulVec physR (vecR (rowAt 184).v) ≠ vecR r.v := by
  intro r _ h
  have h2 := congrFun h 2
  rw [phys_row184] at h2
  have hirr : Irrational (2 * Real.sqrt 2) := by
    simpa using irrational_sqrt_two.natCast_mul (m := 2) (by norm_num)
  exact hirr.ne_int _ h2

/-- Eq. (14), `H` (the comma before `√2` read as a typo). -/
noncomputable def basisH : Fin 8 → ℝ :=
  ![2 - 4 / Real.sqrt 3, 0, 0, Real.sqrt 2 - Real.sqrt (2 / 3), 0, 0, Real.sqrt 2, 0]

/-- Eq. (14), `V`. -/
noncomputable def basisV : Fin 8 → ℝ :=
  ![0, 4 / Real.sqrt 3 - 2, Real.sqrt (2 / 3) - Real.sqrt 2, 0, 0, 0, 0, -Real.sqrt 2]

theorem basis_orth : dotProduct basisH basisV = 0 := by
  simp [dotProduct, Fin.sum_univ_eight, basisH, basisV]

theorem basis_norms : dotProduct basisH basisH = dotProduct basisV basisV := by
  simp [dotProduct, Fin.sum_univ_eight, basisH, basisV]; ring

theorem basis_norm_value : dotProduct basisH basisH = 14 - 20 / Real.sqrt 3 := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have h3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  have s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have r23 : Real.sqrt (2 / 3) = Real.sqrt 2 / Real.sqrt 3 := Real.sqrt_div' 2 (by norm_num)
  simp [dotProduct, Fin.sum_univ_eight, basisH, r23]
  field_simp
  nlinarith [s2, s3]

/-! ## The charge formula (§II) -/

/-- `(0, 0, 0, −3, 0, 1, 1, 1)`. -/
def chargeW : List ℤ := [0, 0, 0, -3, 0, 1, 1, 1]

/-- Six times the charge `Q = v · (0,0,0,−3,0,1,1,1)/3` of the vertex with doubled vector `v`. -/
def charge6 (v : List ℤ) : ℤ := ((v.zip chargeW).map fun p => p.1 * p.2).sum

/-- **The values on the 240 roots**: `6Q ∈ {−8, −6, …, 8}`, with these multiplicities; so `Q` takes `0, ±1/3,
±2/3, ±1` and `±4/3`. -/
theorem charge_values :
    [-8, -6, -4, -2, 0, 2, 4, 6, 8].map (fun q => (rootVecs.filter (charge6 · == q)).length) =
      [3, 16, 30, 48, 46, 48, 30, 16, 3] ∧ rootVecs.length = 240 := by
  decide +kernel

/-- **`|Q| = 4/3` on six roots, all of generation 2.** -/
theorem charge_out_of_range :
    (rows.filter fun r => isRoot r && 6 < (charge6 r.v).natAbs).map (fun r => (r.seq, charge6 r.v, gen r)) =
      [(78, 8, 2), (79, 8, 2), (80, 8, 2), (177, -8, 2), (178, -8, 2), (179, -8, 2)] := by
  decide +kernel

theorem charge_gen013 : ∀ r ∈ rows, isRoot r = true → gen r ≠ 2 → (charge6 r.v).natAbs ≤ 6 := by decide +kernel

/-- **The formula is the printed charge on all 64 rows of generation 1.** -/
theorem charge_gen1 : ∀ p ∈ rs, isRoot p.1 = true → gen p.1 = 1 → charge6 p.1.v = 2 * p.2.q3 := by
  decide +kernel

/-- **Disagreements with the printed charge**, by generation 0, 1, 2, 3 (of 48, 64, 64, 64 roots). -/
theorem charge_mismatch_counts :
    [0, 1, 2, 3].map (fun g => (rs.filter fun p => isRoot p.1 && gen p.1 == g && charge6 p.1.v != 2 * p.2.q3).length) =
      [30, 0, 32, 26] := by
  decide +kernel

/-- Row 13: printed `τ̄⁺` (generation 3), the formula gives `0`. -/
theorem charge_tau_witness :
    symAt 13 = ⟨.tau, true, 3, .cy, .sd, .down, .L⟩ ∧ gen (rowAt 13) = 3 ∧ charge6 (rowAt 13).v = 0 := by
  decide +kernel

/-! ## The sign masks, eqs. (17), (18) -/

/-- Eq. (17): the eight groups of eight 7-bit sign masks. -/
def smTable : List (List ℕ) :=
  [[0x00, 0x07, 0x19, 0x1E, 0x2A, 0x2D, 0x33, 0x34], [0x01, 0x06, 0x18, 0x1F, 0x2B, 0x2C, 0x32, 0x35],
    [0x02, 0x05, 0x1B, 0x1C, 0x28, 0x2F, 0x31, 0x36], [0x03, 0x04, 0x1A, 0x1D, 0x29, 0x2E, 0x30, 0x37],
    [0x08, 0x0F, 0x11, 0x16, 0x22, 0x25, 0x3B, 0x3C], [0x09, 0x0E, 0x10, 0x17, 0x23, 0x24, 0x3A, 0x3D],
    [0x0A, 0x0D, 0x13, 0x14, 0x20, 0x27, 0x39, 0x3E], [0x0B, 0x0C, 0x12, 0x15, 0x21, 0x26, 0x38, 0x3F]]

/-- Eq. (18): the group of each of the 30 Fano planes. -/
def sm2fpi : List ℕ := [5, 8, 4, 3, 7, 6, 3, 2, 6, 5, 1, 4, 6, 7, 3, 3, 8, 6, 3, 1, 6, 6, 2, 3, 5, 8, 4, 3, 7, 6]

theorem smTable_partition : smTable.flatten.Perm (List.range 64) ∧ sm2fpi.length = 30 := by decide +kernel

/-- The paper's examples: `fpi = 1` selects the 5th group, `fpi = 11` the 1st. -/
theorem sm2fpi_examples : sm2fpi.getD 0 0 = 5 ∧ sm2fpi.getD 10 0 = 1 := by decide +kernel

/-- The place in its group of the mask of `p` and the spin `s₁s₀`. -/
def smPos (p s : ℕ) : ℕ := ([[0, 3, 5, 6], [1, 2, 4, 7]].getD p []).getD s 0

/-- The mask predicted for the row `r` on the Fano plane `f`: the group of `f`, the place of `(p, s₁s₀)`, inverted
when `a = 1`. -/
def predictedMask (r : Row) (f : ℕ) : ℕ :=
  let m := (smTable.getD (sm2fpi.getD (f - 1) 0 - 1) []).getD (smPos (pbit r) (spin r)) 0
  if abit r = 1 then 127 - m else m

/-- **Every mask of appendix B is predicted** by (17), (18) and the bits `a, p, s₁, s₀`, for both octonions of
every root. -/
theorem masks_predicted : ∀ r ∈ rows, (r.fpi.zip r.mask).all (fun s => s.2 == predictedMask r s.1) = true := by
  decide +kernel

/-- **Fig. 13 and eq. (19)**: the octonion `fpi = 11`, mask `00H` belongs to row 224 alone, whose bits `apggsscc` are
`00010010`; row 177, the `s` quark named in (19), has those bits in the order `apccssgg` and the octonions
`fpi = 17, 19`. -/
theorem fig13_row :
    (rows.filter fun r => (r.fpi.zip r.mask).contains (11, 0)).map Row.seq = [224] ∧
      (rowAt 224).qbits = 0b00010010 ∧ apccssgg (rowAt 177) = 0b00010010 ∧ (rowAt 177).fpi = [17, 19] ∧
        symAt 224 = ⟨.d, false, -1, .cc, .sd, .down, .L⟩ := by
  decide +kernel

end YangMills.E8Matrices

/-! ## Axioms -/

#print axioms YangMills.E8Matrices.ferm_roots
#print axioms YangMills.E8Matrices.ferm_generations
#print axioms YangMills.E8Matrices.ferm_symbols
#print axioms YangMills.E8Matrices.ferm2_cube
#print axioms YangMills.E8Matrices.bos3_eq
#print axioms YangMills.E8Matrices.bos3_root_count
#print axioms YangMills.E8Matrices.bosA_roots
#print axioms YangMills.E8Matrices.bosI_quarks
#print axioms YangMills.E8Matrices.physR_orth
#print axioms YangMills.E8Matrices.phys_not_root
#print axioms YangMills.E8Matrices.basis_norm_value
#print axioms YangMills.E8Matrices.simple_threeBits
#print axioms YangMills.E8Matrices.charge_values
#print axioms YangMills.E8Matrices.charge_out_of_range
#print axioms YangMills.E8Matrices.charge_mismatch_counts
#print axioms YangMills.E8Matrices.masks_predicted
#print axioms YangMills.E8Matrices.fig13_row
#print axioms YangMills.E8Matrices.sym_simple
#print axioms YangMills.E8Matrices.neg_symbols
#print axioms YangMills.E8Matrices.bar_eq_abit
