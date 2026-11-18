import Mathlib
import YMGap.PlaquetteCell
import YMGap.ProjectedAreas
import YMGap.NormTwo

/-!
# The names of `E₈`: Moxness's appendix B against the objects of this project (2026-11-18)

Tom, 2026-11-18: "read …/E8toH4fold.pdf and apply to ym theire letters words compression"; "isn't the ym about
words and letter and codes"; "we use the same things here… the appendix named all of them and the paths";
"Yes, into Lean".

## Where it comes from

J. G. Moxness, *The 3D Visualization of E8 using an H4 Folding Matrix* (2014), rh-lean
`literature/papers/E8toH4fold.pdf`. Its appendix B (pages 21–39) is one row for each of the `2⁸ = 256` binary
words: the word, its quantum bits, the vector of `E₈` it labels (the split real even form: the 112 vectors with two
entries `±1` and the 128 with all entries `±½` and an even number of plus signs; the 16 vectors `±eᵢ` are the
words left out), the root in simple-root coordinates, its height, the list of named structures the vertex belongs
to, and two of the 480 octonion multiplication tables (a Fano plane of eq. (16) and a sign mask).

`rows` below is that table, transcribed by `scratch_e8_appendix/gen_lean.py` from the text of the PDF (receipt:
`scratch_e8_appendix/receipt.txt`). The vectors are doubled, so that every entry is an integer. The particle
symbols and the column of chemical elements are not carried.

## What is here

* **The table.** `rows`: 256 rows (`rows_length`, `seq_eq`); 240 roots of doubled norm 8 and the 16 vectors `±eᵢ`
  of doubled norm 4 (`norm_cases`, `root_count`), which are exactly the rows named `8Ortho` (`ortho8_iff`,
  `ortho8_axes`); all vectors different (`vecs_nodup`); the words run through all 256 (`bits_all`), and so do the
  quantum bits (`qbits_nodup`). The roots are the 112 of `D₈` and the 128 half-integer ones, named `D8` and `BC8`
  (`root_shapes`, `D8_iff`, `BC8_iff`); on a half-integer root the word is its sign word (`half_bits`).
  `name_counts`: the size of each of the 41 named structures.
* **Two codes.** **`hamming_code`**: the 16 words of the rows named `Hamming` are the extended Hamming code
  `[8, 4, 4]` (closed under addition, minimum distance four). **`hamming_half`**: those rows are exactly the
  half-integer roots whose sign word is in the code. `idempot_code`: the rows named `Idempot` are a second
  `[8, 4, 4]` code, with four words in common (`hamming_idempot`). **`support_code`**,
  **`support_relabel`**: the fourteen sets of four axes of `ProjectedAreas.supports`, with the empty set and the
  whole, are the same code once the axes 3 and 4 are exchanged.
* **The Fano planes.** **`paperFano_eq`**: the octonion of the paper's eq. (15) and Fig. 13 (Baez's) is the Fano
  plane of `PlaquetteCell` (its lines, with the links counted from one), and its lines are those whose codes add
  to zero (`paperFano_code`). `fanoTable`: the thirty Fano planes of eq. (16); each is a Fano plane
  (`fanoTable_fano`), they are different (`fanoTable_nodup`); the eleventh is `PlaquetteCell`'s
  (`fanoTable_eleven`) and the seventh is `ProjectedAreas.supports` through the axis `0`
  (**`fanoTable_seven`**).
* **The thesis's Hamming code (Ch 8 §8.5.3b).** `thesisFano`: the Fano plane of the thesis's exact check (Sage's
  Cayley–Dickson octonions) is the first of the paper's thirty (`thesisFano_eq`). `thesisCode_weights`,
  `thesisKernel`: the thesis's numbers, the row span of its incidence matrix the `[7, 4, 3]` code
  `1 + 7z³ + 7z⁴ + z⁷`, the kernel the simplex code `1 + 7z⁴`, each the dual of the other. **`hamming_puncture`**:
  the appendix's Hamming code with the axis `0` deleted is the thesis's code, the axes `1, …, 7` in order being the
  points `0, …, 6`; **`hamming_extend`**: the appendix's `[8, 4, 4]` is the thesis's code with a parity digit on
  the axis `0`. **`codeLabellings_length`**: of the 5040 orderings of the seven points, exactly 168 carry the one
  code to the other (`mem_codeLabellings`, `codeLabellings_nodup`), the thesis's `168 = |GL(3, 2)|` of §8.5.3.
* **The octonion columns.** `slots`: the 480 pairs (Fano plane, sign mask) of the 240 roots are all different
  (`slots_length`, **`slots_nodup`**): the appendix gives each of the 480 octonions to exactly one root and one
  value of the flip bit, sixteen to each Fano plane (`slots_per_plane`); the 16 words left out have none
  (`no_octonion_iff`).
* **The ninth row and the ninth bit.** **`pascal_row_nine`**: by weight the 256 words are the ninth row of
  Pascal's triangle, and the 16 left out are exactly those of weight 1 and 7. **`nine_bits`**: with the flip bit
  as a ninth digit, `512 = 480 + 32`, the 480 carrying different octonions. **`kind_of_weight`** (the paper's Fig. 8;
  Tom, 2026-11-18: "and the connection to pascals triangle"): the kind of every word is its weight, even for the
  half-integer roots, 3 or 5 for `D₈`, 1 or 7 for the `±eᵢ`; `pascal_columns`: `128 = 1 + 28 + 70 + 28 + 1` and
  `112 = 56 + 56`.
* **The cells.** `cell24_split`: `24cell = 16Cell ∪ 8Cell`, 8 + 16, the two parts of the Hurwitz units.
  `H4_split`, `H4_partition`: `H4 = 24cellH4 ∪ snub24H4` and `H4F = 24cellH4F ∪ snub24H4F`, and the two together
  are the 240 roots.
* **`D₈` and the half-steps of norm two.** `D8_norm_two`: halved, the 112 roots of `D₈` are integer octonions of
  norm two. **`D8_split`**: 24 in each quaternion half and 64 with one unit in each, the split of
  `NormTwo.count_oct_two` (`D8_count_eq_normTwo`); `D4_iff`: the rows named `D4` are the 48 in one half.
  `cube6_half`: the 64 rows named `6Cube` are half-integer, a different 64.
* **A root is a word.** **`root_eq_combo`**: every root is the sum of the simple roots of eq. (7) with the
  multiplicities of its `Rt8` column; `height_eq`: its height is the number of letters. The paths themselves are
  `E8Paths.lean`; the fold is `H4Fold.lean`.

## What this settles and what it does not

Settled: the structures the appendix names are, as finite sets, the codes, the Fano plane, the cells and the
`D₈` split that `PlaquetteCell`, `ProjectedAreas`, `NormTwo` and `HurwitzOrder` already use, as stated above, with
the one relabelling of axes for the code; and the appendix's code is the thesis's Hamming code of Ch 8 §8.5.3b with
one parity digit, with no relabelling at all. The thesis's dictionary for that code (gauge = parity, matter = data,
and its audit: the three lines through a point cannot be the parity digits) is not used or tested here. The table is the paper's, read from its text; every statement here is
checked by the kernel on that table.

Not settled: anything about gauge fields or the Yang–Mills construction. The particle assignments of the
appendix (Lisi's model) are not used. That the 240 rows are all the roots is the count 112 + 128 together with
`vecs_nodup` and `root_shapes`; the Weyl group is not used.
-/

namespace YangMills.E8Names

open YangMills.E8Block

/-! ## The table -/

-- BEGIN GENERATED names
inductive Name where
  | BC8 | E7 | H4 | H4F | D8 | snub24 | altSnub24 | dualSnub24 | snub24E8 | snub24H4 | snub24H4F | D7 | E6 | cube6 | D6 | D4 | E5 | D5 | C4 | cell24 | cell24H4 | cell24E8F | F4s | D3 | cell24H4F | F4 | E4 | cell8 | Hamming | Idempot | ortho8 | cellE8 | cube3 | cell16 | cell16H4 | cell16E8F | cell16H4F | cell16E8 | G2s | B2C2 | D2
  deriving DecidableEq, Repr

def allNames : List Name :=
  [.BC8, .E7, .H4, .H4F, .D8, .snub24, .altSnub24, .dualSnub24, .snub24E8, .snub24H4, .snub24H4F, .D7, .E6, .cube6, .D6, .D4, .E5, .D5, .C4, .cell24, .cell24H4, .cell24E8F, .F4s, .D3, .cell24H4F, .F4, .E4, .cell8, .Hamming, .Idempot, .ortho8, .cellE8, .cube3, .cell16, .cell16H4, .cell16E8F, .cell16H4F, .cell16E8, .G2s, .B2C2, .D2]

def appendixCounts : List ℕ :=
  [128, 126, 120, 120, 112, 103, 102, 102, 96, 96, 96, 84, 72, 64, 60, 48, 40, 40, 32, 24, 24, 24, 24, 12, 24, 24, 20, 16, 16, 16, 16, 16, 8, 8, 8, 8, 8, 8, 6, 4, 4]
-- END GENERATED names

/-- One row of appendix B: its number; the binary word (column `Bn8`, the leftmost digit most significant); the
quantum bits `0apggsscc`; the vector of `E₈`, doubled; the root in simple-root coordinates (`Rt8`; empty for the
words left out); the height (`Ht`); the named structures; the Fano planes of eq. (16) of its two octonions
(flipped, then not flipped) and their sign masks. -/
structure Row where
  seq : ℕ
  bits : ℕ
  qbits : ℕ
  v : List ℤ
  rt : List ℤ
  ht : ℕ
  names : List Name
  fpi : List ℕ
  mask : List ℕ

-- BEGIN GENERATED rows
def rows : List Row := [
  ⟨1, 0, 84, [-1, -1, -1, -1, -1, -1, -1, -1], [0, 0, 0, 0, 1, 0, 0, 0], 1, [.BC8, .E7, .E6, .cube6, .E5, .E4, .C4, .H4, .cell24, .cell8, .altSnub24, .snub24E8, .cell24H4, .cube3, .B2C2, .Hamming, .Idempot], [7, 4], [27, 27]⟩,
  ⟨2, 128, 128, [0, 0, 0, 0, 0, 0, 0, -2], [], 23, [.ortho8], [], []⟩,
  ⟨3, 64, 132, [0, 0, 0, 0, 0, 0, -2, 0], [], 0, [.ortho8], [], []⟩,
  ⟨4, 32, 136, [0, 0, 0, 0, 0, -2, 0, 0], [], 1, [.ortho8], [], []⟩,
  ⟨5, 16, 140, [0, 0, 0, 0, -2, 0, 0, 0], [], 2, [.ortho8], [], []⟩,
  ⟨6, 8, 192, [0, 0, 0, -2, 0, 0, 0, 0], [], 3, [.ortho8, .cell24, .cell16], [], []⟩,
  ⟨7, 4, 196, [0, 0, -2, 0, 0, 0, 0, 0], [], 4, [.ortho8, .cell24, .cell16], [], []⟩,
  ⟨8, 2, 200, [0, -2, 0, 0, 0, 0, 0, 0], [], 5, [.ortho8, .cell24, .cell16], [], []⟩,
  ⟨9, 1, 204, [-2, 0, 0, 0, 0, 0, 0, 0], [], 6, [.ortho8, .cell24, .cell16], [], []⟩,
  ⟨10, 192, 80, [1, 1, -1, -1, -1, -1, -1, -1], [1, 2, 2, 2, 1, 1, 2, 1], 12, [.BC8, .E7, .E6, .cube6, .E5, .E4, .C4, .H4, .cell24, .cell8, .altSnub24, .snub24E8, .snub24H4, .cube3, .B2C2], [7, 4], [5, 5]⟩,
  ⟨11, 160, 92, [1, -1, 1, -1, -1, -1, -1, -1], [1, 1, 2, 2, 1, 1, 2, 1], 11, [.BC8, .E7, .E6, .cube6, .E5, .E4, .C4, .H4, .cell24, .cell8, .altSnub24, .snub24E8, .snub24H4, .cube3, .B2C2], [7, 4], [54, 54]⟩,
  ⟨12, 144, 28, [1, -1, -1, 1, -1, -1, -1, -1], [1, 1, 1, 2, 1, 1, 2, 1], 10, [.BC8, .E7, .E6, .cube6, .E5, .C4, .H4, .cell24, .cell8, .altSnub24, .snub24E8, .snub24H4, .cube3], [4, 7], [49, 49]⟩,
  ⟨13, 136, 176, [1, -1, -1, -1, 1, -1, -1, -1], [1, 1, 1, 1, 1, 1, 2, 1], 9, [.BC8, .E7, .E6, .cube6, .C4, .H4, .cell24, .cell8, .altSnub24, .snub24E8, .cell24H4], [23, 24], [126, 125]⟩,
  ⟨14, 132, 177, [1, -1, -1, -1, -1, 1, -1, -1], [1, 1, 1, 1, 1, 1, 1, 1], 8, [.BC8, .E7, .cube6, .C4, .H4F, .dualSnub24, .cell24E8F, .snub24H4F], [26, 25], [116, 119]⟩,
  ⟨15, 130, 178, [1, -1, -1, -1, -1, -1, 1, -1], [1, 1, 1, 1, 1, 1, 1, 0], 7, [.BC8, .cube6, .H4F, .dualSnub24, .cell24E8F, .snub24H4F], [29, 27], [117, 124]⟩,
  ⟨16, 129, 179, [1, -1, -1, -1, -1, -1, -1, 1], [0, -1, -2, -3, -1, -3, -4, -2], 16, [.BC8, .H4F, .dualSnub24, .cell24E8F, .snub24H4F], [28, 30], [125, 118]⟩,
  ⟨17, 96, 88, [-1, 1, 1, -1, -1, -1, -1, -1], [0, 1, 2, 2, 1, 1, 2, 1], 10, [.BC8, .E7, .E6, .cube6, .E5, .E4, .C4, .H4, .cell24, .cell8, .altSnub24, .cellE8, .snub24H4, .cube3, .B2C2], [7, 4], [40, 40]⟩,
  ⟨18, 80, 24, [-1, 1, -1, 1, -1, -1, -1, -1], [0, 1, 1, 2, 1, 1, 2, 1], 9, [.BC8, .E7, .E6, .cube6, .E5, .C4, .H4, .cell24, .cell8, .altSnub24, .snub24E8, .snub24H4, .cube3], [4, 7], [47, 47]⟩,
  ⟨19, 72, 180, [-1, 1, -1, -1, 1, -1, -1, -1], [0, 1, 1, 1, 1, 1, 2, 1], 8, [.BC8, .E7, .E6, .cube6, .C4, .H4, .cell24, .cell8, .altSnub24, .snub24E8, .snub24H4], [23, 24], [96, 99]⟩,
  ⟨20, 68, 181, [-1, 1, -1, -1, -1, 1, -1, -1], [0, 1, 1, 1, 1, 1, 1, 1], 7, [.BC8, .E7, .cube6, .C4, .H4, .snub24, .altSnub24, .snub24E8, .cell24H4], [26, 25], [106, 105]⟩,
  ⟨21, 66, 182, [-1, 1, -1, -1, -1, -1, 1, -1], [0, 1, 1, 1, 1, 1, 1, 0], 6, [.BC8, .cube6, .H4F, .dualSnub24, .snub24H4F], [29, 27], [107, 98]⟩,
  ⟨22, 65, 183, [-1, 1, -1, -1, -1, -1, -1, 1], [-1, -1, -2, -3, -1, -3, -4, -2], 17, [.BC8, .H4, .snub24, .altSnub24, .cellE8, .snub24H4], [28, 30], [99, 104]⟩,
  ⟨23, 48, 20, [-1, -1, 1, 1, -1, -1, -1, -1], [0, 0, 1, 2, 1, 1, 2, 1], 8, [.BC8, .E7, .E6, .cube6, .E5, .C4, .H4, .cell24, .cell8, .altSnub24, .snub24E8, .snub24H4, .cube3], [4, 7], [28, 28]⟩,
  ⟨24, 40, 184, [-1, -1, 1, -1, 1, -1, -1, -1], [0, 0, 1, 1, 1, 1, 2, 1], 7, [.BC8, .E7, .E6, .cube6, .C4, .H4, .cell24, .cell8, .altSnub24, .snub24E8, .snub24H4], [23, 24], [83, 80]⟩,
  ⟨25, 36, 185, [-1, -1, 1, -1, -1, 1, -1, -1], [0, 0, 1, 1, 1, 1, 1, 1], 6, [.BC8, .E7, .cube6, .C4, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [26, 25], [89, 90]⟩,
  ⟨26, 34, 186, [-1, -1, 1, -1, -1, -1, 1, -1], [0, 0, 1, 1, 1, 1, 1, 0], 5, [.BC8, .cube6, .H4, .snub24, .altSnub24, .snub24E8, .cell24H4], [29, 27], [88, 81]⟩,
  ⟨27, 33, 187, [-1, -1, 1, -1, -1, -1, -1, 1], [-1, -2, -2, -3, -1, -3, -4, -2], 18, [.BC8, .H4F, .dualSnub24, .snub24H4F], [28, 30], [80, 91]⟩,
  ⟨28, 24, 188, [-1, -1, -1, 1, 1, -1, -1, -1], [0, 0, 0, 1, 1, 1, 2, 1], 6, [.BC8, .E7, .E6, .cube6, .C4, .H4, .cell24, .cell8, .altSnub24, .snub24E8, .snub24H4], [23, 24], [77, 78]⟩,
  ⟨29, 20, 189, [-1, -1, -1, 1, -1, 1, -1, -1], [0, 0, 0, 1, 1, 1, 1, 1], 5, [.BC8, .E7, .cube6, .C4, .H4F, .dualSnub24, .snub24H4F], [26, 25], [71, 68]⟩,
  ⟨30, 18, 190, [-1, -1, -1, 1, -1, -1, 1, -1], [0, 0, 0, 1, 1, 1, 1, 0], 4, [.BC8, .cube6, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [29, 27], [70, 79]⟩,
  ⟨31, 17, 191, [-1, -1, -1, 1, -1, -1, -1, 1], [-1, -2, -3, -3, -1, -3, -4, -2], 19, [.BC8, .H4, .snub24, .altSnub24, .cellE8, .cell24H4], [28, 30], [78, 69]⟩,
  ⟨32, 12, 145, [-1, -1, -1, -1, 1, 1, -1, -1], [0, 0, 0, 0, 1, 1, 1, 1], 4, [.BC8, .E7, .cube6, .C4, .H4F, .dualSnub24, .cell24E8F, .snub24H4F], [10, 8], [119, 126]⟩,
  ⟨33, 10, 146, [-1, -1, -1, -1, 1, -1, 1, -1], [0, 0, 0, 0, 1, 1, 1, 0], 3, [.BC8, .cube6, .H4F, .dualSnub24, .cell24E8F, .snub24H4F], [12, 11], [124, 127]⟩,
  ⟨34, 9, 147, [-1, -1, -1, -1, 1, -1, -1, 1], [-1, -2, -3, -4, -1, -3, -4, -2], 20, [.BC8, .H4F, .dualSnub24, .cell24E8F, .snub24H4F], [13, 14], [118, 117]⟩,
  ⟨35, 6, 87, [-1, -1, -1, -1, -1, 1, 1, -1], [0, 0, 0, 0, 1, 1, 0, 0], 2, [.BC8, .cube6, .H4F, .dualSnub24, .cell24E8F, .snub24H4F], [13, 14], [16, 19]⟩,
  ⟨36, 5, 86, [-1, -1, -1, -1, -1, 1, -1, 1], [-1, -2, -3, -4, -1, -3, -5, -2], 21, [.BC8, .H4F, .dualSnub24, .cell24E8F, .snub24H4F], [12, 11], [26, 25]⟩,
  ⟨37, 3, 85, [-1, -1, -1, -1, -1, -1, 1, 1], [-1, -2, -3, -4, -1, -3, -5, -3], 22, [.BC8, .E7, .H4F, .dualSnub24, .cell24E8F, .snub24H4F], [10, 8], [17, 24]⟩,
  ⟨38, 224, 207, [-2, -2, 0, 0, 0, 0, 0, 0], [-1, -2, -2, -2, 0, -1, -2, -1], 11, [.D8, .E7, .D7, .E6, .D6, .E5, .D5, .E4, .D4, .F4s, .H4F, .snub24H4F, .D3, .D3, .D2], [6, 9], [66, 66]⟩,
  ⟨39, 208, 201, [-2, 0, -2, 0, 0, 0, 0, 0], [-1, -1, -2, -2, 0, -1, -2, -1], 10, [.D8, .E7, .D7, .E6, .D6, .E5, .D5, .E4, .D4, .F4s, .H4F, .snub24H4F, .D3, .D3], [1, 2], [93, 94]⟩,
  ⟨40, 200, 195, [-2, 0, 0, -2, 0, 0, 0, 0], [-1, -1, -1, -2, 0, -1, -2, -1], 9, [.D8, .E7, .D7, .E6, .D6, .E5, .D5, .D4, .F4s, .H4F, .snub24H4F], [6, 9], [113, 113]⟩,
  ⟨41, 196, 232, [-2, 0, 0, 0, -2, 0, 0, 0], [-1, -1, -1, -1, 0, -1, -2, -1], 8, [.D8, .E7, .D7, .E6, .D6, .D5, .H4, .snub24, .altSnub24, .snub24E8, .cell24H4, .cell16H4], [16, 15], [87, 87]⟩,
  ⟨42, 194, 45, [-2, 0, 0, 0, 0, -2, 0, 0], [-1, -1, -1, -1, 0, -1, -1, -1], 7, [.D8, .E7, .D7, .D6, .H4F, .dualSnub24, .cell24E8F, .cell16E8F, .snub24H4F], [17, 19], [56, 49]⟩,
  ⟨43, 193, 46, [-2, 0, 0, 0, 0, 0, -2, 0], [-1, -1, -1, -1, 0, -1, -1, 0], 6, [.D8, .D7, .H4F, .dualSnub24, .cell24E8F, .cell16E8F, .snub24H4F], [18, 20], [58, 51]⟩,
  ⟨44, 176, 47, [-2, 0, 0, 0, 0, 0, 0, -2], [0, 1, 2, 3, 2, 3, 4, 2], 17, [.D8, .H4F, .dualSnub24, .cell24E8F, .cell16E8F, .snub24H4F], [22, 21], [58, 58]⟩,
  ⟨45, 168, 235, [-2, 0, 0, 0, 0, 0, 0, 2], [-2, -3, -4, -5, -2, -4, -6, -3], 29, [.D8, .H4F, .dualSnub24, .snub24H4F], [22, 21], [92, 92]⟩,
  ⟨46, 164, 234, [-2, 0, 0, 0, 0, 0, 2, 0], [-1, -1, -1, -1, 0, 0, -1, -1], 6, [.D8, .D7, .H4F, .dualSnub24, .snub24H4F], [18, 20], [92, 85]⟩,
  ⟨47, 162, 233, [-2, 0, 0, 0, 0, 2, 0, 0], [-1, -1, -1, -1, 0, 0, -1, 0], 5, [.D8, .E7, .D7, .D6, .H4F, .dualSnub24, .snub24H4F], [17, 19], [94, 87]⟩,
  ⟨48, 161, 44, [-2, 0, 0, 0, 2, 0, 0, 0], [-1, -1, -1, -1, 0, 0, 0, 0], 4, [.D8, .E7, .D7, .E6, .D6, .D5, .H4F, .dualSnub24, .cell24H4F, .cell16H4F], [16, 15], [49, 49]⟩,
  ⟨49, 152, 71, [-2, 0, 0, 2, 0, 0, 0, 0], [-1, -1, -1, 0, 0, 0, 0, 0], 3, [.D8, .E7, .D7, .E6, .D6, .E5, .D5, .D4, .F4s, .H4F, .snub24H4F], [9, 6], [16, 16]⟩,
  ⟨50, 148, 194, [-2, 0, 2, 0, 0, 0, 0, 0], [-1, -1, 0, 0, 0, 0, 0, 0], 2, [.D8, .E7, .D7, .E6, .D6, .E5, .D5, .E4, .D4, .F4s, .H4F, .snub24H4F, .D3, .D3], [3, 5], [123, 114]⟩,
  ⟨51, 146, 78, [-2, 2, 0, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 0], 1, [.D8, .E7, .D7, .E6, .D6, .E5, .D5, .E4, .D4, .F4s, .H4F, .snub24H4F, .D3, .D3, .D2], [5, 3], [62, 55]⟩,
  ⟨52, 145, 198, [0, -2, -2, 0, 0, 0, 0, 0], [0, -1, -2, -2, 0, -1, -2, -1], 9, [.D8, .E7, .D7, .E6, .D6, .E5, .D5, .E4, .D4, .F4s, .H4F, .snub24H4F, .D3, .D3], [3, 5], [101, 108]⟩,
  ⟨53, 140, 193, [0, -2, 0, -2, 0, 0, 0, 0], [0, -1, -1, -2, 0, -1, -2, -1], 8, [.D8, .E7, .D7, .E6, .D6, .E5, .D5, .D4, .F4s, .H4F, .snub24H4F], [1, 2], [112, 115]⟩,
  ⟨54, 138, 168, [0, -2, 0, 0, -2, 0, 0, 0], [0, -1, -1, -1, 0, -1, -2, -1], 7, [.D8, .E7, .D7, .E6, .D6, .D5, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [15, 16], [80, 80]⟩,
  ⟨55, 137, 109, [0, -2, 0, 0, 0, -2, 0, 0], [0, -1, -1, -1, 0, -1, -1, -1], 6, [.D8, .E7, .D7, .D6, .H4, .snub24, .altSnub24, .snub24E8, .cell24H4, .cell16H4], [19, 17], [54, 63]⟩,
  ⟨56, 134, 110, [0, -2, 0, 0, 0, 0, -2, 0], [0, -1, -1, -1, 0, -1, -1, 0], 5, [.D8, .D7, .H4F, .dualSnub24, .snub24H4F], [20, 18], [52, 61]⟩,
  ⟨57, 133, 111, [0, -2, 0, 0, 0, 0, 0, -2], [1, 1, 2, 3, 2, 3, 4, 2], 18, [.D8, .H4, .snub24, .altSnub24, .cell16E8, .snub24H4], [21, 22], [61, 61]⟩,
  ⟨58, 131, 171, [0, -2, 0, 0, 0, 0, 0, 2], [-1, -3, -4, -5, -2, -4, -6, -3], 28, [.D8, .H4F, .dualSnub24, .cell24E8F, .cell16E8F, .snub24H4F], [21, 22], [91, 91]⟩,
  ⟨59, 112, 170, [0, -2, 0, 0, 0, 0, 2, 0], [0, -1, -1, -1, 0, 0, -1, -1], 5, [.D8, .D7, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [20, 18], [82, 91]⟩,
  ⟨60, 104, 169, [0, -2, 0, 0, 0, 2, 0, 0], [0, -1, -1, -1, 0, 0, -1, 0], 4, [.D8, .E7, .D7, .D6, .H4F, .dualSnub24, .cell24E8F, .cell16E8F, .cell24H4F, .cell16H4F], [19, 17], [80, 89]⟩,
  ⟨61, 100, 108, [0, -2, 0, 0, 2, 0, 0, 0], [0, -1, -1, -1, 0, 0, 0, 0], 3, [.D8, .E7, .D7, .E6, .D6, .D5, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [15, 16], [54, 54]⟩,
  ⟨62, 98, 197, [0, -2, 0, 2, 0, 0, 0, 0], [0, -1, -1, 0, 0, 0, 0, 0], 2, [.D8, .E7, .D7, .E6, .D6, .E5, .D5, .D4, .F4s, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [1, 2], [110, 109]⟩,
  ⟨63, 97, 202, [0, -2, 2, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0], 1, [.D8, .E7, .D7, .E6, .D6, .E5, .D5, .E4, .D4, .F4s, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4, .D3, .D3], [3, 5], [86, 95]⟩,
  ⟨64, 88, 205, [0, 0, -2, -2, 0, 0, 0, 0], [0, 0, -1, -2, 0, -1, -2, -1], 7, [.D8, .E7, .D7, .E6, .D6, .E5, .D5, .D4, .F4s, .H4F, .snub24H4F], [1, 2], [67, 64]⟩,
  ⟨65, 84, 164, [0, 0, -2, 0, -2, 0, 0, 0], [0, 0, -1, -1, 0, -1, -2, -1], 6, [.D8, .E7, .D7, .E6, .D6, .D5, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [15, 16], [99, 99]⟩,
  ⟨66, 82, 97, [0, 0, -2, 0, 0, -2, 0, 0], [0, 0, -1, -1, 0, -1, -1, -1], 5, [.D8, .E7, .D7, .D6, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [19, 17], [5, 12]⟩,
  ⟨67, 81, 98, [0, 0, -2, 0, 0, 0, -2, 0], [0, 0, -1, -1, 0, -1, -1, 0], 4, [.D8, .D7, .H4, .snub24, .altSnub24, .snub24E8, .cell24H4, .cell16H4], [20, 18], [7, 14]⟩,
  ⟨68, 76, 99, [0, 0, -2, 0, 0, 0, 0, -2], [1, 2, 2, 3, 2, 3, 4, 2], 19, [.D8, .H4F, .dualSnub24, .snub24H4F], [21, 22], [14, 14]⟩,
  ⟨69, 74, 167, [0, 0, -2, 0, 0, 0, 0, 2], [-1, -2, -4, -5, -2, -4, -6, -3], 27, [.D8, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [21, 22], [104, 104]⟩,
  ⟨70, 73, 166, [0, 0, -2, 0, 0, 0, 2, 0], [0, 0, -1, -1, 0, 0, -1, -1], 4, [.D8, .D7, .H4F, .dualSnub24, .cell24H4F, .cell16H4F], [20, 18], [97, 104]⟩,
  ⟨71, 70, 165, [0, 0, -2, 0, 0, 2, 0, 0], [0, 0, -1, -1, 0, 0, -1, 0], 3, [.D8, .E7, .D7, .D6, .H4F, .dualSnub24, .snub24H4F], [19, 17], [99, 106]⟩,
  ⟨72, 69, 96, [0, 0, -2, 0, 2, 0, 0, 0], [0, 0, -1, -1, 0, 0, 0, 0], 2, [.D8, .E7, .D7, .E6, .D6, .D5, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [15, 16], [5, 5]⟩,
  ⟨73, 67, 75, [0, 0, -2, 2, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0], 1, [.D8, .E7, .D7, .E6, .D6, .E5, .D5, .D4, .F4s, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [9, 6], [35, 35]⟩,
  ⟨74, 56, 160, [0, 0, 0, -2, -2, 0, 0, 0], [0, 0, 0, -1, 0, -1, -2, -1], 5, [.D8, .E7, .D7, .E6, .D6, .D5, .H4, .snub24, .altSnub24, .cell16E8, .snub24H4], [15, 16], [125, 125]⟩,
  ⟨75, 52, 101, [0, 0, 0, -2, 0, -2, 0, 0], [0, 0, 0, -1, 0, -1, -1, -1], 4, [.D8, .E7, .D7, .D6, .H4F, .dualSnub24, .snub24H4F], [19, 17], [27, 18]⟩,
  ⟨76, 50, 102, [0, 0, 0, -2, 0, 0, -2, 0], [0, 0, 0, -1, 0, -1, -1, 0], 3, [.D8, .D7, .H4, .snub24, .altSnub24, .cell16E8, .snub24H4], [20, 18], [25, 16]⟩,
  ⟨77, 49, 103, [0, 0, 0, -2, 0, 0, 0, -2], [1, 2, 3, 3, 2, 3, 4, 2], 20, [.D8, .H4, .snub24, .altSnub24, .cell16E8, .cell24H4, .cell16H4], [21, 22], [16, 16]⟩,
  ⟨78, 44, 163, [0, 0, 0, -2, 0, 0, 0, 2], [-1, -2, -3, -5, -2, -4, -6, -3], 26, [.D8, .H4F, .dualSnub24, .cell24H4F, .cell16H4F], [21, 22], [118, 118]⟩,
  ⟨79, 42, 162, [0, 0, 0, -2, 0, 0, 2, 0], [0, 0, 0, -1, 0, 0, -1, -1], 3, [.D8, .D7, .H4F, .dualSnub24, .snub24H4F], [20, 18], [127, 118]⟩,
  ⟨80, 41, 161, [0, 0, 0, -2, 0, 2, 0, 0], [0, 0, 0, -1, 0, 0, -1, 0], 2, [.D8, .E7, .D7, .D6, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [19, 17], [125, 116]⟩,
  ⟨81, 38, 100, [0, 0, 0, -2, 2, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0], 1, [.D8, .E7, .D7, .E6, .D6, .D5, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [15, 16], [27, 27]⟩,
  ⟨82, 37, 137, [0, 0, 0, 0, -2, -2, 0, 0], [0, 0, 0, 0, 0, -1, -1, -1], 3, [.D8, .E7, .D7, .D6, .D4, .F4, .H4, .snub24, .snub24E8, .snub24H4], [2, 1], [89, 90]⟩,
  ⟨83, 35, 138, [0, 0, 0, 0, -2, 0, -2, 0], [0, 0, 0, 0, 0, -1, -1, 0], 2, [.D8, .D7, .D4, .F4, .H4, .snub24, .snub24E8, .snub24H4], [5, 3], [88, 81]⟩,
  ⟨84, 28, 139, [0, 0, 0, 0, -2, 0, 0, -2], [1, 2, 3, 4, 2, 3, 4, 2], 21, [.D8, .D4, .F4, .H4, .snub24, .snub24E8, .snub24H4], [9, 6], [91, 91]⟩,
  ⟨85, 26, 3, [0, 0, 0, 0, -2, 0, 0, 2], [-1, -2, -3, -4, -2, -4, -6, -3], 25, [.D8, .D4, .F4, .H4, .snub24, .snub24E8, .snub24H4], [6, 9], [9, 9]⟩,
  ⟨86, 25, 2, [0, 0, 0, 0, -2, 0, 2, 0], [0, 0, 0, 0, 0, 0, -1, -1], 2, [.D8, .D7, .D4, .F4, .H4, .snub24, .snub24E8, .snub24H4], [3, 5], [3, 10]⟩,
  ⟨87, 22, 1, [0, 0, 0, 0, -2, 2, 0, 0], [0, 0, 0, 0, 0, 0, -1, 0], 1, [.D8, .E7, .D7, .D6, .D4, .F4, .H4, .snub24, .snub24E8, .snub24H4], [1, 2], [8, 11]⟩,
  ⟨88, 21, 7, [0, 0, 0, 0, 0, -2, -2, 0], [0, 0, 0, 0, 0, -1, 0, 0], 1, [.D8, .D7, .D4, .F4, .H4, .snub24, .snub24E8, .snub24H4], [6, 9], [23, 23]⟩,
  ⟨89, 19, 6, [0, 0, 0, 0, 0, -2, 0, -2], [1, 2, 3, 4, 2, 3, 5, 2], 22, [.D8, .D4, .F4, .H4, .snub24, .snub24E8, .snub24H4], [3, 5], [29, 20]⟩,
  ⟨90, 14, 15, [0, 0, 0, 0, 0, -2, 0, 2], [-1, -2, -3, -4, -2, -4, -5, -3], 24, [.D8, .D4, .F4, .H4F, .dualSnub24, .snub24H4F, .G2s], [6, 9], [58, 58]⟩,
  ⟨91, 13, 14, [0, 0, 0, 0, 0, -2, 2, 0], [0, 0, 0, 0, 0, 0, 0, -1], 1, [.D8, .D7, .D4, .F4, .H4F, .dualSnub24, .snub24H4F, .G2s], [3, 5], [48, 57]⟩,
  ⟨92, 11, 5, [0, 0, 0, 0, 0, 0, -2, -2], [1, 2, 3, 4, 2, 3, 5, 3], 23, [.D8, .E7, .D4, .F4, .H4, .snub24, .snub24E8, .snub24H4], [1, 2], [22, 21]⟩,
  ⟨93, 7, 13, [0, 0, 0, 0, 0, 0, -2, 2], [-1, -2, -3, -4, -2, -4, -5, -2], 23, [.D8, .D4, .F4, .H4F, .dualSnub24, .snub24H4F, .G2s], [1, 2], [59, 56]⟩,
  ⟨94, 240, 16, [1, 1, 1, 1, -1, -1, -1, -1], [1, 2, 3, 4, 1, 2, 4, 2], 19, [.BC8, .E7, .E6, .cube6, .E5, .C4, .H4F, .cell24, .cell8, .dualSnub24, .cell24E8F, .cell24H4F, .cube3, .Hamming], [4, 7], [2, 2]⟩,
  ⟨95, 232, 248, [1, 1, 1, -1, 1, -1, -1, -1], [1, 2, 3, 3, 1, 2, 4, 2], 18, [.BC8, .E7, .E6, .cube6, .C4, .H4, .cell24, .cell8, .altSnub24, .cellE8, .snub24H4], [24, 23], [87, 84]⟩,
  ⟨96, 228, 249, [1, 1, 1, -1, -1, 1, -1, -1], [1, 2, 3, 3, 1, 2, 3, 2], 17, [.BC8, .E7, .cube6, .C4, .H4, .snub24, .altSnub24, .cellE8, .snub24H4], [25, 26], [93, 94]⟩,
  ⟨97, 226, 250, [1, 1, 1, -1, -1, -1, 1, -1], [1, 2, 3, 3, 1, 2, 3, 1], 16, [.BC8, .cube6, .H4F, .dualSnub24, .snub24H4F, .Idempot], [27, 29], [86, 95]⟩,
  ⟨98, 225, 251, [1, 1, 1, -1, -1, -1, -1, 1], [0, 0, 0, -1, -1, -2, -2, -1], 7, [.BC8, .H4F, .dualSnub24, .cell24H4F], [30, 28], [92, 87]⟩,
  ⟨99, 216, 252, [1, 1, -1, 1, 1, -1, -1, -1], [1, 2, 2, 3, 1, 2, 4, 2], 17, [.BC8, .E7, .E6, .cube6, .C4, .H4, .cell24, .cell8, .altSnub24, .snub24E8, .snub24H4, .Idempot], [24, 23], [73, 74]⟩,
  ⟨100, 212, 253, [1, 1, -1, 1, -1, 1, -1, -1], [1, 2, 2, 3, 1, 2, 3, 2], 16, [.BC8, .E7, .cube6, .C4, .H4F, .dualSnub24, .snub24H4F], [25, 26], [67, 64]⟩,
  ⟨101, 210, 254, [1, 1, -1, 1, -1, -1, 1, -1], [1, 2, 2, 3, 1, 2, 3, 1], 15, [.BC8, .cube6, .H4F, .dualSnub24, .cell24H4F], [27, 29], [72, 65]⟩,
  ⟨102, 209, 255, [1, 1, -1, 1, -1, -1, -1, 1], [0, 0, -1, -1, -1, -2, -2, -1], 8, [.BC8, .H4, .snub24, .altSnub24, .cellE8, .snub24H4], [30, 28], [66, 73]⟩,
  ⟨103, 204, 149, [1, 1, -1, -1, 1, 1, -1, -1], [1, 2, 2, 2, 1, 2, 3, 2], 15, [.BC8, .E7, .cube6, .C4, .H4, .snub24, .altSnub24, .snub24E8, .cell24H4, .Hamming], [10, 8], [105, 96]⟩,
  ⟨104, 202, 150, [1, 1, -1, -1, 1, -1, 1, -1], [1, 2, 2, 2, 1, 2, 3, 1], 14, [.BC8, .cube6, .H4F, .dualSnub24, .snub24H4F], [12, 11], [98, 97]⟩,
  ⟨105, 201, 151, [1, 1, -1, -1, 1, -1, -1, 1], [0, 0, -1, -2, -1, -2, -2, -1], 9, [.BC8, .H4, .snub24, .altSnub24, .cellE8, .snub24H4], [13, 14], [104, 107]⟩,
  ⟨106, 198, 83, [1, 1, -1, -1, -1, 1, 1, -1], [1, 2, 2, 2, 1, 2, 2, 1], 13, [.BC8, .cube6, .H4F, .dualSnub24, .snub24H4F], [13, 14], [14, 13]⟩,
  ⟨107, 197, 82, [1, 1, -1, -1, -1, 1, -1, 1], [0, 0, -1, -2, -1, -2, -3, -1], 10, [.BC8, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4, .Idempot], [12, 11], [4, 7]⟩,
  ⟨108, 195, 81, [1, 1, -1, -1, -1, -1, 1, 1], [0, 0, -1, -2, -1, -2, -3, -2], 11, [.BC8, .E7, .H4F, .dualSnub24, .cell24H4F, .Hamming], [10, 8], [15, 6]⟩,
  ⟨109, 184, 240, [1, -1, 1, 1, 1, -1, -1, -1], [1, 1, 2, 3, 1, 2, 4, 2], 16, [.BC8, .E7, .E6, .cube6, .C4, .H4, .cell24, .cell8, .altSnub24, .snub24E8, .snub24H4], [24, 23], [122, 121]⟩,
  ⟨110, 180, 241, [1, -1, 1, 1, -1, 1, -1, -1], [1, 1, 2, 3, 1, 2, 3, 2], 15, [.BC8, .E7, .cube6, .C4, .H4F, .dualSnub24, .cell24H4F], [25, 26], [112, 115]⟩,
  ⟨111, 178, 242, [1, -1, 1, 1, -1, -1, 1, -1], [1, 1, 2, 3, 1, 2, 3, 1], 14, [.BC8, .cube6, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [27, 29], [123, 114]⟩,
  ⟨112, 177, 243, [1, -1, 1, 1, -1, -1, -1, 1], [0, -1, -1, -1, -1, -2, -2, -1], 9, [.BC8, .H4F, .dualSnub24, .snub24H4F, .Idempot], [30, 28], [113, 122]⟩,
  ⟨113, 172, 153, [1, -1, 1, -1, 1, 1, -1, -1], [1, 1, 2, 2, 1, 2, 3, 2], 14, [.BC8, .E7, .cube6, .C4, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4, .Idempot], [10, 8], [90, 83]⟩,
  ⟨114, 170, 154, [1, -1, 1, -1, 1, -1, 1, -1], [1, 1, 2, 2, 1, 2, 3, 1], 13, [.BC8, .cube6, .H4, .snub24, .altSnub24, .snub24E8, .cell24H4, .Hamming], [12, 11], [81, 82]⟩,
  ⟨115, 169, 155, [1, -1, 1, -1, 1, -1, -1, 1], [0, -1, -1, -2, -1, -2, -2, -1], 10, [.BC8, .H4F, .dualSnub24, .snub24H4F], [13, 14], [91, 88]⟩,
  ⟨116, 166, 95, [1, -1, 1, -1, -1, 1, 1, -1], [1, 1, 2, 2, 1, 2, 2, 1], 12, [.BC8, .cube6, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [13, 14], [61, 62]⟩,
  ⟨117, 165, 94, [1, -1, 1, -1, -1, 1, -1, 1], [0, -1, -1, -2, -1, -2, -3, -1], 11, [.BC8, .H4F, .dualSnub24, .cell24H4F, .Hamming], [12, 11], [55, 52]⟩,
  ⟨118, 163, 93, [1, -1, 1, -1, -1, -1, 1, 1], [0, -1, -1, -2, -1, -2, -3, -2], 12, [.BC8, .E7, .H4F, .dualSnub24, .snub24H4F], [10, 8], [60, 53]⟩,
  ⟨119, 156, 217, [1, -1, -1, 1, 1, 1, -1, -1], [1, 1, 1, 2, 1, 2, 3, 2], 13, [.BC8, .E7, .cube6, .C4, .H4F, .dualSnub24, .snub24H4F], [8, 10], [84, 93]⟩,
  ⟨120, 154, 218, [1, -1, -1, 1, 1, -1, 1, -1], [1, 1, 1, 2, 1, 2, 3, 1], 12, [.BC8, .cube6, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [11, 12], [85, 86]⟩,
  ⟨121, 153, 219, [1, -1, -1, 1, 1, -1, -1, 1], [0, -1, -2, -2, -1, -2, -2, -1], 11, [.BC8, .H4, .snub24, .altSnub24, .cellE8, .cell24H4, .Hamming], [14, 13], [95, 92]⟩,
  ⟨122, 150, 31, [1, -1, -1, 1, -1, 1, 1, -1], [1, 1, 1, 2, 1, 2, 2, 1], 11, [.BC8, .cube6, .H4F, .dualSnub24, .cell24H4F, .Hamming, .Idempot], [14, 13], [57, 58]⟩,
  ⟨123, 149, 30, [1, -1, -1, 1, -1, 1, -1, 1], [0, -1, -2, -2, -1, -2, -3, -1], 12, [.BC8, .H4F, .dualSnub24, .snub24H4F], [11, 12], [51, 48]⟩,
  ⟨124, 147, 29, [1, -1, -1, 1, -1, -1, 1, 1], [0, -1, -2, -2, -1, -2, -3, -2], 13, [.BC8, .E7, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [8, 10], [50, 59]⟩,
  ⟨125, 142, 119, [1, -1, -1, -1, 1, 1, 1, -1], [1, 1, 1, 1, 1, 2, 2, 1], 10, [.BC8, .cube6, .H4F, .dualSnub24, .cell24E8F, .snub24H4F], [28, 30], [27, 16]⟩,
  ⟨126, 141, 118, [1, -1, -1, -1, 1, 1, -1, 1], [0, -1, -2, -3, -1, -2, -3, -1], 13, [.BC8, .H4F, .dualSnub24, .cell24E8F, .snub24H4F], [29, 27], [19, 26]⟩,
  ⟨127, 139, 117, [1, -1, -1, -1, 1, -1, 1, 1], [0, -1, -2, -3, -1, -2, -3, -2], 14, [.BC8, .E7, .H4F, .dualSnub24, .cell24E8F, .snub24H4F, .Idempot], [26, 25], [18, 17]⟩,
  ⟨128, 135, 116, [1, -1, -1, -1, -1, 1, 1, 1], [0, -1, -2, -3, -1, -2, -4, -2], 15, [.BC8, .E7, .E6, .H4F, .dualSnub24, .cell24E8F, .cell24H4F], [23, 24], [24, 27]⟩,
  ⟨129, 120, 244, [-1, 1, 1, 1, 1, -1, -1, -1], [0, 1, 2, 3, 1, 2, 4, 2], 15, [.BC8, .E7, .E6, .cube6, .C4, .H4F, .cell24, .cell8, .dualSnub24, .cell24E8F, .cell24H4F], [24, 23], [100, 103]⟩,
  ⟨130, 116, 245, [-1, 1, 1, 1, -1, 1, -1, -1], [0, 1, 2, 3, 1, 2, 3, 2], 14, [.BC8, .E7, .cube6, .C4, .H4F, .dualSnub24, .snub24H4F, .Idempot], [25, 26], [110, 109]⟩,
  ⟨131, 114, 246, [-1, 1, 1, 1, -1, -1, 1, -1], [0, 1, 2, 3, 1, 2, 3, 1], 13, [.BC8, .cube6, .H4F, .dualSnub24, .snub24H4F], [27, 29], [101, 108]⟩,
  ⟨132, 113, 247, [-1, 1, 1, 1, -1, -1, -1, 1], [-1, -1, -1, -1, -1, -2, -2, -1], 10, [.BC8, .H4F, .dualSnub24, .snub24H4F], [30, 28], [111, 100]⟩,
  ⟨133, 108, 157, [-1, 1, 1, -1, 1, 1, -1, -1], [0, 1, 2, 2, 1, 2, 3, 2], 13, [.BC8, .E7, .cube6, .C4, .H4, .snub24, .altSnub24, .cellE8, .snub24H4], [10, 8], [68, 77]⟩,
  ⟨134, 106, 158, [-1, 1, 1, -1, 1, -1, 1, -1], [0, 1, 2, 2, 1, 2, 3, 1], 12, [.BC8, .cube6, .H4F, .dualSnub24, .snub24H4F], [12, 11], [79, 76]⟩,
  ⟨135, 105, 159, [-1, 1, 1, -1, 1, -1, -1, 1], [-1, -1, -1, -2, -1, -2, -2, -1], 11, [.BC8, .H4F, .dualSnub24, .cell24H4F, .Hamming, .Idempot], [13, 14], [69, 70]⟩,
  ⟨136, 102, 91, [-1, 1, 1, -1, -1, 1, 1, -1], [0, 1, 2, 2, 1, 2, 2, 1], 11, [.BC8, .cube6, .H4, .snub24, .altSnub24, .cellE8, .cell24H4, .Hamming], [13, 14], [35, 32]⟩,
  ⟨137, 101, 90, [-1, 1, 1, -1, -1, 1, -1, 1], [-1, -1, -1, -2, -1, -2, -3, -1], 12, [.BC8, .H4, .snub24, .altSnub24, .cellE8, .snub24H4], [12, 11], [41, 42]⟩,
  ⟨138, 99, 89, [-1, 1, 1, -1, -1, -1, 1, 1], [-1, -1, -1, -2, -1, -2, -3, -2], 13, [.BC8, .E7, .H4F, .dualSnub24, .snub24H4F], [10, 8], [34, 43]⟩,
  ⟨139, 92, 221, [-1, 1, -1, 1, 1, 1, -1, -1], [0, 1, 1, 2, 1, 2, 3, 2], 12, [.BC8, .E7, .cube6, .C4, .H4F, .dualSnub24, .snub24H4F], [8, 10], [74, 67]⟩,
  ⟨140, 90, 222, [-1, 1, -1, 1, 1, -1, 1, -1], [0, 1, 1, 2, 1, 2, 3, 1], 11, [.BC8, .cube6, .H4F, .dualSnub24, .cell24H4F, .Hamming], [11, 12], [75, 72]⟩,
  ⟨141, 89, 223, [-1, 1, -1, 1, 1, -1, -1, 1], [-1, -1, -2, -2, -1, -2, -2, -1], 12, [.BC8, .H4, .snub24, .altSnub24, .cellE8, .snub24H4], [14, 13], [65, 66]⟩,
  ⟨142, 86, 27, [-1, 1, -1, 1, -1, 1, 1, -1], [0, 1, 1, 2, 1, 2, 2, 1], 10, [.BC8, .cube6, .H4F, .dualSnub24, .snub24H4F], [14, 13], [39, 36]⟩,
  ⟨143, 85, 26, [-1, 1, -1, 1, -1, 1, -1, 1], [-1, -1, -2, -2, -1, -2, -3, -1], 13, [.BC8, .H4, .snub24, .altSnub24, .snub24E8, .cell24H4, .Hamming], [11, 12], [45, 46]⟩,
  ⟨144, 83, 25, [-1, 1, -1, 1, -1, -1, 1, 1], [-1, -1, -2, -2, -1, -2, -3, -2], 14, [.BC8, .E7, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4, .Idempot], [8, 10], [44, 37]⟩,
  ⟨145, 78, 115, [-1, 1, -1, -1, 1, 1, 1, -1], [0, 1, 1, 1, 1, 2, 2, 1], 9, [.BC8, .cube6, .H4F, .dualSnub24, .snub24H4F, .Idempot], [28, 30], [5, 14]⟩,
  ⟨146, 77, 114, [-1, 1, -1, -1, 1, 1, -1, 1], [-1, -1, -2, -3, -1, -2, -3, -1], 14, [.BC8, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [29, 27], [13, 4]⟩,
  ⟨147, 75, 113, [-1, 1, -1, -1, 1, -1, 1, 1], [-1, -1, -2, -3, -1, -2, -3, -2], 15, [.BC8, .E7, .H4F, .dualSnub24, .cell24H4F], [26, 25], [12, 15]⟩,
  ⟨148, 71, 112, [-1, 1, -1, -1, -1, 1, 1, 1], [-1, -1, -2, -3, -1, -2, -4, -2], 16, [.BC8, .E7, .E6, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [23, 24], [6, 5]⟩,
  ⟨149, 60, 209, [-1, -1, 1, 1, 1, 1, -1, -1], [0, 0, 1, 2, 1, 2, 3, 2], 11, [.BC8, .E7, .cube6, .C4, .H4F, .dualSnub24, .cell24H4F, .Hamming], [8, 10], [121, 112]⟩,
  ⟨150, 58, 210, [-1, -1, 1, 1, 1, -1, 1, -1], [0, 0, 1, 2, 1, 2, 3, 1], 10, [.BC8, .cube6, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4, .Idempot], [11, 12], [120, 123]⟩,
  ⟨151, 57, 211, [-1, -1, 1, 1, 1, -1, -1, 1], [-1, -2, -2, -2, -1, -2, -2, -1], 13, [.BC8, .H4F, .dualSnub24, .snub24H4F], [14, 13], [114, 113]⟩,
  ⟨152, 54, 23, [-1, -1, 1, 1, -1, 1, 1, -1], [0, 0, 1, 2, 1, 2, 2, 1], 9, [.BC8, .cube6, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [14, 13], [20, 23]⟩,
  ⟨153, 53, 22, [-1, -1, 1, 1, -1, 1, -1, 1], [-1, -2, -2, -2, -1, -2, -3, -1], 14, [.BC8, .H4F, .dualSnub24, .snub24H4F], [11, 12], [30, 29]⟩,
  ⟨154, 51, 21, [-1, -1, 1, 1, -1, -1, 1, 1], [-1, -2, -2, -2, -1, -2, -3, -2], 15, [.BC8, .E7, .H4, .snub24, .altSnub24, .snub24E8, .cell24H4, .Hamming], [8, 10], [31, 22]⟩,
  ⟨155, 46, 127, [-1, -1, 1, -1, 1, 1, 1, -1], [0, 0, 1, 1, 1, 2, 2, 1], 8, [.BC8, .cube6, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [28, 30], [54, 61]⟩,
  ⟨156, 45, 126, [-1, -1, 1, -1, 1, 1, -1, 1], [-1, -2, -2, -3, -1, -2, -3, -1], 15, [.BC8, .H4F, .dualSnub24, .cell24H4F], [29, 27], [62, 55]⟩,
  ⟨157, 43, 125, [-1, -1, 1, -1, 1, -1, 1, 1], [-1, -2, -2, -3, -1, -2, -3, -2], 16, [.BC8, .E7, .H4F, .dualSnub24, .snub24H4F], [26, 25], [63, 60]⟩,
  ⟨158, 39, 124, [-1, -1, 1, -1, -1, 1, 1, 1], [-1, -2, -2, -3, -1, -2, -4, -2], 17, [.BC8, .E7, .E6, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4, .Idempot], [23, 24], [53, 54]⟩,
  ⟨159, 30, 123, [-1, -1, -1, 1, 1, 1, 1, -1], [0, 0, 0, 1, 1, 2, 2, 1], 7, [.BC8, .cube6, .H4F, .dualSnub24, .cell24H4F], [28, 30], [40, 35]⟩,
  ⟨160, 29, 122, [-1, -1, -1, 1, 1, 1, -1, 1], [-1, -2, -3, -3, -1, -2, -3, -1], 16, [.BC8, .H4F, .dualSnub24, .snub24H4F, .Idempot], [29, 27], [32, 41]⟩,
  ⟨161, 27, 121, [-1, -1, -1, 1, 1, -1, 1, 1], [-1, -2, -3, -3, -1, -2, -3, -2], 17, [.BC8, .E7, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [26, 25], [33, 34]⟩,
  ⟨162, 23, 120, [-1, -1, -1, 1, -1, 1, 1, 1], [-1, -2, -3, -3, -1, -2, -4, -2], 18, [.BC8, .E7, .E6, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [23, 24], [43, 40]⟩,
  ⟨163, 15, 144, [-1, -1, -1, -1, 1, 1, 1, 1], [-1, -2, -3, -4, -1, -2, -4, -2], 19, [.BC8, .E7, .E6, .E5, .H4F, .dualSnub24, .cell24E8F, .cell24H4F, .Hamming], [7, 4], [125, 125]⟩,
  ⟨164, 248, 141, [0, 0, 0, 0, 0, 0, 2, -2], [1, 2, 3, 4, 2, 4, 5, 2], 23, [.D8, .D4, .F4, .H4F, .dualSnub24, .snub24H4F, .G2s], [2, 1], [71, 68]⟩,
  ⟨165, 244, 133, [0, 0, 0, 0, 0, 0, 2, 2], [-1, -2, -3, -4, -2, -3, -5, -3], 23, [.D8, .E7, .D4, .F4, .H4, .snub24, .snub24E8, .snub24H4], [2, 1], [106, 105]⟩,
  ⟨166, 242, 142, [0, 0, 0, 0, 0, 2, -2, 0], [0, 0, 0, 0, 0, 0, 0, 1], 1, [.D8, .D7, .D4, .F4, .H4F, .dualSnub24, .snub24H4F, .G2s], [5, 3], [70, 79]⟩,
  ⟨167, 241, 143, [0, 0, 0, 0, 0, 2, 0, -2], [1, 2, 3, 4, 2, 4, 5, 3], 24, [.D8, .D4, .F4, .H4F, .dualSnub24, .snub24H4F, .G2s], [9, 6], [69, 69]⟩,
  ⟨168, 236, 134, [0, 0, 0, 0, 0, 2, 0, 2], [-1, -2, -3, -4, -2, -3, -5, -2], 22, [.D8, .D4, .F4, .H4, .snub24, .snub24E8, .snub24H4], [5, 3], [107, 98]⟩,
  ⟨169, 234, 135, [0, 0, 0, 0, 0, 2, 2, 0], [0, 0, 0, 0, 0, 1, 0, 0], 1, [.D8, .D7, .D4, .F4, .H4, .snub24, .snub24E8, .snub24H4], [9, 6], [104, 104]⟩,
  ⟨170, 233, 129, [0, 0, 0, 0, 2, -2, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], 1, [.D8, .E7, .D7, .D6, .D4, .F4, .H4, .snub24, .snub24E8, .snub24H4], [2, 1], [116, 119]⟩,
  ⟨171, 230, 130, [0, 0, 0, 0, 2, 0, -2, 0], [0, 0, 0, 0, 0, 0, 1, 1], 2, [.D8, .D7, .D4, .F4, .H4, .snub24, .snub24E8, .snub24H4], [5, 3], [117, 124]⟩,
  ⟨172, 229, 131, [0, 0, 0, 0, 2, 0, 0, -2], [1, 2, 3, 4, 2, 4, 6, 3], 25, [.D8, .D4, .F4, .H4, .snub24, .snub24E8, .snub24H4], [9, 6], [118, 118]⟩,
  ⟨173, 227, 11, [0, 0, 0, 0, 2, 0, 0, 2], [-1, -2, -3, -4, -2, -3, -4, -2], 21, [.D8, .D4, .F4, .H4, .snub24, .snub24E8, .snub24H4], [6, 9], [36, 36]⟩,
  ⟨174, 220, 10, [0, 0, 0, 0, 2, 0, 2, 0], [0, 0, 0, 0, 0, 1, 1, 0], 2, [.D8, .D7, .D4, .F4, .H4, .snub24, .snub24E8, .snub24H4], [3, 5], [46, 39]⟩,
  ⟨175, 218, 9, [0, 0, 0, 0, 2, 2, 0, 0], [0, 0, 0, 0, 0, 1, 1, 1], 3, [.D8, .E7, .D7, .D6, .D4, .F4, .H4, .snub24, .snub24E8, .snub24H4], [1, 2], [37, 38]⟩,
  ⟨176, 217, 228, [0, 0, 0, 2, -2, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], 1, [.D8, .E7, .D7, .E6, .D6, .D5, .H4, .cell24, .cell16, .altSnub24, .snub24E8, .snub24H4], [16, 15], [100, 100]⟩,
  ⟨177, 214, 33, [0, 0, 0, 2, 0, -2, 0, 0], [0, 0, 0, 1, 0, 0, 1, 0], 2, [.D8, .E7, .D7, .D6, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [17, 19], [11, 2]⟩,
  ⟨178, 213, 34, [0, 0, 0, 2, 0, 0, -2, 0], [0, 0, 0, 1, 0, 0, 1, 1], 3, [.D8, .D7, .H4F, .dualSnub24, .snub24H4F], [18, 20], [9, 0]⟩,
  ⟨179, 211, 35, [0, 0, 0, 2, 0, 0, 0, -2], [1, 2, 3, 5, 2, 4, 6, 3], 26, [.D8, .H4F, .dualSnub24, .cell24H4F, .cell16H4F], [22, 21], [9, 9]⟩,
  ⟨180, 206, 231, [0, 0, 0, 2, 0, 0, 0, 2], [-1, -2, -3, -3, -2, -3, -4, -2], 20, [.D8, .H4, .snub24, .altSnub24, .cell16E8, .cell24H4, .cell16H4], [22, 21], [111, 111]⟩,
  ⟨181, 205, 230, [0, 0, 0, 2, 0, 0, 2, 0], [0, 0, 0, 1, 0, 1, 1, 0], 3, [.D8, .D7, .H4, .snub24, .altSnub24, .cell16E8, .snub24H4], [18, 20], [111, 102]⟩,
  ⟨182, 203, 229, [0, 0, 0, 2, 0, 2, 0, 0], [0, 0, 0, 1, 0, 1, 1, 1], 4, [.D8, .E7, .D7, .D6, .H4F, .dualSnub24, .snub24H4F], [17, 19], [109, 100]⟩,
  ⟨183, 199, 32, [0, 0, 0, 2, 2, 0, 0, 0], [0, 0, 0, 1, 0, 1, 2, 1], 5, [.D8, .E7, .D7, .E6, .D6, .D5, .H4, .snub24, .altSnub24, .cell16E8, .snub24H4], [16, 15], [2, 2]⟩,
  ⟨184, 188, 203, [0, 0, 2, -2, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], 1, [.D8, .E7, .D7, .E6, .D6, .E5, .D5, .D4, .F4s, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [6, 9], [92, 92]⟩,
  ⟨185, 186, 224, [0, 0, 2, 0, -2, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0], 2, [.D8, .E7, .D7, .E6, .D6, .D5, .H4, .cell24, .cell16, .altSnub24, .snub24E8, .snub24H4], [16, 15], [122, 122]⟩,
  ⟨186, 185, 37, [0, 0, 2, 0, 0, -2, 0, 0], [0, 0, 1, 1, 0, 0, 1, 0], 3, [.D8, .E7, .D7, .D6, .H4F, .dualSnub24, .cell24E8F, .cell16E8F, .snub24H4F], [17, 19], [21, 28]⟩,
  ⟨187, 182, 38, [0, 0, 2, 0, 0, 0, -2, 0], [0, 0, 1, 1, 0, 0, 1, 1], 4, [.D8, .D7, .H4F, .dualSnub24, .cell24H4F, .cell16H4F], [18, 20], [23, 30]⟩,
  ⟨188, 181, 39, [0, 0, 2, 0, 0, 0, 0, -2], [1, 2, 4, 5, 2, 4, 6, 3], 27, [.D8, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [22, 21], [23, 23]⟩,
  ⟨189, 179, 227, [0, 0, 2, 0, 0, 0, 0, 2], [-1, -2, -2, -3, -2, -3, -4, -2], 19, [.D8, .H4F, .dualSnub24, .snub24H4F], [22, 21], [113, 113]⟩,
  ⟨190, 174, 226, [0, 0, 2, 0, 0, 0, 2, 0], [0, 0, 1, 1, 0, 1, 1, 0], 4, [.D8, .D7, .H4, .snub24, .altSnub24, .snub24E8, .cell24H4, .cell16H4], [18, 20], [113, 120]⟩,
  ⟨191, 173, 225, [0, 0, 2, 0, 0, 2, 0, 0], [0, 0, 1, 1, 0, 1, 1, 1], 5, [.D8, .E7, .D7, .D6, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [17, 19], [115, 122]⟩,
  ⟨192, 171, 36, [0, 0, 2, 0, 2, 0, 0, 0], [0, 0, 1, 1, 0, 1, 2, 1], 6, [.D8, .E7, .D7, .E6, .D6, .D5, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [16, 15], [28, 28]⟩,
  ⟨193, 167, 77, [0, 0, 2, 2, 0, 0, 0, 0], [0, 0, 1, 2, 0, 1, 2, 1], 7, [.D8, .E7, .D7, .E6, .D6, .E5, .D5, .D4, .F4s, .H4F, .snub24H4F], [2, 1], [63, 60]⟩,
  ⟨194, 158, 74, [0, 2, -2, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], 1, [.D8, .E7, .D7, .E6, .D6, .E5, .D5, .E4, .D4, .F4s, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4, .D3, .D3], [5, 3], [32, 41]⟩,
  ⟨195, 157, 69, [0, 2, 0, -2, 0, 0, 0, 0], [0, 1, 1, 0, 0, 0, 0, 0], 2, [.D8, .E7, .D7, .E6, .D6, .E5, .D5, .D4, .F4s, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [2, 1], [18, 17]⟩,
  ⟨196, 155, 236, [0, 2, 0, 0, -2, 0, 0, 0], [0, 1, 1, 1, 0, 0, 0, 0], 3, [.D8, .E7, .D7, .E6, .D6, .D5, .H4, .cell24, .cell16, .altSnub24, .snub24E8, .snub24H4], [16, 15], [73, 73]⟩,
  ⟨197, 151, 41, [0, 2, 0, 0, 0, -2, 0, 0], [0, 1, 1, 1, 0, 0, 1, 0], 4, [.D8, .E7, .D7, .D6, .H4F, .dualSnub24, .cell24E8F, .cell16E8F, .cell24H4F, .cell16H4F], [17, 19], [38, 47]⟩,
  ⟨198, 143, 42, [0, 2, 0, 0, 0, 0, -2, 0], [0, 1, 1, 1, 0, 0, 1, 1], 5, [.D8, .D7, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [18, 20], [36, 45]⟩,
  ⟨199, 124, 43, [0, 2, 0, 0, 0, 0, 0, -2], [1, 3, 4, 5, 2, 4, 6, 3], 28, [.D8, .H4F, .dualSnub24, .snub24H4F], [22, 21], [36, 36]⟩,
  ⟨200, 122, 239, [0, 2, 0, 0, 0, 0, 0, 2], [-1, -1, -2, -3, -2, -3, -4, -2], 18, [.D8, .H4, .snub24, .altSnub24, .cell16E8, .snub24H4], [22, 21], [66, 66]⟩,
  ⟨201, 121, 238, [0, 2, 0, 0, 0, 0, 2, 0], [0, 1, 1, 1, 0, 1, 1, 0], 5, [.D8, .D7, .H4F, .dualSnub24, .snub24H4F], [18, 20], [66, 75]⟩,
  ⟨202, 118, 237, [0, 2, 0, 0, 0, 2, 0, 0], [0, 1, 1, 1, 0, 1, 1, 1], 6, [.D8, .E7, .D7, .D6, .H4, .snub24, .altSnub24, .snub24E8, .cell24H4, .cell16H4], [17, 19], [64, 73]⟩,
  ⟨203, 117, 40, [0, 2, 0, 0, 2, 0, 0, 0], [0, 1, 1, 1, 0, 1, 2, 1], 7, [.D8, .E7, .D7, .E6, .D6, .D5, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [16, 15], [47, 47]⟩,
  ⟨204, 115, 65, [0, 2, 0, 2, 0, 0, 0, 0], [0, 1, 1, 2, 0, 1, 2, 1], 8, [.D8, .E7, .D7, .E6, .D6, .E5, .D5, .D4, .F4s, .H4F, .snub24H4F], [2, 1], [12, 15]⟩,
  ⟨205, 110, 70, [0, 2, 2, 0, 0, 0, 0, 0], [0, 1, 2, 2, 0, 1, 2, 1], 9, [.D8, .E7, .D7, .E6, .D6, .E5, .D5, .E4, .D4, .F4s, .H4F, .snub24H4F, .D3, .D3], [5, 3], [19, 26]⟩,
  ⟨206, 109, 206, [2, -2, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], 1, [.D8, .E7, .D7, .E6, .D6, .E5, .D5, .E4, .D4, .F4s, .H4F, .snub24H4F, .D3, .D3, .D2], [3, 5], [72, 65]⟩,
  ⟨207, 107, 66, [2, 0, -2, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0, 0], 2, [.D8, .E7, .D7, .E6, .D6, .E5, .D5, .E4, .D4, .F4s, .H4F, .snub24H4F, .D3, .D3], [5, 3], [13, 4]⟩,
  ⟨208, 103, 199, [2, 0, 0, -2, 0, 0, 0, 0], [1, 1, 1, 0, 0, 0, 0, 0], 3, [.D8, .E7, .D7, .E6, .D6, .E5, .D5, .D4, .F4s, .H4F, .snub24H4F], [6, 9], [111, 111]⟩,
  ⟨209, 94, 172, [2, 0, 0, 0, -2, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0, 0], 4, [.D8, .E7, .D7, .E6, .D6, .D5, .H4F, .cell24, .cell16, .dualSnub24, .cell24H4F, .cell16H4F], [15, 16], [78, 78]⟩,
  ⟨210, 93, 105, [2, 0, 0, 0, 0, -2, 0, 0], [1, 1, 1, 1, 0, 0, 1, 0], 5, [.D8, .E7, .D7, .D6, .H4F, .dualSnub24, .cell24E8F, .cell16E8F, .snub24H4F], [19, 17], [40, 33]⟩,
  ⟨211, 91, 106, [2, 0, 0, 0, 0, 0, -2, 0], [1, 1, 1, 1, 0, 0, 1, 1], 6, [.D8, .D7, .H4F, .dualSnub24, .snub24H4F], [20, 18], [42, 35]⟩,
  ⟨212, 87, 107, [2, 0, 0, 0, 0, 0, 0, -2], [2, 3, 4, 5, 2, 4, 6, 3], 29, [.D8, .H4F, .dualSnub24, .snub24H4F], [21, 22], [35, 35]⟩,
  ⟨213, 79, 175, [2, 0, 0, 0, 0, 0, 0, 2], [0, -1, -2, -3, -2, -3, -4, -2], 17, [.D8, .H4F, .dualSnub24, .snub24H4F], [21, 22], [69, 69]⟩,
  ⟨214, 62, 174, [2, 0, 0, 0, 0, 0, 2, 0], [1, 1, 1, 1, 0, 1, 1, 0], 6, [.D8, .D7, .H4F, .dualSnub24, .snub24H4F], [20, 18], [76, 69]⟩,
  ⟨215, 61, 173, [2, 0, 0, 0, 0, 2, 0, 0], [1, 1, 1, 1, 0, 1, 1, 1], 7, [.D8, .E7, .D7, .D6, .H4F, .dualSnub24, .snub24H4F], [19, 17], [78, 71]⟩,
  ⟨216, 59, 104, [2, 0, 0, 0, 2, 0, 0, 0], [1, 1, 1, 1, 0, 1, 2, 1], 8, [.D8, .E7, .D7, .E6, .D6, .D5, .H4, .snub24, .altSnub24, .snub24E8, .cell24H4, .cell16H4], [15, 16], [40, 40]⟩,
  ⟨217, 55, 67, [2, 0, 0, 2, 0, 0, 0, 0], [1, 1, 1, 2, 0, 1, 2, 1], 9, [.D8, .E7, .D7, .E6, .D6, .E5, .D5, .D4, .F4s, .H4F, .snub24H4F], [9, 6], [14, 14]⟩,
  ⟨218, 47, 73, [2, 0, 2, 0, 0, 0, 0, 0], [1, 1, 2, 2, 0, 1, 2, 1], 10, [.D8, .E7, .D7, .E6, .D6, .E5, .D5, .E4, .D4, .F4s, .H4F, .snub24H4F, .D3, .D3], [2, 1], [33, 34]⟩,
  ⟨219, 31, 79, [2, 2, 0, 0, 0, 0, 0, 0], [1, 2, 2, 2, 0, 1, 2, 1], 11, [.D8, .E7, .D7, .E6, .D6, .E5, .D5, .E4, .D4, .F4s, .H4F, .snub24H4F, .D3, .D3, .D2], [9, 6], [61, 61]⟩,
  ⟨220, 252, 213, [1, 1, 1, 1, 1, 1, -1, -1], [1, 2, 3, 4, 1, 3, 5, 3], 22, [.BC8, .E7, .cube6, .C4, .H4F, .dualSnub24, .snub24H4F], [8, 10], [103, 110]⟩,
  ⟨221, 250, 214, [1, 1, 1, 1, 1, -1, 1, -1], [1, 2, 3, 4, 1, 3, 5, 2], 21, [.BC8, .cube6, .H4F, .dualSnub24, .snub24H4F], [11, 12], [102, 101]⟩,
  ⟨222, 249, 215, [1, 1, 1, 1, 1, -1, -1, 1], [0, 0, 0, 0, -1, -1, 0, 0], 2, [.BC8, .H4F, .dualSnub24, .snub24H4F], [14, 13], [108, 111]⟩,
  ⟨223, 246, 19, [1, 1, 1, 1, -1, 1, 1, -1], [1, 2, 3, 4, 1, 3, 4, 2], 20, [.BC8, .cube6, .H4F, .dualSnub24, .snub24H4F], [14, 13], [10, 9]⟩,
  ⟨224, 245, 18, [1, 1, 1, 1, -1, 1, -1, 1], [0, 0, 0, 0, -1, -1, -1, 0], 3, [.BC8, .H4F, .dualSnub24, .snub24H4F], [11, 12], [0, 3]⟩,
  ⟨225, 243, 17, [1, 1, 1, 1, -1, -1, 1, 1], [0, 0, 0, 0, -1, -1, -1, -1], 4, [.BC8, .E7, .H4F, .dualSnub24, .snub24H4F], [8, 10], [1, 8]⟩,
  ⟨226, 238, 63, [1, 1, 1, -1, 1, 1, 1, -1], [1, 2, 3, 3, 1, 3, 4, 2], 19, [.BC8, .cube6, .H4, .snub24, .altSnub24, .cellE8, .cell24H4], [30, 28], [58, 49]⟩,
  ⟨227, 237, 62, [1, 1, 1, -1, 1, 1, -1, 1], [0, 0, 0, -1, -1, -1, -1, 0], 4, [.BC8, .H4, .snub24, .altSnub24, .cellE8, .snub24H4], [27, 29], [48, 57]⟩,
  ⟨228, 235, 61, [1, 1, 1, -1, 1, -1, 1, 1], [0, 0, 0, -1, -1, -1, -1, -1], 5, [.BC8, .E7, .H4F, .dualSnub24, .snub24H4F], [25, 26], [59, 56]⟩,
  ⟨229, 231, 60, [1, 1, 1, -1, -1, 1, 1, 1], [0, 0, 0, -1, -1, -1, -2, -1], 6, [.BC8, .E7, .E6, .H4, .snub24, .altSnub24, .cellE8, .snub24H4], [24, 23], [49, 50]⟩,
  ⟨230, 222, 59, [1, 1, -1, 1, 1, 1, 1, -1], [1, 2, 2, 3, 1, 3, 4, 2], 18, [.BC8, .cube6, .H4F, .dualSnub24, .snub24H4F], [30, 28], [36, 47]⟩,
  ⟨231, 221, 58, [1, 1, -1, 1, 1, 1, -1, 1], [0, 0, -1, -1, -1, -1, -1, 0], 5, [.BC8, .H4, .snub24, .altSnub24, .snub24E8, .cell24H4], [27, 29], [46, 39]⟩,
  ⟨232, 219, 57, [1, 1, -1, 1, 1, -1, 1, 1], [0, 0, -1, -1, -1, -1, -1, -1], 6, [.BC8, .E7, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [25, 26], [37, 38]⟩,
  ⟨233, 215, 56, [1, 1, -1, 1, -1, 1, 1, 1], [0, 0, -1, -1, -1, -1, -2, -1], 7, [.BC8, .E7, .E6, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [24, 23], [47, 44]⟩,
  ⟨234, 207, 148, [1, 1, -1, -1, 1, 1, 1, 1], [0, 0, -1, -2, -1, -1, -2, -1], 8, [.BC8, .E7, .E6, .E5, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [7, 4], [99, 99]⟩,
  ⟨235, 190, 55, [1, -1, 1, 1, 1, 1, 1, -1], [1, 1, 2, 3, 1, 3, 4, 2], 17, [.BC8, .cube6, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [30, 28], [23, 28]⟩,
  ⟨236, 189, 54, [1, -1, 1, 1, 1, 1, -1, 1], [0, -1, -1, -1, -1, -1, -1, 0], 6, [.BC8, .H4F, .dualSnub24, .snub24H4F], [27, 29], [29, 20]⟩,
  ⟨237, 187, 53, [1, -1, 1, 1, 1, -1, 1, 1], [0, -1, -1, -1, -1, -1, -1, -1], 7, [.BC8, .E7, .H4, .snub24, .altSnub24, .snub24E8, .cell24H4], [25, 26], [22, 21]⟩,
  ⟨238, 183, 52, [1, -1, 1, 1, -1, 1, 1, 1], [0, -1, -1, -1, -1, -1, -2, -1], 8, [.BC8, .E7, .E6, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [24, 23], [28, 31]⟩,
  ⟨239, 175, 152, [1, -1, 1, -1, 1, 1, 1, 1], [0, -1, -1, -2, -1, -1, -2, -1], 9, [.BC8, .E7, .E6, .E5, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [7, 4], [80, 80]⟩,
  ⟨240, 159, 216, [1, -1, -1, 1, 1, 1, 1, 1], [0, -1, -2, -2, -1, -1, -2, -1], 10, [.BC8, .E7, .E6, .E5, .E4, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [4, 7], [87, 87]⟩,
  ⟨241, 126, 51, [-1, 1, 1, 1, 1, 1, 1, -1], [0, 1, 2, 3, 1, 3, 4, 2], 16, [.BC8, .cube6, .H4F, .dualSnub24, .snub24H4F], [30, 28], [9, 2]⟩,
  ⟨242, 125, 50, [-1, 1, 1, 1, 1, 1, -1, 1], [-1, -1, -1, -1, -1, -1, -1, 0], 7, [.BC8, .H4F, .dualSnub24, .snub24H4F], [27, 29], [3, 10]⟩,
  ⟨243, 123, 49, [-1, 1, 1, 1, 1, -1, 1, 1], [-1, -1, -1, -1, -1, -1, -1, -1], 8, [.BC8, .E7, .H4F, .dualSnub24, .snub24H4F], [25, 26], [8, 11]⟩,
  ⟨244, 119, 48, [-1, 1, 1, 1, -1, 1, 1, 1], [-1, -1, -1, -1, -1, -1, -2, -1], 9, [.BC8, .E7, .E6, .H4, .snub24, .altSnub24, .snub24E8, .cell24H4], [24, 23], [2, 1]⟩,
  ⟨245, 111, 156, [-1, 1, 1, -1, 1, 1, 1, 1], [-1, -1, -1, -2, -1, -1, -2, -1], 10, [.BC8, .E7, .E6, .E5, .H4, .snub24, .altSnub24, .cellE8, .snub24H4], [7, 4], [78, 78]⟩,
  ⟨246, 95, 220, [-1, 1, -1, 1, 1, 1, 1, 1], [-1, -1, -2, -2, -1, -1, -2, -1], 11, [.BC8, .E7, .E6, .E5, .E4, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [4, 7], [73, 73]⟩,
  ⟨247, 63, 208, [-1, -1, 1, 1, 1, 1, 1, 1], [-1, -2, -2, -2, -1, -1, -2, -1], 12, [.BC8, .E7, .E6, .E5, .E4, .H4, .snub24, .altSnub24, .snub24E8, .snub24H4], [4, 7], [122, 122]⟩,
  ⟨248, 254, 76, [2, 0, 0, 0, 0, 0, 0, 0], [], 6, [.ortho8], [], []⟩,
  ⟨249, 253, 72, [0, 2, 0, 0, 0, 0, 0, 0], [], 5, [.ortho8], [], []⟩,
  ⟨250, 251, 68, [0, 0, 2, 0, 0, 0, 0, 0], [], 4, [.ortho8], [], []⟩,
  ⟨251, 247, 64, [0, 0, 0, 2, 0, 0, 0, 0], [], 3, [.ortho8], [], []⟩,
  ⟨252, 239, 12, [0, 0, 0, 0, 2, 0, 0, 0], [], 2, [.ortho8], [], []⟩,
  ⟨253, 223, 8, [0, 0, 0, 0, 0, 2, 0, 0], [], 1, [.ortho8], [], []⟩,
  ⟨254, 191, 4, [0, 0, 0, 0, 0, 0, 2, 0], [], 0, [.ortho8], [], []⟩,
  ⟨255, 127, 0, [0, 0, 0, 0, 0, 0, 0, 2], [], 23, [.ortho8], [], []⟩,
  ⟨256, 255, 212, [1, 1, 1, 1, 1, 1, 1, 1], [0, 0, 0, 0, -1, 0, 0, 0], 1, [.BC8, .E7, .E6, .E5, .E4, .H4, .snub24, .altSnub24, .snub24E8, .cell24H4, .Hamming, .Idempot], [4, 7], [100, 100]⟩]
-- END GENERATED rows

/-- The square norm of a list. -/
def sq (v : List ℤ) : ℤ := (v.map fun x => x * x).sum

/-- A root: doubled norm 8. -/
def isRoot (r : Row) : Bool := sq r.v == 8

/-- The row carries the name `n`. -/
def has (r : Row) (n : Name) : Bool := r.names.contains n

/-- The rows carrying the name `n`. -/
def named (n : Name) : List Row := rows.filter (has · n)

/-- Two entries `±2` (doubled `±1`), the rest zero: a root of `D₈`. -/
def isD8 (v : List ℤ) : Bool :=
  v.all (fun x => x == 0 || x == 2 || x == -2) && (v.filter (· != 0)).length == 2

/-- All entries `±1` (doubled `±½`), an even number of them `+1`. -/
def isHalf (v : List ℤ) : Bool :=
  v.all (fun x => x == 1 || x == -1) && (v.filter (· == 1)).length % 2 == 0

/-- The sign word: `1` for each positive entry, the first entry the most significant digit. -/
def signWord (v : List ℤ) : ℕ := v.foldl (fun acc x => 2 * acc + if 0 < x then 1 else 0) 0

/-- The number of ones among the eight digits. -/
def popcount (n : ℕ) : ℕ := ((List.range 8).filter fun i => n.testBit i).length

theorem rows_length : rows.length = 256 := by decide +kernel

theorem seq_eq : rows.map Row.seq = List.range' 1 256 := by decide +kernel

/-- **240 roots and 16 more.** -/
theorem norm_cases : ∀ r ∈ rows, sq r.v = 8 ∨ sq r.v = 4 := by decide +kernel

theorem root_count : (rows.filter isRoot).length = 240 := by decide +kernel

/-- The rows named `8Ortho` are the 16 that are not roots. -/
theorem ortho8_iff : ∀ r ∈ rows, has r .ortho8 = true ↔ sq r.v = 4 := by decide +kernel

/-- They are `±eᵢ`. -/
theorem ortho8_axes : ∀ r ∈ named .ortho8, (r.v.filter (· != 0)).length = 1 := by decide +kernel

theorem vecs_nodup : (rows.map Row.v).Nodup := by decide +kernel

/-- **The words are the 256 words of eight digits.** -/
theorem bits_all : (rows.map Row.bits).Nodup ∧ ∀ r ∈ rows, r.bits < 256 := by decide +kernel

theorem qbits_nodup : (rows.map Row.qbits).Nodup := by decide +kernel

/-- **Every root is of `D₈` or half-integer.** -/
theorem root_shapes : ∀ r ∈ rows, isRoot r = true → isD8 r.v = true ∨ isHalf r.v = true := by decide +kernel

theorem D8_iff : ∀ r ∈ rows, has r .D8 = (isRoot r && isD8 r.v) := by decide +kernel

theorem BC8_iff : ∀ r ∈ rows, has r .BC8 = (isRoot r && isHalf r.v) := by decide +kernel

/-- On a half-integer root the word is the sign word. -/
theorem half_bits : ∀ r ∈ rows, isHalf r.v = true → r.bits = signWord r.v := by decide +kernel

/-- **The sizes of the 41 named structures**, in the order of `allNames`. -/
theorem name_counts : allNames.map (fun n => (named n).length) = appendixCounts := by decide +kernel

/-! ## Two codes -/

/-- An `[8, 4, 4]` code: sixteen words of eight digits, containing zero, closed under addition (exclusive or),
any two at distance at least four. -/
def IsCode (W : List ℕ) : Prop :=
  W.length = 16 ∧ W.Nodup ∧ 0 ∈ W ∧ (∀ a ∈ W, ∀ b ∈ W, a ^^^ b ∈ W) ∧
    ∀ a ∈ W, ∀ b ∈ W, a ≠ b → 4 ≤ popcount (a ^^^ b)

instance : DecidablePred IsCode := fun W => by unfold IsCode; infer_instance

/-- The words of the rows named `Hamming`. -/
def hammingWords : List ℕ := (named .Hamming).map Row.bits

/-- The words of the rows named `Idempot`. -/
def idempotWords : List ℕ := (named .Idempot).map Row.bits

/-- **The rows named `Hamming` are the extended Hamming code.** -/
theorem hamming_code : IsCode hammingWords := by decide +kernel

/-- **They are the half-integer roots whose sign word is in the code.** -/
theorem hamming_half :
    ∀ r ∈ rows, has r .Hamming = (isHalf r.v && hammingWords.contains (signWord r.v)) := by decide +kernel

/-- The rows named `Idempot` are a second `[8, 4, 4]` code. -/
theorem idempot_code : IsCode idempotWords := by decide +kernel

theorem hamming_idempot : (hammingWords.filter (idempotWords.contains ·)).length = 4 := by decide +kernel

/-- The word of a set of axes: the digit of axis `i` is the `(7 − i)`-th, as in `Bn8`. -/
def supportWord (s : List (Fin 8)) : ℕ := (s.map fun i => 2 ^ (7 - i.val)).sum

/-- The supports of `ProjectedAreas` as words, with the empty set and the whole. -/
def supportCode : List ℕ := 0 :: 255 :: ProjectedAreas.supports.map supportWord

/-- The exchange of the axes 3 and 4. -/
def swap34 : Fin 8 → Fin 8 := ![0, 1, 2, 4, 3, 5, 6, 7]

/-- A word with its axes relabelled by `σ`. -/
def relabel (σ : Fin 8 → Fin 8) (w : ℕ) : ℕ :=
  ((List.finRange 8).map fun i => if w.testBit (7 - i.val) then 2 ^ (7 - (σ i).val) else 0).sum

/-- **The supports of `ProjectedAreas` are an `[8, 4, 4]` code.** -/
theorem support_code : IsCode supportCode := by decide +kernel

/-- **It is the appendix's Hamming code, with the axes 3 and 4 exchanged.** -/
theorem support_relabel :
    (∀ w ∈ supportCode, relabel swap34 w ∈ hammingWords) ∧
      ∀ w ∈ hammingWords, ∃ u ∈ supportCode, relabel swap34 u = w := by decide +kernel

/-! ## The Fano planes -/

/-- The octonion of eq. (15) and Fig. 13, `{1,2,4}, {1,3,7}, {1,5,6}, {2,3,5}, {2,6,7}, {3,4,6}, {4,5,7}`,
counted from zero. -/
def paperFano : List (List (Fin 7)) := [[0, 1, 3], [0, 2, 6], [0, 4, 5], [1, 2, 4], [1, 5, 6], [2, 3, 5], [3, 4, 6]]

/-- **The paper's octonion is the Fano plane of `PlaquetteCell`**: the same seven lines. -/
theorem paperFano_eq :
    (∀ i : Fin 7, ∃ t ∈ paperFano, PlaquetteCell.fanoLine i = t.toFinset) ∧
      ∀ t ∈ paperFano, ∃ i : Fin 7, PlaquetteCell.fanoLine i = t.toFinset := by decide

/-- Its lines are the triples of links whose codes add to zero (`PlaquetteCell.line_iff_sum`). -/
theorem paperFano_code : ∀ t ∈ paperFano, (t.map PlaquetteCell.code).sum = 0 := by decide

-- BEGIN GENERATED fano
def fanoTable : List (List (List (Fin 7))) := [
  [[0, 1, 2], [0, 3, 4], [0, 5, 6], [1, 3, 5], [1, 4, 6], [2, 3, 6], [2, 4, 5]],
  [[0, 1, 2], [0, 3, 4], [0, 5, 6], [1, 3, 6], [1, 4, 5], [2, 3, 5], [2, 4, 6]],
  [[0, 1, 2], [0, 3, 5], [0, 4, 6], [1, 3, 4], [1, 5, 6], [2, 3, 6], [2, 4, 5]],
  [[0, 1, 2], [0, 3, 5], [0, 4, 6], [1, 3, 6], [1, 4, 5], [2, 3, 4], [2, 5, 6]],
  [[0, 1, 2], [0, 3, 6], [0, 4, 5], [1, 3, 4], [1, 5, 6], [2, 3, 5], [2, 4, 6]],
  [[0, 1, 2], [0, 3, 6], [0, 4, 5], [1, 3, 5], [1, 4, 6], [2, 3, 4], [2, 5, 6]],
  [[0, 1, 3], [0, 2, 4], [0, 5, 6], [1, 2, 5], [1, 4, 6], [2, 3, 6], [3, 4, 5]],
  [[0, 1, 3], [0, 2, 4], [0, 5, 6], [1, 2, 6], [1, 4, 5], [2, 3, 5], [3, 4, 6]],
  [[0, 1, 3], [0, 2, 5], [0, 4, 6], [1, 2, 4], [1, 5, 6], [2, 3, 6], [3, 4, 5]],
  [[0, 1, 3], [0, 2, 5], [0, 4, 6], [1, 2, 6], [1, 4, 5], [2, 3, 4], [3, 5, 6]],
  [[0, 1, 3], [0, 2, 6], [0, 4, 5], [1, 2, 4], [1, 5, 6], [2, 3, 5], [3, 4, 6]],
  [[0, 1, 3], [0, 2, 6], [0, 4, 5], [1, 2, 5], [1, 4, 6], [2, 3, 4], [3, 5, 6]],
  [[0, 1, 4], [0, 2, 3], [0, 5, 6], [1, 2, 5], [1, 3, 6], [2, 4, 6], [3, 4, 5]],
  [[0, 1, 4], [0, 2, 3], [0, 5, 6], [1, 2, 6], [1, 3, 5], [2, 4, 5], [3, 4, 6]],
  [[0, 1, 4], [0, 2, 5], [0, 3, 6], [1, 2, 3], [1, 5, 6], [2, 4, 6], [3, 4, 5]],
  [[0, 1, 4], [0, 2, 5], [0, 3, 6], [1, 2, 6], [1, 3, 5], [2, 3, 4], [4, 5, 6]],
  [[0, 1, 4], [0, 2, 6], [0, 3, 5], [1, 2, 3], [1, 5, 6], [2, 4, 5], [3, 4, 6]],
  [[0, 1, 4], [0, 2, 6], [0, 3, 5], [1, 2, 5], [1, 3, 6], [2, 3, 4], [4, 5, 6]],
  [[0, 1, 5], [0, 2, 3], [0, 4, 6], [1, 2, 4], [1, 3, 6], [2, 5, 6], [3, 4, 5]],
  [[0, 1, 5], [0, 2, 3], [0, 4, 6], [1, 2, 6], [1, 3, 4], [2, 4, 5], [3, 5, 6]],
  [[0, 1, 5], [0, 2, 4], [0, 3, 6], [1, 2, 3], [1, 4, 6], [2, 5, 6], [3, 4, 5]],
  [[0, 1, 5], [0, 2, 4], [0, 3, 6], [1, 2, 6], [1, 3, 4], [2, 3, 5], [4, 5, 6]],
  [[0, 1, 5], [0, 2, 6], [0, 3, 4], [1, 2, 3], [1, 4, 6], [2, 4, 5], [3, 5, 6]],
  [[0, 1, 5], [0, 2, 6], [0, 3, 4], [1, 2, 4], [1, 3, 6], [2, 3, 5], [4, 5, 6]],
  [[0, 1, 6], [0, 2, 3], [0, 4, 5], [1, 2, 4], [1, 3, 5], [2, 5, 6], [3, 4, 6]],
  [[0, 1, 6], [0, 2, 3], [0, 4, 5], [1, 2, 5], [1, 3, 4], [2, 4, 6], [3, 5, 6]],
  [[0, 1, 6], [0, 2, 4], [0, 3, 5], [1, 2, 3], [1, 4, 5], [2, 5, 6], [3, 4, 6]],
  [[0, 1, 6], [0, 2, 4], [0, 3, 5], [1, 2, 5], [1, 3, 4], [2, 3, 6], [4, 5, 6]],
  [[0, 1, 6], [0, 2, 5], [0, 3, 4], [1, 2, 3], [1, 4, 5], [2, 4, 6], [3, 5, 6]],
  [[0, 1, 6], [0, 2, 5], [0, 3, 4], [1, 2, 4], [1, 3, 5], [2, 3, 6], [4, 5, 6]]]
-- END GENERATED fano

/-- Seven triples of distinct points, any two distinct points on exactly one of them. -/
def isFano (L : List (List (Fin 7))) : Bool :=
  L.length == 7 && L.all (fun t => t.length == 3 && decide t.Nodup) &&
    (List.finRange 7).all fun p => (List.finRange 7).all fun q =>
      p == q || (L.filter fun t => t.contains p && t.contains q).length == 1

theorem fanoTable_fano : fanoTable.all isFano = true := by decide +kernel

theorem fanoTable_nodup : fanoTable.length = 30 ∧ fanoTable.Nodup := by decide +kernel

/-- The eleventh Fano plane of eq. (16) is the paper's octonion, `PlaquetteCell`'s. -/
theorem fanoTable_eleven : fanoTable[10]! = paperFano := by decide +kernel

/-- An axis other than `0`, counted from zero among the other seven. -/
def toFin7 (i : Fin 8) : Fin 7 := ⟨i.val - 1, by have := i.isLt; omega⟩

/-- **The seventh Fano plane of eq. (16) is `ProjectedAreas.supports` through the axis `0`.** -/
theorem fanoTable_seven :
    fanoTable[6]! = (ProjectedAreas.supports.filter fun s => s.contains 0).map fun s => (s.erase 0).map toFin7 := by
  decide +kernel

/-! ## The thesis's Hamming code (Ch 8 §8.5.3b) -/

/-- The Fano plane of the thesis's Hamming reading, Ch 8 §8.5.3b ("The Hamming code reading: gauge = parity,
matter = data"): the lines of Sage's Cayley–Dickson octonions, counted from zero, as the thesis's exact check lists
them (`thesis_final/08_gauge_group_fcc/review_checks_2026-09-26/sequential_root/fcc_fano_exact.sage`, the field
`fano_lines_zero_indexed` of its JSON). -/
def thesisFano : List (List (Fin 7)) := [[0, 1, 2], [0, 3, 4], [0, 5, 6], [1, 3, 5], [1, 4, 6], [2, 3, 6], [2, 4, 5]]

/-- **The thesis's Fano plane is the first of the paper's thirty** (eq. (16), `fpi = 1`). -/
theorem thesisFano_eq : thesisFano = fanoTable[0]! := by decide +kernel

/-- A set of points as a word of seven digits: the point `p` is the digit `2ᵖ`. -/
def pointWord (t : List (Fin 7)) : ℕ := (t.map fun p => 2 ^ p.val).sum

/-- The row span over `𝔽₂` of the incidence matrix of a list of lines: every sum (exclusive or) of their words. -/
def rowSpan (L : List (List (Fin 7))) : List ℕ :=
  (L.map pointWord).foldl (fun S r => (S ++ S.map (· ^^^ r)).dedup) [0]

/-- The kernel of the incidence matrix: the words of seven digits meeting every line in an even number of points. -/
def incidenceKernel (L : List (List (Fin 7))) : List ℕ :=
  (List.range 128).filter fun x => L.all fun t => popcount (x &&& pointWord t) % 2 == 0

/-- The thesis's code: the row span of the incidence matrix of its Fano plane. -/
def thesisCode : List ℕ := rowSpan thesisFano

/-- **The thesis's numbers for the code** (§8.5.3b): sixteen words, closed under addition, with weight enumerator
`1 + 7z³ + 7z⁴ + z⁷`: the `[7, 4, 3]` Hamming code. -/
theorem thesisCode_weights :
    thesisCode.length = 16 ∧ thesisCode.Nodup ∧ (∀ a ∈ thesisCode, ∀ b ∈ thesisCode, a ^^^ b ∈ thesisCode) ∧
      (thesisCode.map popcount).count 0 = 1 ∧ (thesisCode.map popcount).count 3 = 7 ∧
        (thesisCode.map popcount).count 4 = 7 ∧ (thesisCode.map popcount).count 7 = 1 := by decide +kernel

/-- **The thesis's numbers for the kernel** (§8.5.3b): the simplex code, eight words with weight enumerator
`1 + 7z⁴`; and the row span is exactly the words orthogonal to it (the thesis's `ker H = rowspan M`). -/
theorem thesisKernel :
    (incidenceKernel thesisFano).length = 8 ∧
      ((incidenceKernel thesisFano).map popcount).count 0 = 1 ∧
        ((incidenceKernel thesisFano).map popcount).count 4 = 7 ∧
          ∀ x < 128, x ∈ thesisCode ↔ (incidenceKernel thesisFano).all fun k => popcount (x &&& k) % 2 == 0 := by
  decide +kernel

/-- A word of eight digits with the axis `0` deleted: the axes `1, …, 7` become the points `0, …, 6`. -/
def puncture0 (w : ℕ) : ℕ :=
  ((List.finRange 7).map fun p => if w.testBit (6 - p.val) then 2 ^ p.val else 0).sum

/-- A word of seven digits put on the axes `1, …, 7`, with the parity of its weight as the digit of the axis `0`. -/
def extendParity (x : ℕ) : ℕ :=
  (if popcount x % 2 = 1 then 128 else 0) +
    ((List.finRange 7).map fun p => if x.testBit p.val then 2 ^ (6 - p.val) else 0).sum

/-- **The appendix's Hamming code with the axis `0` deleted is the thesis's code**, with no relabelling: the axes
`1, …, 7`, in order, are the points `0, …, 6` of the thesis's Fano plane. -/
theorem hamming_puncture : (hammingWords.map puncture0).Perm thesisCode := by decide +kernel

/-- **The appendix's Hamming code is the thesis's code with one parity digit**: each word of the thesis's code with
the parity of its weight written on the axis `0`. The `[8, 4, 4]` of the appendix is the `[7, 4, 3]` of §8.5.3b
extended. -/
theorem hamming_extend : hammingWords.Perm (thesisCode.map extendParity) := by decide +kernel

/-- A word of seven digits with its points relabelled: the point `p` goes to `σ[p]`. -/
def relabel7 (σ : List (Fin 7)) (x : ℕ) : ℕ :=
  ((List.finRange 7).map fun p => if x.testBit p.val then 2 ^ (σ.getD p.val 0).val else 0).sum

/-- The relabelling `σ` carries the appendix's code, the axis `0` deleted, to the thesis's code. -/
def carriesCode (σ : List (Fin 7)) : Bool :=
  decide (((hammingWords.map puncture0).map (relabel7 σ)).Perm thesisCode)

/-- The orderings of the seven points that carry the code to the thesis's code. -/
def codeLabellings : List (List (Fin 7)) := (List.finRange 7).permutations'.filter carriesCode

/-- Every ordering of the seven points is listed once (`List.mem_permutations'`, `List.nodup_permutations`). -/
theorem mem_codeLabellings (σ : List (Fin 7)) :
    σ ∈ codeLabellings ↔ σ.Perm (List.finRange 7) ∧ carriesCode σ = true := by
  simp [codeLabellings, List.mem_permutations']

theorem codeLabellings_nodup : codeLabellings.Nodup :=
  ((List.permutations_perm_permutations' _).nodup_iff.mp
    (List.nodup_permutations _ (List.nodup_finRange 7))).filter _

/-- **168 of the 5040 relabellings carry the appendix's code to the thesis's**, the identity among them: the
automorphisms of the code, `168 = |GL(3, 2)|`, the count of the thesis's eq. (fano-aut-168) in §8.5.3. The
thesis's `FanoOctonion.lean` takes 168 as a defined number (`fanoAutOrder`) and checks the group order in Sage;
here the count is made by the kernel. -/
theorem codeLabellings_length : codeLabellings.length = 168 ∧ List.finRange 7 ∈ codeLabellings := by
  decide +kernel

/-! ## The octonion columns -/

/-- The pairs (Fano plane, sign mask) of the two octonions of every root. -/
def slots : List (ℕ × ℕ) := rows.flatMap fun r => r.fpi.zip r.mask

theorem slots_length : slots.length = 480 := by decide +kernel

/-- **Each of the 480 octonions is given to exactly one root and one value of the flip bit.** -/
theorem slots_nodup : slots.Nodup := by decide +kernel

theorem slots_per_plane :
    (List.range' 1 30).map (fun k => (slots.filter (·.1 == k)).length) = List.replicate 30 16 := by decide +kernel

theorem no_octonion_iff : ∀ r ∈ rows, r.fpi = [] ↔ has r .ortho8 = true := by decide +kernel

/-! ## The ninth row and the ninth bit -/

/-- **The ninth row of Pascal's triangle.** By their number of ones the 256 words are
`1, 8, 28, 56, 70, 56, 28, 8, 1`. The 16 left out are the words with one 1 or seven, the columns 2 and 8 of the
row (the paper, §II), and the 240 roots are the rest, `1 + 28 + 56 + 70 + 56 + 28 + 1`. -/
theorem pascal_row_nine :
    (List.range 9).map (fun k => (rows.filter fun r => popcount r.bits == k).length) =
        [1, 8, 28, 56, 70, 56, 28, 8, 1] ∧
      (List.range 9).map (fun k => (rows.filter fun r => isRoot r && popcount r.bits == k).length) =
        [1, 0, 28, 56, 70, 56, 28, 0, 1] ∧
      ∀ r ∈ rows, has r .ortho8 = (popcount r.bits == 1 || popcount r.bits == 7) := by decide +kernel

/-- **The ninth bit.** With the flip bit as a ninth digit there are `2⁹ = 512` words: the 480 of the 240 roots
with either value of the flip bit carry 480 different octonions, and the 32 of the 16 words left out carry
none (the paper, §V: `512 = 480 + 32`). -/
theorem nine_bits :
    2 * (rows.filter isRoot).length = 480 ∧ 2 * (rows.filter (fun r => !isRoot r)).length = 32 ∧
      slots.length = 2 * (rows.filter isRoot).length ∧ slots.Nodup := by decide +kernel

/-- **The kind of a word is its weight** (the paper's Fig. 8, column by column). Even weight: a half-integer root
(whose sign word it is, `half_bits`); weight 3 or 5: a root of `D₈`; weight 1 or 7: one of the 16 vectors `±eᵢ`. -/
theorem kind_of_weight :
    ∀ r ∈ rows, (isHalf r.v = (popcount r.bits % 2 == 0)) ∧
      (isD8 r.v = (popcount r.bits == 3 || popcount r.bits == 5)) ∧
        (has r .ortho8 = (popcount r.bits == 1 || popcount r.bits == 7)) := by decide +kernel

/-- **The columns of Fig. 8**: the 128 half-integer roots are `1 + 28 + 70 + 28 + 1` by weight, the 112 roots of `D₈`
are `56 + 56`. -/
theorem pascal_columns :
    (List.range 9).map (fun k => (rows.filter fun r => isHalf r.v && popcount r.bits == k).length) =
        [1, 0, 28, 0, 70, 0, 28, 0, 1] ∧
      (List.range 9).map (fun k => (rows.filter fun r => isD8 r.v && popcount r.bits == k).length) =
        [0, 0, 0, 56, 0, 56, 0, 0, 0] := by decide +kernel

/-! ## The cells -/

/-- **`24cell = 16Cell ∪ 8Cell`**, disjointly. -/
theorem cell24_split :
    ∀ r ∈ rows, has r .cell24 = (has r .cell16 || has r .cell8) ∧ (has r .cell16 && has r .cell8) = false := by
  decide +kernel

/-- **`H4 = 24cellH4 ∪ snub24H4`**, `H4F = 24cellH4F ∪ snub24H4F`. -/
theorem H4_split :
    ∀ r ∈ rows, has r .H4 = (has r .cell24H4 || has r .snub24H4) ∧
      has r .H4F = (has r .cell24H4F || has r .snub24H4F) := by decide +kernel

/-- `H4` and `H4F` are disjoint and together the 240 roots. -/
theorem H4_partition :
    ∀ r ∈ rows, isRoot r = (has r .H4 || has r .H4F) ∧ (has r .H4 && has r .H4F) = false := by decide +kernel

/-! ## `D₈` and the half-steps of norm two -/

/-- A doubled vector, halved, as an integer octonion. -/
def toOct (v : List ℤ) : Oct ℤ :=
  ⟨v.getD 0 0 / 2, v.getD 1 0 / 2, v.getD 2 0 / 2, v.getD 3 0 / 2, v.getD 4 0 / 2, v.getD 5 0 / 2, v.getD 6 0 / 2,
    v.getD 7 0 / 2⟩

/-- The square norms of the two quaternion halves of a doubled vector, halved. -/
def halfNorms (v : List ℤ) : ℤ × ℤ := (sq ((v.take 4).map (· / 2)), sq ((v.drop 4).map (· / 2)))

/-- Halved, the roots of `D₈` are integer octonions of norm two (`NormTwo`). -/
theorem D8_norm_two : ∀ r ∈ named .D8, Oct.normSq (toOct r.v) = 2 := by decide +kernel

/-- **24 in each half, 64 with a unit in each.** -/
theorem D8_split :
    ((named .D8).map fun r => halfNorms r.v).count (2, 0) = 24 ∧
      ((named .D8).map fun r => halfNorms r.v).count (0, 2) = 24 ∧
        ((named .D8).map fun r => halfNorms r.v).count (1, 1) = 64 := by decide +kernel

/-- The number of `D₈` rows is the count of `NormTwo.count_oct_two`. -/
theorem D8_count_eq_normTwo :
    (named .D8).length = (HalfBlock.ofNorm 2).length * (HalfBlock.ofNorm 0).length +
      (HalfBlock.ofNorm 0).length * (HalfBlock.ofNorm 2).length +
        (HalfBlock.ofNorm 1).length * (HalfBlock.ofNorm 1).length := by
  rw [NormTwo.count_oct_two]
  decide +kernel

/-- The rows named `D4` are the 48 inside one half. -/
theorem D4_iff : ∀ r ∈ rows, has r .D4 = (has r .D8 && halfNorms r.v != (1, 1)) := by decide +kernel

/-- The rows named `6Cube` are half-integer: not the 64 of `D8_split`. -/
theorem cube6_half : ∀ r ∈ named .cube6, isHalf r.v = true := by decide +kernel

/-! ## A root is a word -/

/-- The simple roots of eq. (7), doubled. -/
def srm : List (List ℤ) :=
  [[2, -2, 0, 0, 0, 0, 0, 0], [0, 2, -2, 0, 0, 0, 0, 0], [0, 0, 2, -2, 0, 0, 0, 0], [0, 0, 0, 2, -2, 0, 0, 0],
    [-1, -1, -1, -1, -1, -1, -1, -1], [0, 0, 0, 0, 0, 2, 2, 0], [0, 0, 0, 0, 2, -2, 0, 0],
    [0, 0, 0, 0, 0, 2, -2, 0]]

/-- The vector of the simple roots with the multiplicities `c`. -/
def combo (c : List ℤ) : List ℤ := (List.range 8).map fun j => ((c.zip srm).map fun p => p.1 * p.2.getD j 0).sum

/-- **Every root is the sum of its letters**: the simple roots, with the multiplicities of its `Rt8` column
(eq. (9)). -/
theorem root_eq_combo : ∀ r ∈ rows, isRoot r = true → r.v = combo r.rt := by decide +kernel

/-- Its height is the number of letters. -/
theorem height_eq : ∀ r ∈ rows, isRoot r = true → r.rt.sum.natAbs = r.ht := by decide +kernel

end YangMills.E8Names
