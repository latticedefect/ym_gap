import Mathlib
import YMGap.E8Names
import E8Hodge

/-!
# The paths of `E₈`: Moxness's appendix A, every root a word in eight letters (2026-11-18)

Tom, 2026-11-18: "the appendix named all of them and the paths"; "Yes, into Lean".

## Where it comes from

J. G. Moxness, *The 3D Visualization of E8 using an H4 Folding Matrix* (2014), rh-lean
`literature/papers/E8toH4fold.pdf`, appendix A (pages 15–19): the Cartan matrix in the paper's order of the
nodes (Fig. 7), the 120 positive roots in simple-root coordinates with their weights and heights, and their Hasse
diagram, in which an edge labelled `i` joins a root to the root one simple root `i` higher. `cartan` and
`posRoots` below are transcribed by `scratch_e8_appendix/gen_lean.py`; `paths` is one path for each root, read off
the diagram by the same script.

## What is here

* **The Cartan matrix and the roots.** `cartan_eq_srm`: the Cartan matrix is the Gram matrix of the simple roots
  of eq. (7) (`E8Names.srm`, doubled), eq. (8). `posRoots_length`, `posRoots_nodup`, `posRoots_nonneg`,
  **`posRoots_norm`**: 120 different vectors of nonnegative integers, each of square norm two in the Cartan form.
* **The letters and the paths.** A simple root is a letter (`letter`, `simple_mem`). A word in the eight letters
  is a list of them; `wordVec w` counts how often each letter is used. **`path_word`**: the word of `paths` is a
  word for its root; **`path_length`**: its length is the height; **`path_steps`**: every prefix of it is a root,
  so the path climbs the Hasse diagram one letter at a time from a simple root.
* **The heights.** **`height_counts`**: the number of positive roots of height `1, 2, …, 29`.
  **`exponents`**: read across, those counts give `29, 23, 19, 17, 13, 11, 7, 1`, the exponents of `E₈`
  (Kostant's partition, as a count; the exponents are `1, 7, 11, 13, 17, 19, 23, 29`, the residues prime to 30).
  **`highest`**: one root of height 29, `(2, 3, 4, 5, 2, 4, 6, 3)`; `29 + 1 = 30` is the Coxeter number, the
  order of the Coxeter element of rh-lean's `E8Fold.lean` (`C³⁰ = 1`).
* **The join with appendix B.** `rows_on_paths`: the `Rt8` column of every root of `E8Names.rows` is a positive
  root or the negative of one; `rows_positive`: 120 are positive. With `E8Names.root_eq_combo` every row of the
  table is (up to sign) the word of its path, summed. `hamming_heights`: the lengths of the paths of the sixteen
  rows of the Hamming code.
* **The join with rh-lean's Hodge model** (`E8Hodge.lean`, copied from rh-lean and adapted to this pin,
  `E8Hodge.pin.diff`). **`cartan_eq_E8`**: the paper's Cartan matrix is Mathlib's `CartanMatrix.E₈` with its nodes
  relabelled (`paperNode`). **`rows_eq_rootList`**: in Mathlib's coordinates the 240 roots of the table are exactly
  rh-lean's `rootList`, and **`rows_shioda_height`**: each is a section of Shioda height two in the Néron–Severi
  lattice `U ⊕ E₈(−1)` of a rational elliptic surface, the solved model of the Hodge index (signature `(1, 9)`,
  ample-type class `H = e + f`, `E₈` positive on the complement of `U`). The model's own audit: its Hodge hypothesis
  is checked from the definiteness of `E₈`, not derived from geometry; nothing in it is about the transfer form of
  the Wilson theory (`HodgeIndex.FamilyHodge` is open).

## What it means here, and what it does not

A path is a word and its root is the word compressed: `wordVec` keeps how often each letter is used and forgets
their order, and many paths give one root. In `WordHalfStep.lean` a coarse link is the word of fine links of its
staircase and the holonomy keeps their product. Both are compressions of a word to one letter; they are not
joined by any theorem here. Nothing in this file is about gauge fields.
-/

namespace YangMills.E8Paths

open YangMills.E8Names

-- BEGIN GENERATED appendixA
def cartan : List (List ℤ) :=
  [[2, -1, 0, 0, 0, 0, 0, 0],
   [-1, 2, -1, 0, 0, 0, 0, 0],
   [0, -1, 2, -1, 0, 0, 0, 0],
   [0, 0, -1, 2, 0, 0, -1, 0],
   [0, 0, 0, 0, 2, -1, 0, 0],
   [0, 0, 0, 0, -1, 2, -1, 0],
   [0, 0, 0, -1, 0, -1, 2, -1],
   [0, 0, 0, 0, 0, 0, -1, 2]]

def posRoots : List (List ℤ) := [
  [1, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 1],
  [1, 1, 0, 0, 0, 0, 0, 0],
  [0, 1, 1, 0, 0, 0, 0, 0],
  [0, 0, 1, 1, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 1, 0],
  [0, 0, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 1, 1, 0],
  [0, 0, 0, 0, 0, 0, 1, 1],
  [1, 1, 1, 0, 0, 0, 0, 0],
  [0, 1, 1, 1, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 1, 1, 0],
  [0, 0, 1, 1, 0, 0, 1, 0],
  [0, 0, 0, 0, 1, 1, 1, 0],
  [0, 0, 0, 1, 0, 0, 1, 1],
  [0, 0, 0, 0, 0, 1, 1, 1],
  [0, 0, 0, 1, 0, 1, 1, 1],
  [1, 1, 1, 1, 0, 0, 0, 0],
  [0, 1, 1, 1, 0, 0, 1, 0],
  [0, 0, 1, 1, 0, 1, 1, 0],
  [0, 0, 1, 1, 0, 0, 1, 1],
  [0, 0, 0, 1, 1, 1, 1, 0],
  [0, 0, 0, 0, 1, 1, 1, 1],
  [0, 0, 1, 1, 0, 1, 1, 1],
  [1, 1, 1, 1, 0, 0, 1, 0],
  [0, 0, 1, 1, 1, 1, 1, 0],
  [0, 0, 0, 1, 1, 1, 1, 1],
  [0, 1, 1, 1, 0, 1, 1, 0],
  [0, 1, 1, 1, 0, 0, 1, 1],
  [0, 0, 0, 1, 0, 1, 2, 1],
  [0, 0, 1, 1, 1, 1, 1, 1],
  [1, 1, 1, 1, 0, 1, 1, 0],
  [1, 1, 1, 1, 0, 0, 1, 1],
  [0, 1, 1, 1, 1, 1, 1, 0],
  [0, 1, 1, 1, 0, 1, 1, 1],
  [0, 0, 1, 1, 0, 1, 2, 1],
  [0, 0, 0, 1, 1, 1, 2, 1],
  [0, 1, 1, 1, 1, 1, 1, 1],
  [1, 1, 1, 1, 1, 1, 1, 0],
  [0, 0, 1, 1, 1, 1, 2, 1],
  [0, 0, 1, 2, 0, 1, 2, 1],
  [1, 1, 1, 1, 0, 1, 1, 1],
  [0, 1, 1, 1, 0, 1, 2, 1],
  [0, 0, 0, 1, 1, 2, 2, 1],
  [1, 1, 1, 1, 0, 1, 2, 1],
  [0, 1, 1, 2, 0, 1, 2, 1],
  [1, 1, 1, 1, 1, 1, 1, 1],
  [0, 1, 1, 1, 1, 1, 2, 1],
  [0, 0, 1, 1, 1, 2, 2, 1],
  [0, 0, 1, 2, 1, 1, 2, 1],
  [1, 1, 1, 2, 0, 1, 2, 1],
  [0, 1, 2, 2, 0, 1, 2, 1],
  [0, 0, 1, 2, 1, 2, 2, 1],
  [0, 1, 1, 2, 1, 1, 2, 1],
  [1, 1, 1, 1, 1, 1, 2, 1],
  [0, 1, 1, 1, 1, 2, 2, 1],
  [1, 1, 1, 1, 1, 2, 2, 1],
  [1, 1, 2, 2, 0, 1, 2, 1],
  [1, 1, 1, 2, 1, 1, 2, 1],
  [0, 1, 2, 2, 1, 1, 2, 1],
  [0, 0, 1, 2, 1, 2, 3, 1],
  [0, 1, 1, 2, 1, 2, 2, 1],
  [1, 1, 2, 2, 1, 1, 2, 1],
  [1, 1, 1, 2, 1, 2, 2, 1],
  [0, 1, 2, 2, 1, 2, 2, 1],
  [1, 2, 2, 2, 0, 1, 2, 1],
  [0, 0, 1, 2, 1, 2, 3, 2],
  [0, 1, 1, 2, 1, 2, 3, 1],
  [1, 1, 2, 2, 1, 2, 2, 1],
  [1, 1, 1, 2, 1, 2, 3, 1],
  [1, 2, 2, 2, 1, 1, 2, 1],
  [0, 1, 2, 2, 1, 2, 3, 1],
  [0, 1, 1, 2, 1, 2, 3, 2],
  [0, 1, 2, 3, 1, 2, 3, 1],
  [1, 2, 2, 2, 1, 2, 2, 1],
  [0, 1, 2, 2, 1, 2, 3, 2],
  [1, 1, 2, 2, 1, 2, 3, 1],
  [1, 1, 1, 2, 1, 2, 3, 2],
  [0, 1, 2, 3, 1, 2, 3, 2],
  [1, 1, 2, 3, 1, 2, 3, 1],
  [1, 2, 2, 2, 1, 2, 3, 1],
  [1, 1, 2, 2, 1, 2, 3, 2],
  [1, 2, 2, 3, 1, 2, 3, 1],
  [1, 1, 2, 3, 1, 2, 3, 2],
  [1, 2, 2, 2, 1, 2, 3, 2],
  [0, 1, 2, 3, 1, 2, 4, 2],
  [1, 2, 3, 3, 1, 2, 3, 1],
  [1, 1, 2, 3, 1, 2, 4, 2],
  [1, 2, 2, 3, 1, 2, 3, 2],
  [0, 1, 2, 3, 1, 3, 4, 2],
  [1, 2, 3, 3, 1, 2, 3, 2],
  [1, 2, 2, 3, 1, 2, 4, 2],
  [1, 1, 2, 3, 1, 3, 4, 2],
  [0, 1, 2, 3, 2, 3, 4, 2],
  [1, 2, 2, 3, 1, 3, 4, 2],
  [1, 2, 3, 3, 1, 2, 4, 2],
  [1, 1, 2, 3, 2, 3, 4, 2],
  [1, 2, 3, 4, 1, 2, 4, 2],
  [1, 2, 3, 3, 1, 3, 4, 2],
  [1, 2, 2, 3, 2, 3, 4, 2],
  [1, 2, 3, 3, 2, 3, 4, 2],
  [1, 2, 3, 4, 1, 3, 4, 2],
  [1, 2, 3, 4, 1, 3, 5, 2],
  [1, 2, 3, 4, 2, 3, 4, 2],
  [1, 2, 3, 4, 2, 3, 5, 2],
  [1, 2, 3, 4, 1, 3, 5, 3],
  [1, 2, 3, 4, 2, 3, 5, 3],
  [1, 2, 3, 4, 2, 4, 5, 2],
  [1, 2, 3, 4, 2, 4, 5, 3],
  [1, 2, 3, 4, 2, 4, 6, 3],
  [1, 2, 3, 5, 2, 4, 6, 3],
  [1, 2, 4, 5, 2, 4, 6, 3],
  [1, 3, 4, 5, 2, 4, 6, 3],
  [2, 3, 4, 5, 2, 4, 6, 3]]

def paths : List (List (Fin 8)) := [
  [0],
  [1],
  [2],
  [3],
  [4],
  [5],
  [6],
  [7],
  [1, 0],
  [2, 1],
  [3, 2],
  [6, 3],
  [5, 4],
  [6, 5],
  [7, 6],
  [2, 1, 0],
  [3, 2, 1],
  [6, 5, 3],
  [6, 3, 2],
  [6, 5, 4],
  [7, 6, 3],
  [7, 6, 5],
  [7, 6, 5, 3],
  [3, 2, 1, 0],
  [6, 3, 2, 1],
  [6, 5, 3, 2],
  [7, 6, 3, 2],
  [6, 5, 4, 3],
  [7, 6, 5, 4],
  [7, 6, 5, 3, 2],
  [6, 3, 2, 1, 0],
  [6, 5, 4, 3, 2],
  [7, 6, 5, 4, 3],
  [6, 5, 3, 2, 1],
  [7, 6, 3, 2, 1],
  [7, 6, 5, 3, 6],
  [7, 6, 5, 4, 3, 2],
  [6, 5, 3, 2, 1, 0],
  [7, 6, 3, 2, 1, 0],
  [6, 5, 4, 3, 2, 1],
  [7, 6, 5, 3, 2, 1],
  [7, 6, 5, 3, 6, 2],
  [7, 6, 5, 3, 6, 4],
  [7, 6, 5, 4, 3, 2, 1],
  [6, 5, 4, 3, 2, 1, 0],
  [7, 6, 5, 3, 6, 4, 2],
  [7, 6, 5, 3, 6, 2, 3],
  [7, 6, 5, 3, 2, 1, 0],
  [7, 6, 5, 3, 6, 2, 1],
  [7, 6, 5, 3, 6, 4, 5],
  [7, 6, 5, 3, 6, 2, 1, 0],
  [7, 6, 5, 3, 6, 2, 3, 1],
  [7, 6, 5, 4, 3, 2, 1, 0],
  [7, 6, 5, 3, 6, 4, 2, 1],
  [7, 6, 5, 3, 6, 4, 5, 2],
  [7, 6, 5, 3, 6, 4, 2, 3],
  [7, 6, 5, 3, 6, 2, 3, 1, 0],
  [7, 6, 5, 3, 6, 2, 3, 1, 2],
  [7, 6, 5, 3, 6, 4, 5, 2, 3],
  [7, 6, 5, 3, 6, 4, 2, 3, 1],
  [7, 6, 5, 3, 6, 4, 2, 1, 0],
  [7, 6, 5, 3, 6, 4, 5, 2, 1],
  [7, 6, 5, 3, 6, 4, 5, 2, 1, 0],
  [7, 6, 5, 3, 6, 2, 3, 1, 2, 0],
  [7, 6, 5, 3, 6, 4, 2, 3, 1, 0],
  [7, 6, 5, 3, 6, 4, 2, 3, 1, 2],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 1],
  [7, 6, 5, 3, 6, 4, 2, 3, 1, 2, 0],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 1, 0],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 1, 2],
  [7, 6, 5, 3, 6, 2, 3, 1, 2, 0, 1],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 1],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 1, 2, 0],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 1, 0],
  [7, 6, 5, 3, 6, 4, 2, 3, 1, 2, 0, 1],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 1, 2],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7, 1],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 1, 2, 3],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 1, 2, 0, 1],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7, 1, 2],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 1, 2, 0],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7, 1, 0],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7, 1, 2, 3],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 1, 2, 3, 0],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 1, 2, 0, 1],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7, 1, 2, 0],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 1, 2, 3, 0, 1],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7, 1, 2, 3, 0],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7, 1, 2, 0, 1],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7, 1, 2, 3, 6],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 1, 2, 3, 0, 1, 2],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7, 1, 2, 3, 6, 0],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7, 1, 2, 3, 0, 1],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7, 1, 2, 3, 6, 5],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7, 1, 2, 3, 0, 1, 2],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7, 1, 2, 3, 6, 0, 1],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7, 1, 2, 3, 6, 5, 0],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7, 1, 2, 3, 6, 5, 4],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7, 1, 2, 3, 6, 5, 0, 1],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7, 1, 2, 3, 6, 0, 1, 2],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7, 1, 2, 3, 6, 5, 4, 0],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7, 1, 2, 3, 6, 0, 1, 2, 3],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7, 1, 2, 3, 6, 5, 0, 1, 2],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7, 1, 2, 3, 6, 5, 4, 0, 1],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7, 1, 2, 3, 6, 5, 4, 0, 1, 2],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7, 1, 2, 3, 6, 5, 0, 1, 2, 3],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7, 1, 2, 3, 6, 5, 0, 1, 2, 3, 6],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7, 1, 2, 3, 6, 5, 4, 0, 1, 2, 3],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7, 1, 2, 3, 6, 5, 0, 1, 2, 3, 6, 4],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7, 1, 2, 3, 6, 5, 0, 1, 2, 3, 6, 7],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7, 1, 2, 3, 6, 5, 0, 1, 2, 3, 6, 7, 4],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7, 1, 2, 3, 6, 5, 0, 1, 2, 3, 6, 4, 5],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7, 1, 2, 3, 6, 5, 0, 1, 2, 3, 6, 7, 4, 5],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7, 1, 2, 3, 6, 5, 0, 1, 2, 3, 6, 7, 4, 5, 6],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7, 1, 2, 3, 6, 5, 0, 1, 2, 3, 6, 7, 4, 5, 6, 3],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7, 1, 2, 3, 6, 5, 0, 1, 2, 3, 6, 7, 4, 5, 6, 3, 2],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7, 1, 2, 3, 6, 5, 0, 1, 2, 3, 6, 7, 4, 5, 6, 3, 2, 1],
  [7, 6, 5, 3, 6, 4, 5, 2, 3, 6, 7, 1, 2, 3, 6, 5, 0, 1, 2, 3, 6, 7, 4, 5, 6, 3, 2, 1, 0]]
-- END GENERATED appendixA

/-- The dot product of two lists. -/
def dot (a b : List ℤ) : ℤ := ((a.zip b).map fun p => p.1 * p.2).sum

/-- **The Cartan matrix is the Gram matrix of the simple roots** (eq. (8); the simple roots are doubled, so the
Gram matrix is four times the Cartan matrix). -/
theorem cartan_eq_srm : srm.map (fun a => srm.map fun b => dot a b) = cartan.map (fun row => row.map (4 * ·)) := by
  decide +kernel

/-- The Cartan form. -/
def quad (r : List ℤ) : ℤ := dot r (cartan.map fun row => dot row r)

theorem posRoots_length : posRoots.length = 120 := by decide +kernel

theorem posRoots_nodup : posRoots.Nodup := by decide +kernel

theorem posRoots_nonneg : ∀ r ∈ posRoots, ∀ x ∈ r, 0 ≤ x := by decide +kernel

/-- **Every positive root has square norm two.** -/
theorem posRoots_norm : ∀ r ∈ posRoots, quad r = 2 := by decide +kernel

/-! ## Letters, words and paths -/

/-- The letter `i`: the simple root `i`. -/
def letter (i : Fin 8) : List ℤ := (List.finRange 8).map fun j => if j = i then 1 else 0

/-- How often each letter is used in the word `w`: the word, compressed to a vector. -/
def wordVec (w : List (Fin 8)) : List ℤ := (List.finRange 8).map fun j => (w.count j : ℤ)

/-- The height: the sum of the coordinates. -/
def height (r : List ℤ) : ℤ := r.sum

theorem simple_mem : ∀ i : Fin 8, letter i ∈ posRoots := by decide +kernel

theorem paths_length : paths.length = 120 := by decide +kernel

/-- **The word of each path is a word for its root.** -/
theorem path_word : ∀ p ∈ posRoots.zip paths, wordVec p.2 = p.1 := by decide +kernel

/-- **Its length is the height.** -/
theorem path_length : ∀ p ∈ posRoots.zip paths, (p.2.length : ℤ) = height p.1 := by decide +kernel

/-- **Every prefix is a root**: the path climbs the Hasse diagram one letter at a time. -/
theorem path_steps : ∀ p ∈ posRoots.zip paths, ∀ m ∈ List.range' 1 p.2.length, wordVec (p.2.take m) ∈ posRoots := by
  decide +kernel

/-! ## The heights -/

/-- The number of positive roots of each height `1, …, 29`. -/
theorem height_counts :
    (List.range' 1 29).map (fun h => (posRoots.filter fun r => height r == (h : ℤ)).length) =
      [8, 7, 7, 7, 7, 7, 7, 6, 6, 6, 6, 5, 5, 4, 4, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1] := by decide +kernel

/-- **The exponents of `E₈`**: for `k = 1, …, 8`, the number of heights with at least `k` roots. -/
theorem exponents :
    (List.range' 1 8).map (fun k => ((List.range' 1 29).filter fun h =>
        k ≤ (posRoots.filter fun r => height r == (h : ℤ)).length).length) = [29, 23, 19, 17, 13, 11, 7, 1] := by
  decide +kernel

/-- **One root of height 29**, and `29 + 1 = 30`, the Coxeter number. -/
theorem highest : posRoots.filter (fun r => height r == 29) = [[2, 3, 4, 5, 2, 4, 6, 3]] := by decide +kernel

/-! ## The join with appendix B -/

/-- Every root of the table is a positive root or its negative. -/
theorem rows_on_paths : ∀ r ∈ rows, isRoot r = true → r.rt ∈ posRoots ∨ r.rt.map Neg.neg ∈ posRoots := by
  decide +kernel

theorem rows_positive : (rows.filter fun r => isRoot r && posRoots.contains r.rt).length = 120 := by decide +kernel

/-- The heights of the sixteen rows of the Hamming code. -/
theorem hamming_heights :
    (named .Hamming).map Row.ht = [1, 19, 15, 11, 13, 11, 11, 11, 11, 11, 11, 13, 11, 15, 19, 1] := by decide +kernel

/-! ## The join with rh-lean's Hodge model: the 240 roots are Shioda's

Tom, 2026-11-18: "any releationship to a hodge solution"; "ther version is tiny copy and move it to ym and just fix
the errors". `E8Hodge.lean` (rh-lean `intake/raw/plans_2026-11-02/e8_hodge/`, adapted in `E8Hodge.pin.diff`): the
Néron–Severi lattice `U ⊕ E₈(−1)` of a rational elliptic surface, signature `(1, 9)`, the ample-type class `H = e + f`,
Shioda's Mordell–Weil lattice `E₈` on the complement of `U` with the Cartan form as height, and its 240 vectors of
height two (`rootList`, `e8_height_two_card`). -/

open Matrix

/-- The paper's node of Mathlib's node: `CartanMatrix.E₈`'s node `i` is the paper's node `paperNode i` (Fig. 7). The
branch node `3 ↦ 6`; the short arm `1 ↦ 7`; the arm of two `2, 0 ↦ 5, 4`; the long arm `4, 5, 6, 7 ↦ 3, 2, 1, 0`. -/
def paperNode : Fin 8 → Fin 8 := ![4, 7, 5, 6, 3, 2, 1, 0]

theorem paperNode_bijective : Function.Bijective paperNode := by decide

/-- **The paper's Cartan matrix is Mathlib's `E₈`** once the nodes are relabelled by `paperNode`. -/
theorem cartan_eq_E8 :
    ∀ i j : Fin 8, (cartan.getD (paperNode i) []).getD (paperNode j) 0 = CartanMatrix.E₈ i j := by
  decide

/-- A root in the paper's simple-root coordinates, written in Mathlib's. -/
def toMathlib (r : List ℤ) : Fin 8 → ℤ := fun i => r.getD (paperNode i) 0

/-- **The 240 roots of the table are rh-lean's 240**: in Mathlib's coordinates the `Rt8` columns of the 240 roots of
appendix B are, without repetition, exactly `RH.Plans.E8Hodge.rootList`, the integer vectors of `E₈` form two
(`roots_eq_rootList`). -/
theorem rows_eq_rootList :
    ((rows.filter isRoot).map fun r => toMathlib r.rt).Perm RH.Plans.E8Hodge.rootList := by decide +kernel

/-- **Every root of the table is a section of Shioda height two** in the Hodge model `U ⊕ E₈(−1)`: the height
`−B(P, P)` of its class in `T⊥ = E₈(−1)` is `2` (`height_int`). The 240 are all of them (`e8_height_two_card`). -/
theorem rows_shioda_height :
    ∀ r ∈ rows, isRoot r = true →
      -RH.Plans.E8Hodge.latB (RH.Plans.E8Hodge.ι8 fun i => ((toMathlib r.rt i : ℤ) : ℝ))
          (RH.Plans.E8Hodge.ι8 fun i => ((toMathlib r.rt i : ℤ) : ℝ)) = 2 := by
  intro r hr hroot
  have hmem : toMathlib r.rt ∈ RH.Plans.E8Hodge.rootList :=
    rows_eq_rootList.mem_iff.1 (List.mem_map.2 ⟨r, List.mem_filter.2 ⟨hr, hroot⟩, rfl⟩)
  have hq : toMathlib r.rt ⬝ᵥ (CartanMatrix.E₈ *ᵥ toMathlib r.rt) = 2 := by
    have h := Set.ext_iff.1 RH.Plans.E8Hodge.roots_eq_rootList (toMathlib r.rt)
    simp only [Set.mem_setOf_eq] at h
    exact h.2 hmem
  rw [RH.Plans.E8Hodge.height_int, hq]
  norm_num

end YangMills.E8Paths
