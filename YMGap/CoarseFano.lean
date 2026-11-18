import YMGap.CoarseSpans
import YMGap.E8Names
import YMGap.NormTwo
import YMGap.ProjectedAreas

/-!
# The coarse plaquette is the Fano plane (2026-11-18)

## Where this comes from

Tom, 2026-11-16: "two plaquettes is the Fano plane" (`YMGap/PlaquetteCell.lean`, counts only). Tom, 2026-11-18, on
the coarse plaquette of `1 + i + j` having lattice area seven and Euclidean area three, the `n` and `d` of the
`[7, 4, 3]` Hamming code: "yes the plaqueet is the fano structure I keep telling you that!"; "do you not see how this
comes together"; to this file, "Yes, write it".

`YMGap/CoarseLoopPairs.lean` has the seven plaquettes of a smallest closed set on the loop of a coarse plaquette of the
half-step by `1 + i + j` (`surface k`, one in each of the six coordinate planes, `surface_all_planes`).
`YMGap/CoarseSpans.lean`: seven is the order of the loop at strong coupling on their torus (`spans_coarse`).
`YMGap/E8Names.lean`: the thesis's Fano plane (`thesisFano`), its `[7, 4, 3]` code (`thesisCode`), the appendix's
`[8, 4, 4]` code of `E₈` punctured to it (`hamming_puncture`), and the 168 labellings carrying one code to the other
(`codeLabellings_length`).

## What is here

The six coordinate planes of `ℤ⁴` are the six edges of the complete graph on the four axes; with one more point they
are the Fano plane: the four triangles (the three planes of a three-dimensional sublattice) and the three
perfect matchings (two complementary planes) with the extra point are its seven lines. The surface has exactly that:

* `surface_length`: seven plaquettes. `dbl`, `dbl_area`: the plane of `ProjectedAreas.seven_is_six_and_one`, where
  the coarse plaquette's projected area is two (its own plane for `k = 0, 1, 4, 5`, the complement for `k = 2, 3`).
  **`doubled_plane`**: that plane carries two of the plaquettes, every other plane one, so the surface follows the
  projected areas. `IsExtra`: the second of the two.
* `triLines`, `matchLines`, `surfaceLines`: the four triangles and the three matchings with the extra plaquette,
  defined from the planes of the plaquettes.
* **`surface_fano`**: in each of the six coarse planes, `surfaceLines` is a Fano plane on the seven plaquettes:
  seven lines of three, two plaquettes on exactly one line.
* `label k`: the extra plaquette to the point `0`, the planes `01, 23, 02, 13, 12, 03` to `1, 2, 3, 4, 5, 6`;
  `label_nodup`: a bijection. **`surface_eq_thesisFano`**: it carries the surface's lines to the thesis's Fano plane
  (`E8Names.thesisFano`), line for line.
* **`surface_code`**: the code spanned by the surface's lines is the thesis's `[7, 4, 3]` code; with
  `E8Names.hamming_puncture` (**`surface_code_eq_hamming_puncture`**) it is the appendix's `[8, 4, 4]` code of `E₈`
  with the axis `0` deleted.
* `points_eq_latticeArea`, `points_eq_spans`: the number of points is the lattice area of the coarse plaquette and
  the order of its loop at strong coupling on their torus (`CoarseSpans.spans_coarse_latticeArea`).
* `line_card_eq_normSq`: every line has three points, the norm of `1 + i + j` (its Euclidean area). The equality of
  the two numbers is recorded; no map takes one to the other.

**The octonions: `S⁷`, `S³` and `E₈`** (Tom: "yes and we have e8 and s3 and the s7"). `PlaquetteCell` has the Fano
plane on the seven links of two glued plaquettes by a code in `F₂³` (`line_iff_sum`), and `NormTwo` the seven
imaginary octonion units on those links, whose products are the lines (`unit_product`), the shared link being the
doubling unit `ℓ` of `𝕆 = ℍ ⊕ ℍℓ`.

* `tau`, `tau_nodup`, **`tau_lines`**: the thesis's points to the links, lines to lines; the point `0` to the shared
  link. `unitOf k i`: the octonion unit of the `i`-th plaquette. `unitOf_normSq`: each has norm one, on `S⁷`.
  **`unitOf_extra`**: the extra plaquette, in the plane of projected area two, is `ℓ`; the three matchings are the
  three lines through `ℓ`.
* **`surface_lines_mul`**: two plaquettes of a line multiply, up to sign, to the third: the lines of the coarse
  plaquette are the octonion products.
* `lineUnits`, **`line_quaternion`**: the eight units `±1`, `±` the three of a line are closed under the product, a
  quaternion group `Q₈` on an `S³` inside `S⁷`; **`line_assoc`**: the product is associative on `1` and the three
  units of a line; **`not_assoc_off_line`**: and not on three plaquettes off a line.
* `e8Roots`, **`e8Roots_spec`**, `e8Roots_norm`: the sixteen `±2e_c` and the 224 of `ProjectedAreas.roots` are the 240
  roots of `E₈` in doubled coordinates, all different, of norm four. **`unitOf_e8`**: twice the unit of every
  plaquette is one of them.

So the seven plaquettes of the coarse plaquette are the seven imaginary units of the octonions, unit vectors on `S⁷`
and roots of `E₈`; each of its seven lines is a quaternion algebra, an `S³`; the extra plaquette is the doubling unit.

## What is not here

* **That the lines are seen by the geometry of the surface.** The lines are defined from the planes of the plaquettes.
  The plaquettes of a line do not in general meet at a common site (`scratch_plaquette_angle/fano_check.py`: two to
  five of the seven lines, depending on the plane). Which of the two plaquettes of the doubled plane is the extra point
  is a choice; the other choice is also a Fano plane (the script).
* **The transfer kernel and the Fano structure.** Nothing here says the lattice measure, the letter or the gap sees
  the Fano plane (`PlaquetteCell.lean`, "What is not here", unchanged).
* **Golay and Leech.** The `[24, 12, 8]` code and the Leech lattice are in the thesis's Lean
  (`thesis_final/16_riemann_hypothesis/lean_rh_final/SpherePacking/Dim24/Uniqueness/BS81/CodingTheory/`,
  `ClassicalRH/Confluence/GolayLeechChain.lean`); nothing here joins them.
* Nothing on `WordLossContraction`.
-/

set_option autoImplicit false

namespace YangMills.CoarseFano

open YangMills.CoarseLoopPairs YangMills.SpatialClosedSet

theorem surface_length : ∀ k : Fin 6, (surface k).length = 7 := by decide +kernel

/-- The plane of the `i`-th plaquette of the surface. -/
def planeOf (k : Fin 6) (i : Fin 7) : Fin 6 := ((surface k)[i.val]!).2

/-- The plane in which the coarse plaquette's projected area is two: its own plane for `k = 0, 1, 4, 5`, the
complementary one for `k = 2, 3`. -/
def dbl : Fin 6 → Fin 6 := ![0, 1, 3, 2, 4, 5]

set_option maxRecDepth 100000 in
/-- **`dbl k` is the plane of `ProjectedAreas.seven_is_six_and_one`**: the coarse plane or its complement, with
projected area two, every other plane one. -/
theorem dbl_area : ∀ k : Fin 6, (dbl k = k ∨ dbl k = ProjectedAreas.dual k) ∧
    ProjectedAreas.areaAt HalfBlock.α₃ k (dbl k) = 2 ∧
      ∀ c : Fin 6, c ≠ dbl k → ProjectedAreas.areaAt HalfBlock.α₃ k c = 1 := by
  decide +kernel

/-- **That plane carries two of the seven plaquettes, every other plane one.** -/
theorem doubled_plane : ∀ k : Fin 6, ∀ c : Fin 6,
    ((List.finRange 7).filter fun i => planeOf k i = c).length = if c = dbl k then 2 else 1 := by
  decide +kernel

/-- The extra plaquette: the second of the two in the plane `dbl k`. -/
def IsExtra (k : Fin 6) (i : Fin 7) : Prop := planeOf k i = dbl k ∧ ∃ j : Fin 7, j < i ∧ planeOf k j = dbl k

instance (k : Fin 6) (i : Fin 7) : Decidable (IsExtra k i) := by unfold IsExtra; infer_instance

/-- Whether the axis `m` is one of the two axes of the plane `c`. -/
def onAxis (c : Fin 6) (m : Fin 4) : Bool := (plane c).1 == m || (plane c).2 == m

/-- **The four triangles**: for each axis `m`, the three plaquettes (not the extra one) whose planes avoid it, the
three planes of a three-dimensional sublattice. -/
def triLines (k : Fin 6) : List (List (Fin 7)) :=
  (List.finRange 4).map fun m => (List.finRange 7).filter fun i => !(decide (IsExtra k i)) && !(onAxis (planeOf k i) m)

/-- **The three matchings with the extra point**: two complementary planes and the extra plaquette. -/
def matchLines (k : Fin 6) : List (List (Fin 7)) :=
  [((0 : Fin 6), (5 : Fin 6)), (1, 4), (2, 3)].map fun cc =>
    (List.finRange 7).filter fun i =>
      decide (IsExtra k i) || (!(decide (IsExtra k i)) && (planeOf k i == cc.1 || planeOf k i == cc.2))

def surfaceLines (k : Fin 6) : List (List (Fin 7)) := triLines k ++ matchLines k

/-- **The surface is a Fano plane**: seven lines of three plaquettes, two plaquettes on exactly one line. -/
theorem surface_fano : ∀ k : Fin 6, (surfaceLines k).length = 7 ∧ (∀ L ∈ surfaceLines k, L.length = 3) ∧
    ∀ i j : Fin 7, i ≠ j → ((surfaceLines k).filter fun L => i ∈ L ∧ j ∈ L).length = 1 := by
  decide +kernel

/-- The labelling: the extra plaquette to `0`; the planes `01, 02, 03, 12, 13, 23` to `1, 3, 6, 5, 4, 2`. -/
def label (k : Fin 6) (i : Fin 7) : Fin 7 :=
  if IsExtra k i then 0 else ![1, 3, 6, 5, 4, 2] (planeOf k i)

theorem label_nodup : ∀ k : Fin 6, ((List.finRange 7).map (label k)).Nodup := by decide +kernel

/-- The surface's lines in the thesis's labels, each sorted. -/
def labelledLines (k : Fin 6) : List (List (Fin 7)) :=
  (surfaceLines k).map fun L => (L.map (label k)).insertionSort (· ≤ ·)

/-- **The labelling carries the surface's Fano plane to the thesis's**, line for line. -/
theorem surface_eq_thesisFano : ∀ k : Fin 6, (labelledLines k).Perm E8Names.thesisFano := by decide +kernel

/-- **The code of the surface's lines is the thesis's `[7, 4, 3]` code.** -/
theorem surface_code : ∀ k : Fin 6, (E8Names.rowSpan (labelledLines k)).Perm E8Names.thesisCode := by
  decide +kernel

/-- **It is the appendix's `[8, 4, 4]` code of `E₈` with the axis `0` deleted** (`E8Names.hamming_puncture`). -/
theorem surface_code_eq_hamming_puncture (k : Fin 6) :
    (E8Names.rowSpan (labelledLines k)).Perm (E8Names.hammingWords.map E8Names.puncture0) :=
  (surface_code k).trans E8Names.hamming_puncture.symm

/-- The number of points is the lattice area of the coarse plaquette (`PlaquetteAngle.latticeArea_α₃`). -/
theorem points_eq_latticeArea (k : Fin 6) :
    (surface k).length = PlaquetteAngle.latticeArea HalfBlock.α₃ 1 k := by
  rw [surface_length, PlaquetteAngle.latticeArea_α₃]

/-- The number of points is the order of the coarse loop at strong coupling on their torus. -/
theorem points_eq_spans {ω : ℂ} (hω : ω ≠ 1) {l : ℕ+} (hl : 8 ≤ l.val) (k : Fin 6) :
    Spans (l := l) ω (CoarseSpans.coarseSteps l k) (surface k).length := by
  rw [points_eq_latticeArea]
  exact CoarseSpans.spans_coarse_latticeArea hω hl k

/-- Every line has three points, the norm of `1 + i + j`. -/
theorem line_card_eq_normSq (k : Fin 6) : ∀ L ∈ surfaceLines k, (L.length : ℤ) = HalfBlock.normSq HalfBlock.α₃ := by
  intro L hL
  rw [(surface_fano k).2.1 L hL]
  decide

/-! ### The octonions: each plaquette an imaginary unit on `S⁷`, each line a quaternion algebra on `S³` -/

open YangMills.E8Block

/-- The thesis's points to the seven links of two glued plaquettes (`PlaquetteCell`); the point `0`, where the extra
plaquette goes, to the shared link `0`, the doubling unit `ℓ`. -/
def tau : Fin 7 → Fin 7 := ![0, 1, 3, 2, 6, 4, 5]

theorem tau_nodup : ((List.finRange 7).map tau).Nodup := by decide

/-- **`tau` carries the thesis's lines to the Fano lines of the seven links**: their codes add to zero
(`PlaquetteCell.line_iff_sum`). -/
theorem tau_lines : ∀ L ∈ E8Names.thesisFano, (L.map fun p => PlaquetteCell.code (tau p)).sum = 0 := by decide

/-- The octonion unit of the `i`-th plaquette of the surface (`NormTwo.unitO`). -/
def unitOf (k : Fin 6) (i : Fin 7) : Oct ℤ := NormTwo.unitO (tau (label k i))

/-- Each unit has norm one: on `S⁷`. -/
theorem unitOf_normSq : ∀ k i, Oct.normSq (unitOf k i) = 1 := by decide

/-- **The extra plaquette is the doubling unit `ℓ`.** -/
theorem unitOf_extra : ∀ k i, IsExtra k i → unitOf k i = NormTwo.unitO 0 := by decide +kernel

/-- **The lines of the coarse plaquette are the octonion products**: two plaquettes of a line multiply, up to sign, to
the third. -/
theorem surface_lines_mul : ∀ k : Fin 6, ∀ L ∈ surfaceLines k, ∀ i ∈ L, ∀ j ∈ L, i ≠ j →
    ∃ m ∈ L, m ≠ i ∧ m ≠ j ∧ (Oct.mul (unitOf k i) (unitOf k j) = unitOf k m ∨
      Oct.mul (unitOf k i) (unitOf k j) = Oct.smul (-1) (unitOf k m)) := by
  decide +kernel

/-- The octonion `1`. -/
def one8 : Oct ℤ := ⟨1, 0, 0, 0, 0, 0, 0, 0⟩

/-- `1` and the three units of a line. -/
def lineBasis (k : Fin 6) (L : List (Fin 7)) : List (Oct ℤ) := one8 :: L.map (unitOf k)

/-- The eight units `±1`, `±` the three of a line. -/
def lineUnits (k : Fin 6) (L : List (Fin 7)) : List (Oct ℤ) :=
  (lineBasis k L).flatMap fun u => [u, Oct.smul (-1) u]

/-- **Each line is a quaternion group in the octonions**: its eight units are closed under the product, `Q₈` on an
`S³` inside `S⁷`. -/
theorem line_quaternion : ∀ k : Fin 6, ∀ L ∈ surfaceLines k, ∀ x ∈ lineUnits k L, ∀ y ∈ lineUnits k L,
    Oct.mul x y ∈ lineUnits k L := by
  decide +kernel

/-- **On a line the product is associative.** -/
theorem line_assoc : ∀ k : Fin 6, ∀ L ∈ surfaceLines k, ∀ x ∈ lineBasis k L, ∀ y ∈ lineBasis k L,
    ∀ z ∈ lineBasis k L, Oct.mul (Oct.mul x y) z = Oct.mul x (Oct.mul y z) := by
  decide +kernel

/-- **Off a line it is not**: three plaquettes whose units do not associate. -/
theorem not_assoc_off_line : ∀ k : Fin 6, ∃ i j m : Fin 7,
    Oct.mul (Oct.mul (unitOf k i) (unitOf k j)) (unitOf k m) ≠
      Oct.mul (unitOf k i) (Oct.mul (unitOf k j) (unitOf k m)) := by
  decide +kernel

/-- **The 240 roots of `E₈`** in doubled coordinates: the sixteen `±2e_c` and the 224 of `ProjectedAreas.roots`. -/
def e8Roots : List (Oct ℤ) :=
  ((List.finRange 8).flatMap fun c => [Oct.smul 2 (ProjectedAreas.unit8 c), Oct.smul (-2) (ProjectedAreas.unit8 c)])
    ++ ProjectedAreas.roots

theorem e8Roots_spec : e8Roots.length = 240 ∧ e8Roots.Nodup := by decide +kernel

theorem e8Roots_norm : ∀ x ∈ e8Roots, Oct.normSq x = 4 := by decide +kernel

/-- **Twice the unit of every plaquette is a root of `E₈`.** -/
theorem unitOf_e8 : ∀ k i, Oct.smul 2 (unitOf k i) ∈ e8Roots := by decide +kernel

end YangMills.CoarseFano
