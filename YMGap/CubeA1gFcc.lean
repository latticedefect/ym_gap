import YMGap.CubeA1gCount

/-!
# The cube-fixed block counted by the cube orbits of the FCC shells (2026-11-20)

## Where this comes from

`CubeA1gCount`: if a code counts the cube-fixed block in the golden variable, the rung holds with the minimum distance
as exponent. Which count? Tom, 2026-11-20: "can we use lmfdb to figure out"; to "count the cube-fixed block by cube
orbits of the FCC shells?": "Yes, FCC orbits".

LMFDB (`scratch_lmfdb/ladder_lattices.json`, rows copied from the connector): the lattice of a time slice is FCC
(`3.3.4.01.6e.1`: the vectors of `ℤ³` with even coordinate sum), its shells have `12, 6, 24, 12, 24, 8, 48, 6` vectors
at the norms `2, 4, …, 16` (Tom, 2026-11-17: "it does 12-6 and doubles"), and its automorphism group has order `48`,
the cube group of this route. Its first shell is the plaquette letters of a slice: `12 = 3 spatial planes × 4 signs`
(the vectors `±e_i ± e_j`; in four dimensions `D₄`'s `24 = 6 planes × 4`). Through Construction A the Hamming weight of
a code word is twice the norm (`E₈`: `240 = 16 + 14·2⁴`). **The unit is a choice made in this file**: a vector of norm
`n` is given the weight `2n`, one rung per unit of weight per time step. With that choice the distance of this count
is four. **That is not a claim that the exponent is `φ⁻⁴`** (Tom, 2026-11-21: "its not … pH^4"; 2026-11-20: "it coul
dbe phi^-n … depending on the compression"): the exponent is `φ⁻ⁿ` with `n` set by the unit, that is by the
compression, which this file does not determine.

## What is here

* The lattice and the group, by the kernel: `fccShell n` (the vectors of norm `n` with even coordinate sum);
  **`fcc_shell_counts`**: `12, 6, 24, 12, 24, 8, 48, 6` at the norms `2` to `16`, LMFDB's row; `cube48`, the signed
  permutations of the three coordinates: `48` maps, all different (`cube48_length`, `cube48_distinct`);
  **`fcc_shells_one_orbit`**: each of those eight shells is a single orbit of the `48`;
  `fcc_first_shell_planes`: the first shell has four vectors in each of the three coordinate planes;
  `fcc_shell_eighteen`: at the norm `18` there are `36` vectors in two orbits (`(3,3,0)` and `(4,1,1)`).
* The count: `fccOrbitCount n`, the number of `a ≥ b ≥ c ≥ 0` with `a² + b² + c² = n`, for even `n` (the absolute values
  of the coordinates in order, one for each orbit), `0` for odd `n`; **`fccOrbit_values`**: `1, 0, 1, 0, …, 1, 0, 2`
  at `n = 0, …, 18`. In rungs: `fccWeightCount w = fccOrbitCount (w/2)` for even `w`; **`fcc_distance`**: no word of
  weight `1, 2, 3`, the first at `4`: the orbit of the twelve plaquette letters of the slice.
  `fccEnum_eight`: to weight `8` the enumerator is `1 + y⁴ + y⁸` (the Hamming code's is `1 + 14y⁴ + y⁸`,
  `CubeA1gCount.hammingEnum`: the same exponents; the cube's orbits bring the counts to one).
* The statement: `A1gFccAt C o`: at all large lattices `ZA(N) = λᴺ Σ_{w ≤ M} fccWeightCount w · (φ^{−a})^{wN}` at every
  period, the shells up to some `M` that may depend on the lattice. **`rungs_below_four_of_fcc`**: then the inequality
  of `A1gRungAt` holds at every rate below `4`; **`a1gRungAt_of_fcc`**: the open step.

## What it is, and what is not proved

The count Tom chose, as a statement on `ZA`, and its consequence. **Not proved: `A1gFccAt` for their kernel**, exactly
or as a bound (`CubeA1gCount.A1gDominatedAt` at the distance `4` would do). Also not proved: that the orbits are
labelled by the ordered absolute values at every norm (checked by the kernel on the eight shells up to `16`, and at
`18`); that `cube48` is the group `CubeG` of the route (both have 48 elements; no isomorphism is written).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.CubeSkeleton

open Filter YangMills.GoldenCubeGap YangMills.H4Fold
open YM YM.Lattice YM.Slice
open scoped Topology

/-! ## The slice lattice and the cube, by the kernel -/

/-- A vector of `ℤ³`. -/
abbrev V3 := ℤ × ℤ × ℤ

/-- The norm `x² + y² + z²`. -/
def norm3 (x : V3) : ℤ := x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2

/-- The coordinates from `−4` to `4` (enough for the norms below `25`). -/
def box3 : List ℤ := [-4, -3, -2, -1, 0, 1, 2, 3, 4]

/-- **The shell of norm `n` of FCC**: the vectors of `ℤ³` with even coordinate sum and norm `n` (for `n < 25`). -/
def fccShell (n : ℤ) : List V3 :=
  (box3.product (box3.product box3)).filter fun x => decide ((x.1 + x.2.1 + x.2.2) % 2 = 0 ∧ norm3 x = n)

/-- **LMFDB's shell counts of FCC**, `12, 6, 24, 12, 24, 8, 48, 6` at the norms `2, 4, …, 16`. -/
theorem fcc_shell_counts :
    [2, 4, 6, 8, 10, 12, 14, 16].map (fun n : ℤ => (fccShell n).length) = [12, 6, 24, 12, 24, 8, 48, 6] := by
  decide +kernel

/-- The six permutations of the coordinates. -/
def perms3 : List (V3 → V3) :=
  [fun x => x, fun x => (x.1, x.2.2, x.2.1), fun x => (x.2.1, x.1, x.2.2), fun x => (x.2.1, x.2.2, x.1),
    fun x => (x.2.2, x.1, x.2.1), fun x => (x.2.2, x.2.1, x.1)]

/-- The eight changes of sign. -/
def signs3 : List (V3 → V3) :=
  [1, -1].flatMap fun s1 : ℤ => [1, -1].flatMap fun s2 : ℤ => [1, -1].map fun s3 : ℤ =>
    fun x : V3 => (s1 * x.1, s2 * x.2.1, s3 * x.2.2)

/-- **The cube**: the signed permutations of the three coordinates. -/
def cube48 : List (V3 → V3) := signs3.flatMap fun s => perms3.map fun p => s ∘ p

theorem cube48_length : cube48.length = 48 := by decide +kernel

/-- The `48` maps are different: they send `(3, 2, 1)` to `48` different vectors. -/
theorem cube48_distinct : (cube48.map fun g => g (3, 2, 1)).Nodup := by decide +kernel

/-- **Each of the eight shells up to the norm `16` is one orbit of the cube.** -/
theorem fcc_shells_one_orbit :
    ∀ p ∈ ([(2, (1, 1, 0)), (4, (2, 0, 0)), (6, (2, 1, 1)), (8, (2, 2, 0)), (10, (3, 1, 0)), (12, (2, 2, 2)),
        (14, (3, 2, 1)), (16, (4, 0, 0))] : List (ℤ × V3)),
      ∀ x ∈ fccShell p.1, ∃ g ∈ cube48, g p.2 = x := by
  decide +kernel

/-- **The first shell is the plaquette letters of a slice**: four vectors in each of the three coordinate planes
(`3 planes × 4 signs`). -/
theorem fcc_first_shell_planes :
    ((fccShell 2).filter fun x => decide (x.1 = 0)).length = 4 ∧
      ((fccShell 2).filter fun x => decide (x.2.1 = 0)).length = 4 ∧
      ((fccShell 2).filter fun x => decide (x.2.2 = 0)).length = 4 := by
  decide +kernel

/-- **At the norm `18` there are two orbits**: `36` vectors, and `(3, 3, 0)` is not an image of `(4, 1, 1)`. -/
theorem fcc_shell_eighteen :
    (fccShell 18).length = 36 ∧ ¬ ∃ g ∈ cube48, g (4, 1, 1) = ((3, 3, 0) : V3) := by
  decide +kernel

/-! ## The count -/

/-- **The number of cube orbits on the shell of norm `n` of FCC**, counted by the ordered absolute values of the
coordinates: the `a ≥ b ≥ c ≥ 0` with `a² + b² + c² = n`, for even `n`; none for odd `n`. -/
def fccOrbitCount (n : ℕ) : ℕ :=
  if n % 2 = 0 then
    ((List.range (n + 1)).flatMap fun a => (List.range (a + 1)).flatMap fun b =>
      (List.range (b + 1)).filter fun c => decide (a * a + b * b + c * c = n)).length
  else 0

/-- **One orbit on every shell up to the norm `16`, two at `18`.** -/
theorem fccOrbit_values :
    (List.range 19).map fccOrbitCount = [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2] := by
  decide +kernel

/-- **The count in rungs**: a vector of norm `n` has the weight `2n` (the Hamming weight of a code word is twice the
norm); `fccWeightCount w` is the number of orbits of weight `w`. -/
def fccWeightCount (w : ℕ) : ℕ := if w % 2 = 0 then fccOrbitCount (w / 2) else 0

theorem fccWeight_values :
    fccWeightCount 0 = 1 ∧ fccWeightCount 1 = 0 ∧ fccWeightCount 2 = 0 ∧ fccWeightCount 3 = 0 ∧
      fccWeightCount 4 = 1 ∧ fccWeightCount 5 = 0 ∧ fccWeightCount 6 = 0 ∧ fccWeightCount 7 = 0 ∧
      fccWeightCount 8 = 1 := by
  decide +kernel

/-- **The minimum distance is four**: the first word is the orbit of the twelve plaquette letters. -/
theorem fcc_distance : ∀ w, 0 < w → w < 4 → fccWeightCount w = 0 := by
  obtain ⟨-, h1, h2, h3, -⟩ := fccWeight_values
  intro w hw hw4
  interval_cases w
  exacts [h1, h2, h3]

/-- **To weight eight the enumerator is `1 + y^{4N} + y^{8N}`.** -/
theorem fccEnum_eight (y : ℝ) (N : ℕ) : enumSum fccWeightCount 8 y N = 1 + y ^ (4 * N) + y ^ (8 * N) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := fccWeight_values
  simp only [enumSum, Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, h5, h6, h7, h8]
  push_cast
  ring

/-! ## Along a family -/

/-- **The cube orbits of the FCC shells count the cube-fixed block along a family**: at all large lattices a vacuum
weight `λ > 0` and a last weight `M` with `ZA(N) = λᴺ Σ_{w ≤ M} fccWeightCount w · (φ^{−a})^{wN}` at every period
(real parts). -/
def A1gFccAt {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order) : Prop :=
  ∀ᶠ x in o.fuse, ∃ lam : ℝ, 0 < lam ∧ ∃ M : ℕ, ∀ N : ℕ, 0 < N →
    (ZA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) N).re
      = lam ^ N * enumSum fccWeightCount M (rungFactor (C.S.a x.1)) N

theorem a1gEnumeratorAt_of_fcc {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order)
    (h : A1gFccAt C o) : A1gEnumeratorAt C o 4 := by
  filter_upwards [h] with x hx
  obtain ⟨lam, hlam, M, hZ⟩ := hx
  exact ⟨lam, hlam, M, fccWeightCount, fccWeight_values.1, fcc_distance, hZ⟩

/-- **The FCC orbits: every rate below the distance of this count.** If the cube orbits of the FCC shells count the
cube-fixed block along the family in the unit of this file, the inequality of `A1gRungAt` holds at every rate `m < 4`,
four being the distance in that unit; in another unit the number changes with it. -/
theorem rungs_below_four_of_fcc {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order)
    (h : A1gFccAt C o) {m : ℝ} (hm0 : 0 ≤ m) (hm4 : m < 4) :
    ∀ᶠ x in o.fuse, ∃ N : ℕ, 0 < N ∧
      ((ZA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) N).re ^ 2
          - (ZA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) (2 * N)).re)
        * (ZA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) N).re ^ 2
        < 2 * rungFactor (m * C.S.a x.1) ^ N
          * (ZA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) (2 * N)).re ^ 2 :=
  rungs_below_of_enumerator C o hm0 (by exact_mod_cast hm4) (a1gEnumeratorAt_of_fcc C o h)

/-- **The open step, if the cube orbits of the FCC shells count the cube-fixed block.** -/
theorem a1gRungAt_of_fcc {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order)
    (h : A1gFccAt C o) : A1gRungAt C o :=
  a1gRungAt_of_enumerator C o (by norm_num) (a1gEnumeratorAt_of_fcc C o h)

end YangMills.CubeSkeleton
