import YMGap.CoarseFano
import YMGap.SheetColour

/-!
# The twists' Fano plane is the coarse plaquette's (2026-11-18)

## Where this comes from

Tom, 2026-11-18: "join the two fano planes in lean".

Two Fano planes were in the folder, not joined:

* **The coarse plaquette's** (`YMGap/CoarseFano.lean`): the seven plaquettes of the smallest closed surface on the
  loop of the coarse plaquette of `1 + i + j`, one in each of the six coordinate planes and an extra one in the plane
  of projected area two; its lines (`surfaceLines`) are the four triangles (the three planes of a three-dimensional
  sublattice) and the three matchings (two complementary planes) with the extra plaquette; each line is a quaternion
  group `Q₈`, the extra plaquette the doubling unit `ℓ` of `𝕆 = ℍ ⊕ ℍℓ` (`unitOf_extra`).
* **The twists'** (`YMGap/SheetColour.lean`, `scratch_vortex_letter/sheet_fano.py`): a twist of order two is one `ℤ₂`
  per coordinate plane, and three planes give the eight sectors of `F₂³`, the untwisted one and the seven points of a
  Fano plane, whose lines are the triples that close, `n + n′ + n″ = 0`. In `SheetColour` the colours are the three
  planes `{c, j}` through the sheet's direction `j` and the sheet's colour is the plane `{i, a}` of the twist
  (`ColourExchangeAt`); in the tests, `n = (n_ia, n_ij, n_aj)`, the three planes of the sublattice `{i, a, j}`.

## The join

`CoarseFano`'s header: the six coordinate planes are the six edges of the complete graph on the four axes. Send an
edge to its two ends, a vector of `F₂⁴` (`axesVec`). The plaquettes of a twist of plane `{μ, ν}` are plaquettes of that
plane (`xsheetTwist_plane`), so a twist and a plaquette of the same plane have the same vector.

1. **The coarse plaquette's Fano plane is the plane of even sets of axes.** The seven plaquettes, by their planes and
   the extra one by all four axes (`plaqVec`; `ell`), are the seven nonzero even vectors of `F₂⁴`, each once
   (`plaqVec_spec`, `plaqVec_inj`, `plaqVec_onto`, `even_card`), and **three plaquettes are on a line exactly when
   their vectors add to zero** (**`line_iff_sum`**): a triangle closes (`triangle_sum`), two complementary planes add
   to all four axes (`matching_sum`). The octonion product is the sum: two units multiply to `±` a third exactly when
   the vectors add (**`unit_mul_iff_sum`**), and the plaquette of all four axes is `ℓ` (`plaqVec_eq_ell_iff`).
2. **SheetColour's colours are a basis of it.** The colours on the planes `{c, j}`, `c ≠ j`, through the sheet's
   direction (a star of the complete graph) go one to one onto the even vectors (`colourVec_inj`, `colourVec_onto`,
   additive: `colourVec_add`). **`colour_plaquette`**, **`colour_line`**: for every coarse plane and every sheet
   direction, each nonzero set of colours is one plaquette and three sets on a Fano line of the colours are three
   plaquettes on a line of the surface, and conversely. One colour `c` is the plaquette of the plane `{c, j}` in which
   its twist sits (`colourVec_single`), two colours `c, c′` the plaquette of `{c, c′}` (`colourVec_pair`), **the three
   colours together the extra plaquette `ℓ`** (`colourVec_all`).
3. **The exchanges of the sheet's colour are lines of the coarse plaquette.** For the data of `ColourExchangeAt` (the
   sheet's colour on `{i, a}`, `a ≠ j`, `i ≠ j`, the colour on `{c, j}`), the sheet's colour, the colour and their
   product (`mulTwist`, `mulTwist_plane`) are three plaquettes on one line of every coarse surface
   (**`exchange_line`**). Which line (`exchange_third`): for `c = i` and for `c = a` the product is the third plane of
   the sublattice `{i, a, j}`, the same triangle for both; for the colour off the sheet's sublattice, `c = m` the fourth
   axis, **the product is `ℓ`**, and the line is the matching `{ {i, a}, {m, j}, ℓ }`. So `SheetColourExchange`
   (every `c`) is two lines of the coarse plaquette through the plaquette of the sheet's plane: the triangle of the
   sheet's sublattice and the matching through `ℓ`.
4. **The tests' sectors, by their vortex sheets.** The plaquettes a sheet twist of plane `{μ, ν}` carries sit one at
   each point of the plane of the two other axes (`xsheetTwist_sheet`): its vortex sheet lies in the complementary
   plane, vector `axesVec μ ν + ℓ` (`sheetVec`, `sheetVec_eq`). By the planes of the twisted plaquettes the three
   planes of a sublattice add to zero (`test_planes_sum`), so the tests' eight sectors are not a Fano plane that way;
   by the planes of their vortex sheets they are (`testVec_inj`, `testVec_onto`, **`test_line`**). In that labelling
   (`test_images`, with `m` the fourth axis): the sheet's colour `100` is the plaquette `{j, m}`; `010`, `001` are
   `{a, m}`, `{i, m}`; `110`, `101`, `011` are `{a, j}`, `{i, j}`, `{i, a}`; `111` is `ℓ`.
5. **The 't Hooft intersection** (Tom: "Formalize both"). `kappa`: `κ(n) = n₀₁n₂₃ + n₀₂n₁₃ + n₀₃n₁₂` mod `2` on the
   twists of order two on the six planes. One plane has `κ = 0` (`kappa_single`); two planes have odd `κ` exactly
   when they are complementary, their vectors adding to `ℓ` (**`kappa_pair`**); so the matchings through `ℓ` are the
   pairs of odd intersection (**`matching_kappa`**), and of the three exchanges of the sheet's colour only the one
   through `ℓ` lands in odd `κ` (**`exchange_kappa`**). This is the sorting of the tests below, now a theorem; the
   failures themselves stay numerical. The mirror, red with red equal to red with anti-red, is `TwistMirror`.

## The tests in this picture

`scratch_vortex_letter/sheet_fano.out` and `fano_nonabelian.out` (exact `ℤ₂`; `Q8`, `2T` with centre `±1`): the three
lines through the sheet's colour `100` hold in every case; they are the three lines through the plaquette `{j, m}`
(the triangles avoiding `a` and avoiding `i`, and the matching `{ {j, m}, {i, a}, ℓ }`). The one line found to fail
(for `2T` at `β ≥ 2`, sheet length `≥ 3`; `Q8` on a `1 × 1` slice at `β = 1`, length `4`) is `{001, 010, 011}`, the
triangle `{ {i, m}, {a, m}, {i, a} }`: the three planes of the sublattice that does not contain the sheet's direction
`j`.

## The exchange through `ℓ`, tested on tori with four periods (same day)

Tom: "test the exchange through ℓ on a four-period torus". `scratch_vortex_letter/ell_exchange.py` (`.out`): cut along
`j`, the slice is the three-period torus `(i, a, m)`; the sheet's colour sits in every slice, one `(i, a)` plaquette
per `x_m`; a colour `c` is the centre symmetry `U_c` inserted once round the sheet. The sixteen sectors on the planes
`{ia, ij, aj, mj}` agree with the sum over every configuration of the torus to `10⁻¹³` (`ℤ₂` on tori `1×1×1×1`,
`1×1×1×3`, `2×1×1×2`, `1×2×1×2`, `1×1×2×2`; `Q8` on `1×1×1×1`, `1×1×1×2`; `2T` on `1×1×1×1`); `2T` is reduced to
the orbits of conjugation, checked on `Q8` against the full kernel.

* **`ℤ₂`** (seven slices, `1×1×1` up to `2×2×1`, `2×1×2`, `1×2×2`; `β = 0.1 … 1`; sheet lengths `1 … 4`): the
  exchange through `ℓ` holds with equality, `|log Z(s+m) + log Z − log Z(s) − log Z(m)| ≤ 10⁻¹³` (`ell_dm.out`, by
  matrix powers: sums of positive terms, no cancellation), and every one of the 35 lines holds to `10⁻¹³`
  (`ell_kappa.out`).
* **`Q8`, `2T`** (one-site slice, tori `1×1×1×L`, `β = 0.3, 1, 2, 4`, `L = 1 … 4`): **the exchange through `ℓ` fails
  in every case**, by `−4·10⁻⁶` (`2T`, `β = 0.3`, `L = 4`) to `−5.3` (`Q8`, `β = 4`) (`ell_dm.out`); the exchanges
  with `c = i, a` (the triangle of the sheet's sublattice) hold in every case.
* **`Q8` on the slice `2×1×1`** (Tom: "test Q8 on a 2×1×1 slice"; `ell_q8_211.py`, `.out`): `8⁶` states, reduced to
  the `8960` orbits of the gauge group `Q8 × Q8`; the reduction checked against the full kernel (`ℤ₂` on `2×1×1`,
  `Q8` on `1×1×1`) and the sixteen sectors against the sum over the `8⁸` configurations of the torus `2×1×1×1`
  (`4·10⁻¹⁶`); at `L = 1` the torus is `1×1×1×2` with `i` and `j` exchanged, and the numbers agree with it. On the
  new tori `2×1×1×L`, `L = 2, 3, 4`, and at `L = 1`, for `β = 0.3, 1, 2, 4`: **the exchange through `ℓ` fails in every
  case**, by `−5·10⁻⁶` (`β = 0.3`, `L = 4`) to `−12.9` (`β = 4`, `L = 3`); the exchanges with `c = i, a` hold in every
  case.
* **A centre of order three: colour against anti-colour** (Tom: "only red with red … actually anti"; "Test Δ(27)";
  `ell_delta27.py`, `.out`). `Δ(27) ⊂ SU(3)`, generated by `diag(1, ω, ω²)` and the cyclic permutation, centre
  `{1, ω, ω²}`, so `z = ω` and `z⁻¹ = ω²` are different twists; `ℤ₃` for comparison. The 81 sectors of `ℤ₃⁴` checked
  against the sum over every configuration (`ℤ₃` on `1×1×1×1`, `1×1×1×2`, `2×1×1×1`, `1×1×1×3`; `Δ(27)` on `1×1×1×1`,
  `27⁴` configurations; `≤ 3·10⁻¹⁵`), the orbit reduction against the full kernel. **Red with red is red with
  anti-red**: `d(z, z) = d(z, z⁻¹)` for every pair of planes, in both groups, to `4·10⁻¹⁵`; reversing an axis reverses
  every plane through it, and two distinct planes always have an axis that is in one and not the other, so on these
  tori a colour and its anti-colour are mirror images. `Δ(27)` (one-site slice, `β = 0.5 … 8`, `L = 1 … 4`, 2835
  orbits): the exchange through `ℓ` fails in every case, by `−2·10⁻⁵` (`β = 0.5`, `L = 4`) to `−8.7` (`β = 8`); the
  exchanges with `c = i, a` hold in every case. `ℤ₃` (slices `1×1×1`, `2×1×1`, `1×2×1`, `1×1×2`): every exchange holds,
  through `ℓ` with equality (`≤ 8·10⁻¹⁵`).
* **A forward tilt of time** (Tom: "is there a prefered time direction"; "Forward tilt"; "time is emergent … like an
  NMR magnet"; "Test the tilt"; `ell_tilt.py`, `ell_tilt_brute.py`, `.out`). The torus on which going once round `j`
  also steps `δ` sites along an axis `x`; reversing `j` reverses `δ`. `ℤ₃`, the tilted axis of period `3`. *Along `m`*
  (slice `1×1×3`; every twist stays a closed sheet, the sheet's colour having its vortex sheet along `j` and `m`;
  transfer form `tr(U S_m^δ T^L)` checked against the sum over every configuration of the tilted torus to
  `1.6·10⁻¹⁵`): red equals anti-red for every pair and every `δ`, `β`, `L` (`5·10⁻¹⁵`), as the reflection of an axis
  outside the tilt's plane, with the charge conjugation, requires. *Along `a`* (torus `1×3×1×1`, from the sum over
  every configuration; the transfer form does not apply, the kernel splitting the sheet's potential across the seam):
  the sheet's colour, at fixed `x_a`, no longer closes round the tilted time circle (its vortex sheet has an open edge
  on the seam, a 't Hooft loop), and **exactly one pair splits**: the sheet's colour `{i, a}` with the colour
  `{i, j}`, whose two planes differ by the tilt's plane `{a, j}`; `d(z, z) − d(z, z⁻¹) = +0.066, +0.64, +1.95` at
  `β = 0.3, 1, 2` for `δ = +1`, and exactly the opposite for `δ = −1`: reversing the tilt exchanges colour and
  anti-colour. Every exchange still holds, through `ℓ` with equality.
* **Why that line** (`ell_kappa.out`). The product of the sheet's colour `{i, a}` and the colour `{m, j}` is a twist
  on two complementary planes, of odd 't Hooft intersection `κ = n·ñ/4 = n₀₁n₂₃ + n₀₂n₁₃ + n₀₃n₁₂` (the sector of
  half-integer topological charge); the matchings through `ℓ` are exactly the pairs of complementary planes. Over all
  35 lines in all orientations, the only exchanges that fail at sheet length one are those whose two factors have `κ`
  even and whose product has `κ` odd, and for `β ≥ 2` (`Q8`) and `β = 4` (`2T`) every one of them fails; the
  exchanges with a factor of odd `κ` hold everywhere; the exchanges with all three `κ` even fail only at lengths `3`,
  `4` for some `β` (the kind of the failing line of the three-period tests). On `Q8`'s slice `2×1×1` the same:
  only the exchanges into odd `κ` from even factors fail at length one, every one of them for `β ≥ 2`; those with a
  factor of odd `κ` hold everywhere; those with all three `κ` even fail at `β = 1` from length `2`. For `Δ(27)`, with
  `κ` taken mod `3` (the product sector of charge `1/3` or `2/3`): the same; the exchanges from two factors of `κ = 0`
  into `κ ≠ 0` are the only ones that fail at length one, every one of them for `β ≥ 4` (and for `β = 2` from length
  `2`); every exchange with a factor of `κ ≠ 0` holds; those with all three `κ = 0` fail only at lengths `3`, `4` for
  `β ≤ 2`.

So `SheetColour.SheetColourExchange`, which asks the exchange for every colour `c ≠ j`, is false for `Q8`, `2T` and
`Δ(27)` on these tori through its colour `c = m` (for `Δ(27)` with the colours `z`, `z⁻¹`). What the tests leave is the exchange inside the sheet's sublattice, `c = i, a`.
Not tested: `Q8` on the slice `1×1×2` (the colour's own direction doubled; `1×2×1` is `2×1×1` with `i` and `a`
exchanged) and on larger slices, `2T` on slices with more than one site, and `ℤ₂` on a slice with no period one
(`2×2×2` has `2²⁴` states).

## What is not here

* **No identity of weights.** The join is of the two incidence structures by planes of `ℤ⁴`. Nothing relates the
  twisted partition functions of `SheetColour` to the Haar integrals of the Fano surfaces (`SevenTerm`, `SphereCerts`)
  or to the octonion products. The exchange of the sheet's colour, `SheetColour`'s candidate input, is false through
  `ℓ` for the non-abelian groups tested (above), so it is no input; the vortex line's door is
  `SheetDoor.jointExistenceWithGap_of_sheetPurity`.
* **Two labellings.** The colours of `SheetColour` (a star) are a Fano plane by the planes of their plaquettes and not
  by those of their vortex sheets (the vortex sheets of a star at `j` are the three planes avoiding `j`, which close);
  the tests' sectors (a triangle) the other way round. The two differ by `ℓ` on the odd sectors (`sheetVec`). Which
  of the two the transfer kernel sees is not decided here.
* No theorem on the sector of odd `κ`: its suppression and the failure of the exchange through `ℓ` are numerical.
* Nothing on `WordLossContraction`.
-/

set_option autoImplicit false

namespace YangMills.TwistFano

open YangMills.CoarseFano YangMills.SpatialClosedSet

/-! ## 1. The coarse plaquette's Fano plane is the plane of even sets of axes -/

/-- Sets of axes of `ℤ⁴`, as vectors over `F₂`. -/
abbrev V4 := Fin 4 → ZMod 2

/-- **The two axes of a plane**: the edge `{μ, ν}` of the complete graph on the four axes to its two ends. -/
def axesVec (μ ν : Fin 4) : V4 := fun t => (if t = μ then 1 else 0) + (if t = ν then 1 else 0)

/-- All four axes: the vector of the extra plaquette. -/
def ell : V4 := fun _ => 1

/-- An even number of axes. -/
def IsEven (v : V4) : Prop := v 0 + v 1 + v 2 + v 3 = 0

instance : DecidablePred IsEven := fun v => inferInstanceAs (Decidable (v 0 + v 1 + v 2 + v 3 = 0))

/-- The vector of the coordinate plane `c` (`SpatialClosedSet.plane`). -/
def planeVec (c : Fin 6) : V4 := axesVec (plane c).1 (plane c).2

/-- **The vector of a plaquette of the coarse surface** of the plane `k`: the two axes of its plane, and all four for the
extra plaquette. -/
def plaqVec (k : Fin 6) (i : Fin 7) : V4 := if IsExtra k i then ell else planeVec (planeOf k i)

/-- There are seven nonzero even vectors. -/
theorem even_card : (Finset.univ.filter fun v : V4 => v ≠ 0 ∧ IsEven v).card = 7 := by decide +kernel

/-- Each plaquette's vector is nonzero and even. -/
theorem plaqVec_spec : ∀ k : Fin 6, ∀ i : Fin 7, plaqVec k i ≠ 0 ∧ IsEven (plaqVec k i) := by decide +kernel

/-- Different plaquettes, different vectors. -/
theorem plaqVec_inj : ∀ k : Fin 6, ∀ i i' : Fin 7, plaqVec k i = plaqVec k i' → i = i' := by decide +kernel

/-- Every nonzero even vector is a plaquette. -/
theorem plaqVec_onto : ∀ k : Fin 6, ∀ v : V4, v ≠ 0 → IsEven v → ∃ i, plaqVec k i = v := by decide +kernel

set_option synthInstance.maxSize 1024 in
/-- **The lines of the coarse plaquette are the triples whose sets of axes add to zero.** -/
theorem line_iff_sum : ∀ k : Fin 6, ∀ i j m : Fin 7, i ≠ j → j ≠ m → i ≠ m →
    ((∃ L ∈ surfaceLines k, i ∈ L ∧ j ∈ L ∧ m ∈ L) ↔ plaqVec k i + plaqVec k j + plaqVec k m = 0) := by
  decide +kernel

/-- A triangle closes: the three planes of a three-dimensional sublattice add to zero. -/
theorem triangle_sum : ∀ μ ν ρ : Fin 4, axesVec μ ν + axesVec μ ρ + axesVec ν ρ = 0 := by decide +kernel

set_option synthInstance.maxSize 1024 in
/-- Two complementary planes add to all four axes. -/
theorem matching_sum : ∀ μ ν ρ σ : Fin 4, μ ≠ ν → μ ≠ ρ → μ ≠ σ → ν ≠ ρ → ν ≠ σ → ρ ≠ σ →
    axesVec μ ν + axesVec ρ σ = ell := by
  decide +kernel

/-- **The plaquette of all four axes is the doubling unit `ℓ`** (`CoarseFano.unitOf_extra`), and only it. -/
theorem plaqVec_eq_ell_iff : ∀ k : Fin 6, ∀ i : Fin 7,
    (plaqVec k i = ell ↔ IsExtra k i) ∧ (plaqVec k i = ell ↔ unitOf k i = NormTwo.unitO 0) := by
  decide +kernel

open YangMills.E8Block in
/-- **The octonion product is the sum of the sets of axes**: two units of the coarse plaquette multiply to `±` a third
exactly when their vectors add to its vector. -/
theorem unit_mul_iff_sum : ∀ k : Fin 6, ∀ i j m : Fin 7, i ≠ j →
    ((Oct.mul (unitOf k i) (unitOf k j) = unitOf k m ∨
        Oct.mul (unitOf k i) (unitOf k j) = Oct.smul (-1) (unitOf k m)) ↔
      plaqVec k i + plaqVec k j = plaqVec k m) := by
  decide +kernel

/-! ## 2. SheetColour's colours: the three planes through the sheet's direction are a basis -/

/-- **The vector of a set of colours** `n` (the planes `{c, j}`, `c ≠ j`, that carry the colour twist):
`Σ_c n_c {c, j}`. The entry `n j` does not enter (`axesVec j j = 0`). -/
def colourVec (j : Fin 4) (n : V4) : V4 := ∑ c, n c • axesVec c j

lemma colourVec_add (j : Fin 4) (n n' : V4) : colourVec j (n + n') = colourVec j n + colourVec j n' := by
  unfold colourVec
  simp [add_smul, Finset.sum_add_distrib]

lemma colourVec_zero (j : Fin 4) : colourVec j 0 = 0 := by simp [colourVec]

theorem colourVec_even : ∀ j : Fin 4, ∀ n : V4, IsEven (colourVec j n) := by decide +kernel

/-- **One to one**: the colours through `j` are independent. -/
theorem colourVec_inj : ∀ j : Fin 4, ∀ n n' : V4, n j = 0 → n' j = 0 → colourVec j n = colourVec j n' → n = n' := by
  decide +kernel

/-- **Onto the even vectors**: the colours through `j` span. -/
theorem colourVec_onto : ∀ j : Fin 4, ∀ v : V4, IsEven v → ∃ n : V4, n j = 0 ∧ colourVec j n = v := by
  decide +kernel

/-- One colour `c` is the plane `{c, j}` of its twist. -/
theorem colourVec_single : ∀ j c : Fin 4, colourVec j (Pi.single c 1) = axesVec c j := by decide +kernel

/-- Two colours `c, c′` are the plane `{c, c′}`, the one of the two that avoids `j`. -/
theorem colourVec_pair : ∀ j c c' : Fin 4, c ≠ j → c' ≠ j → c ≠ c' →
    colourVec j (Pi.single c 1 + Pi.single c' 1) = axesVec c c' := by
  decide +kernel

/-- **The three colours together are `ℓ`**, the extra plaquette. -/
theorem colourVec_all : ∀ j : Fin 4, colourVec j (fun t => if t = j then 0 else 1) = ell := by decide +kernel

lemma colourVec_ne_zero {j : Fin 4} {n : V4} (hj : n j = 0) (hn : n ≠ 0) : colourVec j n ≠ 0 := by
  intro h
  exact hn (colourVec_inj j n 0 hj rfl (h.trans (colourVec_zero j).symm))

/-- **Each nonzero set of colours is one plaquette of every coarse surface.** -/
theorem colour_plaquette (k : Fin 6) (j : Fin 4) {n : V4} (hj : n j = 0) (hn : n ≠ 0) :
    ∃ i, plaqVec k i = colourVec j n :=
  plaqVec_onto k _ (colourVec_ne_zero hj hn) (colourVec_even j n)

/-- **The colours' Fano plane is the coarse plaquette's.** For a coarse plane `k` and a sheet direction `j`, three
different nonzero sets of colours, at the plaquettes `p`, `q`, `r`: the three plaquettes are on a line of the surface
exactly when the colours close, `n + n′ + n″ = 0`. -/
theorem colour_line (k : Fin 6) (j : Fin 4) {n n' n'' : V4} (hj : n j = 0) (hj' : n' j = 0) (hj'' : n'' j = 0)
    (h12 : n ≠ n') (h23 : n' ≠ n'') (h13 : n ≠ n'') {p q r : Fin 7} (hp : plaqVec k p = colourVec j n)
    (hq : plaqVec k q = colourVec j n') (hr : plaqVec k r = colourVec j n'') :
    (∃ L ∈ surfaceLines k, p ∈ L ∧ q ∈ L ∧ r ∈ L) ↔ n + n' + n'' = 0 := by
  have hpq : p ≠ q := fun h => h12 (colourVec_inj j n n' hj hj' (hp.symm.trans (h ▸ hq)))
  have hqr : q ≠ r := fun h => h23 (colourVec_inj j n' n'' hj' hj'' (hq.symm.trans (h ▸ hr)))
  have hpr : p ≠ r := fun h => h13 (colourVec_inj j n n'' hj hj'' (hp.symm.trans (h ▸ hr)))
  rw [line_iff_sum k p q r hpq hqr hpr, hp, hq, hr, ← colourVec_add, ← colourVec_add]
  have h0 : (n + n' + n'') j = 0 := by simp [hj, hj', hj'']
  constructor
  · intro h
    exact colourVec_inj j _ 0 h0 rfl (h.trans (colourVec_zero j).symm)
  · intro h
    rw [h, colourVec_zero]

/-! ## 3. The exchanges of the sheet's colour are lines of the coarse plaquette -/

section Twist

open YM YM.Lattice YM.Slice YangMills.TorusLattice YangMills.TorusTwist YangMills.SheetColour

variable {G : Gauge} {x : Axis → Side}

/-- **The sheet twist touches only plaquettes of its plane `{i, a}`.** -/
theorem xsheetTwist_plane (a : Axis) (w : G.El) (i : Flat a) {s} (f : XSite x × AxPair)
    (h : xsheetTwist a w i s f ≠ 1) : f.2.val = (i.val, a) ∨ f.2.val = (a, i.val) := by
  by_contra hc
  simp only [not_or] at hc
  apply h
  unfold xsheetTwist
  simp [hc.1, hc.2]

/-- **Its vortex sheet lies in the plane of the two other axes**: the twist does not depend on them, so it carries one
plaquette of `{i, a}` at each of their points. -/
theorem xsheetTwist_sheet (a : Axis) (w : G.El) (i : Flat a) {s} (f f' : XSite x × AxPair) (h2 : f.2 = f'.2)
    (ha : f.1 a = f'.1 a) (hi : f.1 i.val = f'.1 i.val) : xsheetTwist a w i s f = xsheetTwist a w i s f' := by
  unfold xsheetTwist
  rw [ha, hi, h2]

/-- **The product of the sheet's colour and a colour touches only their two planes.** -/
theorem mulTwist_plane {a j : Axis} (w z : G.El) (i : Flat a) (c : Flat j) {s s'} (f : XSite x × AxPair)
    (h : mulTwist (xsheetTwist a w i s) (xsheetTwist j z c s') f ≠ 1) :
    (f.2.val = (i.val, a) ∨ f.2.val = (a, i.val)) ∨ (f.2.val = (c.val, j) ∨ f.2.val = (j, c.val)) := by
  by_cases h1 : xsheetTwist a w i s f = 1
  · right
    refine xsheetTwist_plane (s := s') j z c f fun h2 => h ?_
    simp [mulTwist, h1, h2]
  · exact Or.inl (xsheetTwist_plane a w i f h1)

end Twist

lemma exchange_vecs : ∀ a j i c : Fin 4, i ≠ a → a ≠ j → i ≠ j → c ≠ j →
    axesVec i a ≠ 0 ∧ IsEven (axesVec i a) ∧ axesVec c j ≠ 0 ∧ IsEven (axesVec c j) ∧
      axesVec i a + axesVec c j ≠ 0 ∧ IsEven (axesVec i a + axesVec c j) ∧
      axesVec i a ≠ axesVec c j ∧ axesVec c j ≠ axesVec i a + axesVec c j ∧
      axesVec i a ≠ axesVec i a + axesVec c j ∧ axesVec i a + axesVec c j + (axesVec i a + axesVec c j) = 0 := by
  decide +kernel

/-- **Each exchange of the sheet's colour is a line of every coarse surface.** With the data of
`SheetColour.ColourExchangeAt` (the sheet's colour on `{i, a}`, `a ≠ j`, `i ≠ j`; the colour on `{c, j}`), the sheet's
colour, the colour and their product are three plaquettes `p`, `q`, `r` on one line. -/
theorem exchange_line (k : Fin 6) {a j : Fin 4} (i : {t : Fin 4 // t ≠ a}) (c : {t : Fin 4 // t ≠ j}) (ha : a ≠ j)
    (hi : i.val ≠ j) :
    ∃ p q r : Fin 7, plaqVec k p = axesVec i.val a ∧ plaqVec k q = axesVec c.val j ∧
      plaqVec k r = axesVec i.val a + axesVec c.val j ∧ ∃ L ∈ surfaceLines k, p ∈ L ∧ q ∈ L ∧ r ∈ L := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h0⟩ := exchange_vecs a j i.val c.val i.property ha hi c.property
  obtain ⟨p, hp⟩ := plaqVec_onto k _ h1 h2
  obtain ⟨q, hq⟩ := plaqVec_onto k _ h3 h4
  obtain ⟨r, hr⟩ := plaqVec_onto k _ h5 h6
  refine ⟨p, q, r, hp, hq, hr, ?_⟩
  have hpq : p ≠ q := fun h => h7 (hp.symm.trans (h ▸ hq))
  have hqr : q ≠ r := fun h => h8 (hq.symm.trans (h ▸ hr))
  have hpr : p ≠ r := fun h => h9 (hp.symm.trans (h ▸ hr))
  rw [line_iff_sum k p q r hpq hqr hpr, hp, hq, hr]
  exact h0

/-- **Which line.** The product of the sheet's colour `{i, a}` with the colour `{i, j}` is `{a, j}`, with `{a, j}` it is
`{i, j}`: the three planes of the sheet's sublattice `{i, a, j}`, one line for both. With the colour `{m, j}`, `m` the
fourth axis, it is `ℓ`, the extra plaquette: the line is the matching `{ {i, a}, {m, j}, ℓ }`. -/
theorem exchange_third : ∀ a j i c : Fin 4, i ≠ a → a ≠ j → i ≠ j → c ≠ j →
    (c = i → axesVec i a + axesVec c j = axesVec a j) ∧ (c = a → axesVec i a + axesVec c j = axesVec i j) ∧
      (c ≠ i → c ≠ a → axesVec i a + axesVec c j = ell) := by
  decide +kernel

/-! ## 4. The tests' sectors, by the planes of their vortex sheets -/

/-- **The plane of a twist's vortex sheet**: the two other axes (`xsheetTwist_sheet`). -/
def sheetVec (μ ν : Fin 4) : V4 := axesVec μ ν + ell

set_option synthInstance.maxSize 1024 in
/-- It is the complementary plane. -/
theorem sheetVec_eq : ∀ μ ν ρ σ : Fin 4, μ ≠ ν → μ ≠ ρ → μ ≠ σ → ν ≠ ρ → ν ≠ σ → ρ ≠ σ →
    sheetVec μ ν = axesVec ρ σ := by
  decide +kernel

/-- By the planes of their twisted plaquettes, the three planes of a sublattice add to zero: the tests' eight sectors
are not a Fano plane that way. -/
theorem test_planes_sum : ∀ i a j : Fin 4, axesVec i a + axesVec i j + axesVec a j = 0 := by decide +kernel

/-- **The tests' sectors** `n = (n_ia, n_ij, n_aj)` on the three planes of the sublattice `{i, a, j}`
(`scratch_vortex_letter/sheet_fano.py`), by the planes of their vortex sheets. -/
def testVec (i a j : Fin 4) (n : Fin 3 → ZMod 2) : V4 := n 0 • sheetVec i a + n 1 • sheetVec i j + n 2 • sheetVec a j

lemma testVec_add (i a j : Fin 4) (n n' : Fin 3 → ZMod 2) : testVec i a j (n + n') = testVec i a j n + testVec i a j n' := by
  unfold testVec
  simp only [Pi.add_apply, add_smul]
  abel

lemma testVec_zero (i a j : Fin 4) : testVec i a j 0 = 0 := by simp [testVec]

theorem testVec_even : ∀ i a j : Fin 4, ∀ n : Fin 3 → ZMod 2, IsEven (testVec i a j n) := by decide +kernel

/-- One to one, for three different axes. -/
theorem testVec_inj : ∀ i a j : Fin 4, i ≠ a → i ≠ j → a ≠ j → ∀ n n' : Fin 3 → ZMod 2,
    testVec i a j n = testVec i a j n' → n = n' := by
  decide +kernel

/-- Onto the even vectors, for three different axes. -/
theorem testVec_onto : ∀ i a j : Fin 4, i ≠ a → i ≠ j → a ≠ j → ∀ v : V4, IsEven v →
    ∃ n : Fin 3 → ZMod 2, testVec i a j n = v := by
  decide +kernel

/-- **The tests' Fano plane is the coarse plaquette's**: three different nonzero sectors, at the plaquettes `p`, `q`,
`r`, are on a line of the surface exactly when they close. -/
theorem test_line (k : Fin 6) {i a j : Fin 4} (hia : i ≠ a) (hij : i ≠ j) (haj : a ≠ j) {n n' n'' : Fin 3 → ZMod 2}
    (h12 : n ≠ n') (h23 : n' ≠ n'') (h13 : n ≠ n'') {p q r : Fin 7} (hp : plaqVec k p = testVec i a j n)
    (hq : plaqVec k q = testVec i a j n') (hr : plaqVec k r = testVec i a j n'') :
    (∃ L ∈ surfaceLines k, p ∈ L ∧ q ∈ L ∧ r ∈ L) ↔ n + n' + n'' = 0 := by
  have inj := testVec_inj i a j hia hij haj
  have hpq : p ≠ q := fun h => h12 (inj n n' (hp.symm.trans (h ▸ hq)))
  have hqr : q ≠ r := fun h => h23 (inj n' n'' (hq.symm.trans (h ▸ hr)))
  have hpr : p ≠ r := fun h => h13 (inj n n'' (hp.symm.trans (h ▸ hr)))
  rw [line_iff_sum k p q r hpq hqr hpr, hp, hq, hr, ← testVec_add, ← testVec_add]
  constructor
  · intro h
    exact inj _ 0 (h.trans (testVec_zero i a j).symm)
  · intro h
    rw [h, testVec_zero]

/-- **Where the tests' sectors sit** (`m` the fourth axis): the sheet's colour `100` at `{j, m}`, `010` at `{a, m}`,
`001` at `{i, m}`, `110` at `{a, j}`, `101` at `{i, j}`, `011` at `{i, a}`, `111` at `ℓ`. The tested lines through
`100` are the lines through `{j, m}`; the line `{001, 010, 011}` that fails for `2T` is the triangle of the sublattice
`{i, a, m}`, which does not contain the sheet's direction `j`. -/
theorem test_images : ∀ i a j m : Fin 4, i ≠ a → i ≠ j → i ≠ m → a ≠ j → a ≠ m → j ≠ m →
    testVec i a j ![1, 0, 0] = axesVec j m ∧ testVec i a j ![0, 1, 0] = axesVec a m ∧
      testVec i a j ![0, 0, 1] = axesVec i m ∧ testVec i a j ![1, 1, 0] = axesVec a j ∧
      testVec i a j ![1, 0, 1] = axesVec i j ∧ testVec i a j ![0, 1, 1] = axesVec i a ∧
      testVec i a j ![1, 1, 1] = ell := by
  decide +kernel

/-! ## 5. The 't Hooft intersection of two twists -/

/-- A twist of order two on the six coordinate planes: one `ℤ₂` per plane (`SpatialClosedSet.plane`). -/
abbrev Sector := Fin 6 → ZMod 2

/-- **The 't Hooft intersection** `κ(n) = n·ñ/4 = n₀₁n₂₃ + n₀₂n₁₃ + n₀₃n₁₂` mod `2`: the planes `0, 1, 2` are `01, 02,
03`, their complements `5, 4, 3` are `23, 13, 12`. Odd `κ` is the sector of half-integer topological charge. -/
def kappa (n : Sector) : ZMod 2 := n 0 * n 5 + n 1 * n 4 + n 2 * n 3

/-- The twist on one plane. -/
def single (p : Fin 6) : Sector := Pi.single p 1

/-- One plane has even intersection. -/
theorem kappa_single : ∀ p : Fin 6, kappa (single p) = 0 := by decide +kernel

set_option synthInstance.maxSize 1024 in
/-- **Two planes have odd intersection exactly when they are complementary**, and then their vectors add to `ℓ`. -/
theorem kappa_pair : ∀ p q : Fin 6, p ≠ q → (kappa (single p + single q) = 1 ↔ planeVec p + planeVec q = ell) := by
  decide +kernel

set_option synthInstance.maxSize 1024 in
/-- **The matchings through `ℓ` are the pairs of odd intersection**: two plaquettes of a coarse surface, neither the
extra one, lie on a line with the extra plaquette exactly when the twists on their two planes intersect oddly. -/
theorem matching_kappa : ∀ k : Fin 6, ∀ i j : Fin 7, i ≠ j → ¬ IsExtra k i → ¬ IsExtra k j →
    ((∃ L ∈ surfaceLines k, i ∈ L ∧ j ∈ L ∧ ∃ e ∈ L, IsExtra k e) ↔
      kappa (single (planeOf k i) + single (planeOf k j)) = 1) := by
  decide +kernel

set_option synthInstance.maxSize 1024 in
/-- **Of the three exchanges of the sheet's colour, only the one through `ℓ` lands in odd `κ`.** With the data of
`SheetColour.ColourExchangeAt` (the sheet's colour on `{i, a}`, `a ≠ j`, `i ≠ j`; the colour on `{c, j}`), for the
plane `p` of `{i, a}` and the plane `q` of `{c, j}`, the product of the two twists has odd intersection exactly when
`c` is the fourth axis. -/
theorem exchange_kappa : ∀ a j i c : Fin 4, i ≠ a → a ≠ j → i ≠ j → c ≠ j → ∀ p q : Fin 6,
    planeVec p = axesVec i a → planeVec q = axesVec c j →
    (kappa (single p + single q) = 1 ↔ (c ≠ i ∧ c ≠ a)) := by
  decide +kernel

end YangMills.TwistFano
