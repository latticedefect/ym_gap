import YMGap.Z2Vacua
import YMGap.TwistFano

/-!
# The 64 flux classes of the `ℤ/2` torus are the twists of `TwistFano` (2026-11-19)

## Where this comes from

Tom, 2026-11-19, on `TwoComponent` (line A's start is false for `SO(3) × ℤ/2`; the deconfined `ℤ/2` field's torus
sum runs over 64 flux classes, one `ℤ/2` per coordinate plane of the 4-torus): "it's the plaquettes gluing and
twisting here as well, same thing, if you want to make that connection", then "do both please".

The plaquettes gluing and twisting are `TwistFano`: the six coordinate planes as the edges of `K₄`, each plane to its
two axes in `F₂⁴` (`axesVec`), the seven nonzero even vectors the Fano plane, `SheetColour`'s colours the three planes
through the sheet's direction (`colourVec`), and the 't Hooft intersection `κ` (`kappa`, `kappa_pair`). The 64 classes
are `Z2Vacua`'s (`cyc`, `coset_injective`, `sum_sgn_cyc`, `AllEven`), on `Z2Torus`'s tori and co-tori
(`torus`, `cotorus`, `cotorus_dot_torus`) and `Z2Count`'s complementary type and duality of faces (`compQ`,
`faceDual`). This file joins the two.

## What is here

1. **The plane types.** `TwistFano` indexes the planes by `Fin 6` (`SpatialClosedSet.plane`), `Z2Torus` by their
   `PlaqAxes`. `planeEquiv : Fin 6 ≃ PlaqAxes` sends `c` to `plane c`, in the order `q01, q02, q03, q12, q13, q23`
   (`planeEquiv_table`), and every plane to the same vector (**`planeVec_eq`**: `planeVec c = faceVec (planeEquiv c)`,
   by `rfl`).
2. **`compQ` is the complementary plane.** `faceVec q + faceVec (compQ q) = ℓ` (**`faceVec_add_compQ`**), and `compQ q`
   is the only plane that does this (`add_eq_ell_iff`); in `TwistFano`'s indexing it is `Fin.rev`, `c ↦ 5 − c`
   (`compQ_planeEquiv`). On their lattice: **the co-torus of `q` is the coordinate torus of `compQ q` read through
   the duality of faces** (**`cotorus_eq_dual`**: `cotorus n q = torus n (compQ q) 0 ∘ faceDual n`). A co-torus and a
   torus through `0` have exactly one face in common, `(0, q)`, when their types agree, and none otherwise
   (`cotorus_torus_meet`). So **the dual torus of `r` and the torus of `q′` meet in exactly one face when
   `q′ = compQ r`, and not at all otherwise** (**`dual_torus_meet`**; mod `2`, `dual_torus_dot_torus`).
3. **The 64 classes are the twist sectors of order two on the six planes.** `fluxEquiv : (PlaqAxes → ZMod 2) ≃ Sector`
   reads a class in `TwistFano`'s indexing. The flux of `cyc n h` through the co-torus of the plane `c` is the twist
   of `h` on `c` (**`flux_cyc`**, which is `cotorus_dot_cyc`; `flux_cyc_sector`). **`κ` pairs each plane through the
   time axis `0` with its complement** (**`kappa_eq`**: `κ(h) = Σ_{q ∋ 0} h_q h_{compQ q}`; `kappa_fluxEquiv`), and
   it is **the quadratic refinement of the intersection pairing of the 64 classes**: the cycle of class `h` read
   through the duality of faces, against the cycle of class `h′`, is `Σ_q h_q h′_{compQ q}` (**`intersection`**), and
   `κ(h + h′) = κ(h) + κ(h′) + (cyc h ∘ faceDual) · cyc h′` (**`kappa_add`**); the pairing is even
   (`intersection_self`). Two planes have odd `κ` exactly when complementary (**`kappa_planeFlux`**, derived from
   `TwistFano.kappa_pair` and `add_eq_ell_iff`).
4. **The planes through the time axis `0` are a colour star at the sheet direction `j = 0`.** The class `timeFlux m`
   twists the plane `{0, c}` when `m c = 1` and no spatial plane. The eight classes twisted only on the time planes
   (`timeTwists`, `card_timeTwists`) are the images of `TwistFano`'s colour sets at `j = 0`, the `m` with `m 0 = 0`
   (`colourSets`, `timeTwists_eq`, `timeFlux_inj`), so **a sum over the eight time twists is a sum over
   `TwistFano`'s colour sectors** (**`sum_timeTwists`**). The Fano label of a class (`fluxVec`, the sum of its twisted
   planes' vectors) is, on a colour set, `TwistFano.colourVec 0 m` (**`fluxVec_timeFlux`**): the eight labels are `0`
   once (`time_zero`) and the seven Fano points, each once (**`time_even`**, `time_once`, **`time_fano_points`**);
   each nonzero one is one plaquette of every coarse surface (`time_plaquette`), and three are on a line of it exactly
   when they close as flux classes (**`time_line`**, from `TwistFano.colour_line`). One colour is the twist on one
   time plane (`colour_planes`); the anticolours, the complements, are the spatial planes (`anticolour_planes`); two
   colours have the label of the third colour's anticolour, all three the label `ℓ` (`colour_pairs`); the colours
   alone have even `κ` (`kappa_timeFlux`) and each colour has odd `κ` with its anticolour (`kappa_anticolour`).
   **The average over the eight time twists of the character `sgn (ω · cyc h)` is the projector onto zero flux of `ω`
   through the three time tori** (**`sum_sgn_time`**), the eight-class form of `Z2Vacua.sum_sgn_cyc`.
5. **`AllEven` in this language.** `periods n ω : Sector` is the flux of `ω` through the six coordinate tori.
   `AllEven n ω` exactly when this sector is untwisted (**`allEven_iff`**), exactly when `ω` is orthogonal to all 64
   classes (`allEven_iff_cyc`); `ω · cyc h = Σ_c h_c · periods_c` (`dot_cyc_periods`); a closed field's periods do not
   depend on the base point of the tori (`periods_translate`, from `flux_invariant`). The cycle of class `h` read
   through the duality of faces is a closed field (`dual_cyc_closed`) whose period sector is `h` on the complementary
   planes (**`periods_dual_cyc`**), even exactly when `h = 0` (`allEven_dual_cyc_iff`).

## What it means

The 64 classes of `Z2Vacua` and the twists of `TwistFano` are one set, plane by plane, and the two incidence
structures agree: `Z2Count`'s complementary type is `TwistFano`'s complement (the matching through `ℓ`), and `κ`,
which `TwistFano` writes as a formula, is on their lattice the intersection of coordinate tori through the duality of
faces: the co-torus of a plane, which detects the twist on that plane (`flux_cyc`), is the torus of the complementary
plane (the plane of the vortex sheet, in `TwistFano` §4's words), and two coordinate tori meet in one face exactly
when their planes are complementary. The sum `64 · evenSum` of `Z2Vacua.classes_eq` is the sum over all twist sectors
of order two; `AllEven` is the untwisted sector. Among the 64, the eight twists in the planes through the time axis are `TwistFano`'s colour sectors at `j = 0`, labelled by the
Fano plane as in `TwistFano` §2, and averaging the `ℤ/2` character over them projects onto zero flux through the three
time tori.

## Not here

* **No weights.** Nothing on the size of a twisted sector of the `ℤ/2` sum, on `Peven`, or on the suppression of odd
  `κ`; `TwistFano`'s tests stay numerical.
* **One axis.** Only the star at the time axis `0` is stated; the other three stars are not written.
* **One labelling.** `fluxVec` labels a class by the planes of its twisted faces (`TwistFano` §2). By vortex sheets
  (`TwistFano` §4, `sheetVec`) the time star goes to the spatial triangle, which closes (`spatial_triangle`).
* `TwistFano.xsheetTwist` lives on the slice types (`XSite`); no map from it to `cotorus` is written. That the
  co-torus has the sheet twist's pattern (faces of one type at fixed coordinates in that type, one at each point of
  the complementary plane) is read off the two definitions, not proved.
* What the "eight degenerate vacua per slice" of `Z2Vacua`'s header are in these terms is not proved here.
* Nothing on `WordLossContraction`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.Z2FluxFano

open YM YM.Lattice Finset Matrix YangMills.Z2Torus YangMills.Z2Poisson
open YangMills.TwistFano (V4 axesVec ell IsEven planeVec plaqVec colourVec kappa Sector)
open YangMills.CoarseFano (surfaceLines)

variable (n : Side)

/-! ## 1. The plane types -/

lemma plane_lt : ∀ c : Fin 6, (SpatialClosedSet.plane c).1 < (SpatialClosedSet.plane c).2 := by decide +kernel

/-- `TwistFano`'s plane `c` (`SpatialClosedSet.plane c`) as their face type. -/
def toPlaq (c : Fin 6) : PlaqAxes := ⟨SpatialClosedSet.plane c, plane_lt c⟩

/-- Their face type as `TwistFano`'s index. -/
def ofPlaq (q : PlaqAxes) : Fin 6 :=
  if q = q01 then 0 else if q = q02 then 1 else if q = q03 then 2 else if q = q12 then 3 else
    if q = q13 then 4 else 5

lemma ofPlaq_toPlaq : ∀ c : Fin 6, ofPlaq (toPlaq c) = c := by decide +kernel

lemma toPlaq_ofPlaq : ∀ q : PlaqAxes, toPlaq (ofPlaq q) = q := by decide +kernel

/-- **The plane types match**: `TwistFano`'s six planes and their six face types. -/
def planeEquiv : Fin 6 ≃ PlaqAxes where
  toFun := toPlaq
  invFun := ofPlaq
  left_inv := ofPlaq_toPlaq
  right_inv := toPlaq_ofPlaq

lemma planeEquiv_apply (c : Fin 6) : planeEquiv c = toPlaq c := rfl

lemma planeEquiv_val (c : Fin 6) : (planeEquiv c).val = SpatialClosedSet.plane c := rfl

/-- In order: `TwistFano`'s planes `0, …, 5` are their `q01, q02, q03, q12, q13, q23`. -/
theorem planeEquiv_table : planeEquiv 0 = q01 ∧ planeEquiv 1 = q02 ∧ planeEquiv 2 = q03 ∧ planeEquiv 3 = q12 ∧
    planeEquiv 4 = q13 ∧ planeEquiv 5 = q23 := by
  decide +kernel

/-- The vector of a face type: its two axes. -/
def faceVec (q : PlaqAxes) : V4 := axesVec q.val.1 q.val.2

/-- **Each plane goes to the same vector.** -/
theorem planeVec_eq (c : Fin 6) : planeVec c = faceVec (planeEquiv c) := rfl

theorem faceVec_eq (q : PlaqAxes) : faceVec q = planeVec (planeEquiv.symm q) := by
  rw [planeVec_eq, Equiv.apply_symm_apply]

/-- Different face types, different vectors. -/
theorem faceVec_inj : ∀ q q' : PlaqAxes, faceVec q = faceVec q' → q = q' := by decide +kernel

/-! ## 2. `compQ` is the complementary plane; the co-torus is the dual of the complementary torus -/

/-- **`compQ` is `TwistFano`'s complementary plane**: the two vectors add to all four axes. -/
theorem faceVec_add_compQ : ∀ q : PlaqAxes, faceVec q + faceVec (compQ q) = ell := by decide +kernel

/-- It is the only plane that does. -/
theorem add_eq_ell_iff : ∀ q q' : PlaqAxes, faceVec q + faceVec q' = ell ↔ q' = compQ q := by decide +kernel

/-- In `TwistFano`'s indexing the complement is `Fin.rev`: `01 ↔ 23`, `02 ↔ 13`, `03 ↔ 12`. -/
theorem compQ_planeEquiv : ∀ c : Fin 6, compQ (planeEquiv c) = planeEquiv c.rev := by decide +kernel

theorem compQ_table : compQ q01 = q23 ∧ compQ q02 = q13 ∧ compQ q03 = q12 ∧ compQ q12 = q03 ∧ compQ q13 = q02 ∧
    compQ q23 = q01 := by
  decide +kernel

lemma compQ_compQ (q : PlaqAxes) : compQ (compQ q) = q := (compQ_facts q).1

lemma compQ_ne : ∀ q : PlaqAxes, compQ q ≠ q := by decide +kernel

lemma notInQ_compQ : ∀ (c : Axis) (q : PlaqAxes), ¬ InQ c (compQ q) ↔ InQ c q := by decide +kernel

/-- **The co-torus of `q` is the coordinate torus of the complementary plane, read through the duality of faces.** -/
theorem cotorus_eq_dual (q : PlaqAxes) : cotorus n q = torus n (compQ q) 0 ∘ faceDual n := by
  funext p
  obtain ⟨y, r⟩ := p
  show (if r = q ∧ ∀ c, InQ c q → y c = 0 then (1 : ZMod 2) else 0) =
    (if compQ r = compQ q ∧
        ∀ c, ¬ InQ c (compQ q) → (y - Z2Torus.e n (compA r) - Z2Torus.e n (compB r)) c = (0 : Site n) c
      then 1 else 0)
  by_cases hr : r = q
  · subst hr
    refine if_congr (and_congr ⟨fun _ => rfl, fun _ => rfl⟩ (forall_congr' fun c => ?_)) rfl rfl
    rw [notInQ_compQ]
    refine imp_congr_right fun hc => ?_
    obtain ⟨hA, hB, -, -⟩ := comp_spec r
    have h1 : c ≠ compA r := by rintro rfl; exact hA hc
    have h2 : c ≠ compB r := by rintro rfl; exact hB hc
    simp [e_apply_ne n h1, e_apply_ne n h2]
  · have hc : compQ r ≠ compQ q := fun h => hr (by rw [← compQ_compQ r, h, compQ_compQ])
    simp [hr, hc]

/-- The torus of `q`, read through the duality of faces, is the co-torus of the complementary plane. -/
theorem torus_faceDual (q : PlaqAxes) : torus n q 0 ∘ faceDual n = cotorus n (compQ q) := by
  rw [cotorus_eq_dual, compQ_compQ]

lemma ite_eq_one_iff (P : Prop) [Decidable P] : ((if P then 1 else 0 : ZMod 2) = 1) ↔ P := by
  by_cases h : P
  · simp [h]
  · rw [if_neg h]; exact iff_of_false (by decide) h

/-- **A co-torus and a torus through `0` meet in one face exactly when their types agree.** -/
theorem cotorus_torus_meet (q q' : PlaqAxes) (p : Face (Per n)) :
    (cotorus n q p = 1 ∧ torus n q' 0 p = 1) ↔ (q = q' ∧ p = (0, q)) := by
  obtain ⟨y, r⟩ := p
  simp only [cotorus, torus, ite_eq_one_iff]
  constructor
  · rintro ⟨⟨hrq, h1⟩, ⟨hrq', h2⟩⟩
    subst hrq
    subst hrq'
    refine ⟨rfl, Prod.ext ?_ rfl⟩
    show y = 0
    funext c
    by_cases hc : InQ c r
    · exact h1 c hc
    · simpa using h2 c hc
  · rintro ⟨rfl, hp⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    exact ⟨⟨rfl, fun _ _ => rfl⟩, ⟨rfl, fun _ _ => rfl⟩⟩

/-- **Two coordinate tori meet in one face exactly when their planes are complementary**: the torus of `r` read
through the duality of faces and the torus of `q′` have exactly the face `(0, q′)` in common when `q′ = compQ r`, and
no face otherwise. -/
theorem dual_torus_meet (r q' : PlaqAxes) (p : Face (Per n)) :
    ((torus n r 0 ∘ faceDual n) p = 1 ∧ torus n q' 0 p = 1) ↔ (q' = compQ r ∧ p = (0, q')) := by
  rw [torus_faceDual, cotorus_torus_meet]
  constructor
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

/-- The same, mod `2`. -/
theorem dual_torus_dot_torus (r q' : PlaqAxes) :
    (torus n r 0 ∘ faceDual n) ⬝ᵥ torus n q' 0 = if q' = compQ r then 1 else 0 := by
  rw [torus_faceDual, cotorus_dot_torus]
  exact if_congr eq_comm rfl rfl

/-! ## 3. The 64 classes are the twist sectors; `κ` is the intersection -/

/-- **The 64 flux classes are `TwistFano`'s twist sectors of order two on the six planes.** -/
def fluxEquiv : (PlaqAxes → ZMod 2) ≃ Sector where
  toFun h := fun c => h (planeEquiv c)
  invFun s := fun q => s (planeEquiv.symm q)
  left_inv h := by funext q; simp only [Equiv.apply_symm_apply]
  right_inv s := by funext c; simp only [Equiv.symm_apply_apply]

lemma fluxEquiv_apply (h : PlaqAxes → ZMod 2) (c : Fin 6) : fluxEquiv h c = h (planeEquiv c) := rfl

lemma fluxEquiv_add (h h' : PlaqAxes → ZMod 2) : fluxEquiv (h + h') = fluxEquiv h + fluxEquiv h' := rfl

/-- **The flux of the cycle of class `h` through the co-torus of the plane `c` is the twist of `h` on `c`**
(`cotorus_dot_cyc`, in `TwistFano`'s indexing). -/
theorem flux_cyc (h : PlaqAxes → ZMod 2) (c : Fin 6) :
    cotorus n (planeEquiv c) ⬝ᵥ cyc n h = fluxEquiv h c :=
  cotorus_dot_cyc n h _

/-- The cycle of the twist sector `s` has flux `s c` through the co-torus of `c`. -/
theorem flux_cyc_sector (s : Sector) (c : Fin 6) :
    cotorus n (planeEquiv c) ⬝ᵥ cyc n (fluxEquiv.symm s) = s c := by
  rw [flux_cyc, Equiv.apply_symm_apply]

/-- `κ` in their face types. -/
theorem kappa_fluxEquiv (h : PlaqAxes → ZMod 2) :
    kappa (fluxEquiv h) = h q01 * h q23 + h q02 * h q13 + h q03 * h q12 := by
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := planeEquiv_table
  simp only [TwistFano.kappa, fluxEquiv_apply, e0, e1, e2, e3, e4, e5]

/-- The planes through the time axis `0`: `01, 02, 03`. -/
def timePlanes : Finset PlaqAxes := univ.filter fun q => InQ 0 q

lemma timePlanes_eq : timePlanes = {q01, q02, q03} := by decide +kernel

/-- **`κ` pairs each plane through the time axis with its complement**: `κ(h) = Σ_{q ∋ 0} h_q h_{compQ q}`. -/
theorem kappa_eq (h : PlaqAxes → ZMod 2) : kappa (fluxEquiv h) = ∑ q ∈ timePlanes, h q * h (compQ q) := by
  obtain ⟨c1, c2, c3, -, -, -⟩ := compQ_table
  rw [kappa_fluxEquiv, timePlanes_eq, sum_insert (show q01 ∉ ({q02, q03} : Finset PlaqAxes) by decide +kernel),
    sum_insert (show q02 ∉ ({q03} : Finset PlaqAxes) by decide +kernel), sum_singleton, c1, c2, c3, add_assoc]

/-- The cycle of class `h`, read through the duality of faces, is the sum of the co-tori of the complementary
planes. -/
lemma cyc_faceDual (h : PlaqAxes → ZMod 2) (p : Face (Per n)) :
    cyc n h (faceDual n p) = ∑ q, h q * cotorus n (compQ q) p := by
  simp only [cyc]
  refine sum_congr rfl fun q _ => ?_
  rw [← torus_faceDual, Function.comp_apply]

lemma dual_cyc_dot (h : PlaqAxes → ZMod 2) (w : Face (Per n) → ZMod 2) :
    (cyc n h ∘ faceDual n) ⬝ᵥ w = ∑ q, h q * (cotorus n (compQ q) ⬝ᵥ w) := by
  simp only [dotProduct, Function.comp_apply, cyc_faceDual, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => by ring

/-- **The intersection pairing of the 64 classes**: the cycle of class `h` read through the duality of faces, against
the cycle of class `h′`, counts the complementary pairs. -/
theorem intersection (h h' : PlaqAxes → ZMod 2) :
    (cyc n h ∘ faceDual n) ⬝ᵥ cyc n h' = ∑ q, h q * h' (compQ q) := by
  rw [dual_cyc_dot]
  simp only [cotorus_dot_cyc]

/-- **`κ` is the quadratic refinement of the intersection pairing.** -/
theorem kappa_add (h h' : PlaqAxes → ZMod 2) :
    kappa (fluxEquiv (h + h')) =
      kappa (fluxEquiv h) + kappa (fluxEquiv h') + (cyc n h ∘ faceDual n) ⬝ᵥ cyc n h' := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := compQ_table
  rw [intersection, kappa_fluxEquiv, kappa_fluxEquiv, kappa_fluxEquiv, sum_plaqAxes]
  simp only [Pi.add_apply, c1, c2, c3, c4, c5, c6]
  ring

lemma six_even : ∀ a b c d e f : ZMod 2, a * f + b * e + c * d + d * c + e * b + f * a = 0 := by decide +kernel

/-- The pairing is even: every class meets itself evenly. -/
theorem intersection_self (h : PlaqAxes → ZMod 2) : (cyc n h ∘ faceDual n) ⬝ᵥ cyc n h = 0 := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := compQ_table
  rw [intersection, sum_plaqAxes, c1, c2, c3, c4, c5, c6]
  exact six_even _ _ _ _ _ _

/-- The twist on the single plane `q`. -/
def planeFlux (q : PlaqAxes) : PlaqAxes → ZMod 2 := Pi.single q 1

lemma fluxEquiv_planeFlux (q : PlaqAxes) : fluxEquiv (planeFlux q) = TwistFano.single (planeEquiv.symm q) := by
  funext c
  rw [fluxEquiv_apply]
  simp only [planeFlux, TwistFano.single, Pi.single_apply]
  exact if_congr (Equiv.apply_eq_iff_eq_symm_apply planeEquiv) rfl rfl

/-- **Two planes have odd `κ` exactly when they are complementary** (`TwistFano.kappa_pair`, through
`add_eq_ell_iff`). -/
theorem kappa_planeFlux (p q : PlaqAxes) (hpq : p ≠ q) :
    kappa (fluxEquiv (planeFlux p + planeFlux q)) = 1 ↔ q = compQ p := by
  rw [fluxEquiv_add, fluxEquiv_planeFlux, fluxEquiv_planeFlux,
    TwistFano.kappa_pair _ _ (planeEquiv.symm.injective.ne hpq), ← faceVec_eq, ← faceVec_eq, add_eq_ell_iff]

/-! ## 4. The planes through the time axis are a colour star -/

/-- **`TwistFano`'s colour sets at the sheet direction `j = 0`**: the `m : V4` with `m 0 = 0`. -/
def colourSets : Finset V4 := univ.filter fun m => m 0 = 0

/-- The flux class of the colour set `m`: the plane `{0, c}` is twisted exactly when `m c = 1`, no spatial plane is. -/
def timeFlux (m : V4) : PlaqAxes → ZMod 2 := fun q => if q.val.1 = 0 then m q.val.2 else 0

/-- **The eight time twists**: the classes twisted on the planes through the time axis only. -/
def timeTwists : Finset (PlaqAxes → ZMod 2) := univ.filter fun h => ∀ q, ¬ InQ 0 q → h q = 0

theorem card_timeTwists : timeTwists.card = 8 := by decide +kernel

/-- The time twists are the classes of the colour sets. -/
theorem timeTwists_eq : timeTwists = colourSets.image timeFlux := by decide +kernel

/-- Different colour sets, different classes. -/
theorem timeFlux_inj : ∀ m m' : V4, m 0 = 0 → m' 0 = 0 → timeFlux m = timeFlux m' → m = m' := by decide +kernel

lemma mem_colourSets {m : V4} : m ∈ colourSets ↔ m 0 = 0 := by simp [colourSets]

/-- **A sum over the eight time twists is a sum over `TwistFano`'s colour sectors at `j = 0`.** -/
theorem sum_timeTwists {M : Type*} [AddCommMonoid M] (G : (PlaqAxes → ZMod 2) → M) :
    ∑ h ∈ timeTwists, G h = ∑ m ∈ colourSets, G (timeFlux m) := by
  rw [timeTwists_eq, sum_image]
  intro m hm m' hm' hmm'
  exact timeFlux_inj m m' (mem_colourSets.mp (mem_coe.mp hm)) (mem_colourSets.mp (mem_coe.mp hm')) hmm'

lemma timeFlux_add (m m' : V4) : timeFlux (m + m') = timeFlux m + timeFlux m' := by
  funext q
  simp only [timeFlux, Pi.add_apply]
  split_ifs <;> simp

lemma timeFlux_zero : timeFlux 0 = 0 := by
  funext q
  simp [timeFlux]

/-- **The Fano label of a flux class**: the sum of the vectors of its twisted planes. -/
def fluxVec (h : PlaqAxes → ZMod 2) : V4 := ∑ q, h q • faceVec q

/-- **On a colour set the label is `TwistFano`'s `colourVec 0`.** -/
theorem fluxVec_timeFlux : ∀ m : V4, fluxVec (timeFlux m) = colourVec 0 m := by decide +kernel

/-- **The labels of the time twists are the even vectors** (`TwistFano.colourVec_onto`, `colourVec_even`). -/
theorem time_even (v : V4) : IsEven v ↔ ∃ m ∈ colourSets, fluxVec (timeFlux m) = v := by
  constructor
  · intro hv
    obtain ⟨m, hm, rfl⟩ := TwistFano.colourVec_onto 0 v hv
    exact ⟨m, mem_colourSets.mpr hm, fluxVec_timeFlux m⟩
  · rintro ⟨m, -, rfl⟩
    rw [fluxVec_timeFlux]
    exact TwistFano.colourVec_even 0 m

/-- **Each once** (`TwistFano.colourVec_inj`). -/
theorem time_once {m m' : V4} (hm : m ∈ colourSets) (hm' : m' ∈ colourSets)
    (h : fluxVec (timeFlux m) = fluxVec (timeFlux m')) : m = m' := by
  rw [fluxVec_timeFlux, fluxVec_timeFlux] at h
  exact TwistFano.colourVec_inj 0 m m' (mem_colourSets.mp hm) (mem_colourSets.mp hm') h

/-- The untwisted sector is the only one labelled `0`. -/
theorem time_zero {m : V4} (hm : m ∈ colourSets) : fluxVec (timeFlux m) = 0 ↔ m = 0 := by
  have h0 : fluxVec (timeFlux 0) = 0 := by rw [fluxVec_timeFlux, TwistFano.colourVec_zero]
  constructor
  · intro h
    exact time_once hm (mem_colourSets.mpr rfl) (h.trans h0.symm)
  · rintro rfl
    exact h0

/-- **The seven nonzero time twists are the seven Fano points** (`TwistFano.even_card`). -/
theorem time_fano_points :
    (colourSets.filter (· ≠ 0)).image (fun m => fluxVec (timeFlux m)) = univ.filter (fun v : V4 => v ≠ 0 ∧ IsEven v) ∧
      ((colourSets.filter (· ≠ 0)).image (fun m => fluxVec (timeFlux m))).card = 7 := by
  have h : (colourSets.filter (· ≠ 0)).image (fun m => fluxVec (timeFlux m)) =
      univ.filter (fun v : V4 => v ≠ 0 ∧ IsEven v) := by
    decide +kernel
  refine ⟨h, ?_⟩
  rw [h]
  exact TwistFano.even_card

/-- **Each nonzero time twist is one plaquette of every coarse surface.** -/
theorem time_plaquette (k : Fin 6) {m : V4} (hm : m ∈ colourSets) (hm0 : m ≠ 0) :
    ∃! i : Fin 7, plaqVec k i = fluxVec (timeFlux m) := by
  obtain ⟨i, hi⟩ := TwistFano.colour_plaquette k 0 (mem_colourSets.mp hm) hm0
  rw [← fluxVec_timeFlux] at hi
  exact ⟨i, hi, fun i' hi' => TwistFano.plaqVec_inj k i' i (hi'.trans hi.symm)⟩

/-- **Three time twists are on a line of the coarse surface exactly when they close as flux classes**
(`TwistFano.colour_line`). -/
theorem time_line (k : Fin 6) {m m' m'' : V4} (h0 : m 0 = 0) (h0' : m' 0 = 0) (h0'' : m'' 0 = 0)
    (h12 : m ≠ m') (h23 : m' ≠ m'') (h13 : m ≠ m'') {p q r : Fin 7}
    (hp : plaqVec k p = fluxVec (timeFlux m)) (hq : plaqVec k q = fluxVec (timeFlux m'))
    (hr : plaqVec k r = fluxVec (timeFlux m'')) :
    (∃ L ∈ surfaceLines k, p ∈ L ∧ q ∈ L ∧ r ∈ L) ↔ timeFlux m + timeFlux m' + timeFlux m'' = 0 := by
  rw [fluxVec_timeFlux] at hp hq hr
  rw [TwistFano.colour_line k 0 h0 h0' h0'' h12 h23 h13 hp hq hr, ← timeFlux_add, ← timeFlux_add]
  constructor
  · intro h
    rw [h, timeFlux_zero]
  · intro h
    have hs : (m + m' + m'') 0 = 0 := by simp [h0, h0', h0'']
    exact timeFlux_inj _ 0 hs rfl (h.trans timeFlux_zero.symm)

/-- **One colour is the twist on one time plane**: the colour `c` on the plane `{0, c}`. -/
theorem colour_planes : ∀ q : PlaqAxes, InQ 0 q → timeFlux (Pi.single q.val.2 1) = planeFlux q := by
  decide +kernel

/-- **The anticolours are the spatial planes**: a plane contains the time axis exactly when its complement does not. -/
theorem anticolour_planes : ∀ q : PlaqAxes, InQ 0 q ↔ ¬ InQ 0 (compQ q) := by decide +kernel

/-- Two colours have the label of the anticolour of the third; all three, the label `ℓ`
(`TwistFano.colourVec_pair`, `colourVec_all`). -/
theorem colour_pairs : ∀ q q' q'' : PlaqAxes, InQ 0 q → InQ 0 q' → InQ 0 q'' → q ≠ q' → q' ≠ q'' → q ≠ q'' →
    fluxVec (planeFlux q + planeFlux q') = faceVec (compQ q'') ∧
      fluxVec (planeFlux q + planeFlux q' + planeFlux q'') = ell := by
  decide +kernel

/-- The colours alone have even `κ`. -/
theorem kappa_timeFlux : ∀ m : V4, kappa (fluxEquiv (timeFlux m)) = 0 := by decide +kernel

/-- **Each colour has odd `κ` with its anticolour.** -/
theorem kappa_anticolour (q : PlaqAxes) : kappa (fluxEquiv (planeFlux q + planeFlux (compQ q))) = 1 :=
  (kappa_planeFlux q (compQ q) (compQ_ne q).symm).mpr rfl

/-- By the planes of their vortex sheets the three time planes go to the three spatial planes, which close. -/
theorem spatial_triangle : faceVec q12 + faceVec q13 + faceVec q23 = 0 := by decide +kernel

lemma sum_sgn_eq_card {α : Type*} (S : Finset α) (f : α → ZMod 2) :
    ∑ a ∈ S, sgn (f a) = ((S.filter fun a => f a = 0).card : ℝ) - (S.filter fun a => ¬ f a = 0).card := by
  rw [← sum_filter_add_sum_filter_not S (fun a => f a = 0)]
  have h1 : ∑ a ∈ S.filter (fun a => f a = 0), sgn (f a) = ∑ a ∈ S.filter (fun a => f a = 0), (1 : ℝ) :=
    sum_congr rfl fun a ha => by simp [sgn, (mem_filter.mp ha).2]
  have h2 : ∑ a ∈ S.filter (fun a => ¬ f a = 0), sgn (f a) = ∑ a ∈ S.filter (fun a => ¬ f a = 0), (-1 : ℝ) :=
    sum_congr rfl fun a ha => by simp [sgn, (mem_filter.mp ha).2]
  rw [h1, h2]
  simp only [sum_const, nsmul_eq_mul, mul_one, mul_neg]
  ring

lemma timeFlux_dot (m : V4) (x : PlaqAxes → ZMod 2) :
    ∑ q, timeFlux m q * x q = m 1 * x q01 + m 2 * x q02 + m 3 * x q03 := by
  rw [sum_plaqAxes]
  simp [timeFlux, q01, q02, q03, q12, q13, q23]

lemma colour_count : ∀ a b c : ZMod 2,
    (colourSets.filter fun m => m 1 * a + m 2 * b + m 3 * c = 0).card =
        (if a = 0 ∧ b = 0 ∧ c = 0 then 8 else 4) ∧
      (colourSets.filter fun m => ¬ m 1 * a + m 2 * b + m 3 * c = 0).card =
        (if a = 0 ∧ b = 0 ∧ c = 0 then 0 else 4) := by
  decide +kernel

/-- **The average over the eight time twists projects onto zero flux through the three time tori**: the eight-class
form of `Z2Vacua.sum_sgn_cyc`. -/
theorem sum_sgn_time (ω : Face (Per n) → ZMod 2) :
    ∑ h ∈ timeTwists, sgn (ω ⬝ᵥ cyc n h) = if ∀ q ∈ timePlanes, torus n q 0 ⬝ᵥ ω = 0 then 8 else 0 := by
  rw [sum_timeTwists]
  simp only [dot_cyc, timeFlux_dot]
  rw [sum_sgn_eq_card colourSets (fun m => m 1 * (torus n q01 0 ⬝ᵥ ω) + m 2 * (torus n q02 0 ⬝ᵥ ω) +
    m 3 * (torus n q03 0 ⬝ᵥ ω))]
  obtain ⟨h1, h2⟩ := colour_count (torus n q01 0 ⬝ᵥ ω) (torus n q02 0 ⬝ᵥ ω) (torus n q03 0 ⬝ᵥ ω)
  rw [h1, h2, timePlanes_eq]
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  split_ifs <;> norm_num

/-! ## 5. `AllEven` in this language -/

/-- **The periods of a plaquette field**: its flux through the six coordinate tori through `0`, as a twist sector. -/
def periods (ω : Face (Per n) → ZMod 2) : Sector := fun c => torus n (planeEquiv c) 0 ⬝ᵥ ω

/-- **`AllEven` is the untwisted sector.** -/
theorem allEven_iff (ω : Face (Per n) → ZMod 2) : AllEven n ω ↔ periods n ω = 0 := by
  constructor
  · intro h
    funext c
    exact h _
  · intro h q
    have := congrFun h (planeEquiv.symm q)
    simpa [periods] using this

/-- **The character pairing**: `ω · cyc h = Σ_c h_c · periods_c`. -/
theorem dot_cyc_periods (ω : Face (Per n) → ZMod 2) (h : PlaqAxes → ZMod 2) :
    ω ⬝ᵥ cyc n h = ∑ c, fluxEquiv h c * periods n ω c := by
  rw [dot_cyc]
  exact (Equiv.sum_comp planeEquiv (fun q => h q * (torus n q 0 ⬝ᵥ ω))).symm

/-- `AllEven` is orthogonality to all 64 classes. -/
theorem allEven_iff_cyc (ω : Face (Per n) → ZMod 2) : AllEven n ω ↔ ∀ h, ω ⬝ᵥ cyc n h = 0 := by
  constructor
  · intro hω h
    rw [dot_cyc]
    exact sum_eq_zero fun q _ => by rw [hω q, mul_zero]
  · intro h q
    have := h (planeFlux q)
    rw [dot_cyc] at this
    simpa [planeFlux, Pi.single_apply] using this

/-- On a closed field the periods do not depend on the base point of the tori (`flux_invariant`). -/
theorem periods_translate {ω : Face (Per n) → ZMod 2} (hω : d2 n *ᵥ ω = 0) (t : Site n) :
    (fun c => torus n (planeEquiv c) t ⬝ᵥ ω) = periods n ω :=
  funext fun _ => flux_invariant n hω _ t

lemma cyc_faceDual_eq (h : PlaqAxes → ZMod 2) : cyc n h ∘ faceDual n = ∑ q, h q • cotorus n (compQ q) := by
  funext p
  simp only [Function.comp_apply, cyc_faceDual, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- **The cycle of class `h` read through the duality of faces is a closed field.** -/
theorem dual_cyc_closed (h : PlaqAxes → ZMod 2) : d2 n *ᵥ (cyc n h ∘ faceDual n) = 0 := by
  rw [cyc_faceDual_eq, mulVec_sum]
  exact sum_eq_zero fun q _ => by rw [mulVec_smul, cotorus_mem_kerM, smul_zero]

/-- **Its period sector is `h` on the complementary planes.** -/
theorem periods_dual_cyc (h : PlaqAxes → ZMod 2) : periods n (cyc n h ∘ faceDual n) = fun c => fluxEquiv h c.rev := by
  funext c
  simp only [periods]
  rw [dotProduct_comm, dual_cyc_dot]
  simp only [cotorus_dot_torus, mul_ite, mul_one, mul_zero]
  rw [sum_eq_single (compQ (planeEquiv c))]
  · rw [compQ_compQ, if_pos rfl, fluxEquiv_apply, compQ_planeEquiv]
  · intro q _ hq
    rw [if_neg]
    intro hq'
    exact hq (by rw [← hq', compQ_compQ])
  · simp

/-- **The dual of a cycle is even exactly when its class is zero.** -/
theorem allEven_dual_cyc_iff (h : PlaqAxes → ZMod 2) : AllEven n (cyc n h ∘ faceDual n) ↔ h = 0 := by
  rw [allEven_iff, periods_dual_cyc]
  constructor
  · intro H
    funext q
    have := congrFun H (planeEquiv.symm q).rev
    simpa [fluxEquiv_apply, Fin.rev_rev] using this
  · rintro rfl
    rfl

end YangMills.Z2FluxFano
