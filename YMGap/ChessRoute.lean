import YMGap.ChessThermal

/-!
# T7c reduced: the excited-state part from a chessboard expectation and the time defect (2026-11-17)

Tom, 2026-11-17: "Yes, reduce it".

`ChessThermal.lean`: for a slab that is a quarter of the torus in time, the excited-state part of its reflected
pair is at most the square root of its four-fold chessboard expectation times `D e^D`, `D` the time defect of the
Wilson partition functions at the torus's own period. This file puts the family's smeared insertions in that form
and states what is left of T7c.

## What is proved

* `seen_window_gen`: the window of an insertion, for any window that covers the support of the test
  (`SlabPairs.seen_window` is the case `half − 2k`).
* `slab_at`: at one lattice, a combination that reads a window `w` after the reflection plane is a slab observable
  of width `w`, and its three reflected pairs are `brickPair` at the separations `0, k, 2k`.
* `pairDensity`, **`chess`**: the pair density `(F ∘ θ)* · F` of the combination, and the Wilson expectation of the
  pair density times its translate by half the time period. `word_column_two`, **`chessOf_eq_chess`**: for the
  quarter slab of the combination, the chessboard column `θD · D · θD · D` is that product, so its expectation is
  `chess`: a correlation of four copies of the smeared insertion, placed at the four quarters of the time circle.
* **`quarterSlab`**: at all large volumes and, in each, all fine lattices, the combination is a slab observable of
  width a quarter of the time period, with the three pairs and with chessboard expectation `chess`.
* `periodDefect`: the time defect `2 log Z(n) − log Z(2n)` of the Wilson partition functions at the torus's own
  time period `n`.
* **`FamilyChessDefect`** (the reduced input; open): at all large lattices `chess · (D e^D) < ε`.
  **`quadThermal_of_chessDefect`**, **`thermalVanishes_of_chessDefect`**, **`sliceTransferBridge_of_chessDefect`**:
  T7c and the bridge T7 from it. Door **`jointExistenceWithGap_of_timeDefect_chess`**.
* The split: `FamilyChessBound` (the chessboard expectation is bounded along the family) and `FamilyPeriodDefect`
  (the time defect at the torus's own period tends to zero) give `FamilyChessDefect`
  (**`familyChessDefect_of_bound`**); door `jointExistenceWithGap_of_timeDefect_chessBound`.

## What is open

* **`FamilyPeriodDefect`.** A statement about the Wilson partition functions alone: on the family's tori,
  `2 log Z(n) − log Z(2n) → 0` at the torus's own time period (the second torus has twice the time period; it is
  not a lattice of the family). It is ground-state dominance at the physical time period of the box, uniformly in
  the mesh.
* **`FamilyChessBound`.** That the four-fold correlation `chess` stays bounded along the family. It is a
  correlation of smeared insertions at separated points; two of the four copies sit half a period away, so the
  points do not stay in a compact set. Checked since (`YMGap/PointBound.lean`): their `Around.fits_budget` needs only
  the separation of the points, not a compact set, and every `Final` carries the cell hypothesis it consumes; so
  every lattice point function at separated points is bounded along the family
  (`PointBound.pointBound_of_final`). **Proved since** (`YMGap/ChessBound.lean`): the expansion of `chess` into
  such point functions is written, and `YangMills.familyChessBound : FamilyChessBound` is a theorem. It is no
  longer open.
* **The gap of the spectra along the family** (`FamilySliceGapInput`, `FamilyTimeDefect`), as before.
* `WordLossContraction` is not reduced.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.ChessRoute

open MeasureTheory Filter Function
open YM YM.Lattice YM.Wilson YM.Cells YM.Slice YM.Slice.Time
open YangMills.BrickPairs YangMills.TimeDefectRoute YangMills.TransferTrace YangMills.SlabPairs
open YangMills.ChessThermal
open YM.Extraction YM.Extraction.Banks
open scoped Topology

variable {G : YM.Gauge} (C : YM.Family G) {N p : ℕ}

/-! ### The window of an insertion, for any window that covers the support -/

/-- **An insertion of a test whose support lies in times `(t, T − t)` reads only the first `w` time steps**, at all
fine lattices, for every window `w` with `T ≤ a·w`. -/
lemma seen_window_gen {a : Axis} (f : YM.Extraction.Order) (Q : YM.Table.PastTest C.book a) (p : ℕ)
    (i : Fin Q.n) {t T : ℝ} (ht : 0 < t)
    (hg : ∀ x ∈ tsupport Q.f, t ≤ x i a ∧ x i a ≤ T - t)
    (w : ℕ → ℕ) (hw : ∀ j, T ≤ C.S.a (f.mesh j) * (w j : ℝ))
    (hwn : ∀ j, w j ≤ (C.side (f.mesh j) p).val) :
    ∀ᶠ j in atTop, ∀ r, weightValue C Q (f.mesh j) p r ≠ 0 →
      LocalOn {x : Site (C.side (f.mesh j) p) | (x a - 0).val < w j} (C.seen (Q.v i) (r i)) := by
  have hh (u : Cover) : ∀ᶠ j : ℕ in atTop, C.S.a (f.mesh j) * |(u a : ℝ)| < t := by
    have he : Tendsto (fun j => C.S.a (f.mesh j) * |(u a : ℝ)|) atTop (𝓝 0) := by
      simpa only [zero_mul, Function.comp_apply] using
        ((C.S.shrinks.comp f.mesh.cofinal).mul_const |(u a : ℝ)|)
    exact he.eventually (gt_mem_nhds ht)
  filter_upwards [eventually_all_finset (C.localSection (Q.v i).1).stencil |>.mpr (fun u _ => hh u)]
    with j hi x hq
  have he := hg (Order.cells C (f.mesh j) p x) (subset_closure hq)
  have hpos := C.S.a_pos (f.mesh j)
  intro U V h
  apply C.localO (f.mesh j) p (Q.v i).1 _ (x i) U V (agrees_mono h ?_)
  intro q hq
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
  have hz : (((lift (x i) a + u a : ℤ)) : ℝ) = ((lift (x i) a : ℤ) : ℝ) + u a := Int.cast_add ..
  change t ≤ C.S.a (f.mesh j) * ((lift (x i) a : ℤ) : ℝ) ∧
    C.S.a (f.mesh j) * ((lift (x i) a : ℤ) : ℝ) ≤ T - t at he
  have ht' : C.S.a (f.mesh j) * |(u a : ℝ)| < t := hi u hu
  rw [← abs_of_pos hpos, ← abs_mul, abs_lt] at ht'
  have e' : C.S.a (f.mesh j) * (((lift (x i) a + u a : ℤ)) : ℝ)
      = C.S.a (f.mesh j) * ((lift (x i) a : ℤ) : ℝ) + C.S.a (f.mesh j) * (u a : ℝ) := by rw [hz]; ring
  have hw1 : (0 : ℝ) < ((lift (x i) a + u a : ℤ) : ℝ) := by
    have h0 : 0 < C.S.a (f.mesh j) * (((lift (x i) a + u a : ℤ)) : ℝ) := by rw [e']; linarith [he.1, ht'.1]
    exact (mul_pos_iff_of_pos_left hpos).mp h0
  have hw2 : ((lift (x i) a + u a : ℤ) : ℝ) < (w j : ℝ) := by
    by_contra hcon
    have h3 := mul_le_mul_of_nonneg_left (not_lt.mp hcon) hpos.le
    linarith [he.2, ht'.2, hw j]
  have hwz : 0 < lift (x i) a + u a ∧ lift (x i) a + u a < (w j : ℤ) := by
    constructor
    · exact_mod_cast hw1
    · exact_mod_cast hw2
  show ((wrap (C.side (f.mesh j) p) u + x i) a - 0).val < w j
  have hy : (wrap (C.side (f.mesh j) p) u + x i) a - 0
      = (((lift (x i) a + u a).toNat : ℕ) : Per (C.side (f.mesh j) p)) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hwz.1.le]
    change (u a : Per (C.side (f.mesh j) p)) + x i a - 0 = ((lift (x i) a + u a : ℤ) : Per _)
    simp only [Int.cast_add, lift, ZMod.coe_valMinAbs, sub_zero]; abel
  have hn := hwn j
  rw [hy, ZMod.val_natCast_of_lt]
  · omega
  · omega

/-! ### At one lattice: a combination that reads a window is a slab, with its pairs -/

/-- **At one lattice.** If the combination of the smeared insertions reads only the first `w` time steps after the
reflection plane, it is a slab observable `D` of width `w` whose window starts at the plane, and the reflected
pairs at the shifts `0, 1, 2` are `brickPair D` at the separations `0, k, 2k`. -/
lemma slab_at (H : C.Makes) {m : ℕ} (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ)
    (hsuf : ∀ i, C.sufficient N (W i).v) (hsupp : ∀ i, supported C (W i) p)
    (hfit : ∀ (n' : ℕ), n' ≤ 2 → ∀ (i : Fin m) (x : YM.Points (W i).n), x ∈ tsupport (W i).f →
      ∀ l, x l YM.timeAxis < C.S.radius p - n')
    (hk2 : 2 * (C.S.denominator N).val ≤ (C.side N p).val)
    {w : ℕ} (hw0 : 0 < w) (hwn : w < (C.side N p).val)
    (hloc : LocalOn {x : Site (C.side N p) | (x YM.timeAxis - 0).val < w} (comb C W c N p)) :
    ∃ D : Brick YM.timeAxis G (C.side N p), D.width = w ∧ comb C W c N p = D.value 0 ∧
      pairRe C (N, p) W W c = brickPair D (C.beta N p) (0 - (D.width : Per (C.side N p))) 0 ∧
      pairRe C (N, p) W (fun i => shiftTest (TimeDefectRoute.half + TimeDefectRoute.half) (W i)) c
        = brickPair D (C.beta N p) (0 - (D.width : Per (C.side N p))) (C.S.denominator N).val ∧
      pairRe C (N, p) W (fun i => shiftTest
          (TimeDefectRoute.half + TimeDefectRoute.half + (TimeDefectRoute.half + TimeDefectRoute.half)) (W i)) c
        = brickPair D (C.beta N p) (0 - (D.width : Per (C.side N p))) (2 * (C.S.denominator N).val) := by
  have hs1r : ((TimeDefectRoute.half + TimeDefectRoute.half : NNReal) : ℝ) = ((1 : ℕ) : ℝ) := by
    rw [NNReal.coe_add]; simp [TimeDefectRoute.half]; norm_num
  have hs2r : ((TimeDefectRoute.half + TimeDefectRoute.half
      + (TimeDefectRoute.half + TimeDefectRoute.half) : NNReal) : ℝ) = ((2 : ℕ) : ℝ) := by
    rw [NNReal.coe_add, NNReal.coe_add]; simp [TimeDefectRoute.half]; norm_num
  obtain ⟨m', rfl⟩ : ∃ m', w = m' + 1 := ⟨w - 1, by omega⟩
  obtain ⟨D, hDw, hD⟩ := Time.selects (a := YM.timeAxis) (comb C W c N p)
    (continuous_comb C W c N p) 0 hwn hloc
  have hc0 : ∀ U, comb C W c N p U = comb C W c N p
      (Lattice.translate (offset YM.timeAxis (((0 : ℕ) : Per (C.side N p)))) U) := by
    intro U
    congr 1
    funext e
    simp [Lattice.translate, offset]
  have hc1 : ∀ U, comb C (fun i => shiftTest (TimeDefectRoute.half + TimeDefectRoute.half) (W i)) c N p U
      = comb C W c N p (Lattice.translate (offset YM.timeAxis
          ((((C.S.denominator N).val : ℕ) : Per (C.side N p)))) U) := by
    intro U
    unfold comb
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [stem_shift C H (W i) (hsuf i) (TimeDefectRoute.half + TimeDefectRoute.half) 1 hs1r
      (hfit 1 (by norm_num) i) (by omega) U, one_mul]
  have hc2 : ∀ U, comb C (fun i => shiftTest
        (TimeDefectRoute.half + TimeDefectRoute.half + (TimeDefectRoute.half + TimeDefectRoute.half)) (W i))
        c N p U
      = comb C W c N p (Lattice.translate (offset YM.timeAxis
          (((2 * (C.S.denominator N).val : ℕ) : Per (C.side N p)))) U) := by
    intro U
    unfold comb
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [stem_shift C H (W i) (hsuf i)
      (TimeDefectRoute.half + TimeDefectRoute.half + (TimeDefectRoute.half + TimeDefectRoute.half)) 2 hs2r
      (hfit 2 le_rfl i) (by omega) U]
  have hpair0 := pairRe_eq_form C H W W c hsuf hsupp
  have hpair1 := pairRe_eq_form C H W
    (fun i => shiftTest (TimeDefectRoute.half + TimeDefectRoute.half) (W i)) c hsuf hsupp
  have hpair2 := pairRe_eq_form C H W (fun i => shiftTest
    (TimeDefectRoute.half + TimeDefectRoute.half + (TimeDefectRoute.half + TimeDefectRoute.half)) (W i))
    c hsuf hsupp
  have e0 := form_translate_eq_brickPair (plane C N p YM.timeAxis) rfl D (C.beta N p) 0 hD hc0
  have e1 := form_translate_eq_brickPair (plane C N p YM.timeAxis) rfl D (C.beta N p)
    (C.S.denominator N).val hD hc1
  have e2 := form_translate_eq_brickPair (plane C N p YM.timeAxis) rfl D (C.beta N p)
    (2 * (C.S.denominator N).val) hD hc2
  exact ⟨D, hDw, hD, hpair0.trans e0, hpair1.trans e1, hpair2.trans e2⟩

/-! ### The chessboard expectation in the family's own terms -/

/-- **The pair density** of the combination: `(F ∘ θ)* · F`, the integrand of its reflected pair at shift zero. -/
def pairDensity {m : ℕ} (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (N p : ℕ)
    (U : Config G (C.side N p)) : ℂ :=
  star (comb C W c N p ((plane C N p YM.timeAxis).pullC G U)) * comb C W c N p U

/-- **The chessboard expectation of the combination**: the Wilson expectation of the pair density times its
translate by half the time period. Four copies of the smeared insertion, at the four quarters of the time circle. -/
def chess {m : ℕ} (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (N p : ℕ) : ℝ :=
  (moment (C.beta N p) (fun U => pairDensity C W c N p U * pairDensity C W c N p
    (Lattice.translate (offset YM.timeAxis
      (((plane C N p YM.timeAxis).half.val : ℕ) : Per (C.side N p))) U))).re

/-- The observable of the chessboard column `θD, D, θD, D`. -/
lemma word_column_two {a : Axis} {n : YM.Lattice.Side} (D : Brick a G n) (b : Per n) (U : Config G n) :
    word (column D 2) b U
      = D.reflect.value b U * D.value (b + (D.width : Per n)) U
        * (D.reflect.value (b + ((2 * D.width : ℕ) : Per n)) U
          * D.value (b + (D.width : Per n) + ((2 * D.width : ℕ) : Per n)) U) := by
  have e : column D 2 = [D.reflect, D, D.reflect, D] := rfl
  rw [e, read, read, read, read]
  simp only [Brick.reflect_width, word_nil, mul_one]
  have h2 : b + (D.width : Per n) + (D.width : Per n) = b + ((2 * D.width : ℕ) : Per n) := by
    push_cast; ring
  have h3 : b + (D.width : Per n) + (D.width : Per n) + (D.width : Per n)
      = b + (D.width : Per n) + ((2 * D.width : ℕ) : Per n) := by
    push_cast; ring
  rw [h3, h2]
  ring

/-- **The chessboard expectation of the quarter slab of the combination is `chess`.** -/
lemma chessOf_eq_chess {m : ℕ} (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ)
    (D : Brick YM.timeAxis G (C.side N p)) (hD : comb C W c N p = D.value 0)
    (hw : 2 * D.width = (plane C N p YM.timeAxis).half.val) :
    chessOf D (C.beta N p) (0 - (D.width : Per (C.side N p))) = chess C W c N p := by
  have hg : ∀ V : Config G (C.side N p),
      D.reflect.value (0 - (D.width : Per (C.side N p))) V
        * D.value (0 - (D.width : Per (C.side N p)) + (D.width : Per (C.side N p))) V
        = pairDensity C W c N p V := by
    intro V
    have e1 : D.reflect.value (0 - (D.width : Per (C.side N p))) V
        = star (D.value 0 ((plane C N p YM.timeAxis).pullC G V)) :=
      (flipValue_oneSided (plane C N p YM.timeAxis) rfl D V).symm
    unfold pairDensity
    rw [sub_add_cancel, e1, ← hD]
  unfold chessOf chess
  congr 2
  funext U
  rw [word_column_two]
  have t1 : D.reflect.value (0 - (D.width : Per (C.side N p)) + ((2 * D.width : ℕ) : Per (C.side N p))) U
      = D.reflect.value (0 - (D.width : Per (C.side N p)))
          (Lattice.translate (offset YM.timeAxis ((2 * D.width : ℕ) : Per (C.side N p))) U) :=
    (translation D.reflect _ _ U).symm
  have t2 : D.value (0 - (D.width : Per (C.side N p)) + (D.width : Per (C.side N p))
        + ((2 * D.width : ℕ) : Per (C.side N p))) U
      = D.value (0 - (D.width : Per (C.side N p)) + (D.width : Per (C.side N p)))
          (Lattice.translate (offset YM.timeAxis ((2 * D.width : ℕ) : Per (C.side N p))) U) :=
    (translation D _ _ U).symm
  rw [t1, t2, hg U, hg, hw]

/-! ### The quarter slab of the family -/

/-- The times of the support of a test are below half the radius less `c`, in all large volumes. -/
lemma eventually_time_le (S : Schedule) {n : ℕ} (f : YM.Test n) (c : ℝ) (i : Fin n) (a : Axis) :
    ∀ᶠ p : ℕ in atTop, ∀ x ∈ tsupport f, x i a ≤ S.radius p / 2 - c := by
  obtain ⟨R, hR⟩ := (f.hasCompactSupport.image
    (show Continuous fun x : YM.Points n => x i a from by fun_prop)).bddAbove
  filter_upwards [S.radius_diverges.eventually (eventually_ge_atTop (2 * (R + c)))] with p hp
  intro x hx
  have := hR ⟨x, hx, rfl⟩
  linarith

/-- **The family's smeared insertions as a quarter slab.** At all large volumes and, in each, all fine lattices:
a slab observable `D` of width a quarter of the time period, whose window starts at the reflection plane; the
reflected pairs at the shifts `0, 1, 2` are its pairs at the separations `0, k, 2k`; its chessboard expectation is
`chess`. -/
theorem quarterSlab (H : C.Makes) (o : YM.Extraction.Order) {m : ℕ}
    (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) :
    ∀ᶠ x in o.fuse, ∃ (D : Brick YM.timeAxis G (C.side x.1 x.2)) (b : Per (C.side x.1 x.2)) (R : ℕ),
      2 * D.width + (R + 2 * (C.S.denominator x.1).val) = (C.side x.1 x.2).val ∧
      4 * D.width = (C.side x.1 x.2).val ∧
      pairRe C x W W c = brickPair D (C.beta x.1 x.2) b 0 ∧
      pairRe C x W (fun j => shiftTest (TimeDefectRoute.half + TimeDefectRoute.half) (W j)) c
        = brickPair D (C.beta x.1 x.2) b (C.S.denominator x.1).val ∧
      pairRe C x W (fun j => shiftTest
          (TimeDefectRoute.half + TimeDefectRoute.half + (TimeDefectRoute.half + TimeDefectRoute.half)) (W j)) c
        = brickPair D (C.beta x.1 x.2) b (2 * (C.S.denominator x.1).val) ∧
      chessOf D (C.beta x.1 x.2) b = chess C W c x.1 x.2 := by
  rw [Order.fused, Order.late]
  -- the volume
  have hp1 : ∀ᶠ k in atTop, ∀ i, suitable C.S (o.per k) (W i).f :=
    eventually_all.mpr fun i => o.per.cofinal.eventually (reading C.S (W i).f)
  have hp2 : ∀ᶠ k in atTop, ∀ (i : Fin m) (l : Fin (W i).n), ∀ x ∈ tsupport (W i).f,
      x l YM.timeAxis ≤ C.S.radius (o.per k) / 2 - 1 :=
    eventually_all.mpr fun i => eventually_all.mpr fun l =>
      o.per.cofinal.eventually (eventually_time_le C.S (W i).f 1 l YM.timeAxis)
  have hp3 : ∀ᶠ k in atTop, (3 : ℝ) ≤ C.S.radius (o.per k) :=
    o.per.cofinal.eventually (C.S.radius_diverges.eventually (eventually_ge_atTop 3))
  filter_upwards [hp1, hp2, hp3] with k h1 h2 h3
  obtain ⟨q, hq⟩ := C.S.period_four (o.per k)
  have hqpos : 0 < q := by
    have := (C.S.period (o.per k)).pos
    omega
  have hrad : C.S.radius (o.per k) / 2 = (q : ℝ) := by
    unfold Schedule.radius; rw [hq]; push_cast; ring
  have hmargin : ∀ (i : Fin m) (l : Fin (W i).n), ∃ t : ℝ, 0 < t ∧ ∀ x ∈ tsupport (W i).f,
      t ≤ x l YM.timeAxis ∧ x l YM.timeAxis ≤ (q : ℝ) - t := by
    intro i l
    obtain ⟨r, hr, hgr⟩ := limits_test C (W i) (o.per k) (h1 i) (i := l)
    refine ⟨min r 1, lt_min hr one_pos, fun x hx => ⟨(min_le_left _ _).trans (hgr x hx).1, ?_⟩⟩
    have := h2 i l x hx
    rw [hrad] at this
    linarith [min_le_right r 1]
  -- the mesh
  have hm1 : ∀ᶠ j in atTop, ∀ i, C.sufficient (o.mesh j) (W i).v :=
    eventually_all.mpr fun i => eventually_all.mpr fun l =>
      o.mesh.cofinal.eventually (eventually_ge_atTop (C.ref ((W i).v l).1))
  have hside : ∀ j, (C.side (o.mesh j) (o.per k)).val = 4 * (q * (C.S.denominator (o.mesh j)).val) := by
    intro j
    show ((C.S.period (o.per k)) * C.S.denominator (o.mesh j) : ℕ+).val = _
    rw [PNat.mul_coe, hq]; ring
  have hakj : ∀ j, C.S.a (o.mesh j) * ((C.S.denominator (o.mesh j)).val : ℝ) = 1 := by
    intro j
    have hkposR : (0 : ℝ) < ((C.S.denominator (o.mesh j)).val : ℝ) := by
      exact_mod_cast (C.S.denominator (o.mesh j)).pos
    unfold Schedule.a; exact inv_mul_cancel₀ hkposR.ne'
  have hm2 : ∀ᶠ j in atTop, ∀ (i : Fin m) (l : Fin (W i).n)
      (r : Fin (W i).n → Site (C.side (o.mesh j) (o.per k))),
      weightValue C (W i) (o.mesh j) (o.per k) r ≠ 0 →
        LocalOn {x : Site (C.side (o.mesh j) (o.per k)) |
            (x YM.timeAxis - 0).val < q * (C.S.denominator (o.mesh j)).val}
          (C.seen ((W i).v l) (r l)) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun l => ?_
    obtain ⟨t, ht, hg⟩ := hmargin i l
    refine seen_window_gen C o (W i) (o.per k) l ht hg
      (fun j => q * (C.S.denominator (o.mesh j)).val) (fun j => ?_) (fun j => ?_)
    · push_cast
      have := hakj j
      nlinarith
    · rw [hside j]; omega
  filter_upwards [hm1, hm2] with j hsuf hloc
  have hkpos : 0 < (C.S.denominator (o.mesh j)).val := (C.S.denominator (o.mesh j)).pos
  have hE : (C.side (o.mesh j) (o.per k)).val = 2 * (plane C (o.mesh j) (o.per k) YM.timeAxis).half.val :=
    (plane C (o.mesh j) (o.per k) YM.timeAxis).even
  have hn := hside j
  have hw0 : 0 < q * (C.S.denominator (o.mesh j)).val := Nat.mul_pos hqpos hkpos
  have hfit : ∀ (n' : ℕ), n' ≤ 2 → ∀ (i : Fin m) (x : YM.Points (W i).n), x ∈ tsupport (W i).f →
      ∀ l, x l YM.timeAxis < C.S.radius (o.per k) - n' := by
    intro n' hn' i x hx l
    have h := h2 i l x hx
    have hn'' : (n' : ℝ) ≤ 2 := by exact_mod_cast hn'
    linarith
  have hlocal : LocalOn {x : Site (C.side (o.mesh j) (o.per k)) |
      (x YM.timeAxis - 0).val < q * (C.S.denominator (o.mesh j)).val}
      (comb C W c (o.mesh j) (o.per k)) :=
    comb_local C W c _ (fun i l r h0 => hloc i l r h0)
  have hk2 : 2 * (C.S.denominator (o.mesh j)).val ≤ (C.side (o.mesh j) (o.per k)).val := by
    rw [hn]; nlinarith
  have hwn : q * (C.S.denominator (o.mesh j)).val < (C.side (o.mesh j) (o.per k)).val := by
    rw [hn]; omega
  obtain ⟨D, hDw, hD, e0, e1, e2⟩ := slab_at C H W c hsuf h1 hfit hk2 hw0 hwn hlocal
  have hhalf : (plane C (o.mesh j) (o.per k) YM.timeAxis).half.val
      = 2 * (q * (C.S.denominator (o.mesh j)).val) := by omega
  have h2k : 2 * (C.S.denominator (o.mesh j)).val ≤ 2 * (q * (C.S.denominator (o.mesh j)).val) := by
    nlinarith
  refine ⟨D, 0 - (D.width : Per (C.side (o.mesh j) (o.per k))),
    2 * (q * (C.S.denominator (o.mesh j)).val) - 2 * (C.S.denominator (o.mesh j)).val, ?_, ?_, e0, e1, e2, ?_⟩
  · show 2 * D.width + (2 * (q * (C.S.denominator (o.mesh j)).val) - 2 * (C.S.denominator (o.mesh j)).val
        + 2 * (C.S.denominator (o.mesh j)).val) = (C.side (o.mesh j) (o.per k)).val
    rw [hDw, hn]; omega
  · show 4 * D.width = (C.side (o.mesh j) (o.per k)).val
    rw [hDw, hn]
  · exact chessOf_eq_chess C W c D hD (by rw [hDw, hhalf])

end YangMills.ChessRoute

namespace YangMills

open ChessRoute ChessThermal BrickPairs TransferTrace TimeDefectRoute
open MeasureTheory Filter
open scoped Topology

/-- **The time defect of the Wilson partition functions at the torus's own time period**:
`2 log Z(n) − log Z(2n)` on the lattice `x` of the family, `n` its side. -/
noncomputable def periodDefect {G : YM.Gauge} (C : YM.Family G) (x : ℕ × ℕ) : ℝ :=
  SliceDoubling.defect (G := G) (n := C.side x.1 x.2) YM.timeAxis (C.beta x.1 x.2) (C.side x.1 x.2).val

/-- **What is left of T7c (open).** At all large lattices of the family, the chessboard expectation of the
combination times `D e^D`, `D` the time defect at the torus's own period, is below any `ε`. -/
def FamilyChessDefect : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (ε : ℝ), 0 < ε →
        ∀ᶠ x in o.fuse, chess C W c x.1 x.2 * (periodDefect C x * Real.exp (periodDefect C x)) < ε

/-- **T7c on quadrature pairs from the chessboard expectation and the time defect.** -/
theorem quadThermal_of_chessDefect (h : FamilyChessDefect) : QuadThermal := by
  intro g hg C hm o S F m W c ε hε
  filter_upwards [h g hg C hm o S F m W c (ε ^ 2) (by positivity), quarterSlab C hm o W c] with x hx hq
  obtain ⟨D, b, R, hper, h4, h0, h1, h2, hch⟩ := hq
  have hth := (brickChess D (beta_nonneg hm x.1 x.2) b hper h4).thermal_le (beta_nonneg hm x.1 x.2) hε
    (by rw [hch]; exact hx)
  exact ⟨(brickChess D (beta_nonneg hm x.1 x.2) b hper h4).toQuadPairs.recast h0 h1 h2, hth⟩

/-- **T7c from the chessboard expectation and the time defect.** -/
theorem thermalVanishes_of_chessDefect (h : FamilyChessDefect) : ThermalVanishes :=
  thermalVanishes_of_quadThermal (quadThermal_of_chessDefect h)

/-- **The bridge T7 from the chessboard expectation and the time defect.** -/
theorem sliceTransferBridge_of_chessDefect (h : FamilyChessDefect) : SliceTransferBridge :=
  sliceTransferBridge_of_thermalVanishes (thermalVanishes_of_chessDefect h)

/-- **The terminal from the time-defect inputs and the chessboard form of T7c.** -/
theorem jointExistenceWithGap_of_timeDefect_chess (hA : FamilyTimeDefect) (hC : FamilyChessDefect) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_timeDefect_thermal hA (thermalVanishes_of_chessDefect hC)

/-- **The chessboard expectation is bounded along the family.** Stated here as an input of the reduction; proved
in `YMGap/ChessBound.lean` (`YangMills.familyChessBound`). -/
def FamilyChessBound : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ),
        ∃ B : ℝ, ∀ᶠ x in o.fuse, chess C W c x.1 x.2 ≤ B

/-- **The time defect at the torus's own period tends to zero along the family (open).** A statement about the
Wilson partition functions alone. -/
def FamilyPeriodDefect : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ x in o.fuse, periodDefect C x < ε

/-- **A bounded chessboard expectation and a vanishing time defect give what is left of T7c.** -/
theorem familyChessDefect_of_bound (hB : FamilyChessBound) (hD : FamilyPeriodDefect) : FamilyChessDefect := by
  intro g hg C hm o S F m W c ε hε
  obtain ⟨B, hBev⟩ := hB g hg C hm o S F m W c
  have hB' : (0 : ℝ) < max B 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hδ : 0 < min 1 (ε / (2 * max B 1 * Real.exp 1)) :=
    lt_min one_pos (div_pos hε (by positivity))
  filter_upwards [hBev, hD g hg C hm o S F _ hδ] with x hb hd
  have hd0 : 0 ≤ periodDefect C x :=
    SliceDoubling.defect_nonneg YM.timeAxis _ (beta_nonneg hm x.1 x.2) (C.side x.1 x.2).pos
  have hd1 : periodDefect C x < 1 := lt_of_lt_of_le hd (min_le_left _ _)
  have hd2 : periodDefect C x < ε / (2 * max B 1 * Real.exp 1) := lt_of_lt_of_le hd (min_le_right _ _)
  have hexp : Real.exp (periodDefect C x) ≤ Real.exp 1 := Real.exp_le_exp.mpr hd1.le
  have hX0 : 0 ≤ periodDefect C x * Real.exp (periodDefect C x) := mul_nonneg hd0 (Real.exp_pos _).le
  have hX : periodDefect C x * Real.exp (periodDefect C x) ≤ periodDefect C x * Real.exp 1 :=
    mul_le_mul_of_nonneg_left hexp hd0
  have hcb : chess C W c x.1 x.2 ≤ max B 1 := hb.trans (le_max_left _ _)
  have h1 : chess C W c x.1 x.2 * (periodDefect C x * Real.exp (periodDefect C x))
      ≤ max B 1 * (periodDefect C x * Real.exp 1) :=
    (mul_le_mul_of_nonneg_right hcb hX0).trans (mul_le_mul_of_nonneg_left hX hB'.le)
  have h2 : max B 1 * (periodDefect C x * Real.exp 1) < ε := by
    have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have h3 : periodDefect C x * (2 * max B 1 * Real.exp 1) < ε := by
      rwa [lt_div_iff₀ (by positivity)] at hd2
    nlinarith
  exact lt_of_le_of_lt h1 h2

/-- **The terminal from the time-defect inputs, a bounded chessboard expectation and a vanishing time defect at the
torus's own period.** -/
theorem jointExistenceWithGap_of_timeDefect_chessBound (hA : FamilyTimeDefect) (hB : FamilyChessBound)
    (hD : FamilyPeriodDefect) : JointExistenceWithGap :=
  jointExistenceWithGap_of_timeDefect_chess hA (familyChessDefect_of_bound hB hD)

end YangMills
