import YMGap.SectorChess
import YMGap.ChessBound

/-!
# The quarter slab, invariant under the antipodal twists, and the door from the sectors' time defects (2026-11-19)

## Where this comes from

Tom, 2026-11-19: "Excited part". `SectorChess` bounds the excited part in every sector for a slab that is a quarter
of the torus, by the sector's four-fold trace (at most the chessboard expectation, bounded along the family by their
`familyChessBound`) times the sector's time defect. This file supplies the quarter slab of the family invariant
under the centre twists (their `ChessRoute.quarterSlab` with the antipodal sheets kept out of every stencil, as
`SlabTwist.slabPairs_twist` did for `slabPairs`) and assembles the door: the gap by sectors from the sectors' time
defects alone.

## What is here

* `seen_box_gen`: their `ChessRoute.seen_window_gen` with the sheets at the antipodal coordinate `half` of every
  spatial direction kept out of each stencil.
* `crop_fill`, **`symbol_eq_extend`**: a brick whose value at `b` is a field function `k` has the symbol
  `extend k` (every window is the crop of its own fill); **`pulse_twist_of_value`**: so its kernel is invariant
  under the twist of a sheet `k` does not read (no need to write the brick out).
* **`quarterSlab_twist`**: their `quarterSlab`, with the invariance of the slab's kernel under the centre twist of
  every central element on the antipodal sheet of every spatial direction.
* `SectorDefectGap q z i j l C o` (open): positive sector partition functions at the own period `n` and at `2n`, and
  every sector's time defect at `n` at most `e^{−ΔP}`, for every sheet position. **`brickSectorGap_of_sectorDefect`**:
  it gives the gap by sectors on their kernel (the ratio by `SectorRatio.brickSumRep_ratio`, the excited part by
  `SectorChess.brickSumRep_excited` with `familyChessBound`). Door **`jointExistenceWithGap_of_sectorDefect`**
  (`FamilySectorDefectGap`): **the terminal from the sectors' time defects alone**, a statement about partition
  functions.

## What it means

With `z = 1` the sectors are the whole torus and the input is line A's time defect at the own period
(`FamilyPeriodDefect` with a rate). With the twist kept at `SO(3) × ℤ/2` (`z = diag(1₃, −1₄)`, the three spatial
directions), it asks the time defect of every electric-flux sector, each with its own vacuum; the degenerate `ℤ/2`
vacua, which keep the plain defect above `½ log 8`, sit in different sectors.

## Not here

The sectors' time defects themselves (at `SO(3) × ℤ/2`: `SO(3) ⊕ 1₄`'s plus the `ℤ/2` sector's).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.QuarterTwist

open MeasureTheory Filter Function
open YM YM.Lattice YM.Wilson YM.Cells YM.Slice YM.Slice.Time YM.TimeKernel
open YangMills.BrickPairs YangMills.TimeDefectRoute YangMills.TransferTrace YangMills.FluxSectors
open YangMills.SlabTwist
open scoped Topology Matrix.Norms.Frobenius

/-! ## The symbol of a brick from its value -/

section slab

variable {G : YM.Gauge} {n : YM.Lattice.Side} {a : Axis} {m : ℕ}

/-- The crop of the fill of a window is the window. -/
lemma crop_fill (b : Per n) (hm : m + 1 < n.val) (S : Sequence m G a n) : crop a b m (fill a b S) = S := by
  refine Prod.ext ?_ ?_
  · funext i
    have hi : ((b + (i.val : Per n)) - b).val = i.val := by
      rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega)]
    show (if h : (b + (i.val : Per n) - b).val < m + 2 then S.1 ⟨_, h⟩ else 1) = S.1 i
    rw [dif_pos (by rw [hi]; exact i.isLt)]
    exact congrArg S.1 (Fin.ext hi)
  · funext i
    have hi : ((b + (i.val : Per n)) - b).val = i.val := by
      rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega)]
    show (if h : (b + (i.val : Per n) - b).val < m + 1 then S.2 ⟨_, h⟩ else 1) = S.2 i
    rw [dif_pos (by rw [hi]; exact i.isLt)]
    exact congrArg S.2 (Fin.ext hi)

/-- **A brick whose value at `b` is `k` has the symbol `extend k`.** -/
lemma symbol_eq_extend (D : Brick a G n) (k : Config G n → ℂ) (b : Per n) (hD : k = D.value b)
    (hm : D.joints + 1 < n.val) (S : Sequence D.joints G a n) : D.symbol S = Time.extend k a b D.joints S := by
  unfold Time.extend
  simp only [Function.comp]
  rw [hD]
  unfold Brick.value
  rw [show leaves a (chain a (fill a b S)) = fill a b S from (slice a).right_inv _, crop_fill b hm S]

/-- **The kernel of a brick whose value is a field function `k` is invariant under the twist of a sheet `k` does
not read.** -/
theorem pulse_twist_of_value (D : Brick a G n) (k : Config G n → ℂ) (X : Set (Site n)) (H : LocalOn X k)
    (b : Per n) (hD : k = D.value b) (hm : D.joints + 1 < n.val) {w : G.El} (hw : ∀ h, w * h = h * w)
    (i : Flat a) (s : Per n) (hX : ∀ x ∈ X, x i.val ≠ s) (β : ℝ) (x y : Leaf G a n) :
    D.pulse β (sheetField a w i s * x) (sheetField a w i s * y) = D.pulse β x y :=
  testB_twist hw i s β D.symbol (fun S => by
    rw [symbol_eq_extend D k b hD hm, symbol_eq_extend D k b hD hm]
    exact extend_twist k X i s hX H b w S) x y

end slab

/-! ## The quarter slab of the family -/

section family

open YM.Extraction YM.Extraction.Banks YangMills.SlabPairs YangMills.ChessRoute YangMills.ChessThermal

variable {G : YM.Gauge} (C : YM.Family G) {N p : ℕ}

/-- **An insertion stays inside a window and away from the antipodal sheets** at all fine lattices (their
`ChessRoute.seen_window_gen` with the spatial directions added). -/
lemma seen_box_gen {a : Axis} (f : YM.Extraction.Order) (Q : YM.Table.PastTest C.book a) (p : ℕ)
    (i : Fin Q.n) {t T : ℝ} (ht : 0 < t)
    (hg : ∀ x ∈ tsupport Q.f, t ≤ x i a ∧ x i a ≤ T - t)
    (hsp : ∀ x ∈ tsupport Q.f, ∀ b : Axis, |x i b| ≤ C.S.radius p - t)
    (w : ℕ → ℕ) (hw : ∀ j, T ≤ C.S.a (f.mesh j) * (w j : ℝ))
    (hwn : ∀ j, w j ≤ (C.side (f.mesh j) p).val) :
    ∀ᶠ j in atTop, ∀ r, weightValue C Q (f.mesh j) p r ≠ 0 →
      LocalOn {x : Site (C.side (f.mesh j) p) | (x a - 0).val < w j ∧
          ∀ b : Axis, b ≠ a → x b ≠ (((plane C (f.mesh j) p a).half.val : ℕ) : Per (C.side (f.mesh j) p))}
        (C.seen (Q.v i) (r i)) := by
  have hh (u : Cover) : ∀ᶠ j : ℕ in atTop, ∀ b : Axis, C.S.a (f.mesh j) * |(u b : ℝ)| < t := by
    refine eventually_all.mpr fun b => ?_
    have he : Tendsto (fun j => C.S.a (f.mesh j) * |(u b : ℝ)|) atTop (𝓝 0) := by
      simpa only [zero_mul, Function.comp_apply] using
        ((C.S.shrinks.comp f.mesh.cofinal).mul_const |(u b : ℝ)|)
    exact he.eventually (gt_mem_nhds ht)
  filter_upwards [eventually_all_finset (C.localSection (Q.v i).1).stencil |>.mpr (fun u _ => hh u)]
    with j hi x hq
  have he := hg (Order.cells C (f.mesh j) p x) (subset_closure hq)
  have hsx := hsp (Order.cells C (f.mesh j) p x) (subset_closure hq)
  have hpos := C.S.a_pos (f.mesh j)
  have hev := (plane C (f.mesh j) p a).even
  have hb : C.S.radius p = C.S.a (f.mesh j) * ((plane C (f.mesh j) p a).half.val : ℝ) := by
    have hl := C.S.span_side (f.mesh j) p
    rw [show (C.S.side (f.mesh j) p).val = 2 * (plane C (f.mesh j) p a).half.val from hev] at hl
    unfold Schedule.radius; rw [← hl]; push_cast; ring
  intro U V h
  apply C.localO (f.mesh j) p (Q.v i).1 _ (x i) U V (agrees_mono h ?_)
  intro q hq
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
  have ht' : ∀ b : Axis, C.S.a (f.mesh j) * |(u b : ℝ)| < t := hi u hu
  refine ⟨?_, ?_⟩
  · -- the time window, as in `seen_window_gen`
    have hz : (((lift (x i) a + u a : ℤ)) : ℝ) = ((lift (x i) a : ℤ) : ℝ) + u a := Int.cast_add ..
    change t ≤ C.S.a (f.mesh j) * ((lift (x i) a : ℤ) : ℝ) ∧
      C.S.a (f.mesh j) * ((lift (x i) a : ℤ) : ℝ) ≤ T - t at he
    have ht'' := ht' a
    rw [← abs_of_pos hpos, ← abs_mul, abs_lt] at ht''
    have e' : C.S.a (f.mesh j) * (((lift (x i) a + u a : ℤ)) : ℝ)
        = C.S.a (f.mesh j) * ((lift (x i) a : ℤ) : ℝ) + C.S.a (f.mesh j) * (u a : ℝ) := by rw [hz]; ring
    have hw1 : (0 : ℝ) < ((lift (x i) a + u a : ℤ) : ℝ) := by
      have h0 : 0 < C.S.a (f.mesh j) * (((lift (x i) a + u a : ℤ)) : ℝ) := by rw [e']; linarith [he.1, ht''.1]
      exact (mul_pos_iff_of_pos_left hpos).mp h0
    have hw2 : ((lift (x i) a + u a : ℤ) : ℝ) < (w j : ℝ) := by
      by_contra hcon
      have h3 := mul_le_mul_of_nonneg_left (not_lt.mp hcon) hpos.le
      linarith [he.2, ht''.2, hw j]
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
  · -- the antipodal sheets, as in `SlabTwist.seen_box`
    intro b _
    have hz : (((lift (x i) b + u b : ℤ)) : ℝ) = ((lift (x i) b : ℤ) : ℝ) + u b := Int.cast_add ..
    have hsxb := hsx b
    change |C.S.a (f.mesh j) * ((lift (x i) b : ℤ) : ℝ)| ≤ C.S.radius p - t at hsxb
    have ht'' := ht' b
    rw [hb] at hsxb
    have hbd : |((lift (x i) b + u b : ℤ) : ℝ)| < ((plane C (f.mesh j) p a).half.val : ℝ) := by
      have h1 : |C.S.a (f.mesh j) * (((lift (x i) b + u b : ℤ)) : ℝ)|
          < C.S.a (f.mesh j) * ((plane C (f.mesh j) p a).half.val : ℝ) := by
        rw [hz, mul_add]
        calc |C.S.a (f.mesh j) * ((lift (x i) b : ℤ) : ℝ) + C.S.a (f.mesh j) * (u b : ℝ)|
            ≤ |C.S.a (f.mesh j) * ((lift (x i) b : ℤ) : ℝ)| + |C.S.a (f.mesh j) * (u b : ℝ)| := abs_add_le _ _
          _ < C.S.a (f.mesh j) * ((plane C (f.mesh j) p a).half.val : ℝ) := by
            rw [abs_mul (C.S.a (f.mesh j)) (u b : ℝ), abs_of_pos hpos]
            linarith
      rw [abs_mul, abs_of_pos hpos] at h1
      exact lt_of_mul_lt_mul_left h1 hpos.le
    have hbdZ : |lift (x i) b + u b| < ((plane C (f.mesh j) p a).half.val : ℤ) := by exact_mod_cast hbd
    show (wrap (C.side (f.mesh j) p) u + x i) b ≠ (((plane C (f.mesh j) p a).half.val : ℕ) : Per _)
    have hy : (wrap (C.side (f.mesh j) p) u + x i) b = ((lift (x i) b + u b : ℤ) : Per (C.side (f.mesh j) p)) := by
      change (u b : Per (C.side (f.mesh j) p)) + x i b = ((lift (x i) b + u b : ℤ) : Per _)
      simp only [Int.cast_add, lift, ZMod.coe_valMinAbs]; abel
    rw [hy, ← Int.cast_natCast]
    intro hc
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hc
    rw [hev] at hd
    push_cast at hd
    have h0 := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> [skip; skip] <;>
      (rw [abs_lt] at hbdZ; omega))
    rw [abs_lt] at hbdZ
    omega

/-- **The family's quarter slab, invariant under the antipodal centre twists.** Their `ChessRoute.quarterSlab`, with
the invariance of the slab's kernel under the centre twist of every central element on the antipodal sheet of every
spatial direction. -/
theorem quarterSlab_twist (H : C.Makes) (o : YM.Extraction.Order) {m : ℕ}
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
      chessOf D (C.beta x.1 x.2) b = chess C W c x.1 x.2 ∧
      ∃ s : Per (C.side x.1 x.2), ∀ (w : G.El), (∀ h, w * h = h * w) → ∀ (i : Flat YM.timeAxis) (β : ℝ)
        (X Y : Leaf G YM.timeAxis (C.side x.1 x.2)),
        D.pulse β (sheetField YM.timeAxis w i s * X) (sheetField YM.timeAxis w i s * Y) = D.pulse β X Y := by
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
  -- the margins, in time and in space
  have hmargin : ∀ (i : Fin m) (l : Fin (W i).n), ∃ t : ℝ, 0 < t ∧ (∀ x ∈ tsupport (W i).f,
      t ≤ x l YM.timeAxis ∧ x l YM.timeAxis ≤ (q : ℝ) - t) ∧
      ∀ x ∈ tsupport (W i).f, ∀ b : Axis, |x l b| ≤ C.S.radius (o.per k) - t := by
    intro i l
    obtain ⟨r, hr, hgr⟩ := limits_test C (W i) (o.per k) (h1 i) (i := l)
    have hsp : ∀ b : Axis, ∃ t : ℝ, 0 < t ∧ ∀ x ∈ tsupport (W i).f, |x l b| ≤ C.S.radius (o.per k) - t :=
      fun b => spatial_margin C (W i) (o.per k) (h1 i) l b
    choose ts hts hgs using hsp
    obtain ⟨t₀, ht₀, ht₀le⟩ : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ b, t₀ ≤ ts b :=
      ⟨Finset.univ.inf' Finset.univ_nonempty ts, (Finset.lt_inf'_iff _).mpr fun b _ => hts b,
        fun b => Finset.inf'_le _ (Finset.mem_univ b)⟩
    refine ⟨min (min r 1) t₀, lt_min (lt_min hr one_pos) ht₀, fun x hx => ⟨?_, ?_⟩, fun x hx b => ?_⟩
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (hgr x hx).1)
    · have := h2 i l x hx
      rw [hrad] at this
      have : min (min r 1) t₀ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    · have := hgs b x hx
      have : min (min r 1) t₀ ≤ ts b := (min_le_right _ _).trans (ht₀le b)
      linarith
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
            (x YM.timeAxis - 0).val < q * (C.S.denominator (o.mesh j)).val ∧
            ∀ b : Axis, b ≠ YM.timeAxis →
              x b ≠ (((plane C (o.mesh j) (o.per k) YM.timeAxis).half.val : ℕ) : Per (C.side (o.mesh j) (o.per k)))}
          (C.seen ((W i).v l) (r l)) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun l => ?_
    obtain ⟨t, ht, hg, hsp⟩ := hmargin i l
    refine seen_box_gen C o (W i) (o.per k) l ht hg hsp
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
  set X : Set (Site (C.side (o.mesh j) (o.per k))) := {x |
      (x YM.timeAxis - 0).val < q * (C.S.denominator (o.mesh j)).val ∧
      ∀ b : Axis, b ≠ YM.timeAxis →
        x b ≠ (((plane C (o.mesh j) (o.per k) YM.timeAxis).half.val : ℕ) : Per (C.side (o.mesh j) (o.per k)))}
    with hXdef
  have hlocX : LocalOn X (comb C W c (o.mesh j) (o.per k)) :=
    comb_local C W c _ (fun i l r h0 => hloc i l r h0)
  have hlocal : LocalOn {x : Site (C.side (o.mesh j) (o.per k)) |
      (x YM.timeAxis - 0).val < q * (C.S.denominator (o.mesh j)).val}
      (comb C W c (o.mesh j) (o.per k)) := by
    intro U V hUV
    exact hlocX U V (agrees_mono hUV fun x hx => hx.1)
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
    2 * (q * (C.S.denominator (o.mesh j)).val) - 2 * (C.S.denominator (o.mesh j)).val, ?_, ?_, e0, e1, e2, ?_,
    (((plane C (o.mesh j) (o.per k) YM.timeAxis).half.val : ℕ) : Per (C.side (o.mesh j) (o.per k))), ?_⟩
  · show 2 * D.width + (2 * (q * (C.S.denominator (o.mesh j)).val) - 2 * (C.S.denominator (o.mesh j)).val
        + 2 * (C.S.denominator (o.mesh j)).val) = (C.side (o.mesh j) (o.per k)).val
    rw [hDw, hn]; omega
  · show 4 * D.width = (C.side (o.mesh j) (o.per k)).val
    rw [hDw, hn]
  · exact chessOf_eq_chess C W c D hD (by rw [hDw, hhalf])
  · intro w hw i β X' Y'
    have hjm : D.joints + 1 < (C.side (o.mesh j) (o.per k)).val := by
      show D.width < _
      rw [hDw]; exact hwn
    exact pulse_twist_of_value D _ X hlocX 0 hD hjm hw i _ (fun x hx => hx.2 i.val i.property) β X' Y'

end family

/-! ## The door from the sectors' time defects -/

open YangMills.SectorSum YangMills.SectorBrick YangMills.SectorRatio YangMills.SectorChess YangMills.JointFlux
open YangMills.FluxCost YangMills.ChessRoute YangMills.ChessThermal

/-- **The sectors' time defects along a family (open).** For a central `z` with `z^q = 1` and three spatial
directions: a rate `Δ > 0` such that at all large lattices, for every sheet position, every joint sector of their
kernel has positive partition functions at the torus's own period `n` and at `2n`, and time defect at `n` at most
`e^{−ΔP}`, `P` the physical period. A statement about partition functions only. -/
def SectorDefectGap {g : GaugeGroup} (q : ℕ) [NeZero q] (z : g.core.El) (hzq : z ^ q = 1)
    (i j l : Flat YM.timeAxis) (C : YM.Family g.core) (o : YM.Extraction.Order) : Prop :=
  ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse, ∀ (s : Per (C.side x.1 x.2)) (e : ZMod q × ZMod q × ZMod q),
    0 < brickSectorZ (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) hzq i j l s e (C.side x.1 x.2).val ∧
    0 < brickSectorZ (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) hzq i j l s e (2 * (C.side x.1 x.2).val) ∧
    brickSectorDefect (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) hzq i j l s e (C.side x.1 x.2).val
      ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ)))

/-- **The sectors' time defects give the gap by sectors on their kernel**: the ratio by `brickSumRep_ratio`, the
excited part by `brickSumRep_excited` with their `familyChessBound`, the slab by `quarterSlab_twist`. -/
theorem brickSectorGap_of_sectorDefect {g : GaugeGroup} (hg : g.IsSimple) (C : YM.Family g.core) (hm : C.Makes)
    (o : YM.Extraction.Order) (S : YM.Table C.book) (F : YM.Spec.Final C o S) (q : ℕ) [NeZero q] (z : g.core.El)
    (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i j l : Flat YM.timeAxis)
    (h : SectorDefectGap q z hzq i j l C o) : BrickSectorGap C o := by
  obtain ⟨Δ, hΔ, hdef⟩ := h
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt (2 * Real.log 4 / Δ)
  refine ⟨Δ / 2, by positivity, fun m W c ε hε => ?_⟩
  obtain ⟨B, hB⟩ := familyChessBound g hg C hm o S F m W c
  set Nc := Fintype.card (ZMod q × ZMod q × ZMod q) with hNc
  have hNpos : (0 : ℝ) < Nc := by exact_mod_cast SectorChess.card_pos (q := q)
  set B' := max B 1 with hB'
  have hB'pos : 0 < B' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set c₀ := min ((ε / Nc) ^ 2 / (2 * B' * Real.exp 1)) 1 with hc₀
  have hc₀pos : 0 < c₀ := lt_min (by positivity) one_pos
  obtain ⟨P₁, hP₁⟩ := exists_nat_gt (-Real.log c₀ / Δ)
  filter_upwards [hdef, hB, quarterSlab_twist C hm o W c, eventually_period_ge C o (max P₀ P₁)]
    with x hd hBx hqs hp
  obtain ⟨D, b, R, hw, h4, h0, h1, h2, hch, s, hinv⟩ := hqs
  have hβ := beta_nonneg hm x.1 x.2
  have hD : ∀ i' : Flat YM.timeAxis, Invariant (centreTwists YM.timeAxis hzq i' s) (D.pulse (C.beta x.1 x.2)) :=
    fun i' => invariant_of_sheets hz hzq _ i' s fun w hw' X Y => hinv w hw' i' _ X Y
  have hn : 0 < (C.side x.1 x.2).val := PNat.pos _
  have hPge : ((max P₀ P₁ : ℕ) : ℝ) ≤ (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) := by exact_mod_cast hp
  have hP0le : (P₀ : ℝ) ≤ (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) :=
    le_trans (by exact_mod_cast le_max_left P₀ P₁) hPge
  have hP1le : (P₁ : ℝ) ≤ (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) :=
    le_trans (by exact_mod_cast le_max_right P₀ P₁) hPge
  set δ := Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ))) with hδdef
  refine ⟨D, b, R, hw, h0, h1, h2, q, inferInstance, z, hz, hzq, i, j, l, s, s, s, hD i, hD j, hD l, hβ, ?_, ?_⟩
  · -- the ratio, from the sectors' time defects
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hPP : 2 * Real.log 4 ≤ Δ * ((C.S.period x.2 : ℕ+) : ℕ) := by
      have h2' := (div_lt_iff₀ hΔ).mp hP₀
      have h3 := mul_le_mul_of_nonneg_left hP0le hΔ.le
      linarith
    have hε0 : 0 < 4 * δ := by positivity
    have hε1 : 4 * δ < 1 := by
      rw [hδdef, ← Real.exp_log (show (0 : ℝ) < 4 by norm_num), ← Real.exp_add, Real.exp_lt_one_iff]
      linarith
    have hr := brickSumRep_ratio D hβ b (C.S.denominator x.1).pos hw hz hzq i j l s (hD i) (hD j) (hD l) hn hε0 hε1
      (fun e => ⟨(hd s e).1, (hd s e).2.1⟩) (fun e => by linarith [(hd s e).2.2])
    refine hr.mono fun j' hj' => ?_
    intro e i' hi'
    refine (hj' e i' hi').trans (Real.exp_le_exp.mpr ?_)
    have hper : C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) = (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) :=
      C.S.span_side x.1 x.2
    have hnpos : (0 : ℝ) < (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) := by exact_mod_cast hn
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, div_le_iff₀ hnpos]
    have e' : -((Δ / 2) * C.S.a x.1) * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ)
        = -(Δ / 2) * (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) := by
      rw [← hper]; ring
    rw [e']
    linarith
  · -- the excited part, from the chessboard bound and the sectors' time defects
    have hδpos : 0 < δ := Real.exp_pos _
    have hδc : δ < c₀ := by
      rw [hδdef, ← Real.exp_log hc₀pos, Real.exp_lt_exp]
      have h2' := (div_lt_iff₀ hΔ).mp hP₁
      have h3 := mul_le_mul_of_nonneg_left hP1le hΔ.le
      linarith
    have hδ1 : δ ≤ 1 := le_trans hδc.le (min_le_right _ _)
    have hlt : B' * (δ * Real.exp δ) < (ε / Nc) ^ 2 := by
      have he : Real.exp δ ≤ Real.exp 1 := Real.exp_le_exp.mpr hδ1
      have hc' : c₀ ≤ (ε / Nc) ^ 2 / (2 * B' * Real.exp 1) := min_le_left _ _
      have hE := Real.exp_pos 1
      have hq2 : 0 < (ε / Nc) ^ 2 := by positivity
      calc B' * (δ * Real.exp δ) ≤ B' * (c₀ * Real.exp 1) := by gcongr
        _ ≤ B' * ((ε / Nc) ^ 2 / (2 * B' * Real.exp 1) * Real.exp 1) := by gcongr
        _ = (ε / Nc) ^ 2 / 2 := by field_simp
        _ < (ε / Nc) ^ 2 := by linarith
    exact brickSumRep_excited D hβ b (C.S.denominator x.1).pos hw h4 hz hzq i j l s (hD i) (hD j) (hD l)
      (fun e => ⟨(hd s e).1, (hd s e).2.1⟩) hε (hch.trans_le (hBx.trans (le_max_left _ _))) hδpos.le
      (fun e => (hd s e).2.2) hlt

/-- **The sectors' time defects at every simple group (open)**: for each, a central element of finite order and
three spatial directions whose sector time defects decay along the families their construction returns. -/
def FamilySectorDefectGap : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∃ (q : ℕ) (_ : NeZero q) (z : g.core.El) (_ : ∀ h, z * h = h * z)
    (hzq : z ^ q = 1) (i j l : Flat YM.timeAxis), ∀ C : YM.Family g.core, C.Makes →
      C.path.levels.clock.kernel.penalty = 1 → ∀ (o : YM.Extraction.Order) (S : YM.Table C.book),
        YM.Spec.Final C o S → SectorDefectGap q z hzq i j l C o

/-- **The terminal from the sectors' time defects.** -/
theorem jointExistenceWithGap_of_sectorDefect (h : FamilySectorDefectGap) : JointExistenceWithGap :=
  jointExistenceWithGap_of_brickSectorGap fun g hg C hm hp o S F => by
    obtain ⟨q, hq, z, hz, hzq, i, j, l, hC⟩ := h g hg
    exact brickSectorGap_of_sectorDefect hg C hm o S F q z hz hzq i j l (hC C hm hp o S F)

end YangMills.QuarterTwist
