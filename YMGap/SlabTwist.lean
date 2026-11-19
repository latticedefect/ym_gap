import YMGap.SectorBrick
import YMGap.SlabPairs

/-!
# Their slab observables are invariant under the antipodal centre twists (2026-11-19)

## Where this comes from

Tom, 2026-11-19: "Yes, prove it" (that the slab observable of `SlabPairs.slabPairs` is invariant under the centre
twists of sheets its smearing does not reach; the open construction left by `SectorBrick`).

## The argument

* Their slab kernel `testB β B` integrates `B · weights` over the interior leaves and threads of a window from `x`
  to `y`. Twisting `x`, `y` and changing variables on the interior leaves (their Haar measure is left invariant)
  leaves it unchanged when the weights are (their `weight_sheet`) and the symbol `B` is (`testB_twist`).
* Their `Time.selects` makes the symbol `extend k = k ∘ chain ∘ fill`. The field `chain (fill (twisted window))`
  differs from `chain (fill window)` only on the links of the sheet, so `extend k` is invariant when `k` does not
  read the sheet (`extend_twist`). `brickOf`: the brick of `selects`, written out, so its symbol is known.
* Their tests lie in the box `Inside` (every coordinate strictly inside the radius) and are compactly supported, so
  every spatial coordinate has a margin (`spatial_margin`); at fine meshes each insertion's stencil stays away from
  the sheets at the antipodal coordinate `half` in every spatial direction (`seen_box`, their `seen_window` with
  the spatial directions added). So the combination of the smeared words does not read those sheets.
* **`slabPairs_twist`**: their `slabPairs`, with its brick written out: at all large lattices the reflected pairs
  are those of a slab observable `D`, and `D.pulse` is invariant under the centre twist of every central element on
  the antipodal sheet of every spatial direction.

## The door

`TwistSpectraGap q z i j l C o`: for a central `z` with `z^q = 1` and three spatial directions (the three distinct
ones; with one direction repeated the sectors are those of fewer directions, and at `SO(3) × ℤ/2` the degenerate vacua
of the others stay in them), a rate `Δ > 0` such that at all large lattices, for every such slab observable, the
transfer form by sectors (`brickSumRep`) has every sector's ratio at most `e^{−Δa}` and its excited part below any
`ε`. **`brickSectorGap_of_twistSpectra`**, door **`jointExistenceWithGap_of_twistSpectra`**
(`FamilyTwistSpectraGap`: at each simple group, some central `z` and three directions). With `z = 1` the sectors
are trivial and the input is line A's.

## On the route (2026-11-19)

`testB_twist`, `extend_twist`, `spatial_margin` are used by `QuarterTwist`. The door here (`FamilyTwistSpectraGap`)
is valid but not the route: it asks the excited part for every invariant slab observable, while the chessboard bound
reaches only a slab that is a quarter of the torus; the route uses `QuarterTwist.quarterSlab_twist`, not
`slabPairs_twist`. The route is `QuarterTwist.jointExistenceWithGap_of_sectorDefect`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.SlabTwist

open MeasureTheory Filter Function
open YM YM.Lattice YM.Wilson YM.Cells YM.Slice YM.Slice.Time YM.TimeKernel
open YangMills.BrickPairs YangMills.TimeDefectRoute YangMills.TransferTrace YangMills.FluxSectors
open scoped Topology Matrix.Norms.Frobenius

/-! ## The slab kernel of a twisted window -/

section slab

variable {G : YM.Gauge} {n : YM.Lattice.Side} {a : Axis} {m : ℕ}

/-- The twist on a sheet applied to every leaf of a window. -/
def twistSeq (w : G.El) (i : Flat a) (s : Per n) (S : Sequence m G a n) : Sequence m G a n :=
  (fun k => sheetField a w i s * S.1 k, S.2)

lemma seed_twist (w : G.El) (i : Flat a) (s : Per n) (x y : Leaf G a n) (v : LinksIn m G a n) :
    seed (sheetField a w i s * x) (sheetField a w i s * y) (((fun _ => sheetField a w i s), 1) * v)
      = twistSeq w i s (seed x y v) := by
  refine Prod.ext ?_ ?_
  · funext k
    show packet ((fun _ => sheetField a w i s) * v.1) (sheetField a w i s * x) (sheetField a w i s * y) k
      = sheetField a w i s * packet v.1 x y k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [packet, Fin.snoc_last]
    · refine Fin.cases ?_ (fun l => ?_) j
      · simp only [packet, Fin.snoc_castSucc, Fin.cons_zero]
      · simp only [packet, Fin.snoc_castSucc, Fin.cons_succ, Pi.mul_apply]
  · show 1 * v.2 = v.2
    exact one_mul _

lemma weightFrame_twist {w : G.El} (hw : ∀ h, w * h = h * w) (i : Flat a) (s : Per n) (β : ℝ)
    (S : Sequence m G a n) : weightFrame β (twistSeq w i s S) = weightFrame β S := by
  unfold weightFrame twistSeq
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [weight_sheet hw i s]

/-- **The slab kernel of a twisted window.** If the symbol is invariant under the twist of every leaf on a sheet,
the kernel is invariant under the twist: `testB(κx, κy) = testB(x, y)`. -/
theorem testB_twist {w : G.El} (hw : ∀ h, w * h = h * w) (i : Flat a) (s : Per n) (β : ℝ)
    (B : FieldTest m G a n) (hB : ∀ S, B (twistSeq w i s S) = B S) (x y : Leaf G a n) :
    testB β B (sheetField a w i s * x) (sheetField a w i s * y) = testB β B x y := by
  unfold testB
  rw [← integral_mul_left_eq_self
    (fun v => evaluated β B (seed (sheetField a w i s * x) (sheetField a w i s * y) v))
    ((((fun _ => sheetField a w i s), 1) : LinksIn m G a n))]
  congr 1
  funext v
  show evaluated β B (seed (sheetField a w i s * x) (sheetField a w i s * y)
    (((fun _ => sheetField a w i s), 1) * v)) = evaluated β B (seed x y v)
  rw [seed_twist]
  unfold evaluated
  rw [hB, weightFrame_twist hw]

/-- **The symbol of `selects` does not see a sheet its field function does not read.** -/
theorem extend_twist (k : Config G n → ℂ) (X : Set (Site n)) (i : Flat a) (s : Per n)
    (hX : ∀ x ∈ X, x i.val ≠ s) (H : LocalOn X k) (b : Per n) (w : G.El) (S : Sequence m G a n) :
    Time.extend k a b m (twistSeq w i s S) = Time.extend k a b m S := by
  unfold Time.extend
  simp only [Function.comp]
  apply H
  intro e he _
  have hx := hX _ he
  unfold chain
  split_ifs with h
  · unfold fill twistSeq
    rfl
  · unfold fill twistSeq
    simp only
    split_ifs with hw
    · rw [Pi.mul_apply]
      have h1 : sheetField a w i s (drop a e.1, ⟨e.2, h⟩) = 1 := by
        unfold sheetField
        rw [if_neg]
        rintro ⟨-, h2⟩
        exact hx h2
      rw [h1, one_mul]
    · rfl

/-- **The brick of `Time.selects`, written out.** -/
def brickOf (k : Config G n → ℂ) (hk : Continuous k) (b : Per n) (m : ℕ) : Brick a G n :=
  ⟨m, Time.extend k a b m, hk.comp ((chain_cont _).comp (fill_cont _))⟩

lemma width_brickOf (k : Config G n → ℂ) (hk : Continuous k) (b : Per n) (m : ℕ) :
    (brickOf (a := a) k hk b m).width = m + 1 := rfl

/-- Its value at `b` is the field function (the proof of `Time.selects`). -/
lemma value_brickOf (k : Config G n → ℂ) (hk : Continuous k) (b : Per n) (_ : m + 1 < n.val)
    (H : LocalOn {x : Site n | (x a - b).val < m + 1} k) : k = (brickOf (a := a) k hk b m).value b := by
  refine funext fun U => H U _ ?_
  intro i hp _
  change (i.1 a - b).val < m + 1 at hp
  have he := Nat.lt_succ_of_lt hp
  change U i = chain a (fill a b (crop a b m (leaves a U))) i
  have ht : fill a b (crop a b m (leaves a U)) (i.1 a) = leaves a U (i.1 a) := by
    unfold fill
    rw [dif_pos he, dif_pos hp]
    apply Prod.ext <;> simp [crop, Per, add_comm b]
  conv_lhs => rw [show U = chain a (leaves a U) from ((slice a).left_inv _).symm]
  simp only [chain, ht]

/-- **The kernel of the brick is invariant under the twist of a sheet its field function does not read.** -/
theorem pulse_brickOf_twist (k : Config G n → ℂ) (hk : Continuous k) (b : Per n) (X : Set (Site n))
    (H : LocalOn X k) {w : G.El} (hw : ∀ h, w * h = h * w) (i : Flat a) (s : Per n) (hX : ∀ x ∈ X, x i.val ≠ s)
    (β : ℝ) (x y : Leaf G a n) :
    (brickOf (a := a) k hk b m).pulse β (sheetField a w i s * x) (sheetField a w i s * y)
      = (brickOf (a := a) k hk b m).pulse β x y :=
  testB_twist hw i s β _ (fun S => extend_twist k X i s hX H b w S) x y

end slab

/-! ## The smeared insertions do not reach the antipodal sheets -/

section family

open YM.Extraction YM.Extraction.Banks YangMills.SlabPairs

variable {G : YM.Gauge} (C : YM.Family G) {N p : ℕ}

/-- **Every spatial coordinate of a test in their box has a margin.** -/
lemma spatial_margin {a : Axis} (Q : YM.Table.PastTest C.book a) (p : ℕ) (hv : supported C Q p) (l : Fin Q.n)
    (b : Axis) : ∃ t : ℝ, 0 < t ∧ ∀ x ∈ tsupport Q.f, |x l b| ≤ C.S.radius p - t := by
  rcases (tsupport Q.f).eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  have hc : ContinuousOn (fun x : YM.Points Q.n => |x l b|) (tsupport Q.f) :=
    (show Continuous fun x : YM.Points Q.n => |x l b| from by fun_prop).continuousOn
  obtain ⟨y, hy, he⟩ := Q.f.hasCompactSupport.exists_isMaxOn h hc
  have hin := hv hy l b
  refine ⟨C.S.radius p - |y l b|, by rw [sub_pos]; exact abs_lt.mpr hin, fun z hz => ?_⟩
  have := he hz
  simp only [Set.mem_setOf_eq] at this
  linarith

/-- **An insertion stays inside the time window and away from the antipodal sheets** at all fine lattices (their
`SlabPairs.seen_window` with the spatial directions added). -/
lemma seen_box {a : Axis} (f : YM.Extraction.Order) (Q : YM.Table.PastTest C.book a) (p : ℕ)
    (i : Fin Q.n) {t : ℝ} (ht : 0 < t)
    (hg : ∀ x ∈ tsupport Q.f, t ≤ x i a ∧ x i a ≤ C.S.radius p - 2 - t)
    (hsp : ∀ x ∈ tsupport Q.f, ∀ b : Axis, |x i b| ≤ C.S.radius p - t) :
    ∀ᶠ j in atTop, ∀ r, weightValue C Q (f.mesh j) p r ≠ 0 →
      LocalOn {x : Site (C.side (f.mesh j) p) |
          (x a - 0).val < (plane C (f.mesh j) p a).half.val - 2 * (C.S.denominator (f.mesh j)).val ∧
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
  have hkpos : (0 : ℝ) < ((C.S.denominator (f.mesh j)).val : ℝ) := by
    exact_mod_cast (C.S.denominator (f.mesh j)).pos
  have hak : C.S.a (f.mesh j) * ((C.S.denominator (f.mesh j)).val : ℝ) = 1 := by
    unfold Schedule.a; exact inv_mul_cancel₀ hkpos.ne'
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
  · -- the time window, as in `seen_window`
    have hz : (((lift (x i) a + u a : ℤ)) : ℝ) = ((lift (x i) a : ℤ) : ℝ) + u a := Int.cast_add ..
    change t ≤ C.S.a (f.mesh j) * ((lift (x i) a : ℤ) : ℝ) ∧
      C.S.a (f.mesh j) * ((lift (x i) a : ℤ) : ℝ) ≤ C.S.radius p - 2 - t at he
    have ht'' := ht' a
    rw [← abs_of_pos hpos, ← abs_mul, abs_lt] at ht''
    rw [hb] at he
    have e' : C.S.a (f.mesh j) * (((lift (x i) a + u a : ℤ)) : ℝ)
        = C.S.a (f.mesh j) * ((lift (x i) a : ℤ) : ℝ) + C.S.a (f.mesh j) * (u a : ℝ) := by rw [hz]; ring
    have hw1 : (0 : ℝ) < ((lift (x i) a + u a : ℤ) : ℝ) := by
      have h0 : 0 < C.S.a (f.mesh j) * (((lift (x i) a + u a : ℤ)) : ℝ) := by rw [e']; linarith [he.1, ht''.1]
      exact (mul_pos_iff_of_pos_left hpos).mp h0
    have hw2 : ((lift (x i) a + u a : ℤ) : ℝ)
        < ((plane C (f.mesh j) p a).half.val : ℝ) - 2 * ((C.S.denominator (f.mesh j)).val : ℝ) := by
      by_contra hcon
      have h3 := mul_le_mul_of_nonneg_left (not_lt.mp hcon) hpos.le
      have e : C.S.a (f.mesh j) * (((plane C (f.mesh j) p a).half.val : ℝ)
            - 2 * ((C.S.denominator (f.mesh j)).val : ℝ))
          = C.S.a (f.mesh j) * ((plane C (f.mesh j) p a).half.val : ℝ) - 2 := by
        linear_combination (-2 : ℝ) * hak
      linarith [he.2, ht''.2]
    have hw : 0 < lift (x i) a + u a ∧
        lift (x i) a + u a < ((plane C (f.mesh j) p a).half.val : ℤ) - 2 * ((C.S.denominator (f.mesh j)).val : ℤ) := by
      constructor
      · exact_mod_cast hw1
      · exact_mod_cast hw2
    show ((wrap (C.side (f.mesh j) p) u + x i) a - 0).val
      < (plane C (f.mesh j) p a).half.val - 2 * (C.S.denominator (f.mesh j)).val
    have hy : (wrap (C.side (f.mesh j) p) u + x i) a - 0
        = (((lift (x i) a + u a).toNat : ℕ) : Per (C.side (f.mesh j) p)) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hw.1.le]
      change (u a : Per (C.side (f.mesh j) p)) + x i a - 0 = ((lift (x i) a + u a : ℤ) : Per _)
      simp only [Int.cast_add, lift, ZMod.coe_valMinAbs, sub_zero]; abel
    rw [hy, ZMod.val_natCast_of_lt]
    · omega
    · omega
  · -- the antipodal sheets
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

/-- **The slab observable of the family, invariant under the antipodal centre twists.** Their `slabPairs`, with the
brick of `Time.selects` written out: at all large lattices the reflected pairs of the combination are those of a
slab observable `D` whose kernel is invariant under the centre twist of every central element on the sheet at the
antipodal coordinate of every spatial direction. -/
theorem slabPairs_twist : ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ),
        ∀ᶠ x in o.fuse, ∃ (D : Brick YM.timeAxis g.core (C.side x.1 x.2)) (b : Per (C.side x.1 x.2)) (R : ℕ),
          2 * D.width + (R + 2 * (C.S.denominator x.1).val) = (C.side x.1 x.2).val ∧
          pairRe C x W W c = brickPair D (C.beta x.1 x.2) b 0 ∧
          pairRe C x W (fun j => shiftTest (TimeDefectRoute.half + TimeDefectRoute.half) (W j)) c
            = brickPair D (C.beta x.1 x.2) b (C.S.denominator x.1).val ∧
          pairRe C x W (fun j => shiftTest (TimeDefectRoute.half + TimeDefectRoute.half + (TimeDefectRoute.half + TimeDefectRoute.half)) (W j)) c
            = brickPair D (C.beta x.1 x.2) b (2 * (C.S.denominator x.1).val) ∧
          ∃ s : Per (C.side x.1 x.2), ∀ (w : g.core.El), (∀ h, w * h = h * w) → ∀ (i : Flat YM.timeAxis) (β : ℝ)
            (X Y : Leaf g.core YM.timeAxis (C.side x.1 x.2)),
            D.pulse β (sheetField YM.timeAxis w i s * X) (sheetField YM.timeAxis w i s * Y) = D.pulse β X Y := by
  intro g hg C hm o S F m W c
  rw [Order.fused, Order.late]
  have hs1r : ((TimeDefectRoute.half + TimeDefectRoute.half : NNReal) : ℝ) = ((1 : ℕ) : ℝ) := by
    rw [NNReal.coe_add]; simp [TimeDefectRoute.half]; norm_num
  have hs2r : ((TimeDefectRoute.half + TimeDefectRoute.half + (TimeDefectRoute.half + TimeDefectRoute.half) : NNReal) : ℝ) = ((2 : ℕ) : ℝ) := by
    rw [NNReal.coe_add, NNReal.coe_add]; simp [TimeDefectRoute.half]; norm_num
  have hp1 : ∀ᶠ k in atTop, ∀ i, suitable C.S (o.per k) (W i).f :=
    eventually_all.mpr fun i => o.per.cofinal.eventually (reading C.S (W i).f)
  have hp2 : ∀ᶠ k in atTop, ∀ i,
      suitable C.S (o.per k) (shiftTest (TimeDefectRoute.half + TimeDefectRoute.half + (TimeDefectRoute.half + TimeDefectRoute.half)) (W i)).f :=
    eventually_all.mpr fun i => o.per.cofinal.eventually
      (reading C.S (shiftTest (TimeDefectRoute.half + TimeDefectRoute.half + (TimeDefectRoute.half + TimeDefectRoute.half)) (W i)).f)
  have hp3 : ∀ᶠ k in atTop, (3 : ℝ) ≤ C.S.radius (o.per k) :=
    o.per.cofinal.eventually (C.S.radius_diverges.eventually (eventually_ge_atTop 3))
  filter_upwards [hp1, hp2, hp3] with k h1 h2 h3
  -- the margins of every test and every point, in time and in space
  have hmargin : ∀ (i : Fin m) (l : Fin (W i).n), ∃ t : ℝ, 0 < t ∧ (∀ x ∈ tsupport (W i).f,
      t ≤ x l YM.timeAxis ∧ x l YM.timeAxis ≤ C.S.radius (o.per k) - 2 - t) ∧
      ∀ x ∈ tsupport (W i).f, ∀ b : Axis, |x l b| ≤ C.S.radius (o.per k) - t := by
    intro i l
    obtain ⟨r, hr, hgr⟩ := limits_test C (W i) (o.per k) (h1 i) (i := l)
    obtain ⟨r', hr', hgr'⟩ :=
      limits_test C (shiftTest (TimeDefectRoute.half + TimeDefectRoute.half + (TimeDefectRoute.half + TimeDefectRoute.half)) (W i)) (o.per k) (h2 i) (i := l)
    have hsp : ∀ b : Axis, ∃ t : ℝ, 0 < t ∧ ∀ x ∈ tsupport (W i).f, |x l b| ≤ C.S.radius (o.per k) - t :=
      fun b => spatial_margin C (W i) (o.per k) (h1 i) l b
    choose ts hts hgs using hsp
    obtain ⟨t₀, ht₀, ht₀le⟩ : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ b, t₀ ≤ ts b :=
      ⟨Finset.univ.inf' Finset.univ_nonempty ts, (Finset.lt_inf'_iff _).mpr fun b _ => hts b,
        fun b => Finset.inf'_le _ (Finset.mem_univ b)⟩
    refine ⟨min (min r r') t₀, lt_min (lt_min hr hr') ht₀, fun x hx => ⟨?_, ?_⟩, fun x hx b => ?_⟩
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (hgr x hx).1)
    · have hx' := mem_tsupport_shiftTest C (W i) (TimeDefectRoute.half + TimeDefectRoute.half + (TimeDefectRoute.half + TimeDefectRoute.half)) hx
      have hle := (hgr' _ hx').2
      have hco : (x + timeVec (W i).n ((TimeDefectRoute.half + TimeDefectRoute.half + (TimeDefectRoute.half + TimeDefectRoute.half) : NNReal) : ℝ)) l YM.timeAxis
          = x l YM.timeAxis + 2 := by
        have h := sub_timeVec_time (x + timeVec (W i).n ((TimeDefectRoute.half + TimeDefectRoute.half + (TimeDefectRoute.half + TimeDefectRoute.half) : NNReal) : ℝ))
          ((TimeDefectRoute.half + TimeDefectRoute.half + (TimeDefectRoute.half + TimeDefectRoute.half) : NNReal) : ℝ) l
        rw [add_sub_cancel_right] at h
        have hs : ((TimeDefectRoute.half + TimeDefectRoute.half + (TimeDefectRoute.half + TimeDefectRoute.half) : NNReal) : ℝ) = 2 := by
          rw [hs2r]; norm_num
        linarith
      rw [hco] at hle
      have : min (min r r') t₀ ≤ r' := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    · have := hgs b x hx
      have : min (min r r') t₀ ≤ ts b := (min_le_right _ _).trans (ht₀le b)
      linarith
  -- the mesh: fine enough for the tokens, every insertion inside the window and off the antipodal sheets
  have hm1 : ∀ᶠ j in atTop, ∀ i, C.sufficient (o.mesh j) (W i).v :=
    eventually_all.mpr fun i => eventually_all.mpr fun l =>
      o.mesh.cofinal.eventually (eventually_ge_atTop (C.ref ((W i).v l).1))
  have hm2 : ∀ᶠ j in atTop, ∀ (i : Fin m) (l : Fin (W i).n) (r : Fin (W i).n → Site (C.side (o.mesh j) (o.per k))),
      weightValue C (W i) (o.mesh j) (o.per k) r ≠ 0 →
        LocalOn {x : Site (C.side (o.mesh j) (o.per k)) |
            (x YM.timeAxis - 0).val < (plane C (o.mesh j) (o.per k) YM.timeAxis).half.val
              - 2 * (C.S.denominator (o.mesh j)).val ∧
            ∀ b : Axis, b ≠ YM.timeAxis →
              x b ≠ (((plane C (o.mesh j) (o.per k) YM.timeAxis).half.val : ℕ) : Per (C.side (o.mesh j) (o.per k)))}
          (C.seen ((W i).v l) (r l)) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun l => ?_
    obtain ⟨t, ht, hg, hsp⟩ := hmargin i l
    exact seen_box C o (W i) (o.per k) l ht hg hsp
  filter_upwards [hm1, hm2] with j hsuf hloc
  have hE : (C.side (o.mesh j) (o.per k)).val = 2 * (plane C (o.mesh j) (o.per k) YM.timeAxis).half.val :=
    (plane C (o.mesh j) (o.per k) YM.timeAxis).even
  have hkpos : 0 < (C.S.denominator (o.mesh j)).val := (C.S.denominator (o.mesh j)).pos
  have hkposR : (0 : ℝ) < ((C.S.denominator (o.mesh j)).val : ℝ) := by exact_mod_cast hkpos
  have hak : C.S.a (o.mesh j) * ((C.S.denominator (o.mesh j)).val : ℝ) = 1 := by
    unfold Schedule.a; exact inv_mul_cancel₀ hkposR.ne'
  have hb : C.S.radius (o.per k)
      = C.S.a (o.mesh j) * ((plane C (o.mesh j) (o.per k) YM.timeAxis).half.val : ℝ) := by
    have hl := C.S.span_side (o.mesh j) (o.per k)
    rw [show (C.S.side (o.mesh j) (o.per k)).val
      = 2 * (plane C (o.mesh j) (o.per k) YM.timeAxis).half.val from hE] at hl
    unfold Schedule.radius; rw [← hl]; push_cast; ring
  have h3k : 3 * (C.S.denominator (o.mesh j)).val
      ≤ (plane C (o.mesh j) (o.per k) YM.timeAxis).half.val := by
    have hhalf : ((plane C (o.mesh j) (o.per k) YM.timeAxis).half.val : ℝ)
        = C.S.radius (o.per k) * ((C.S.denominator (o.mesh j)).val : ℝ) := by
      rw [hb]; linear_combination (-((plane C (o.mesh j) (o.per k) YM.timeAxis).half.val : ℝ)) * hak
    have hR : (3 : ℝ) * ((C.S.denominator (o.mesh j)).val : ℝ)
        ≤ ((plane C (o.mesh j) (o.per k) YM.timeAxis).half.val : ℝ) := by
      rw [hhalf]; exact mul_le_mul_of_nonneg_right h3 hkposR.le
    exact_mod_cast hR
  obtain ⟨m', hm'⟩ : ∃ m', (plane C (o.mesh j) (o.per k) YM.timeAxis).half.val
      - 2 * (C.S.denominator (o.mesh j)).val = m' + 1 :=
    ⟨(plane C (o.mesh j) (o.per k) YM.timeAxis).half.val - 2 * (C.S.denominator (o.mesh j)).val - 1,
      by omega⟩
  have hlt : m' + 1 < (C.side (o.mesh j) (o.per k)).val := by omega
  set X : Set (Site (C.side (o.mesh j) (o.per k))) := {x |
      (x YM.timeAxis - 0).val < (plane C (o.mesh j) (o.per k) YM.timeAxis).half.val
        - 2 * (C.S.denominator (o.mesh j)).val ∧
      ∀ b : Axis, b ≠ YM.timeAxis →
        x b ≠ (((plane C (o.mesh j) (o.per k) YM.timeAxis).half.val : ℕ) : Per (C.side (o.mesh j) (o.per k)))}
    with hXdef
  have hlocX : LocalOn X (comb C W c (o.mesh j) (o.per k)) :=
    comb_local C W c _ (fun i l r h0 => hloc i l r h0)
  have hlocal : LocalOn {x : Site (C.side (o.mesh j) (o.per k)) | (x YM.timeAxis - 0).val < m' + 1}
      (comb C W c (o.mesh j) (o.per k)) := by
    intro U V hUV
    refine hlocX U V (agrees_mono hUV ?_)
    intro x hx
    rw [← hm']
    exact hx.1
  obtain ⟨D, hDdef⟩ : ∃ D : Brick YM.timeAxis g.core (C.side (o.mesh j) (o.per k)),
      D = brickOf (comb C W c (o.mesh j) (o.per k)) (continuous_comb C W c (o.mesh j) (o.per k)) 0 m' := ⟨_, rfl⟩
  have hDw : D.width = m' + 1 := by rw [hDdef]; rfl
  have hD : comb C W c (o.mesh j) (o.per k) = D.value 0 := by
    rw [hDdef]; exact value_brickOf _ (continuous_comb C W c (o.mesh j) (o.per k)) 0 hlt hlocal
  -- the shifted combinations are translates
  have hfit : ∀ (n' : ℕ), n' ≤ 2 → ∀ (i : Fin m) (x : YM.Points (W i).n), x ∈ tsupport (W i).f →
      ∀ l, x l YM.timeAxis < C.S.radius (o.per k) - n' := by
    intro n' hn' i x hx l
    obtain ⟨t, ht, hg, -⟩ := hmargin i l
    have h := (hg x hx).2
    have : (n' : ℝ) ≤ 2 := by exact_mod_cast hn'
    linarith
  have hc0 : ∀ U, comb C W c (o.mesh j) (o.per k) U = comb C W c (o.mesh j) (o.per k)
      (translate (offset YM.timeAxis (((0 : ℕ) : Per (C.side (o.mesh j) (o.per k))))) U) := by
    intro U
    congr 1
    funext e
    simp [Lattice.translate, offset]
  have hc1 : ∀ U, comb C (fun i => shiftTest (TimeDefectRoute.half + TimeDefectRoute.half) (W i)) c (o.mesh j) (o.per k) U
      = comb C W c (o.mesh j) (o.per k) (translate (offset YM.timeAxis
          ((((C.S.denominator (o.mesh j)).val : ℕ) : Per (C.side (o.mesh j) (o.per k))))) U) := by
    intro U
    unfold comb
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [stem_shift C hm (W i) (hsuf i) (TimeDefectRoute.half + TimeDefectRoute.half) 1 hs1r (hfit 1 (by norm_num) i) (by omega) U, one_mul]
  have hc2 : ∀ U, comb C (fun i => shiftTest (TimeDefectRoute.half + TimeDefectRoute.half + (TimeDefectRoute.half + TimeDefectRoute.half)) (W i)) c (o.mesh j) (o.per k) U
      = comb C W c (o.mesh j) (o.per k) (translate (offset YM.timeAxis
          (((2 * (C.S.denominator (o.mesh j)).val : ℕ) : Per (C.side (o.mesh j) (o.per k))))) U) := by
    intro U
    unfold comb
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [stem_shift C hm (W i) (hsuf i) (TimeDefectRoute.half + TimeDefectRoute.half + (TimeDefectRoute.half + TimeDefectRoute.half)) 2 hs2r (hfit 2 le_rfl i) (by omega) U]
  -- the pairs
  have hpair0 := pairRe_eq_form C hm W W c hsuf h1
  have hpair1 := pairRe_eq_form C hm W (fun i => shiftTest (TimeDefectRoute.half + TimeDefectRoute.half) (W i)) c hsuf h1
  have hpair2 := pairRe_eq_form C hm W (fun i => shiftTest (TimeDefectRoute.half + TimeDefectRoute.half + (TimeDefectRoute.half + TimeDefectRoute.half)) (W i)) c hsuf h1
  have e0 := form_translate_eq_brickPair (plane C (o.mesh j) (o.per k) YM.timeAxis) rfl D
    (C.beta (o.mesh j) (o.per k)) 0 hD hc0
  have e1 := form_translate_eq_brickPair (plane C (o.mesh j) (o.per k) YM.timeAxis) rfl D
    (C.beta (o.mesh j) (o.per k)) (C.S.denominator (o.mesh j)).val hD hc1
  have e2 := form_translate_eq_brickPair (plane C (o.mesh j) (o.per k) YM.timeAxis) rfl D
    (C.beta (o.mesh j) (o.per k)) (2 * (C.S.denominator (o.mesh j)).val) hD hc2
  refine ⟨D, (plane C (o.mesh j) (o.per k) YM.timeAxis).baseLine - (D.width : Per _),
    2 * (C.S.denominator (o.mesh j)).val, ?_, ?_, ?_, ?_,
    (((plane C (o.mesh j) (o.per k) YM.timeAxis).half.val : ℕ) : Per (C.side (o.mesh j) (o.per k))), ?_⟩
  · show 2 * D.width + (2 * (C.S.denominator (o.mesh j)).val + 2 * (C.S.denominator (o.mesh j)).val)
      = (C.side (o.mesh j) (o.per k)).val
    rw [hDw]; omega
  · exact hpair0.trans e0
  · exact hpair1.trans e1
  · exact hpair2.trans e2
  · intro w hw i β X' Y'
    rw [hDdef]
    exact pulse_brickOf_twist _ _ 0 X hlocX hw i _ (fun x hx => hx.2 i.val i.property) β X' Y'

end family

/-! ## The door with the slab invariance discharged -/

open YangMills.SectorSum YangMills.SectorBrick YangMills.JointFlux YangMills.FluxCost

/-- **The sector spectra along a family (open).** For a central `z` with `z^q = 1`: a rate `Δ > 0` such that for
every combination of past tests, at all large lattices, for every slab observable whose pairs are the combination's
and whose kernel is invariant under the centre twists on a sheet of every spatial direction, and every three
at three spatial directions `i`, `j`, `l` (in practice the three distinct ones), the transfer form by sectors has
every sector's ratio eventually at most `e^{−Δa}` and its excited part eventually below any `ε`. -/
def TwistSpectraGap {g : GaugeGroup} (q : ℕ) [NeZero q] (z : g.core.El) (hz : ∀ h, z * h = h * z)
    (hzq : z ^ q = 1) (i j l : Flat YM.timeAxis) (C : YM.Family g.core) (o : YM.Extraction.Order) : Prop :=
  ∃ Δ : ℝ, 0 < Δ ∧ ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (ε : ℝ), 0 < ε →
    ∀ᶠ x in o.fuse, ∀ (D : Brick YM.timeAxis g.core (C.side x.1 x.2)) (b : Per (C.side x.1 x.2)) (R : ℕ)
      (h : 2 * D.width + (R + 2 * (C.S.denominator x.1).val) = (C.side x.1 x.2).val)
      (s : Per (C.side x.1 x.2))
      (hD₀ : Invariant (centreTwists YM.timeAxis hzq i s) (D.pulse (C.beta x.1 x.2)))
      (hD₁ : Invariant (centreTwists YM.timeAxis hzq j s) (D.pulse (C.beta x.1 x.2)))
      (hD₂ : Invariant (centreTwists YM.timeAxis hzq l s) (D.pulse (C.beta x.1 x.2))) (hβ : 0 ≤ C.beta x.1 x.2),
      pairRe C x W W c = brickPair D (C.beta x.1 x.2) b 0 →
      pairRe C x W (fun j => shiftTest (TimeDefectRoute.half + TimeDefectRoute.half) (W j)) c
        = brickPair D (C.beta x.1 x.2) b (C.S.denominator x.1).val →
      pairRe C x W (fun j => shiftTest (TimeDefectRoute.half + TimeDefectRoute.half + (TimeDefectRoute.half + TimeDefectRoute.half)) (W j)) c
        = brickPair D (C.beta x.1 x.2) b (2 * (C.S.denominator x.1).val) →
      let Q := brickSumRep D hβ b (C.S.denominator x.1).pos h hz hzq i j l s s s hD₀ hD₁ hD₂
      (∀ᶠ j in atTop, Q.ratio (Real.exp (-(Δ * C.S.a x.1))) j) ∧ ∀ᶠ j in atTop, Q.excited j ≤ ε

/-- The invariance of the slab kernel under the centre twists, from its invariance under every central element. -/
lemma invariant_of_sheets {G : YM.Gauge} {n : YM.Lattice.Side} {q : ℕ} [NeZero q] {z : G.El}
    (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (P : K (Leaf G YM.timeAxis n)) (i : Flat YM.timeAxis) (s : Per n)
    (h : ∀ (w : G.El), (∀ h, w * h = h * w) → ∀ X Y, P (sheetField YM.timeAxis w i s * X)
      (sheetField YM.timeAxis w i s * Y) = P X Y) :
    Invariant (centreTwists YM.timeAxis hzq i s) P := by
  intro k X Y
  rw [centreTwists_act, centreTwists_act]
  exact h _ (pow_central hz k.val) X Y

/-- **The sector spectra give the gap by sectors on their kernel**: the slab observable is supplied by
`slabPairs_twist`. -/
theorem brickSectorGap_of_twistSpectra {g : GaugeGroup} (hg : g.IsSimple) (C : YM.Family g.core) (hm : C.Makes)
    (o : YM.Extraction.Order) (S : YM.Table C.book) (F : YM.Spec.Final C o S) (q : ℕ) [NeZero q] (z : g.core.El)
    (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i j l : Flat YM.timeAxis) (h : TwistSpectraGap q z hz hzq i j l C o) :
    BrickSectorGap C o := by
  obtain ⟨Δ, hΔ, hfam⟩ := h
  refine ⟨Δ, hΔ, fun m W c ε hε => ?_⟩
  filter_upwards [hfam m W c ε hε, slabPairs_twist g hg C hm o S F m W c] with x hx hs
  obtain ⟨D, b, R, hw, h0, h1, h2, s, hinv⟩ := hs
  have hβ := beta_nonneg hm x.1 x.2
  have hD : ∀ i : Flat YM.timeAxis, Invariant (centreTwists YM.timeAxis hzq i s) (D.pulse (C.beta x.1 x.2)) :=
    fun i => invariant_of_sheets hz hzq _ i s fun w hw' X Y => hinv w hw' i _ X Y
  exact ⟨D, b, R, hw, h0, h1, h2, q, inferInstance, z, hz, hzq, i, j, l, s, s, s, hD i, hD j, hD l, hβ,
    hx D b R hw s (hD i) (hD j) (hD l) hβ h0 h1 h2⟩

/-- **The sector spectra at every simple group (open)**: for each, a central element of finite order whose sector
spectra have the gap along the families their construction returns. -/
def FamilyTwistSpectraGap : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∃ (q : ℕ) (_ : NeZero q) (z : g.core.El) (hz : ∀ h, z * h = h * z)
    (hzq : z ^ q = 1) (i j l : Flat YM.timeAxis), ∀ C : YM.Family g.core, C.Makes →
      C.path.levels.clock.kernel.penalty = 1 → ∀ (o : YM.Extraction.Order) (S : YM.Table C.book),
        YM.Spec.Final C o S → TwistSpectraGap q z hz hzq i j l C o

/-- **The door from the sector spectra.** -/
theorem jointExistenceWithGap_of_twistSpectra (h : FamilyTwistSpectraGap) : JointExistenceWithGap :=
  jointExistenceWithGap_of_brickSectorGap fun g hg C hm hp o S F => by
    obtain ⟨q, hq, z, hz, hzq, i, j, l, hC⟩ := h g hg
    exact brickSectorGap_of_twistSpectra hg C hm o S F q z hz hzq i j l (hC C hm hp o S F)

end YangMills.SlabTwist
