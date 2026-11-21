import YMGap.CubeSlab

/-!
# The quarter slab of an orbit family: its symbol is cube-invariant when the orbit insertion is (2026-11-20)

## Where this comes from

Step S3a of `CubeSkeleton`: their quarter slab (`ChessRoute.quarterSlab`) for the 48 images of a family of tests, with a
symbol invariant under the cube acting on its slices and threads (`CubeSlab.seqMove`). Their slab is built by
`Time.selects` from the combination of the smeared insertions, `comb`: `comb = D.value 0`. A slab that reads a window
shorter than the period is determined by that identity: `D.symbol S = comb (chain (fill 0 S))` (`symbol_eq`). The cube
acting on a sequence is their lattice pull-back on the filled lattice (`chain_fill_seqMove`). So the symbol is
cube-invariant as soon as `comb` is invariant under their `pull s 0`.

## What is here

* **`quarterSlab_comb`**: `ChessRoute.quarterSlab` with the identity `comb = D.value 0` kept (the same proof).
* `crop_fill` (a short window is recovered from its filling), **`symbol_eq`**, `leafMove_one'`,
  `leaves_pull_chain_thread`, **`chain_fill_seqMove`**, **`symbol_invariant_of_comb`**.
* **`orbitSlab_symbol_of_comb`**: S3a from the invariance of the orbit insertion under the cube.
* **`quarterSlab_halves`**: the quarter slab and its reflection fill half the time period, and the remaining
  period (the free propagation `R` plus the two shifts `2k`) is the other half.

## Not here

The invariance of the orbit insertion `comb C (orbitTests W) (orbitCoeffs c)` under `pull s 0` (`CubeSkeleton.
orbitComb_invariant`).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.CubeSkeleton

open MeasureTheory Filter Function
open YM YM.Lattice YM.Wilson YM.Cells YM.Slice YM.Slice.Time
open YangMills.BrickPairs YangMills.TimeDefectRoute YangMills.TransferTrace YangMills.SlabPairs
open YangMills.ChessThermal YangMills.ChessRoute YangMills.CubeLattice
open YM.Extraction YM.Extraction.Banks
open scoped Topology

section quarter

variable {G : YM.Gauge} (C : YM.Family G)

/-- **`ChessRoute.quarterSlab`, with the identity `comb = D.value 0` kept** (the same proof). -/
theorem quarterSlab_comb (H : C.Makes) (o : YM.Extraction.Order) {m : ℕ}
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
      comb C W c x.1 x.2 = D.value 0 := by
  rw [Order.fused, Order.late]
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
    2 * (q * (C.S.denominator (o.mesh j)).val) - 2 * (C.S.denominator (o.mesh j)).val, ?_, ?_, e0, e1, e2, ?_, hD⟩
  · show 2 * D.width + (2 * (q * (C.S.denominator (o.mesh j)).val) - 2 * (C.S.denominator (o.mesh j)).val
        + 2 * (C.S.denominator (o.mesh j)).val) = (C.side (o.mesh j) (o.per k)).val
    rw [hDw, hn]; omega
  · show 4 * D.width = (C.side (o.mesh j) (o.per k)).val
    rw [hDw, hn]
  · exact chessOf_eq_chess C W c D hD (by rw [hDw, hhalf])

end quarter

/-! ## The symbol of a slab is determined by its value on a short window -/

section symbol

variable {G : Gauge} {n : Side} {m : ℕ}

lemma crop_fill (S : Sequence m G timeAxis n) (hm : m + 2 ≤ n.val) :
    crop timeAxis (0 : Per n) m (fill timeAxis 0 S) = S := by
  have hv : ∀ (i : ℕ), i < m + 2 → (((0 : Per n) + (i : Per n)) - 0).val = i := by
    intro i hi
    rw [zero_add, sub_zero]
    exact ZMod.val_natCast_of_lt (by omega)
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · change (fill timeAxis 0 S ((0 : Per n) + (i.val : Per n))).1 = S.1 i
    have h0 : (((0 : Per n) + (i.val : Per n)) - 0).val < m + 2 := by rw [hv i.val i.isLt]; exact i.isLt
    unfold fill
    simp only
    rw [dif_pos h0]
    exact congrArg S.1 (Fin.ext (hv i.val i.isLt))
  · change (fill timeAxis 0 S ((0 : Per n) + (i.val : Per n))).2 = S.2 i
    have h0 : (((0 : Per n) + (i.val : Per n)) - 0).val < m + 1 := by rw [hv i.val (by omega)]; exact i.isLt
    unfold fill
    simp only
    rw [dif_pos h0]
    exact congrArg S.2 (Fin.ext (hv i.val (by omega)))

/-- **A slab whose value at time `0` is `k` has the symbol `k ∘ chain ∘ fill`.** -/
lemma symbol_eq (D : Brick timeAxis G n) (hw : D.joints + 2 ≤ n.val) (k : Config G n → ℂ) (hk : k = D.value 0)
    (S : Sequence D.joints G timeAxis n) : D.symbol S = k (chain timeAxis (fill timeAxis 0 S)) := by
  rw [hk]
  unfold Brick.value
  rw [show leaves timeAxis (chain timeAxis (fill timeAxis 0 S)) = fill timeAxis 0 S from
    (slice (G := G) (n := n) timeAxis).right_inv _, crop_fill S hw]

lemma leafMove_one' (s : CubeG) : leafMove (G := G) (n := n) (s : Signed) (fun _ => 1) = fun _ => 1 := by
  funext t
  rw [leafMove_apply]
  split_ifs <;> simp

/-- The thread of the pulled-back lattice is the moved thread. -/
lemma leaves_pull_chain_thread (s : CubeG) (x : Circle G timeAxis n) (z : Per n) :
    (leaves timeAxis (pull (s : Signed) 0 (chain timeAxis x)) z).2 = threadMove s (x z).2 := by
  funext v
  change pull (s : Signed) 0 (chain timeAxis x) (plane timeAxis z v, timeAxis) = (x z).2 (rowMap s v)
  unfold pull
  simp only [Step.rotate, posDir, Step.read, Step.used, affine, add_zero, s.2.1, s.2.2, Bool.false_xor,
    Bool.false_eq_true, if_false]
  simp only [chain, dite_true, act_plane_time, drop_act_plane]

/-- **The cube on a sequence is their pull-back on the filled lattice.** -/
lemma chain_fill_seqMove (g : CubeG) (S : Sequence m G timeAxis n) :
    chain timeAxis (fill timeAxis 0 (seqMove g S)) = pull ((g⁻¹ : CubeG) : Signed) 0 (chain timeAxis (fill timeAxis 0 S)) := by
  have hl : leaves timeAxis (pull ((g⁻¹ : CubeG) : Signed) 0 (chain timeAxis (fill timeAxis 0 S)))
      = fill timeAxis 0 (seqMove g S) := by
    funext z
    refine Prod.ext ?_ ?_
    · rw [leaves_pull_chain]
      unfold fill seqMove cubeSmul
      simp only
      split_ifs
      · rfl
      · exact leafMove_one' _
    · rw [leaves_pull_chain_thread]
      unfold fill seqMove
      simp only
      split_ifs
      · rfl
      · rfl
  rw [← hl]
  exact (slice (G := G) (n := n) timeAxis).left_inv _

/-- **The symbol of the slab is cube-invariant when its value is.** -/
theorem symbol_invariant_of_comb (D : Brick timeAxis G n) (hw : D.joints + 2 ≤ n.val) (k : Config G n → ℂ)
    (hk : k = D.value 0) (hinv : ∀ (s : CubeG) U, k (pull (s : Signed) 0 U) = k U) (g : CubeG)
    (S : Sequence D.joints G timeAxis n) : D.symbol (seqMove g S) = D.symbol S := by
  rw [symbol_eq D hw k hk, symbol_eq D hw k hk, chain_fill_seqMove, hinv]

end symbol

/-! ## S3a from the invariance of the orbit insertion -/

/-- **S3a from the invariance of the orbit insertion under the cube.** -/
theorem orbitSlab_symbol_of_comb (g : GaugeGroup) (C : YM.Family g.core) (hm : C.Makes) (o : YM.Extraction.Order)
    {m : ℕ} (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ)
    (hinv : ∀ᶠ x in o.fuse, ∀ (s : CubeG) (U : Config g.core (C.side x.1 x.2)),
      comb C (orbitTests W) (orbitCoeffs c) x.1 x.2 (pull (s : Signed) 0 U)
        = comb C (orbitTests W) (orbitCoeffs c) x.1 x.2 U) :
    ∀ᶠ x in o.fuse, ∃ (D : YM.Slice.Brick YM.timeAxis g.core (C.side x.1 x.2)) (b : Per (C.side x.1 x.2))
      (R : ℕ),
      2 * D.width + (R + 2 * (C.S.denominator x.1).val) = (C.side x.1 x.2).val ∧
      4 * D.width = (C.side x.1 x.2).val ∧
      pairRe C x (orbitTests W) (orbitTests W) (orbitCoeffs c) = brickPair D (C.beta x.1 x.2) b 0 ∧
      pairRe C x (orbitTests W) (fun j => shiftTest (TimeDefectRoute.half + TimeDefectRoute.half) (orbitTests W j)) (orbitCoeffs c)
        = brickPair D (C.beta x.1 x.2) b (C.S.denominator x.1).val ∧
      pairRe C x (orbitTests W) (fun j => shiftTest (TimeDefectRoute.half + TimeDefectRoute.half + (TimeDefectRoute.half + TimeDefectRoute.half)) (orbitTests W j)) (orbitCoeffs c)
        = brickPair D (C.beta x.1 x.2) b (2 * (C.S.denominator x.1).val) ∧
      chessOf D (C.beta x.1 x.2) b = chess C (orbitTests W) (orbitCoeffs c) x.1 x.2 ∧
      ∀ (h : CubeG) S, D.symbol (seqMove h S) = D.symbol S := by
  filter_upwards [quarterSlab_comb C hm o (orbitTests W) (orbitCoeffs c), hinv] with x hx hi
  obtain ⟨D, b, R, h1, h2, h3, h4, h5, h6, hk⟩ := hx
  have hw : D.joints + 2 ≤ (C.side x.1 x.2).val := by
    have : D.width = D.joints + 1 := rfl
    omega
  exact ⟨D, b, R, h1, h2, h3, h4, h5, h6, fun h S => symbol_invariant_of_comb D hw _ hk hi h S⟩

/-! ## The orbit insertion is invariant once one moved test is the pulled-back test -/

section orbitComb

open YangMills.CubeChessboard YangMills.CubeGap YangMills.CubeSchwarz

variable {G : YM.Gauge} (C : YM.Family G)

/-- Left multiplication by a cube move, on their `Cube`. -/
def cubeLeft (t : CubeG) : CubeChessboard.Cube ≃ CubeChessboard.Cube where
  toFun g := ⟨(t : Signed) * g.val, (cubeGroup.mul_mem t.2 g.2 : _)⟩
  invFun g := ⟨((t⁻¹ : CubeG) : Signed) * g.val, (cubeGroup.mul_mem (t⁻¹).2 g.2 : _)⟩
  left_inv g := by
    apply Subtype.ext
    show ((t⁻¹ : CubeG) : Signed) * ((t : Signed) * g.val) = g.val
    rw [← mul_assoc, ← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one, one_mul]
  right_inv g := by
    apply Subtype.ext
    show (t : Signed) * (((t⁻¹ : CubeG) : Signed) * g.val) = g.val
    rw [← mul_assoc, ← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one, one_mul]

/-- **The orbit insertion is cube-invariant if one moved test is the pulled-back test.** -/
theorem orbitComb_of_stem {m : ℕ} (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (N p : ℕ)
    (hst : ∀ (g : CubeChessboard.Cube) (i : Fin m) (U : Config G (C.side N p)),
      stem C (moveTest g.val (cube_spatial g) (W i)) N p U = stem C (W i) N p (pull g.val 0 U))
    (t : CubeG) (U : Config G (C.side N p)) :
    comb C (orbitTests W) (orbitCoeffs c) N p (pull (t : Signed) 0 U) = comb C (orbitTests W) (orbitCoeffs c) N p U := by
  unfold comb
  have e : ∀ V : Config G (C.side N p), (∑ k, orbitCoeffs c k * stem C (orbitTests W k) N p V)
      = ∑ q : CubeChessboard.Cube × Fin m, c q.2 * stem C (W q.2) N p (pull q.1.val 0 V) := by
    intro V
    rw [← Equiv.sum_comp (orbitEquiv m).symm]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [orbitCoeffs, orbitTests, Equiv.apply_symm_apply]
    rw [hst]
  rw [e, e, Fintype.sum_prod_type, Fintype.sum_prod_type]
  conv_rhs => rw [← Equiv.sum_comp (cubeLeft t)]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => ?_
  rw [pull_pull]
  simp [cubeLeft, affine]

end orbitComb

/-- **The quarter slab is one half of the reflected pair.** The slab `D` and its reflection fill half the time period
(`2·width = n/2`), and the rest of the period, the free propagation `R` with the two shifts `2k`, is the other half. -/
theorem quarterSlab_halves {width R k n : ℕ} (h : 2 * width + (R + 2 * k) = n) (h4 : 4 * width = n) :
    2 * (2 * width) = n ∧ 2 * (R + 2 * k) = n := by
  constructor <;> omega

end YangMills.CubeSkeleton
