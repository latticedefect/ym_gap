import YMGap.BrickPairs

/-!
# The bridge, second span: the smeared insertions of the family as one slab observable (2026-11-17)

Tom, 2026-11-17: "Build the bridge"; "Yes, assemble it".

`BrickPairs.lean` proved that the reflected pairs of every slab observable are traces of the kernel, and left
`BrickPairs.SlabPairs`: at all large lattices of the family, the reflected pairs of a combination of smeared words
at the shifts `0, 1, 2` are the pairs of one slab observable at the separations `0, k, 2k`. This file assembles it.

## The generic part (any torus)

* **`flippedCrop_shift`**, **`flipValue_oneSided`**: the pull-back of a slab observable whose window starts at the
  cut is the reflected slab observable on the mirror window. (Their `Time.flipValue` is for a window centred on the
  cut; the pair of a slab with its reflection needs the window on one side.)
* **`form_slab`**, **`form_translate_eq_brickPair`**: for a site cut, the cut form of a slab observable `F` whose
  window starts at the cut, against its translate by `u` steps, is `BrickPairs.brickPair` at separation `u`.

## The family

* `seen_add`: an insertion at a translated site is the insertion on the translated field (their `Family.rotated`
  at the identity).
* `comb`: the combination `Σ c_j F_{W_j}` of the smeared insertions, a continuous function of the field.
  **`pairRe_eq_form`**: the reflected pair of the combination is one cut form (their `Banks.at_cut`, summed).
* **`shift_weight`**, **`stem_shift`**: the smeared insertion of a test moved forward by `j` whole units of time is
  the smeared insertion on the field translated `j·k` steps, `k` the lattice steps per unit of time. The sum over
  the sites is reindexed by the translation; at a site that crosses the seam of the torus both weights vanish,
  because the support of the test lies in positive times below the radius less `j` (`lift_add_nat`).
* **`seen_window`**: an insertion of a test whose support ends two units of time before the radius reads only the
  first `half − 2k` time steps, at all fine lattices (their `Banks.hair` with the window bounded by the support;
  `Family.localO`). `comb_local`.
* **`slabPairs : BrickPairs.SlabPairs`** (the assembly). At all large volumes and, in each, all fine lattices: the
  combination is a slab observable `D` whose window starts at the reflection plane (`Time.selects`), of width
  `half − 2k`; the combinations of the tests moved by one and two units are `D` moved `k` and `2k` steps; the
  three reflected pairs are `brickPair D` at the separations `0, k, 2k`; the period is `2·width + 2k + 2k`.
* **`YangMills.transferForm : TransferForm`** and **`YangMills.quadratureForm : QuadratureForm`**: T7a and T7a-ii
  are theorems. For every family with their history, at all large lattices, the reflected pairs of every
  combination of smeared words at the shifts `0, 1, 2` have a transfer form `Σ w_{mn} μ_nᵘ μ_mᵛ` with `w ≥ 0`
  over spectra whose traces converge to the Wilson partition functions.

## What is not here

* **The excited-state part** (T7c: `ThermalVanishes`, `BrickPairs.SlabThermal`). The bridge
  `SliceTransferBridge` is proved from T7c, which asks that the part of the pair carried by excited states in the
  remaining period be small at all large lattices. With this file the transfer form exists; that its excited part
  is small is a statement about the Wilson partition functions on the torus (ground-state dominance at the torus's
  own time period, uniformly in the mesh: `ThermalByDefect`), and it is open.
* **The gap of the spectra along the family** (`FamilySliceGapInput`): the open mathematics.
* So `SliceTransferBridge` is not proved, no door has lost a hypothesis, and `WordLossContraction` is not reduced.
  What changed: the construction between the kernel and the lattice pairs, which their library does not contain
  (plan fact F5), is now complete; the two statements left on this line are both about partition functions.
* The slab here has width `half − 2k`, the largest that leaves room for the shifts; the remaining period of the
  transfer form is `4k` steps, four units of time. A slab of width fixed by the support of the tests (so that the
  remaining period grows with the volume) would serve T7c better; the padding is transfer steps inside the slab's
  own kernel, so the excited-state part is the same quantity, but this is not proved here.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.SlabPairs

open MeasureTheory Filter Function
open YM YM.Lattice YM.Wilson YM.Cells YM.Slice YM.Slice.Time
open YangMills.BrickPairs YangMills.TimeDefectRoute YangMills.TransferTrace
open scoped Topology

/-! ### A slab on one side of a cut -/

section slab

variable {G : YM.Gauge} {n : YM.Lattice.Side} {m : ℕ}

/-- **The reflection of a window onto its mirror window.** If the cut takes the time `t` to the end of the window
that starts at `t'`, the slices of the reflected field on the window at `t` are the slices of the field on the
window at `t'`, in reverse. (Their `Time.flippedCrop` is the case `t' = t`.) -/
lemma flippedCrop_shift (C : Cut n) (t t' : Per n) (h : level C t = t' + ((m + 1 : ℕ) : Per n))
    (F : Config G n) :
    crop C.pos t m (leaves C.pos (C.pullC G F)) = reverseF (crop C.pos t' m (leaves C.pos F)) := by
  have ht : F = chain C.pos (leaves C.pos F) := ((slice C.pos).left_inv _).symm
  set M := leaves C.pos F with hM
  have hx : leaves C.pos (C.pullC G F) = opposite C M := by
    conv_lhs => rw [ht, mirrors]
    exact (slice C.pos).apply_symm_apply _
  have hs (i : ℕ) : level C (t + i) = t' + (↑(m + 1 : ℕ) : Per n) - i := by
    unfold level; rw [← h]; unfold level; abel
  rw [hx]; apply Prod.ext
  · ext1 i
    have hd : i.val < m + 2 := i.isLt
    simp [crop, opposite, reverseF, hs, Nat.cast_sub (by omega : i.val ≤ m + 1), add_sub_assoc]
  ext1 i
  have hh := i.isLt
  simp [crop, opposite, reverseF, hs, Nat.cast_sub (by omega : i.val ≤ m), add_sub_assoc]; ring_nf

/-- **The pull-back of a slab observable whose window starts at a site cut is the reflected slab observable on the
mirror window**, the one that ends at the cut. -/
lemma flipValue_oneSided (C : Cut n) (h : C.kind = .site) (B : Brick C.pos G n) (F : Config G n) :
    star (B.value C.baseLine (C.pullC G F)) = B.reflect.value (C.baseLine - (B.width : Per n)) F := by
  have he : level C C.baseLine
      = (C.baseLine - ((B.joints + 1 : ℕ) : Per n)) + ((B.joints + 1 : ℕ) : Per n) := by
    rw [level, h, Kind.shift]; push_cast; ring
  unfold Brick.value
  rw [flippedCrop_shift C _ _ he F]; rfl

/-- **The cut form of a slab observable against its translate is its reflected pair.** For a site cut and a slab
observable `D` whose window starts at the cut: the form of `D` moved `u` steps later against `D` is
`brickPair D` at separation `u`, the reflected slab ending at the cut. -/
lemma form_slab (P : Cut n) (hk : P.kind = .site) (D : Brick P.pos G n) (β : ℝ) (u : ℕ) :
    (Cells.form β P (fun U => D.value (P.baseLine + (u : Per n)) U) (D.value P.baseLine)).re
      = brickPair D β (P.baseLine - (D.width : Per n)) u := by
  unfold Cells.form brickPair
  congr 2
  funext U
  rw [flipValue_oneSided P hk D U, mul_comm]
  congr 2
  abel

/-- The same, with the slab observable and its translate given as functions of the field. -/
theorem form_translate_eq_brickPair (P : Cut n) (hk : P.kind = .site) (D : Brick P.pos G n) (β : ℝ) (u : ℕ)
    {F Fu : Config G n → ℂ} (hF : F = D.value P.baseLine)
    (hFu : ∀ U, Fu U = F (translate (offset P.pos (u : Per n)) U)) :
    (Cells.form β P Fu F).re = brickPair D β (P.baseLine - (D.width : Per n)) u := by
  rw [← form_slab P hk D β u, hF]
  congr 2
  funext U
  rw [hFu U, hF, translation]

end slab

/-! ### The smeared insertions of the family -/

section family

open YM.Extraction YM.Extraction.Banks

variable {G : YM.Gauge} (C : YM.Family G) {N p : ℕ}

/-- **An insertion at a translated site is the insertion on the translated field** (their `Family.rotated` at the
identity). -/
lemma seen_add (H : C.Makes) (v : C.book.Token) (hv : C.ref v.1 ≤ N) (o b : Site (C.side N p))
    (U : Config G (C.side N p)) : C.seen v (o + b) U = C.seen v o (translate b U) := by
  have h := C.rotated H hv v.2 1 o b U
  rw [pull_one] at h
  have e1 : ((C.labels.level v.1).act (Signed.ortho 1)) v.2 = v.2 := by
    rw [show (1 : Signed).ortho = 1 from map_one Signed.inclusionO]; simp
  have e2 : affine 1 b o = o + b := by simp [affine]
  rw [e1, e2] at h
  exact h

lemma continuous_stem {a : Axis} (Q : YM.Table.PastTest C.book a) (N p : ℕ) : Continuous (stem C Q N p) := by
  unfold stem
  exact continuous_finsetSum _ fun r _ => elementary C Q r

/-- **The combination of the smeared insertions** of the past tests `W` with the coefficients `c`, on the lattice
`(N, p)`: a function of the field. -/
def comb {a : Axis} {m : ℕ} (W : Fin m → YM.Table.PastTest C.book a) (c : Fin m → ℂ) (N p : ℕ)
    (U : Config G (C.side N p)) : ℂ :=
  ∑ j, c j * stem C (W j) N p U

lemma continuous_comb {a : Axis} {m : ℕ} (W : Fin m → YM.Table.PastTest C.book a) (c : Fin m → ℂ) (N p : ℕ) :
    Continuous (comb C W c N p) := by
  unfold comb
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_stem C (W j) N p)

/-- The cut form of two combinations is the double sum of the cut forms of the smeared insertions. -/
lemma form_comb {a : Axis} {m : ℕ} (β : ℝ) (P : Cut (C.side N p))
    (W V : Fin m → YM.Table.PastTest C.book a) (c : Fin m → ℂ) :
    Cells.form β P (comb C V c N p) (comb C W c N p)
      = ∑ i, ∑ j, star (c i) * c j * Cells.form β P (stem C (V j) N p) (stem C (W i) N p) := by
  unfold Cells.form moment comb
  have hpull : Continuous (P.pullC G) := continuous_pull _ _
  have e : ∀ U : Config G (C.side N p),
      (∑ j, c j * stem C (V j) N p U) * star (∑ i, c i * stem C (W i) N p (P.pullC G U))
        = ∑ i, ∑ j, star (c i) * c j * (stem C (V j) N p U * star (stem C (W i) N p (P.pullC G U))) := by
    intro U
    rw [star_sum, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul']
    ring
  have hint : ∀ i j, Integrable (fun U : Config G (C.side N p) =>
      star (c i) * c j * (stem C (V j) N p U * star (stem C (W i) N p (P.pullC G U)))) (law G _ β) :=
    fun i j => continuous_integrable β (continuous_const.mul
      ((continuous_stem C (V j) N p).mul ((continuous_stem C (W i) N p).comp hpull).star))
  simp_rw [e]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hint i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hint i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]

/-- **The reflected pair of a combination is one cut form**: their `Banks.at_cut` for each pair of tests, summed.
At a lattice fine enough for the tokens of `W` and a volume in which the tests of `W` fit. -/
lemma pairRe_eq_form (H : C.Makes) {m : ℕ} (W V : Fin m → YM.Table.PastTest C.book YM.timeAxis)
    (c : Fin m → ℂ) (hq : ∀ i, C.sufficient N (W i).v) (he : ∀ i, supported C (W i) p) :
    pairRe C (N, p) W V c
      = (Cells.form (C.beta N p) (plane C N p YM.timeAxis) (comb C V c N p) (comb C W c N p)).re := by
  rw [form_comb]
  unfold pairRe latticePair
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [at_cut C (W i) (V j) (hq i) (he i) H]

/-! ### A shift of the test by whole units of time is a translation of the field -/

/-- The centred representative of a time coordinate moved `j` steps forward: it grows by `j`, or wraps once. -/
lemma lift_add_nat {n : Side} (z : Per n) (j : ℕ) :
    (2 * (ZMod.valMinAbs z + (j : ℤ)) ≤ n.val →
        ZMod.valMinAbs (z + (j : Per n)) = ZMod.valMinAbs z + j) ∧
      ((n.val : ℤ) < 2 * (ZMod.valMinAbs z + (j : ℤ)) → j ≤ n.val →
        ZMod.valMinAbs (z + (j : Per n)) = ZMod.valMinAbs z + j - n.val) := by
  have hz := ZMod.valMinAbs_mem_Ioc z
  rw [Set.mem_Ioc] at hz
  constructor
  · intro h
    refine (ZMod.valMinAbs_spec _ _).mpr ⟨?_, Set.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
    push_cast
    simp
  · intro h hj
    refine (ZMod.valMinAbs_spec _ _).mpr ⟨?_, Set.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
    push_cast
    simp

lemma cells_coord {n' : ℕ} (r : Fin n' → Site (C.side N p)) (i : Fin n') (b : Axis) :
    Order.cells C N p r i b = C.S.a N * (lift (r i) b : ℝ) := rfl

/-- **A test moved forward by `j` units of time, read at the sites moved `j·k` steps forward, is the test read at
the sites**, `k` the number of lattice steps per unit of time. On the seam of the torus both vanish: the support
of the test is in positive times, below the radius less `j`. -/
lemma shift_weight (Q : YM.Table.PastTest C.book YM.timeAxis) (s : NNReal) (j : ℕ) (hs : (s : ℝ) = j)
    (hfit : ∀ x ∈ tsupport Q.f, ∀ i, x i YM.timeAxis < C.S.radius p - j)
    (hj : j * (C.S.denominator N).val ≤ (C.side N p).val) (r : Fin Q.n → Site (C.side N p)) :
    Q.f (Order.cells C N p
        (fun i => r i + offset YM.timeAxis ((j * (C.S.denominator N).val : ℕ) : Per (C.side N p)))
          - timeVec Q.n s)
      = Q.f (Order.cells C N p r) := by
  set k := (C.S.denominator N).val with hk
  set τ : Site (C.side N p) := offset YM.timeAxis ((j * k : ℕ) : Per (C.side N p)) with hτ
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (C.S.denominator N).pos
  have hak : C.S.a N * (k : ℝ) = 1 := by
    unfold Schedule.a; rw [← hk]; exact inv_mul_cancel₀ hkpos.ne'
  have hper : C.S.a N * ((C.side N p).val : ℝ) = 2 * C.S.radius p := by
    rw [C.S.span_side N p]; unfold Schedule.radius; ring
  have ha := C.S.a_pos N
  -- the coordinates of the two arguments
  have hother : ∀ (i : Fin Q.n) (b : Axis), b ≠ YM.timeAxis →
      (Order.cells C N p (fun i => r i + τ) - timeVec Q.n s) i b = Order.cells C N p r i b := by
    intro i b hb
    have h1 : (timeVec Q.n (s : ℝ) i) b = 0 := by simp [timeVec, hb]
    have h2 : lift (r i + τ) b = lift (r i) b := by
      unfold lift; rw [Pi.add_apply, hτ, offOffset _ _ hb, add_zero]
    rw [PiLp.sub_apply, PiLp.sub_apply, h1, sub_zero, cells_coord, cells_coord, h2]
  have htime : ∀ i : Fin Q.n,
      (Order.cells C N p (fun i => r i + τ) - timeVec Q.n s) i YM.timeAxis
        = C.S.a N * (lift (r i + τ) YM.timeAxis : ℝ) - j := by
    intro i
    rw [sub_timeVec_time, cells_coord, hs]
  have hlift : ∀ i : Fin Q.n, lift (r i + τ) YM.timeAxis
      = ZMod.valMinAbs (r i YM.timeAxis + ((j * k : ℕ) : Per (C.side N p))) := by
    intro i; unfold lift; rw [Pi.add_apply, hτ, atOffset]
  by_cases hA : ∀ i : Fin Q.n, 2 * (ZMod.valMinAbs (r i YM.timeAxis) + ((j * k : ℕ) : ℤ)) ≤ (C.side N p).val
  · -- no point crosses the seam: the two arguments are equal
    congr 1
    refine PiLp.ext fun i => PiLp.ext fun b => ?_
    by_cases hb : b = YM.timeAxis
    · subst hb
      rw [htime, hlift, (lift_add_nat (r i YM.timeAxis) (j * k)).1 (hA i), cells_coord]
      show C.S.a N * (((ZMod.valMinAbs (r i YM.timeAxis) + ((j * k : ℕ) : ℤ) : ℤ)) : ℝ) - j
        = C.S.a N * ((ZMod.valMinAbs (r i YM.timeAxis) : ℤ) : ℝ)
      push_cast
      linear_combination (j : ℝ) * hak
    · exact hother i b hb
  · -- a point crosses the seam: both vanish
    push_neg at hA
    obtain ⟨i, hi⟩ := hA
    have hc := lift_centers (r i) YM.timeAxis
    have hlr : lift (r i) YM.timeAxis = ZMod.valMinAbs (r i YM.timeAxis) := rfl
    have hiR : ((C.side N p).val : ℝ) < 2 * ((ZMod.valMinAbs (r i YM.timeAxis) : ℝ) + (j : ℝ) * k) := by
      have : (((C.side N p).val : ℤ) : ℝ) < ((2 * (ZMod.valMinAbs (r i YM.timeAxis) + ((j * k : ℕ) : ℤ)) : ℤ) : ℝ) :=
        Int.cast_lt.mpr hi
      push_cast at this
      exact this
    have hcR : 2 * (ZMod.valMinAbs (r i YM.timeAxis) : ℝ) ≤ ((C.side N p).val : ℝ) := by
      have := hc.2; rw [hlr] at this
      exact_mod_cast this
    have hX : C.S.a N * ((C.side N p).val : ℝ)
        < 2 * (C.S.a N * (ZMod.valMinAbs (r i YM.timeAxis) : ℝ)) + 2 * j := by
      have h := mul_lt_mul_of_pos_left hiR ha
      have e : C.S.a N * (2 * ((ZMod.valMinAbs (r i YM.timeAxis) : ℝ) + (j : ℝ) * k))
          = 2 * (C.S.a N * (ZMod.valMinAbs (r i YM.timeAxis) : ℝ)) + 2 * j := by
        linear_combination (2 * (j : ℝ)) * hak
      linarith
    have h1 : Q.f (Order.cells C N p r) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
      have hf := hfit _ hmem i
      rw [cells_coord, hlr] at hf
      linarith
    have h2 : Q.f (Order.cells C N p (fun i => r i + τ) - timeVec Q.n s) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
      have hp := Q.past _ hmem i
      change 0 < (Order.cells C N p (fun i => r i + τ) - timeVec Q.n s) i YM.timeAxis at hp
      rw [htime, hlift, (lift_add_nat (r i YM.timeAxis) (j * k)).2 hi hj] at hp
      push_cast at hp
      have e2 : C.S.a N * ((ZMod.valMinAbs (r i YM.timeAxis) : ℝ) + (j : ℝ) * k - ((C.side N p).val : ℝ)) - j
          = C.S.a N * (ZMod.valMinAbs (r i YM.timeAxis) : ℝ) - 2 * C.S.radius p := by
        linear_combination (j : ℝ) * hak - hper
      rw [e2] at hp
      have h3 := mul_le_mul_of_nonneg_left hcR ha.le
      have hrad := C.S.radius_pos p
      linarith
    rw [h1, h2]

/-- The smeared insertion of a shifted test, written on the points of the test itself. -/
lemma stem_shiftTest (Q : YM.Table.PastTest C.book YM.timeAxis) (s : NNReal) (U : Config G (C.side N p)) :
    stem C (shiftTest s Q) N p U
      = ∑ r : Fin Q.n → Site (C.side N p),
          (((C.S.a N : ℂ) ^ (4 * Q.n)) * Q.f (Order.cells C N p r - timeVec Q.n s))
            * ∏ i, C.seen (Q.v i) (r i) U := rfl

/-- **The smeared insertion of a test moved forward by `j` units of time is the smeared insertion on the field
translated `j·k` steps.** -/
lemma stem_shift (H : C.Makes) (Q : YM.Table.PastTest C.book YM.timeAxis) (hq : C.sufficient N Q.v)
    (s : NNReal) (j : ℕ) (hs : (s : ℝ) = j)
    (hfit : ∀ x ∈ tsupport Q.f, ∀ i, x i YM.timeAxis < C.S.radius p - j)
    (hj : j * (C.S.denominator N).val ≤ (C.side N p).val) (U : Config G (C.side N p)) :
    stem C (shiftTest s Q) N p U
      = stem C Q N p (translate
          (offset YM.timeAxis ((j * (C.S.denominator N).val : ℕ) : Per (C.side N p))) U) := by
  rw [stem_shiftTest]
  unfold stem
  rw [← Equiv.sum_comp (Equiv.addRight (fun _ : Fin Q.n =>
      offset YM.timeAxis ((j * (C.S.denominator N).val : ℕ) : Per (C.side N p))))
    (fun r => (((C.S.a N : ℂ) ^ (4 * Q.n)) * Q.f (Order.cells C N p r - timeVec Q.n s))
            * ∏ i, C.seen (Q.v i) (r i) U)]
  refine Finset.sum_congr rfl fun r _ => ?_
  show (((C.S.a N : ℂ) ^ (4 * Q.n)) * Q.f (Order.cells C N p
        (fun i => r i + offset YM.timeAxis ((j * (C.S.denominator N).val : ℕ) : Per (C.side N p)))
          - timeVec Q.n s))
      * ∏ i, C.seen (Q.v i)
          (r i + offset YM.timeAxis ((j * (C.S.denominator N).val : ℕ) : Per (C.side N p))) U
    = base C Q N p r _
  unfold base weightValue
  rw [shift_weight C Q s j hs hfit hj r]
  congr 1
  exact Finset.prod_congr rfl fun i _ => seen_add C H (Q.v i) (hq i) (r i) _ U

/-! ### The time window of the smeared insertion -/

/-- **An insertion of a test whose support ends two units of time before the radius reads only the first
`half − 2k` time steps**, at all fine lattices. Their `Banks.hair` with the window bounded by the support of the
test: an insertion reads a fixed stencil of lattice offsets around its site (`Family.localO`), whose reach in
physical units shrinks with the mesh. -/
lemma seen_window {a : Axis} (f : YM.Extraction.Order) (Q : YM.Table.PastTest C.book a) (p : ℕ)
    (i : Fin Q.n) {t : ℝ} (ht : 0 < t)
    (hg : ∀ x ∈ tsupport Q.f, t ≤ x i a ∧ x i a ≤ C.S.radius p - 2 - t) :
    ∀ᶠ j in atTop, ∀ r, weightValue C Q (f.mesh j) p r ≠ 0 →
      LocalOn {x : Site (C.side (f.mesh j) p) |
          (x a - 0).val < (plane C (f.mesh j) p a).half.val - 2 * (C.S.denominator (f.mesh j)).val}
        (C.seen (Q.v i) (r i)) := by
  have hh (u : Cover) : ∀ᶠ j : ℕ in atTop, C.S.a (f.mesh j) * |(u a : ℝ)| < t := by
    have he : Tendsto (fun j => C.S.a (f.mesh j) * |(u a : ℝ)|) atTop (𝓝 0) := by
      simpa only [zero_mul, Function.comp_apply] using
        ((C.S.shrinks.comp f.mesh.cofinal).mul_const |(u a : ℝ)|)
    exact he.eventually (gt_mem_nhds ht)
  filter_upwards [eventually_all_finset (C.localSection (Q.v i).1).stencil |>.mpr (fun u _ => hh u)]
    with j hi x hq
  have he := hg (Order.cells C (f.mesh j) p x) (subset_closure hq)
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
  have hz : (((lift (x i) a + u a : ℤ)) : ℝ) = ((lift (x i) a : ℤ) : ℝ) + u a := Int.cast_add ..
  change t ≤ C.S.a (f.mesh j) * ((lift (x i) a : ℤ) : ℝ) ∧
    C.S.a (f.mesh j) * ((lift (x i) a : ℤ) : ℝ) ≤ C.S.radius p - 2 - t at he
  have ht' : C.S.a (f.mesh j) * |(u a : ℝ)| < t := hi u hu
  rw [← abs_of_pos hpos, ← abs_mul, abs_lt] at ht'
  rw [hb] at he
  have e' : C.S.a (f.mesh j) * (((lift (x i) a + u a : ℤ)) : ℝ)
      = C.S.a (f.mesh j) * ((lift (x i) a : ℤ) : ℝ) + C.S.a (f.mesh j) * (u a : ℝ) := by rw [hz]; ring
  have hw1 : (0 : ℝ) < ((lift (x i) a + u a : ℤ) : ℝ) := by
    have h0 : 0 < C.S.a (f.mesh j) * (((lift (x i) a + u a : ℤ)) : ℝ) := by rw [e']; linarith [he.1, ht'.1]
    exact (mul_pos_iff_of_pos_left hpos).mp h0
  have hw2 : ((lift (x i) a + u a : ℤ) : ℝ)
      < ((plane C (f.mesh j) p a).half.val : ℝ) - 2 * ((C.S.denominator (f.mesh j)).val : ℝ) := by
    by_contra hcon
    have h3 := mul_le_mul_of_nonneg_left (not_lt.mp hcon) hpos.le
    have e : C.S.a (f.mesh j) * (((plane C (f.mesh j) p a).half.val : ℝ)
          - 2 * ((C.S.denominator (f.mesh j)).val : ℝ))
        = C.S.a (f.mesh j) * ((plane C (f.mesh j) p a).half.val : ℝ) - 2 := by
      linear_combination (-2 : ℝ) * hak
    linarith [he.2, ht'.2]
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

/-- A combination of smeared insertions reads a set of sites that each of its insertions reads. -/
lemma comb_local {a : Axis} {m : ℕ} (W : Fin m → YM.Table.PastTest C.book a) (c : Fin m → ℂ)
    (X : Set (Site (C.side N p)))
    (hloc : ∀ (j : Fin m) (i : Fin (W j).n) (r : Fin (W j).n → Site (C.side N p)),
      weightValue C (W j) N p r ≠ 0 → LocalOn X (C.seen ((W j).v i) (r i))) :
    LocalOn X (comb C W c N p) := by
  intro U V hUV
  unfold comb stem
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold base
  by_cases h0 : weightValue C (W j) N p r = 0
  · rw [h0]; simp
  · congr 1
    exact Finset.prod_congr rfl fun i _ => hloc j i r h0 U V hUV

/-! ### The assembly -/

/-- A point of the support of a test, moved by `s` in time, is in the support of the shifted test. -/
lemma mem_tsupport_shiftTest (Q : YM.Table.PastTest C.book YM.timeAxis) (s : NNReal)
    {x : YM.Points Q.n} (hx : x ∈ tsupport Q.f) :
    x + timeVec Q.n s ∈ tsupport (shiftTest s Q).f := by
  have h : tsupport (shiftTest s Q).f
      = (Homeomorph.subRight (timeVec Q.n (s : ℝ))) ⁻¹' tsupport Q.f :=
    tsupport_comp_eq_preimage Q.f (Homeomorph.subRight (timeVec Q.n (s : ℝ)))
  rw [h]
  show x + timeVec Q.n s - timeVec Q.n s ∈ tsupport Q.f
  rw [add_sub_cancel_right]
  exact hx

/-- **The reflected pairs of the family are the pairs of one slab observable** (`BrickPairs.SlabPairs`). At all
large volumes and, in each, all fine lattices: the combination of the smeared insertions reads only the first
`half − 2k` time steps after the reflection plane (`seen_window`), so it is a slab observable `D` whose window
starts at the plane (`Time.selects`); the combination of the tests moved forward by one and two units of time is
`D` moved `k` and `2k` steps later (`stem_shift`); the reflected pair is the cut form (`pairRe_eq_form`), which is
the pair of `D` (`form_translate_eq_brickPair`). The period is `2·width + 2k + 2k`. -/
theorem slabPairs : SlabPairs := by
  intro g hg C hm o S F m W c
  rw [Order.fused, Order.late]
  have hs1r : ((TimeDefectRoute.half + TimeDefectRoute.half : NNReal) : ℝ) = ((1 : ℕ) : ℝ) := by
    rw [NNReal.coe_add]; simp [TimeDefectRoute.half]; norm_num
  have hs2r : ((TimeDefectRoute.half + TimeDefectRoute.half + (TimeDefectRoute.half + TimeDefectRoute.half) : NNReal) : ℝ) = ((2 : ℕ) : ℝ) := by
    rw [NNReal.coe_add, NNReal.coe_add]; simp [TimeDefectRoute.half]; norm_num
  -- the volume: the tests and their shifts by two fit, and the radius is at least three
  have hp1 : ∀ᶠ k in atTop, ∀ i, suitable C.S (o.per k) (W i).f :=
    eventually_all.mpr fun i => o.per.cofinal.eventually (reading C.S (W i).f)
  have hp2 : ∀ᶠ k in atTop, ∀ i,
      suitable C.S (o.per k) (shiftTest (TimeDefectRoute.half + TimeDefectRoute.half + (TimeDefectRoute.half + TimeDefectRoute.half)) (W i)).f :=
    eventually_all.mpr fun i => o.per.cofinal.eventually
      (reading C.S (shiftTest (TimeDefectRoute.half + TimeDefectRoute.half + (TimeDefectRoute.half + TimeDefectRoute.half)) (W i)).f)
  have hp3 : ∀ᶠ k in atTop, (3 : ℝ) ≤ C.S.radius (o.per k) :=
    o.per.cofinal.eventually (C.S.radius_diverges.eventually (eventually_ge_atTop 3))
  filter_upwards [hp1, hp2, hp3] with k h1 h2 h3
  -- the margins of every test and every point
  have hmargin : ∀ (i : Fin m) (l : Fin (W i).n), ∃ t : ℝ, 0 < t ∧ ∀ x ∈ tsupport (W i).f,
      t ≤ x l YM.timeAxis ∧ x l YM.timeAxis ≤ C.S.radius (o.per k) - 2 - t := by
    intro i l
    obtain ⟨r, hr, hgr⟩ := limits_test C (W i) (o.per k) (h1 i) (i := l)
    obtain ⟨r', hr', hgr'⟩ :=
      limits_test C (shiftTest (TimeDefectRoute.half + TimeDefectRoute.half + (TimeDefectRoute.half + TimeDefectRoute.half)) (W i)) (o.per k) (h2 i) (i := l)
    refine ⟨min r r', lt_min hr hr', fun x hx => ⟨(min_le_left _ _).trans (hgr x hx).1, ?_⟩⟩
    have hx' := mem_tsupport_shiftTest C (W i) (TimeDefectRoute.half + TimeDefectRoute.half + (TimeDefectRoute.half + TimeDefectRoute.half)) hx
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
    linarith [min_le_right r r']
  -- the mesh: fine enough for the tokens, and every insertion inside the window
  have hm1 : ∀ᶠ j in atTop, ∀ i, C.sufficient (o.mesh j) (W i).v :=
    eventually_all.mpr fun i => eventually_all.mpr fun l =>
      o.mesh.cofinal.eventually (eventually_ge_atTop (C.ref ((W i).v l).1))
  have hm2 : ∀ᶠ j in atTop, ∀ (i : Fin m) (l : Fin (W i).n) (r : Fin (W i).n → Site (C.side (o.mesh j) (o.per k))),
      weightValue C (W i) (o.mesh j) (o.per k) r ≠ 0 →
        LocalOn {x : Site (C.side (o.mesh j) (o.per k)) |
            (x YM.timeAxis - 0).val < (plane C (o.mesh j) (o.per k) YM.timeAxis).half.val
              - 2 * (C.S.denominator (o.mesh j)).val}
          (C.seen ((W i).v l) (r l)) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun l => ?_
    obtain ⟨t, ht, hg⟩ := hmargin i l
    exact seen_window C o (W i) (o.per k) l ht hg
  filter_upwards [hm1, hm2] with j hsuf hloc
  -- the lattice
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
  have hlocal : LocalOn {x : Site (C.side (o.mesh j) (o.per k)) | (x YM.timeAxis - 0).val < m' + 1}
      (comb C W c (o.mesh j) (o.per k)) := by
    rw [← hm']
    exact comb_local C W c _ (fun i l r h0 => hloc i l r h0)
  obtain ⟨D, hDw, hD⟩ := Time.selects (a := YM.timeAxis) (comb C W c (o.mesh j) (o.per k))
    (continuous_comb C W c (o.mesh j) (o.per k)) 0 hlt hlocal
  -- the shifted combinations are translates
  have hfit : ∀ (n' : ℕ), n' ≤ 2 → ∀ (i : Fin m) (x : YM.Points (W i).n), x ∈ tsupport (W i).f →
      ∀ l, x l YM.timeAxis < C.S.radius (o.per k) - n' := by
    intro n' hn' i x hx l
    obtain ⟨t, ht, hg⟩ := hmargin i l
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
    2 * (C.S.denominator (o.mesh j)).val, ?_, ?_, ?_, ?_⟩
  · show 2 * D.width + (2 * (C.S.denominator (o.mesh j)).val + 2 * (C.S.denominator (o.mesh j)).val)
      = (C.side (o.mesh j) (o.per k)).val
    rw [hDw]; omega
  · exact hpair0.trans e0
  · exact hpair1.trans e1
  · exact hpair2.trans e2

end family

end YangMills.SlabPairs

namespace YangMills

open BrickPairs TransferTrace TimeDefectRoute

/-- **T7a, proved.** At all large lattices of a family with their history, the reflected pairs of every combination
of smeared words at the shifts `0, 1, 2` have a transfer form `Σ w_{mn} μ_nᵘ μ_mᵛ` with `w ≥ 0` over spectra whose
traces converge to the Wilson partition functions. -/
theorem transferForm : TransferForm := transferForm_of_slabPairs SlabPairs.slabPairs

/-- **T7a-ii, proved**: the reflected pairs are limits of normalised traces of quadrature matrices. -/
theorem quadratureForm : QuadratureForm := quadratureForm_of_slabPairs SlabPairs.slabPairs

end YangMills
