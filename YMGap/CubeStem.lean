import YMGap.CubeOrbitSlab

/-!
# A test moved by a cube move has the insertion of the test on the pulled-back lattice (2026-11-20)

## Where this comes from

Step S3a″ of `CubeSkeleton`: `stem (g · W) U = stem W (pull g 0 U)` at large lattices. Their smeared insertion is
`Banks.stem C Q N p U = Σ_r a^{4n} f(cells r) ∏ᵢ seen(vᵢ)(rᵢ) U`. Reindex the sites by `r = g · r'`: the local
observables move as their `Family.rotated` says (as in their `LatticeFamily.oriented`); the cells move as the points,
`place (g · y) = g · place y`, except where a flipped coordinate sits on the seam `2 y = n` of the torus (the symmetric
lift `ZMod.valMinAbs` is not odd there); and at the seam both sides vanish, since a point with a coordinate `± L/2`
is outside their box `Inside` and the test is `suitable` (supported in it) at large volume.

## What is here

`neg_seam`, `seam_coord`, **`place_act`**, **`weightValue_move`**, **`stem_move`** (one lattice), **`stem_moveTest_of`**
(along the family: the condition holds eventually, by their `reading` and the mesh).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.CubeSkeleton

open MeasureTheory Filter Function
open YM YM.Lattice YM.Wilson YM.Extraction YM.Extraction.Banks YangMills.CubeLattice YangMills.ParitySwap
open scoped Topology

variable {G : YM.Gauge} (C : YM.Family G) {N p : ℕ}

lemma neg_seam {n : ℕ} [NeZero n] (y : ZMod n) (h : 2 * y.val = n) : -y = y := by
  have h2 : y + y = 0 := by
    have : ((2 * y.val : ℕ) : ZMod n) = 0 := by rw [h]; exact ZMod.natCast_self n
    rw [Nat.cast_mul, ZMod.natCast_zmod_val] at this
    push_cast at this
    rw [two_mul] at this
    exact this
  exact neg_eq_of_add_eq_zero_left h2

/-- A coordinate on the seam is placed at `± radius`, i.e. at the radius. -/
lemma seam_coord (y : Site (C.side N p)) (k : Axis) (h : 2 * (y k).val = (C.side N p).val) :
    (C.S.place y : E4) k = C.S.radius p := by
  have hm := (ZMod.valMinAbs_mul_two_eq_iff (y k)).mpr h
  show C.S.a N * ((ZMod.valMinAbs (y k) : ℤ) : ℝ) = C.S.radius p
  have hr : ((ZMod.valMinAbs (y k) : ℤ) : ℝ) = ((C.side N p).val : ℝ) / 2 := by
    have : ((ZMod.valMinAbs (y k) * 2 : ℤ) : ℝ) = (((C.side N p).val : ℤ) : ℝ) := by exact_mod_cast hm
    push_cast at this
    linarith
  rw [hr, Schedule.radius, ← C.S.span_side N p]
  ring

/-- **The cells move as the points off the seam.** -/
lemma place_act (s : Signed) (y : Site (C.side N p))
    (hy : ∀ k, s.flip k = true → 2 * (y k).val ≠ (C.side N p).val) :
    C.S.place (s.act y) = Ortho.move s.ortho (C.S.place y) := by
  rw [Signed.ortho_move]
  apply PiLp.ext
  intro j
  obtain ⟨k, rfl⟩ := s.perm.surjective j
  show C.S.a N * ((ZMod.valMinAbs ((s.act y) (s.perm k)) : ℤ) : ℝ)
    = s.act (fun i => C.S.a N * ((ZMod.valMinAbs (y i) : ℤ) : ℝ)) (s.perm k)
  rw [Signed.act_at, Signed.act_at]
  cases hf : s.flip k
  · simp
  · simp only [if_true]
    rw [ZMod.valMinAbs_neg_of_ne_half (hy k hf)]
    push_cast
    ring

/-- **The weight of a moved test at the moved sites is the weight of the test**, for a test supported in the box. -/
lemma weightValue_move (W : YM.Table.PastTest C.book YM.timeAxis) (s : Signed) (hs : Spatial s)
    (hsuit : suitable C.S p W.f) (r : Fin W.n → Site (C.side N p)) :
    weightValue C (moveTest s hs W) N p (fun i => affine s 0 (r i)) = weightValue C W N p r := by
  show W.f (pmove s⁻¹.ortho W.n (points fun i => C.S.place (affine s 0 (r i))))
    = W.f (points fun i => C.S.place (r i))
  have hzero : ∀ x : Points W.n, x ∉ Inside C.S p W.n → W.f x = 0 := by
    intro x hx
    by_contra h0
    exact hx (hsuit (subset_tsupport _ h0))
  by_cases hgood : ∀ i k, s.flip k = true → 2 * (r i k).val ≠ (C.side N p).val
  · have e : (points fun i => C.S.place (affine s 0 (r i)) : Points W.n)
        = pmove s.ortho W.n (points fun i => C.S.place (r i)) := by
      rw [pmove_apply]
      apply PiLp.ext
      intro i
      simp only [affine, add_zero]
      show C.S.place (s.act (r i)) = Ortho.move s.ortho (C.S.place (r i))
      exact place_act C s (r i) (hgood i)
    rw [e, pmove_inv]
  · push Not at hgood
    obtain ⟨i, k, hk, hseam⟩ := hgood
    have hB : (points fun i => C.S.place (r i) : Points W.n) ∉ Inside C.S p W.n := by
      intro hin
      have := (hin i k).2
      change (C.S.place (r i) : E4) k < C.S.radius p at this
      rw [seam_coord C (r i) k hseam] at this
      exact lt_irrefl _ this
    have hA : pmove s⁻¹.ortho W.n (points fun i => C.S.place (affine s 0 (r i))) ∉ Inside C.S p W.n := by
      intro hin
      have h1 := hin i k
      rw [pmove_apply] at h1
      change -(C.S.radius p) < (Ortho.move s⁻¹.ortho (C.S.place (affine s 0 (r i))) : E4) k ∧
        (Ortho.move s⁻¹.ortho (C.S.place (affine s 0 (r i))) : E4) k < C.S.radius p at h1
      rw [Signed.ortho_move] at h1
      have hkk : k = (s⁻¹).perm (s.perm k) := by simp
      have hv : (C.S.place (affine s 0 (r i)) : E4) (s.perm k) = C.S.radius p := by
        have e2 : affine s 0 (r i) = s.act (r i) := by simp [affine]
        rw [e2]
        show C.S.a N * ((ZMod.valMinAbs ((s.act (r i)) (s.perm k)) : ℤ) : ℝ) = C.S.radius p
        rw [Signed.act_at, hk, if_pos rfl, neg_seam _ hseam]
        exact seam_coord C (r i) k hseam
      have hc : (WithLp.toLp 2 ((s⁻¹).act (WithLp.ofLp (C.S.place (affine s 0 (r i))))) : E4) k
          = if (s⁻¹).flip (s.perm k) then -C.S.radius p else C.S.radius p := by
        show ((s⁻¹).act (WithLp.ofLp (C.S.place (affine s 0 (r i))))) k = _
        conv_lhs => rw [hkk]
        rw [Signed.act_at]
        show (if (s⁻¹).flip (s.perm k) then -(C.S.place (affine s 0 (r i)) : E4) (s.perm k)
          else (C.S.place (affine s 0 (r i)) : E4) (s.perm k)) = _
        rw [hv]
      rw [hc] at h1
      split_ifs at h1 <;> linarith [h1.1, h1.2]
    rw [hzero _ hA, hzero _ hB]

/-- **One lattice: the insertion of a moved test is the insertion on the pulled-back lattice.** -/
theorem stem_move (H : C.Makes) (W : YM.Table.PastTest C.book YM.timeAxis) (s : Signed) (hs : Spatial s)
    (hsuit : suitable C.S p W.f) (hsuf : C.sufficient N W.v) (U : Config G (C.side N p)) :
    stem C (moveTest s hs W) N p U = stem C W N p (pull s 0 U) := by
  unfold stem
  have hinj : Function.Injective (fun (r : Fin W.n → Site (C.side N p)) i => affine s 0 (r i)) := by
    intro r r' h
    funext i
    have := congrFun h i
    simp only [affine, add_zero] at this
    exact s.act_injective this
  have hbij := (Finite.injective_iff_surjective.mp hinj)
  show ∑ r : Fin W.n → Site (C.side N p), base C (moveTest s hs W) N p r U = _
  refine (Fintype.sum_bijective _ ⟨hinj, hbij⟩ (fun r => base C W N p r (pull s 0 U))
    (fun r => base C (moveTest s hs W) N p r U) fun r => ?_).symm
  unfold base
  have hw := weightValue_move C W s hs hsuit r
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl hw.symm)
    (Finset.prod_congr rfl fun i _ => (C.rotated H (hsuf i) (W.v i).2 s (r i) 0 U).symm)

open YangMills.CubeChessboard YangMills.CubeSchwarz in
/-- **Along the family: a test moved by a cube move has the insertion of the test on the pulled-back lattice**, at all
large lattices (the volume makes the tests `suitable`, their `reading`; the mesh makes them `sufficient`). -/
theorem stem_moveTest_of (H : C.Makes) (o : YM.Extraction.Order) {m : ℕ}
    (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) :
    ∀ᶠ x in o.fuse, ∀ (h : CubeChessboard.Cube) (i : Fin m) (U : Config G (C.side x.1 x.2)),
      stem C (moveTest h.val (cube_spatial h) (W i)) x.1 x.2 U = stem C (W i) x.1 x.2 (pull h.val 0 U) := by
  rw [Order.fused, Order.late]
  have hp1 : ∀ᶠ k in atTop, ∀ i, suitable C.S (o.per k) (W i).f :=
    eventually_all.mpr fun i => o.per.cofinal.eventually (reading C.S (W i).f)
  filter_upwards [hp1] with k h1
  have hm1 : ∀ᶠ j in atTop, ∀ i, C.sufficient (o.mesh j) (W i).v :=
    eventually_all.mpr fun i => eventually_all.mpr fun l =>
      o.mesh.cofinal.eventually (eventually_ge_atTop (C.ref ((W i).v l).1))
  filter_upwards [hm1] with j hsuf
  intro h i U
  exact stem_move C H (W i) h.val (cube_spatial h) (h1 i) (hsuf i) U

end YangMills.CubeSkeleton
