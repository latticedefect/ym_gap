import YMGap.ReflectionSchwarz
import YMGap.Translation
import YMGap.TomboulisYaffe
import WilsonBridge

/-!
# The Tomboulis–Yaffe doubling on the joined lattice (2026-11-18)

Tom, 2026-11-18: "Yes, build it" (the doubling, on the lattice that is the public one and theirs at once, the closing
left open). The public lattice (`Configuration g l`, `wilsonLaw`) and theirs (`YM.Wilson.Config g.core l`,
`YM.Wilson.law`) are one (`WilsonBridge.law_eq`); the Wilson loops here are their `travel` along their walks, the
reflection positivity is the public one (`HalfEnergy`, `ReflectionSchwarz`).

## The step

A rectangle `R × T` in the plane (`i`, time), its bottom leg in the reflection plane `t = 0`, `T ≤ L` on the torus of
side `2 L`. Its holonomy is `b · z`, `b` the bottom leg (shared links), `z` the rest (positive links). With
`c_{αβ} = b_{αβ}/d`, `A_{αβ} = O · z_{βα}`, the Wilson loop with an insertion `O` is `O · W = Σ c_{αβ} A_{αβ}`, and
`Σ |c_{αβ}|² = 1/d` (`b` unitary). The Schwarz inequality (`schwarz_sum_one`) gives
`|E[O W]|² ≤ (1/d) Σ Re E[A_{αβ} · conj (A_{αβ} ∘ θ)] = Re E[O · conj (O ∘ θ) · (1/d) tr (z (θz)⁻¹)]`, and `z (θz)⁻¹` is the
holonomy of the doubled rectangle `R × 2T` (the reflection of a walk is the walk with its time steps flipped,
`travel_reflectConfig`).

## What is here

* Walks: `usedLinks`, `travel_congr` (a holonomy reads only the links its walk uses), `stop_replicate`,
  `mem_usedLinks_replicate`; the rectangle split as bottom leg and `restWalk`, its time flip `flipT`, the doubled walk.
* `bottom_fixed`, `rest_half`: the bottom leg reads shared links, the rest reads shared and positive links (`T ≤ L`).
* `reflectConfig_eq_pull`: the public time reflection is their `pull` by `Signed.mirror timeAxis`;
  `travel_reflectConfig`.
* `row_norm_sq`, `norm_entry_le_one`, `sum_norm_sq`: the rows of a unitary matrix; `trace_doubled`.
* **`doubling_step`**: `|E[O · W(R × T)]|² ≤ Re E[O · conj (O ∘ θ) · W(R × 2T)]`, with an insertion `O` of the shared and
  positive links, for any Haar probability invariant under inversion.
* `coreHaar` (their Haar measure at the public type), `law_coreHaar`, `moment_rect`; `integral_rect_corner` (the corner
  does not matter, by `Translation.integral_wilsonLaw_shiftConfig`); `integral_rect_perm` (axis permutations, by their
  `moment_pull`); `rect_reverse` (the rectangle walked backwards is the conjugate); `loopValue_symm` (the two legs
  are interchangeable).
* **`time_doubling`**, **`space_doubling`** (the space direction through the axis symmetry):
  `|⟨W(R × T)⟩|² ≤ |⟨W(R × 2T)⟩|` and `≤ |⟨W(2R × T)⟩|`.
* **`chessboard`**, **`chessboard_rpow`**: for `n = 2 L = 2^p R = 2^q T`, `|⟨W(R × T)⟩| ≤ |⟨W(n × n)⟩|^{R T / n²}`.
* **`rect_filled`**: the rectangle that fills the plane is `(1/d) tr (Q P Q⁻¹ P⁻¹)`, `Q`, `P` the two winding loops through
  its corner.
* `TYFilled` (**open**): the Tomboulis–Yaffe inequality for the filled plane, `|⟨W(n × n)⟩| ≤ 2 (1 − ⟨F^{[0]}[V]⟩)`.
  **`tyInequality_of_filled`**, **`tyInequality_iff_filled`**: on the cubic torus of even side,
  `TomboulisYaffe.TYInequality` (every rectangle in the plane of the vortex) is equivalent to `TYFilled`.

## What is not here

`TYFilled`. The doubling reduces Theorem 2 of Kanazawa to its own case at the filled plane, and the reduction goes both
ways, so nothing is lost and nothing is gained about the closing: it is the statement that the commutator of the two
winding loops through one point has expectation at most `2 (1 − ⟨F^{[0]}⟩)`. Kanazawa's proof carries the vortex
projection `F^{[m]}[V]` through the doubling (`doubling_step` takes the insertion), and merges the vortex with its
reflection by Lemma 1 at each step; that merging, with a Wilson loop present, is not written here (on the public
lattice `TwistedTrace.twistedLoop_add_coboundary` is the change of variables it needs). At the end of that chain the
loop is again `(1/d) tr (Q P Q⁻¹ P⁻¹)`, now with the projection inserted (`TomboulisYaffe.lean`, "The closing").

`WordLossContraction` is not reduced by this file. The chessboard bounds Wilson loops (confinement), not the gap.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.WilsonDoubling

open MeasureTheory YM.Lattice
open scoped BigOperators ComplexConjugate

/-! ## The links a walk reads -/

section Walks

variable {R : Type*} [AddCommGroup R] [One R]

/-- The links a walk reads, in order. -/
def usedLinks (x : YM.Four R) : YM.Lattice.Walk → List (YM.Lattice.Edge (YM.Four R))
  | [] => []
  | d :: w => d.used x :: usedLinks (x + d.vec) w

lemma travel_congr {K : Type*} [Group K] {U V : Links R K} (x : YM.Four R) (w : YM.Lattice.Walk)
    (h : ∀ e ∈ usedLinks x w, U e = V e) : travel U x w = travel V x w := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih =>
    simp only [travel]
    have hd : U (d.used x) = V (d.used x) := h _ List.mem_cons_self
    rw [ih (x + d.vec) fun e he => h e (List.mem_cons_of_mem _ he)]
    unfold YM.Lattice.Step.read
    rw [hd]

lemma usedLinks_append (x : YM.Four R) (a b : YM.Lattice.Walk) :
    usedLinks x (a ++ b) = usedLinks x a ++ usedLinks (stop x a) b := by
  induction a generalizing x <;> simp_all [usedLinks, stop]

lemma stop_replicate (x : YM.Four R) (n : ℕ) (d : YM.Lattice.Step) :
    stop x (List.replicate n d) = x + n • d.vec := by
  induction n generalizing x with
  | zero => simp [stop]
  | succ n ih =>
    rw [List.replicate_succ, stop, ih, succ_nsmul']
    abel

lemma mem_usedLinks_replicate {x : YM.Four R} {n : ℕ} {d : YM.Lattice.Step} {e : YM.Lattice.Edge (YM.Four R)}
    (h : e ∈ usedLinks x (List.replicate n d)) : ∃ k < n, e = d.used (x + k • d.vec) := by
  induction n generalizing x with
  | zero => simp [usedLinks] at h
  | succ n ih =>
    rw [List.replicate_succ, usedLinks, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨0, Nat.succ_pos _, by simpa using h⟩
    · obtain ⟨k, hk, rfl⟩ := ih h
      refine ⟨k + 1, Nat.succ_lt_succ hk, ?_⟩
      rw [succ_nsmul', add_assoc]

end Walks

/-! ## The rectangle in the plane (`i`, time) -/

/-- The rest of the rectangle after its bottom leg: up `T`, back `R`, down `T`. -/
def restWalk (i : Axis) (R T : ℕ) : YM.Lattice.Walk :=
  List.replicate T (posDir timeAxis) ++ List.replicate R (negDir i) ++ List.replicate T (negDir timeAxis)

lemma rectWalk_eq (i : Axis) (R T : ℕ) :
    YangMills.TomboulisYaffe.rectWalk i timeAxis R T = List.replicate R (posDir i) ++ restWalk i R T := by
  simp [YangMills.TomboulisYaffe.rectWalk, restWalk, List.append_assoc]

/-- The time flip of a step. -/
def flipT (d : YM.Lattice.Step) : YM.Lattice.Step := d.rotate (YM.Signed.mirror timeAxis)

lemma flipT_pos_time : flipT (posDir timeAxis) = negDir timeAxis := by
  simp [flipT, YM.Lattice.Step.rotate, YM.Signed.mirror, posDir, negDir]

lemma flipT_neg_time : flipT (negDir timeAxis) = posDir timeAxis := by
  simp [flipT, YM.Lattice.Step.rotate, YM.Signed.mirror, posDir, negDir]

lemma flipT_pos {i : Axis} (hi : i ≠ timeAxis) : flipT (posDir i) = posDir i := by
  simp [flipT, YM.Lattice.Step.rotate, YM.Signed.mirror, posDir, Ne.symm hi]

lemma flipT_neg {i : Axis} (hi : i ≠ timeAxis) : flipT (negDir i) = negDir i := by
  simp [flipT, YM.Lattice.Step.rotate, YM.Signed.mirror, negDir, Ne.symm hi]

/-- The rest, flipped in time: down `T`, back `R`, up `T`. -/
lemma rest_map_flipT {i : Axis} (hi : i ≠ timeAxis) (R T : ℕ) :
    (restWalk i R T).map flipT = List.replicate T (negDir timeAxis) ++ List.replicate R (negDir i)
      ++ List.replicate T (posDir timeAxis) := by
  simp [restWalk, List.map_replicate, flipT_pos_time, flipT_neg_time, flipT_neg hi]

/-- The flipped rest, walked backwards: down `T`, forward `R`, up `T`. -/
lemma reverse_flipped {i : Axis} (hi : i ≠ timeAxis) (R T : ℕ) :
    reverse ((restWalk i R T).map flipT) = List.replicate T (negDir timeAxis) ++ List.replicate R (posDir i)
      ++ List.replicate T (posDir timeAxis) := by
  rw [rest_map_flipT hi]
  simp [reverse, List.reverse_append, List.reverse_replicate, List.map_replicate, List.append_assoc]

variable {l : ℕ+}

lemma stop_rest (i : Axis) (x : Site l) (R T : ℕ) :
    stop (x + R • YM.Lattice.step i) (restWalk i R T) = x := by
  simp only [restWalk, stop_append, stop_replicate, YM.Lattice.Step.vec_pos, YM.Lattice.Step.vec_neg, smul_neg]
  abel

lemma stop_flipped {i : Axis} (hi : i ≠ timeAxis) (x : Site l) (R T : ℕ) :
    stop (x + R • YM.Lattice.step i) ((restWalk i R T).map flipT) = x := by
  rw [rest_map_flipT hi]
  simp only [stop_append, stop_replicate, YM.Lattice.Step.vec_pos, YM.Lattice.Step.vec_neg, smul_neg]
  abel

/-- The doubled walk, from the bottom-left corner `x − T t̂` of the doubled rectangle. -/
lemma doubled_walk (i : Axis) (R T : ℕ) :
    (List.replicate R (posDir i) ++ List.replicate T (posDir timeAxis))
      ++ (List.replicate T (posDir timeAxis) ++ List.replicate R (negDir i) ++ List.replicate T (negDir timeAxis)
        ++ List.replicate T (negDir timeAxis))
      = YangMills.TomboulisYaffe.rectWalk i timeAxis R (2 * T) := by
  simp only [YangMills.TomboulisYaffe.rectWalk, two_mul, List.replicate_add, List.append_assoc]

/-! ## Which links the rectangle reads -/

variable {L : ℕ}

lemma timeVal_of_coord (y : Site l) (m : ℕ) (hm : m < l.val) (h : y timeAxis = (m : ZMod l.val)) :
    timeVal y = m := by
  unfold timeVal
  rw [h, ZMod.val_natCast_of_lt hm]

lemma L_pos (hL : l.val = 2 * L) : 0 < L := by
  have := l.pos
  omega

lemma used_pos (i : Axis) (y : Site l) : (posDir i).used y = (y, i) := rfl

lemma used_neg (i : Axis) (y : Site l) : (negDir i).used y = (y - YM.Lattice.step i, i) := rfl

/-- The bottom leg reads only shared links. -/
lemma bottom_fixed {i : Axis} (hi : i ≠ timeAxis) {x : Site l} (hx : x timeAxis = 0) (R : ℕ) :
    ∀ e ∈ usedLinks x (List.replicate R (posDir i)), IsFixedLink L e := by
  intro e he
  obtain ⟨k, -, rfl⟩ := mem_usedLinks_replicate he
  rw [used_pos]
  refine ⟨hi, Or.inl ?_⟩
  have h : (x + k • (posDir i).vec : Site l) timeAxis = ((0 : ℕ) : ZMod l.val) := by
    simp [hx, Ne.symm hi]
  exact timeVal_of_coord _ 0 l.pos h

/-- The rest of the rectangle reads only shared and positive links, when `T ≤ L`. -/
lemma rest_half (hL : l.val = 2 * L) {i : Axis} (hi : i ≠ timeAxis) {x : Site l} (hx : x timeAxis = 0)
    (R T : ℕ) (hT : T ≤ L) :
    ∀ e ∈ usedLinks (x + R • YM.Lattice.step i) (restWalk i R T), IsFixedLink L e ∨ IsPosLink L e := by
  have hL0 := L_pos hL
  intro e he
  simp only [restWalk, usedLinks_append, List.mem_append, stop_append, stop_replicate] at he
  rcases he with (he | he) | he
  · -- up `T`: time links at times `k < T`
    obtain ⟨k, hk, rfl⟩ := mem_usedLinks_replicate he
    right
    rw [used_pos]
    have h : (x + R • YM.Lattice.step i + k • (posDir timeAxis).vec : Site l) timeAxis
        = ((k : ℕ) : ZMod l.val) := by
      simp [hx, Ne.symm hi]
    have hv := timeVal_of_coord _ k (by omega) h
    unfold IsPosLink
    rw [if_pos rfl, hv]
    omega
  · -- back `R`: spatial links at time `T`
    obtain ⟨k, -, rfl⟩ := mem_usedLinks_replicate he
    rw [used_neg]
    have h : ((x + R • YM.Lattice.step i + T • (posDir timeAxis).vec) + k • (negDir i).vec
        - YM.Lattice.step i : Site l) timeAxis = ((T : ℕ) : ZMod l.val) := by
      simp [hx, Ne.symm hi]
    have hv := timeVal_of_coord _ T (by omega) h
    by_cases h0 : T = 0 ∨ T = L
    · left
      exact ⟨hi, by rw [hv]; exact h0⟩
    · right
      unfold IsPosLink
      rw [if_neg hi, hv]
      omega
  · -- down `T`: time links at times `T − 1 − k`
    obtain ⟨k, hk, rfl⟩ := mem_usedLinks_replicate he
    right
    rw [used_neg]
    have hcoord : (x + R • YM.Lattice.step i + T • (posDir timeAxis).vec + R • (negDir i).vec
        + k • (negDir timeAxis).vec - YM.Lattice.step timeAxis : Site l) timeAxis
        = ((T - (k + 1) : ℕ) : ZMod l.val) := by
      rw [Nat.cast_sub (by omega)]
      simp [hx, Ne.symm hi]
      ring
    have hv := timeVal_of_coord _ (T - (k + 1)) (by omega) hcoord
    unfold IsPosLink
    rw [if_pos rfl, hv]
    omega

/-! ## The reflection is their pull by the time mirror -/

lemma act_mirror (y : Site l) : (YM.Signed.mirror timeAxis).act y = reflectSite y := by
  funext k
  by_cases hk : k = timeAxis
  · subst hk
    simp [YM.Signed.act, YM.Signed.mirror, reflectSite]
  · simp [YM.Signed.act, YM.Signed.mirror, reflectSite, Function.update_of_ne hk, Ne.symm hk]

lemma reflectSite_of_time_zero {y : Site l} (hy : y timeAxis = 0) : reflectSite y = y := by
  funext k
  by_cases hk : k = timeAxis
  · subst hk; rw [reflectSite_time, hy, neg_zero]
  · rw [reflectSite_of_ne y hk]

variable {g : GaugeGroup}

/-- **The time reflection is their pull by the mirror of the time axis.** -/
lemma reflectConfig_eq_pull (U : YM.Wilson.Config g.core l) :
    (reflectConfig (g := g) U : YM.Wilson.Config g.core l)
      = YM.Lattice.pull (K := g.core.El) (YM.Signed.mirror timeAxis) (0 : Site l) U := by
  funext ⟨y, j⟩
  by_cases hj : j = timeAxis
  · subst hj
    rw [reflectConfig_time]
    simp only [YM.Lattice.pull, YM.Lattice.affine, add_zero, act_mirror]
    simp [Step.rotate, Step.read, Step.used, YM.Signed.mirror, posDir, timeStep]
    rfl
  · rw [reflectConfig_spatial U y hj]
    simp only [YM.Lattice.pull, YM.Lattice.affine, add_zero, act_mirror]
    simp [Step.rotate, Step.read, Step.used, YM.Signed.mirror, posDir, Ne.symm hj]

/-- **The holonomy of a reflected configuration** is the holonomy along the time-flipped walk from the reflected
site. -/
lemma travel_reflectConfig (U : YM.Wilson.Config g.core l) (y : Site l) (w : YM.Lattice.Walk) :
    travel (K := g.core.El) (reflectConfig (g := g) U) y w = travel U (reflectSite y) (w.map flipT) := by
  rw [reflectConfig_eq_pull, travel_pull]
  simp only [YM.Lattice.affine, add_zero, act_mirror]
  rfl

/-! ## Unitary matrices -/

lemma row_norm_sq (G : YM.Gauge) (u : G.El) (α : Fin G.repDim) : ∑ β, ‖G.mat u α β‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (G.mat_mul_star u) α) α
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  simp_rw [Matrix.star_apply, Complex.star_def, Complex.mul_conj'] at h
  exact_mod_cast h

lemma norm_entry_le_one (G : YM.Gauge) (u : G.El) (α β : Fin G.repDim) : ‖G.mat u α β‖ ≤ 1 := by
  have h : ‖G.mat u α β‖ ^ 2 ≤ 1 := by
    rw [← row_norm_sq G u α]
    exact Finset.single_le_sum (f := fun β => ‖G.mat u α β‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ β)
  nlinarith [norm_nonneg (G.mat u α β)]

lemma sum_norm_sq (G : YM.Gauge) (u : G.El) : ∑ α, ∑ β, ‖G.mat u α β‖ ^ 2 = G.repDim := by
  simp_rw [row_norm_sq]
  simp

lemma trace_travel_rotate (G : YM.Gauge) {n : YM.Lattice.Side} (U : YM.Wilson.Config G n) (y : YM.Lattice.Site n)
    (P Q : YM.Lattice.Walk) (h : stop (stop y P) Q = y) :
    (G.mat (travel U y (P ++ Q))).trace = (G.mat (travel U (stop y P) (Q ++ P))).trace := by
  rw [travel_append, travel_append, h, YM.Gauge.mat_mul, YM.Gauge.mat_mul, Matrix.trace_mul_comm]

/-! ## The doubling step -/

/-- The Wilson rectangle on the public lattice: `(1/d) tr` of the holonomy round the `R × T` rectangle in the plane
(`μ`, `ν`), with its corner at `x` (`TomboulisYaffe.wilsonRect`). -/
abbrev rect (U : Configuration g l) (x : Site l) (μ ν : Axis) (R T : ℕ) : ℂ :=
  YangMills.TomboulisYaffe.wilsonRect (G := g.core) (n := l) U x μ ν R T

lemma continuous_entry (w : YM.Lattice.Walk) (y : Site l) (α β : Fin g.core.repDim) :
    Continuous fun U : Configuration g l => g.core.mat (travel U y w) α β := by
  have h := YM.Wilson.continuous_travel (G := g.core) w y
  exact (continuous_apply β).comp ((continuous_apply α).comp (g.core.continuous_mat.comp h))

lemma continuous_rect (x : Site l) (μ ν : Axis) (R T : ℕ) :
    Continuous fun U : Configuration g l => rect U x μ ν R T := by
  have h := YM.Wilson.continuous_travel (G := g.core) (YangMills.TomboulisYaffe.rectWalk μ ν R T) x
  unfold rect YangMills.TomboulisYaffe.wilsonRect
  exact ((g.core.continuous_mat.comp h).matrix_trace).div_const _

/-- The holonomy of the doubled rectangle: `tr (z · (θz)⁻¹) = tr (holonomy of R × 2T from x − T t̂)`. -/
lemma trace_doubled {i : Axis} (hi : i ≠ timeAxis) {x : Site l} (hx : x timeAxis = 0) (R T : ℕ)
    (U : Configuration g l) :
    (g.core.mat (travel U (x + R • YM.Lattice.step i) (restWalk i R T))
        * star (g.core.mat (travel (reflectConfig U) (x + R • YM.Lattice.step i) (restWalk i R T)))).trace
      = (g.core.mat (travel U (x - T • YM.Lattice.step timeAxis)
          (YangMills.TomboulisYaffe.rectWalk i timeAxis R (2 * T)))).trace := by
  set y0 : Site l := x + R • YM.Lattice.step i with hy0
  have hy0t : y0 timeAxis = 0 := by simp [hy0, hx, Ne.symm hi]
  rw [travel_reflectConfig, reflectSite_of_time_zero hy0t, ← YM.Gauge.mat_inv, ← travel_reverse,
    stop_flipped hi x R T, ← YM.Gauge.mat_mul, ← stop_rest i x R T, ← travel_append, stop_rest i x R T,
    reverse_flipped hi R T]
  have hPQ : restWalk i R T ++ (List.replicate T (negDir timeAxis) ++ List.replicate R (posDir i)
      ++ List.replicate T (posDir timeAxis))
      = (List.replicate T (posDir timeAxis) ++ List.replicate R (negDir i) ++ List.replicate T (negDir timeAxis)
          ++ List.replicate T (negDir timeAxis))
        ++ (List.replicate R (posDir i) ++ List.replicate T (posDir timeAxis)) := by
    simp only [restWalk, List.append_assoc]
  have hP : stop y0 (List.replicate T (posDir timeAxis) ++ List.replicate R (negDir i)
      ++ List.replicate T (negDir timeAxis) ++ List.replicate T (negDir timeAxis))
      = x - T • YM.Lattice.step timeAxis := by
    simp only [hy0, stop_append, stop_replicate, Step.vec_pos, Step.vec_neg, smul_neg]
    abel
  have hQ : stop (x - T • YM.Lattice.step timeAxis)
      (List.replicate R (posDir i) ++ List.replicate T (posDir timeAxis)) = y0 := by
    simp only [hy0, stop_append, stop_replicate, Step.vec_pos]
    abel
  rw [hPQ, trace_travel_rotate g.core U y0 _ _ (by rw [hP, hQ]), hP, doubled_walk]

/-- **The Tomboulis–Yaffe doubling step, in time.** On the public lattice of side `2 L`, for a rectangle `R × T` in
the plane (`i`, time) with its bottom leg in the reflection plane (`x` at time `0`) and `T ≤ L`, and an insertion `O`
that reads only the shared and positive links:
`|E[O · W(R × T)]|² ≤ Re E[O · conj (O ∘ θ) · W(R × 2T)]`, the doubled rectangle running from time `−T` to `T`. -/
theorem doubling_step {L : ℕ} (hL : l.val = 2 * L) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsInvInvariant] (β : ℝ) {i : Axis} (hi : i ≠ timeAxis) {x : Site l}
    (hx : x timeAxis = 0) (R T : ℕ) (hT : T ≤ L) (O : Configuration g l → ℂ) (hOl : HalfLocal L O)
    (hOm : Measurable O) (CO : ℝ) (hOC : ∀ U, ‖O U‖ ≤ CO) :
    ‖∫ U, O U * rect U x i timeAxis R T ∂wilsonLaw g l β haar‖ ^ 2
      ≤ (∫ U, O U * conj (O (reflectConfig U))
          * rect U (x - T • YM.Lattice.step timeAxis) i timeAxis R (2 * T) ∂wilsonLaw g l β haar).re := by
  haveI := isProbabilityMeasure_wilsonLaw (l := l) β haar
  have hd0 : (0 : ℝ) < (g.core.repDim : ℝ) := by exact_mod_cast g.core.dimPos
  have hdC : ((g.core.repDim : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
  set y0 : Site l := x + R • YM.Lattice.step i with hy0
  have hCO : 0 ≤ CO := (norm_nonneg _).trans (hOC fun _ => 1)
  let c : Fin g.core.repDim × Fin g.core.repDim → Configuration g l → ℂ := fun p U =>
    g.core.mat (travel U x (List.replicate R (posDir i))) p.1 p.2 / (g.core.repDim : ℂ)
  let A : Fin g.core.repDim × Fin g.core.repDim → Configuration g l → ℂ := fun p U =>
    O U * g.core.mat (travel U y0 (restWalk i R T)) p.2 p.1
  have hcl : ∀ p, SharedLocal L (c p) := fun p U V h => by
    simp only [c]
    rw [travel_congr (K := g.core.El) (U := U) (V := V) x _ fun e he => h e (bottom_fixed hi hx R e he)]
  have hAl : ∀ p, HalfLocal L (A p) := fun p U V h => by
    simp only [A]
    rw [hOl U V h, travel_congr (K := g.core.El) (U := U) (V := V) y0 _
      fun e he => h e (rest_half hL hi hx R T hT e he)]
  have hcm : ∀ p, Measurable (c p) := fun p =>
    ((continuous_entry _ x p.1 p.2).div_const _).measurable
  have hAm : ∀ p, Measurable (A p) := fun p => hOm.mul (continuous_entry _ y0 p.2 p.1).measurable
  have hK : ∀ U, ∑ p, ‖c p U‖ ^ 2 ≤ 1 / (g.core.repDim : ℝ) := fun U => by
    refine le_of_eq ?_
    simp only [c, norm_div, Complex.norm_natCast, div_pow]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.sum_div]
    rw [sum_norm_sq]
    field_simp
  have hAC : ∀ p U, ‖A p U‖ ≤ CO := fun p U => by
    simp only [A, norm_mul]
    calc ‖O U‖ * ‖g.core.mat (travel U y0 (restWalk i R T)) p.2 p.1‖ ≤ CO * 1 :=
          mul_le_mul (hOC U) (norm_entry_le_one _ _ _ _) (norm_nonneg _) hCO
      _ = CO := mul_one _
  have hS := schwarz_sum_one hL haar β c A hcl hAl hcm hAm (1 / (g.core.repDim : ℝ)) CO hK hAC
  -- the left side
  have hLHS : ∀ U : Configuration g l, O U * rect U x i timeAxis R T = ∑ p, c p U * A p U := fun U => by
    have hhol : travel (K := g.core.El) U x (YangMills.TomboulisYaffe.rectWalk i timeAxis R T)
        = travel (K := g.core.El) U x (List.replicate R (posDir i))
          * travel (K := g.core.El) U y0 (restWalk i R T) := by
      rw [rectWalk_eq, travel_append, stop_replicate, Step.vec_pos]
    simp only [rect, YangMills.TomboulisYaffe.wilsonRect, c, A]
    rw [hhol, YM.Gauge.mat_mul, Matrix.trace, Fintype.sum_prod_type]
    simp only [Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    ring
  -- the right side
  have hint : ∀ p, Integrable (fun U => A p U * conj (A p (reflectConfig U))) (wilsonLaw g l β haar) :=
    fun p => Integrable.of_bound
      (((hAm p).mul (Complex.continuous_conj.measurable.comp
        ((hAm p).comp measurable_reflectConfig))).aestronglyMeasurable) (CO * CO)
      (ae_of_all _ fun U => by
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul (hAC p U) (hAC p _) (norm_nonneg _) hCO)
  have hpt : ∀ U : Configuration g l, (((1 / (g.core.repDim : ℝ) : ℝ)) : ℂ) * ∑ p, A p U * conj (A p (reflectConfig U))
      = O U * conj (O (reflectConfig U)) * rect U (x - T • YM.Lattice.step timeAxis) i timeAxis R (2 * T) := by
    intro U
    have htr := trace_doubled (g := g) hi hx R T U
    simp only [rect, YangMills.TomboulisYaffe.wilsonRect, A]
    rw [← htr, Matrix.trace, Fintype.sum_prod_type]
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.star_apply, Complex.star_def, map_mul]
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_div]
    simp_rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
    push_cast
    field_simp
    ring
  have hRHS : 1 / (g.core.repDim : ℝ) * ∑ p, (∫ U, A p U * conj (A p (reflectConfig U)) ∂wilsonLaw g l β haar).re
      = (∫ U, O U * conj (O (reflectConfig U))
          * rect U (x - T • YM.Lattice.step timeAxis) i timeAxis R (2 * T) ∂wilsonLaw g l β haar).re := by
    rw [← Complex.re_sum, ← integral_finsetSum _ fun p _ => hint p, ← Complex.re_ofReal_mul,
      ← integral_const_mul]
    congr 1
    exact integral_congr_ae (ae_of_all _ hpt)
  calc ‖∫ U, O U * rect U x i timeAxis R T ∂wilsonLaw g l β haar‖ ^ 2
      = ‖∫ U, ∑ p, c p U * A p U ∂wilsonLaw g l β haar‖ ^ 2 := by
        rw [integral_congr_ae (ae_of_all _ hLHS)]
    _ ≤ 1 / (g.core.repDim : ℝ) * ∑ p, (∫ U, A p U * conj (A p (reflectConfig U)) ∂wilsonLaw g l β haar).re := hS
    _ = _ := hRHS

/-! ## Their Haar measure at the public type; bounds -/

/-- Their Haar probability measure of the gauge group, at the type of the public lattice. -/
def coreHaar (g : GaugeGroup) : Measure g.image := g.core.probHaar

instance (g : GaugeGroup) : IsProbabilityMeasure (coreHaar g) :=
  inferInstanceAs (IsProbabilityMeasure g.core.probHaar)

instance (g : GaugeGroup) : (coreHaar g).IsInvInvariant :=
  inferInstanceAs (g.core.probHaar.IsInvInvariant)

lemma law_coreHaar (β : ℝ) : wilsonLaw g l β (coreHaar g) = YM.Wilson.law g.core l β :=
  YangMills.law_eq l β

lemma norm_trace_le (G : YM.Gauge) (u : G.El) : ‖(G.mat u).trace‖ ≤ G.repDim := by
  unfold Matrix.trace
  refine (norm_sum_le _ _).trans ?_
  calc ∑ α, ‖(G.mat u).diag α‖ ≤ ∑ _α : Fin G.repDim, (1 : ℝ) :=
        Finset.sum_le_sum fun α _ => norm_entry_le_one G u α α
    _ = G.repDim := by simp

lemma norm_rect_le_one (U : Configuration g l) (x : Site l) (μ ν : Axis) (R T : ℕ) :
    ‖rect U x μ ν R T‖ ≤ 1 := by
  unfold rect YangMills.TomboulisYaffe.wilsonRect
  rw [norm_div, Complex.norm_natCast, div_le_one (by exact_mod_cast g.core.dimPos)]
  exact norm_trace_le g.core _

/-- The expectation of the rectangle, as their moment. -/
lemma moment_rect (β : ℝ) (x : Site l) (μ ν : Axis) (R T : ℕ) :
    YM.Wilson.moment β (fun U : YM.Wilson.Config g.core l => YangMills.TomboulisYaffe.wilsonRect U x μ ν R T)
      = ∫ U, rect U x μ ν R T ∂wilsonLaw g l β (coreHaar g) := by
  unfold YM.Wilson.moment
  rw [law_coreHaar]
  rfl

/-! ## Translations: the corner does not matter -/

lemma travel_shiftConfig (a : Site l) (U : YM.Wilson.Config g.core l) (y : Site l) (w : YM.Lattice.Walk) :
    travel (K := g.core.El) (shiftConfig (g := g) a U) y w = travel U (y + a) w := by
  induction w generalizing y with
  | nil => rfl
  | cons d w ih =>
    simp only [travel]
    rw [ih, show y + d.vec + a = y + a + d.vec by abel]
    congr 1
    rcases d with ⟨j, _ | _⟩
    · rfl
    · simp only [Step.read, Step.used, if_true]
      rw [show y + a - YM.Lattice.step j = y - YM.Lattice.step j + a by abel]
      rfl

lemma rect_shiftConfig (a : Site l) (U : Configuration g l) (x : Site l) (μ ν : Axis) (R T : ℕ) :
    rect (shiftConfig a U) x μ ν R T = rect U (x + a) μ ν R T := by
  unfold rect YangMills.TomboulisYaffe.wilsonRect
  rw [travel_shiftConfig]

lemma integral_rect_corner (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ) (x : Site l)
    (μ ν : Axis) (R T : ℕ) :
    ∫ U, rect U x μ ν R T ∂wilsonLaw g l β haar = ∫ U, rect U 0 μ ν R T ∂wilsonLaw g l β haar := by
  have h := integral_wilsonLaw_shiftConfig β haar x (fun U => rect U 0 μ ν R T)
    (continuous_rect 0 μ ν R T).measurable
  simp only [rect_shiftConfig, zero_add] at h
  exact h

/-- The size of the expectation of the `R × T` rectangle in the plane (`μ`, `ν`) (any corner). -/
def loopValue (l : ℕ+) (haar : Measure g.image) (β : ℝ) (μ ν : Axis) (R T : ℕ) : ℝ :=
  ‖∫ U, rect U 0 μ ν R T ∂wilsonLaw g l β haar‖

/-- **The doubling in time** for the bare loop: `|⟨W(R × T)⟩|² ≤ |⟨W(R × 2T)⟩|`, for `T ≤ L`. -/
theorem time_doubling {L : ℕ} (hL : l.val = 2 * L) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsInvInvariant] (β : ℝ) {i : Axis} (hi : i ≠ timeAxis) (R T : ℕ) (hT : T ≤ L) :
    loopValue l haar β i timeAxis R T ^ 2 ≤ loopValue l haar β i timeAxis R (2 * T) := by
  have h := doubling_step hL haar β hi (x := 0) rfl R T hT (fun _ => 1) (fun _ _ _ => rfl)
    measurable_const 1 (fun _ => by simp)
  simp only [one_mul, map_one, mul_one] at h
  rw [integral_rect_corner haar β (0 - T • YM.Lattice.step timeAxis)] at h
  exact h.trans (Complex.re_le_norm _)

/-! ## Axis permutations, and the two legs exchanged -/

/-- An axis permutation, as a signed permutation without flips. -/
def perm (σ : Equiv.Perm Axis) : YM.Signed := ⟨σ, fun _ => false⟩

lemma rectWalk_map_perm (σ : Equiv.Perm Axis) (μ ν : Axis) (R T : ℕ) :
    (YangMills.TomboulisYaffe.rectWalk μ ν R T).map (fun d => d.rotate (perm σ))
      = YangMills.TomboulisYaffe.rectWalk (σ μ) (σ ν) R T := by
  simp [YangMills.TomboulisYaffe.rectWalk, List.map_replicate, Step.rotate, perm, posDir, negDir]

/-- **Expectations of rectangles are invariant under axis permutations** (their `moment_pull`). -/
lemma integral_rect_perm (β : ℝ) (σ : Equiv.Perm Axis) (y : Site l) (μ ν : Axis) (R T : ℕ) :
    ∫ U, rect U ((perm σ).act y) (σ μ) (σ ν) R T ∂wilsonLaw g l β (coreHaar g)
      = ∫ U, rect U y μ ν R T ∂wilsonLaw g l β (coreHaar g) := by
  have hF := YM.Wilson.moment_pull (G := g.core) (n := l) β (perm σ) 0
    (fun U : YM.Wilson.Config g.core l => rect U y μ ν R T)
    (YM.Wilson.continuous_integrable β (continuous_rect y μ ν R T))
  unfold YM.Wilson.moment at hF
  rw [law_coreHaar]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun U => ?_)) hF
  show _ = rect (YM.Lattice.pull (K := g.core.El) (perm σ) 0 U) y μ ν R T
  unfold rect YangMills.TomboulisYaffe.wilsonRect
  rw [travel_pull, rectWalk_map_perm]
  simp [YM.Lattice.affine]

lemma reverse_rectWalk (μ ν : Axis) (R T : ℕ) :
    reverse (YangMills.TomboulisYaffe.rectWalk μ ν R T) = YangMills.TomboulisYaffe.rectWalk ν μ T R := by
  simp [reverse, YangMills.TomboulisYaffe.rectWalk, List.reverse_append, List.reverse_replicate,
    List.map_replicate, List.append_assoc]

lemma stop_rectWalk (x : Site l) (μ ν : Axis) (R T : ℕ) :
    stop x (YangMills.TomboulisYaffe.rectWalk μ ν R T) = x := by
  simp only [YangMills.TomboulisYaffe.rectWalk, stop_append, stop_replicate, Step.vec_pos, Step.vec_neg,
    smul_neg]
  abel

/-- **The rectangle walked the other way round** is the complex conjugate. -/
lemma rect_reverse (U : Configuration g l) (x : Site l) (μ ν : Axis) (R T : ℕ) :
    rect U x ν μ T R = conj (rect U x μ ν R T) := by
  have h := travel_reverse (R := ZMod l.val) (K := g.core.El) (YangMills.TomboulisYaffe.rectWalk μ ν R T) U x
  rw [stop_rectWalk, reverse_rectWalk] at h
  unfold rect YangMills.TomboulisYaffe.wilsonRect
  rw [h, YM.Gauge.mat_inv, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, map_div₀,
    Complex.conj_natCast]
  rfl

/-- **The two legs are interchangeable**: `|⟨W(R × T)⟩| = |⟨W(T × R)⟩|` in the plane (`i`, time). -/
lemma loopValue_symm (β : ℝ) (i : Axis) (R T : ℕ) :
    loopValue l (coreHaar g) β i timeAxis R T = loopValue l (coreHaar g) β i timeAxis T R := by
  unfold loopValue
  have h1 := integral_rect_perm (g := g) (l := l) β (Equiv.swap i timeAxis) 0 timeAxis i R T
  rw [Equiv.swap_apply_right, Equiv.swap_apply_left, YM.Signed.act_zero] at h1
  rw [h1]
  simp_rw [rect_reverse (g := g) (l := l) _ 0 i timeAxis T R]
  rw [integral_conj, RCLike.norm_conj]

/-- **The doubling in space**, through the axis symmetry: `|⟨W(R × T)⟩|² ≤ |⟨W(2R × T)⟩|`, for `R ≤ L`. -/
theorem space_doubling {L : ℕ} (hL : l.val = 2 * L) (β : ℝ) {i : Axis} (hi : i ≠ timeAxis) (R T : ℕ)
    (hR : R ≤ L) :
    loopValue l (coreHaar g) β i timeAxis R T ^ 2 ≤ loopValue l (coreHaar g) β i timeAxis (2 * R) T := by
  rw [loopValue_symm β i R T, loopValue_symm β i (2 * R) T]
  exact time_doubling hL (coreHaar g) β hi T R hR

/-! ## The chessboard -/

lemma two_pow_le {q T : ℕ} {L : ℕ} (hL : l.val = 2 * L) (hq : 2 ^ (q + 1) * T ≤ l.val) :
    2 ^ q * T ≤ L ∧ 2 ^ q * T ≤ l.val := by
  have h : 2 * (2 ^ q * T) ≤ 2 * L := by
    rw [← hL]
    calc 2 * (2 ^ q * T) = 2 ^ (q + 1) * T := by ring
      _ ≤ l.val := hq
  omega

theorem time_iter {L : ℕ} (hL : l.val = 2 * L) (β : ℝ) {i : Axis} (hi : i ≠ timeAxis) (R T : ℕ) :
    ∀ q : ℕ, 2 ^ q * T ≤ l.val →
      loopValue l (coreHaar g) β i timeAxis R T ^ (2 ^ q)
        ≤ loopValue l (coreHaar g) β i timeAxis R (2 ^ q * T)
  | 0, _ => by simp
  | q + 1, hq => by
    obtain ⟨hL', hq'⟩ := two_pow_le hL hq
    have ih := time_iter hL β hi R T q hq'
    calc loopValue l (coreHaar g) β i timeAxis R T ^ (2 ^ (q + 1))
        = (loopValue l (coreHaar g) β i timeAxis R T ^ (2 ^ q)) ^ 2 := by rw [← pow_mul, pow_succ]
      _ ≤ loopValue l (coreHaar g) β i timeAxis R (2 ^ q * T) ^ 2 :=
          pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) ih 2
      _ ≤ loopValue l (coreHaar g) β i timeAxis R (2 * (2 ^ q * T)) :=
          time_doubling hL (coreHaar g) β hi R _ hL'
      _ = loopValue l (coreHaar g) β i timeAxis R (2 ^ (q + 1) * T) := by rw [pow_succ]; ring_nf

theorem space_iter {L : ℕ} (hL : l.val = 2 * L) (β : ℝ) {i : Axis} (hi : i ≠ timeAxis) (R T : ℕ) :
    ∀ p : ℕ, 2 ^ p * R ≤ l.val →
      loopValue l (coreHaar g) β i timeAxis R T ^ (2 ^ p)
        ≤ loopValue l (coreHaar g) β i timeAxis (2 ^ p * R) T := by
  intro p hp
  rw [loopValue_symm β i R T, loopValue_symm β i _ T]
  exact time_iter hL β hi T R p hp

/-- **The chessboard estimate for Wilson rectangles.** On the cubic torus of side `n = 2 L`, for a rectangle
`R × T` in the plane (`i`, time) with `n = 2^p R = 2^q T`: `|⟨W(R × T)⟩|^{2^{p+q}} ≤ |⟨W(n × n)⟩|`. -/
theorem chessboard {L : ℕ} (hL : l.val = 2 * L) (β : ℝ) {i : Axis} (hi : i ≠ timeAxis) (p q R T : ℕ)
    (hR : 2 ^ p * R = l.val) (hT : 2 ^ q * T = l.val) :
    loopValue l (coreHaar g) β i timeAxis R T ^ (2 ^ (p + q))
      ≤ loopValue l (coreHaar g) β i timeAxis l.val l.val := by
  have h1 := time_iter (g := g) hL β hi R T q hT.le
  rw [hT] at h1
  have h2 := space_iter (g := g) hL β hi R l.val p hR.le
  rw [hR] at h2
  calc loopValue l (coreHaar g) β i timeAxis R T ^ (2 ^ (p + q))
      = (loopValue l (coreHaar g) β i timeAxis R T ^ (2 ^ q)) ^ (2 ^ p) := by
        rw [← pow_mul, pow_add, mul_comm]
    _ ≤ loopValue l (coreHaar g) β i timeAxis R l.val ^ (2 ^ p) :=
        pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) h1 _
    _ ≤ _ := h2

/-- **The chessboard estimate as an area law**: `|⟨W(R × T)⟩| ≤ |⟨W(n × n)⟩|^{R T / n²}`. -/
theorem chessboard_rpow {L : ℕ} (hL : l.val = 2 * L) (β : ℝ) {i : Axis} (hi : i ≠ timeAxis) (p q R T : ℕ)
    (hR : 2 ^ p * R = l.val) (hT : 2 ^ q * T = l.val) :
    loopValue l (coreHaar g) β i timeAxis R T
      ≤ loopValue l (coreHaar g) β i timeAxis l.val l.val ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) := by
  have h := chessboard (g := g) hL β hi p q R T hR hT
  have hl0 : (0 : ℝ) < l.val := by exact_mod_cast l.pos
  have hN0 : (2 ^ (p + q) : ℕ) ≠ 0 := by positivity
  have hprod : ((2 ^ (p + q) : ℕ) : ℝ) * (R * T) = (l.val : ℝ) * l.val := by
    have : (2 ^ p * R) * (2 ^ q * T) = l.val * l.val := by rw [hR, hT]
    have h' : ((2 ^ p * R : ℕ) : ℝ) * ((2 ^ q * T : ℕ) : ℝ) = (l.val : ℝ) * l.val := by exact_mod_cast this
    push_cast at h' ⊢
    rw [← h', pow_add]
    ring
  have hexp : (R * T : ℝ) / ((l.val : ℝ) * l.val) = (((2 ^ (p + q) : ℕ) : ℝ))⁻¹ := by
    rw [← hprod]
    have : (R : ℝ) * T ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hprod
      nlinarith
    field_simp
    exact div_self this
  rw [hexp]
  calc loopValue l (coreHaar g) β i timeAxis R T
      = (loopValue l (coreHaar g) β i timeAxis R T ^ (2 ^ (p + q))) ^ (((2 ^ (p + q) : ℕ) : ℝ))⁻¹ := by
        exact (Real.pow_rpow_inv_natCast (norm_nonneg _) hN0).symm
    _ ≤ _ := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) h (by positivity)

/-! ## The filled plane: the commutator of the two winding loops -/

lemma nsmul_side (v : Site l) : l.val • v = 0 := by
  funext j
  simp [nsmul_eq_mul]

lemma travel_winding_back (U : Configuration g l) (x : Site l) (μ : Axis) :
    travel (K := g.core.El) U x (List.replicate l.val (negDir μ))
      = (travel (K := g.core.El) U x (List.replicate l.val (posDir μ)))⁻¹ := by
  have h := travel_reverse (R := ZMod l.val) (K := g.core.El) (List.replicate l.val (posDir μ)) U x
  rw [stop_replicate, nsmul_side, add_zero] at h
  rw [← h]
  simp [reverse, List.reverse_replicate, List.map_replicate]

/-- **The rectangle that fills the plane** is the commutator of the two winding loops through its corner:
`W(n × n) = (1/d) tr (Q P Q⁻¹ P⁻¹)`, `Q` the loop round the `μ` circle, `P` round the `ν` circle. -/
lemma rect_filled (U : Configuration g l) (x : Site l) (μ ν : Axis) :
    rect U x μ ν l.val l.val
      = (g.core.mat (travel (K := g.core.El) U x (List.replicate l.val (posDir μ))
          * travel (K := g.core.El) U x (List.replicate l.val (posDir ν))
          * (travel (K := g.core.El) U x (List.replicate l.val (posDir μ)))⁻¹
          * (travel (K := g.core.El) U x (List.replicate l.val (posDir ν)))⁻¹)).trace / g.core.repDim := by
  unfold rect YangMills.TomboulisYaffe.wilsonRect YangMills.TomboulisYaffe.rectWalk
  rw [travel_append, travel_append, travel_append]
  simp only [stop_append, stop_replicate, nsmul_side, add_zero]
  rw [travel_winding_back, travel_winding_back]

/-! ## The Tomboulis–Yaffe inequality reduces to the filled plane -/

/-- **The Tomboulis–Yaffe inequality at the filled plane** (open): the case `R = T = n` of
`TomboulisYaffe.TYInequality`, `|⟨W(n × n)⟩| ≤ 2 (1 − ⟨F^{[0]}[V]⟩)`, for the rectangle that fills the plane of the
vortex, whose loop is the commutator of the two winding loops (`rect_filled`). -/
def TYFilled (a : Axis) (β : ℝ) (z : g.core.El) (i : YM.Slice.Flat a) (s : YM.Lattice.Per l) {q : ℕ} [NeZero q] :
    Prop :=
  ‖YM.Wilson.moment β
      (fun U : YM.Wilson.Config g.core l => YangMills.TomboulisYaffe.wilsonRect U 0 a i.val l.val l.val)‖
    ≤ 2 * YangMills.TomboulisYaffe.vortexDeficit (q := q) a β z i s

/-- The plane of the vortex, carried to a plane through the time axis. -/
lemma loopValue_plane (β : ℝ) (a ν : Axis) (R T : ℕ) :
    ‖∫ U, rect U 0 a ν R T ∂wilsonLaw g l β (coreHaar g)‖
      = loopValue l (coreHaar g) β (Equiv.swap ν timeAxis a) timeAxis R T := by
  unfold loopValue
  have h1 := integral_rect_perm (g := g) (l := l) β (Equiv.swap ν timeAxis) 0 a ν R T
  rw [Equiv.swap_apply_left, YM.Signed.act_zero] at h1
  rw [h1]

lemma swap_ne_time {a ν : Axis} (h : ν ≠ a) : Equiv.swap ν timeAxis a ≠ timeAxis := by
  intro h'
  have : a = ν := by
    have := congrArg (Equiv.swap ν timeAxis) h'
    rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
  exact h this.symm

/-- **The Tomboulis–Yaffe inequality from its filled-plane case**, by the doubling: on the cubic torus of even side,
`TYFilled` gives `TYInequality` for every rectangle in the plane of the vortex. -/
theorem tyInequality_of_filled {L : ℕ} (hL : l.val = 2 * L) {a : Axis} {β : ℝ} {z : g.core.El}
    {i : YM.Slice.Flat a} {s : YM.Lattice.Per l} {q : ℕ} [NeZero q] (h : TYFilled (q := q) a β z i s) :
    YangMills.TomboulisYaffe.TYInequality (G := g.core) (n := l) (q := q) a β z i s := by
  intro x R T p p' hR hT
  set vd := YangMills.TomboulisYaffe.vortexDeficit (G := g.core) (n := l) (q := q) a β z i s with hvd
  set i' := Equiv.swap i.val timeAxis a with hi'
  have hi'ne : i' ≠ timeAxis := swap_ne_time i.property
  unfold TYFilled at h
  rw [moment_rect, loopValue_plane β a i.val] at h
  rw [moment_rect, integral_rect_corner, loopValue_plane β a i.val]
  have hvd0 : 0 ≤ vd := by
    have := (norm_nonneg _).trans h
    linarith
  have hcb := chessboard_rpow (g := g) hL β hi'ne p p' R T hR.symm hT.symm
  have hl0 : (0 : ℝ) < l.val := by exact_mod_cast l.pos
  have hR' : (R : ℝ) ≤ l.val := by
    have : R ≤ l.val := by rw [hR]; exact Nat.le_mul_of_pos_left R (by positivity)
    exact_mod_cast this
  have hT' : (T : ℝ) ≤ l.val := by
    have : T ≤ l.val := by rw [hT]; exact Nat.le_mul_of_pos_left T (by positivity)
    exact_mod_cast this
  set e : ℝ := (R * T : ℝ) / ((l.val : ℝ) * l.val) with he
  have he0 : 0 ≤ e := by positivity
  have he1 : e ≤ 1 := by
    rw [he, div_le_one (by positivity)]
    exact mul_le_mul hR' hT' (Nat.cast_nonneg _) hl0.le
  calc loopValue l (coreHaar g) β i' timeAxis R T
      ≤ loopValue l (coreHaar g) β i' timeAxis l.val l.val ^ e := hcb
    _ ≤ (2 * vd) ^ e := Real.rpow_le_rpow (norm_nonneg _) h he0
    _ = 2 ^ e * vd ^ e := Real.mul_rpow (by norm_num) hvd0
    _ ≤ 2 * vd ^ e := mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) he1)
          (Real.rpow_nonneg hvd0 _)

/-- **The Tomboulis–Yaffe inequality is equivalent to its filled-plane case**, on the cubic torus of even side. -/
theorem tyInequality_iff_filled {L : ℕ} (hL : l.val = 2 * L) {a : Axis} {β : ℝ} {z : g.core.El}
    {i : YM.Slice.Flat a} {s : YM.Lattice.Per l} {q : ℕ} [NeZero q] :
    YangMills.TomboulisYaffe.TYInequality (G := g.core) (n := l) (q := q) a β z i s
      ↔ TYFilled (q := q) a β z i s := by
  refine ⟨fun h => ?_, tyInequality_of_filled hL⟩
  have h0 := h 0 l.val l.val 0 0 (by simp) (by simp)
  have hl0 : (0 : ℝ) < l.val := by exact_mod_cast l.pos
  rw [show ((l.val : ℕ) * (l.val : ℕ) : ℝ) / ((l : ℝ) * l) = 1 from div_self (by positivity),
    Real.rpow_one] at h0
  exact h0

end YangMills.WilsonDoubling
