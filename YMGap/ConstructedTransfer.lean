import YMGap.ConstructedVectors
import YM.Dash.Regular

/-!
# The transfer step for the submission's construction (2026-11-15)

`TransferInput` (`YMGap/Reduction.lean`) says that uniform clustering of the lattice family passes to the continuum
correlations of the mixed state. It is stated for an arbitrary hierarchy and was proved for none. This file proves
it for every hierarchy `hierarchy F Q` of the submission's construction (`F : YM.Spec.Final C f S`).

## What is used from their library

* `Seed.generic : f.PointLimits C S` (`YM/Spec/Closed.lean`, `YM/Extraction/Limits.lean`): tables `P p` at fixed
  period with `Meshes` (the lattice moments at lattice points converge to `P p`, locally uniformly on
  configurations with no coordinate ties modulo the period) and `VolumePoints` (`P (f.per i)` converges to `S`,
  uniformly on compact sets of configurations with no coordinate ties).
* `Order.evaluated`: the lattice moments along lattice points converging to `x` converge to `(P p).read x`.
* `YM.Extraction.room`, `no_wrap_tie`: a compact set is inside all large periods, and there `Cyclic` is `generic`.
* `YM.Dash.full`: configurations with no coordinate ties are dense.
* `Table.smooth_read`, `Table.at_project`: the correlations are continuous at separated points and are the table's
  values on class representatives.

## What is here

* `near`, `tendsto_gridPoint_near`: the lattice point below a continuum point, and its convergence.
* `place_wrap`, `tendsto_place`, `tendsto_place_sub`: for a cover point inside the period, the torus position of
  its image is its grid point; so torus positions of differences converge to differences.
* `LatticeBoundAt`, `LatticeBound`, `latticeBound_of_clusters`: `WilsonFamily.ClustersUniformly` for the family of
  a construction, in the library's terms.
* `mesh_step`: at a fixed large period the bound passes to the fixed-period table (mesh to zero).
* `read_clusters_generic`: the bound for `S` at configurations with no coordinate ties (period to infinity).
* `read_clusters`: the bound for `S` at all separated configurations (density and continuity).
* **`hierarchy_timeClusters`**: `(wilsonFamily C).ClustersUniformly Δ → (hierarchy F Q).TimeClustersAt none Δ`.
* **`jointExistenceWithGap_of_constructedClustering`**: the terminal from `ConstructedClusteringInput` alone.

The lattice bound is used for the shape `(M + η/8, η/2)` to give the continuum bound for the shape `(M, η)`: lattice
points approximating a continuum cluster of shape `(M, η)` have a slightly worse shape.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary
open Function Set Filter
open scoped Topology Matrix.Norms.Frobenius

/-! ### Lattice points approximating a continuum point -/

/-- Composition with a map commutes with appending two tuples. -/
lemma comp_append {α β : Type*} (φ : α → β) {n m : ℕ} (r : Fin n → α) (r' : Fin m → α) :
    (fun k => φ (Fin.append r r' k)) = Fin.append (fun k => φ (r k)) (fun k => φ (r' k)) := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;> simp

section schedule

variable (S : YM.Schedule)

lemma gridPoint_sub (N : ℕ) (z z' : YM.Lattice.Cover) :
    S.gridPoint N (z - z') = S.gridPoint N z - S.gridPoint N z' := by
  apply PiLp.ext
  intro i
  simp [YM.Schedule.gridPoint, mul_sub]

/-- **A cover point inside the period is its own centred representative**: if its grid point is within the radius
of the period, the torus position of its image is its grid point. -/
lemma place_wrap {N p : ℕ} {z : YM.Lattice.Cover} (hz : ‖S.gridPoint N z‖ < S.radius p) :
    S.place (YM.Lattice.wrap (S.side N p) z) = S.gridPoint N z := by
  have ha := S.a_pos N
  have hs := S.span_side N p
  have hbox : ∀ i, -((S.side N p).val : ℤ) < 2 * z i ∧ 2 * z i ≤ (S.side N p).val := by
    intro i
    have hi : |S.a N * (z i : ℝ)| < S.radius p := by
      have h1 : ‖(S.gridPoint N z) i‖ ≤ ‖S.gridPoint N z‖ := PiLp.norm_apply_le _ i
      have h2 : (S.gridPoint N z) i = S.a N * (z i : ℝ) := rfl
      rw [h2, Real.norm_eq_abs] at h1
      exact lt_of_le_of_lt h1 hz
    rw [YM.Schedule.radius, ← hs, abs_lt] at hi
    have e1 : -(S.a N * ((S.side N p).val : ℝ) / 2) = S.a N * (-((S.side N p).val : ℝ) / 2) := by ring
    have e2 : S.a N * ((S.side N p).val : ℝ) / 2 = S.a N * (((S.side N p).val : ℝ) / 2) := by ring
    have h1 : -((S.side N p).val : ℝ) / 2 < (z i : ℝ) := lt_of_mul_lt_mul_left (e1 ▸ hi.1) ha.le
    have h2 : (z i : ℝ) < ((S.side N p).val : ℝ) / 2 := lt_of_mul_lt_mul_left (e2 ▸ hi.2) ha.le
    have h1' : -((S.side N p).val : ℝ) < 2 * (z i : ℝ) := by linarith
    have h2' : 2 * (z i : ℝ) < ((S.side N p).val : ℝ) := by linarith
    exact ⟨by exact_mod_cast h1', by exact_mod_cast h2'.le⟩
  rw [YM.Schedule.place, YM.Lattice.lift_eq_iff.mpr ⟨rfl, hbox⟩]

/-- The lattice point below a continuum point: the integer part of each coordinate in lattice units. -/
def near (N : ℕ) (X : Spacetime) : YM.Lattice.Cover := fun i => ⌊X i / S.a N⌋

/-- The grid points of the lattice points below `X` converge to `X` as the mesh goes to zero. -/
lemma tendsto_gridPoint_near {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) (X : Spacetime) :
    Tendsto (fun j => S.gridPoint (k j) (near S (k j) X)) atTop (𝓝 X) := by
  have ha : Tendsto (fun j => S.a (k j)) atTop (𝓝 0) := S.shrinks.comp hk
  have hcoord : ∀ i : Axis,
      Tendsto (fun j => S.a (k j) * ((⌊X i / S.a (k j)⌋ : ℤ) : ℝ)) atTop (𝓝 (X i)) := by
    intro i
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) ha
    have hpos := S.a_pos (k j)
    have h1 : ((⌊X i / S.a (k j)⌋ : ℤ) : ℝ) ≤ X i / S.a (k j) := Int.floor_le _
    have h2 : X i / S.a (k j) < ((⌊X i / S.a (k j)⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    rw [le_div_iff₀ hpos] at h1
    rw [div_lt_iff₀ hpos] at h2
    rw [Real.dist_eq, abs_le]
    constructor <;> nlinarith
  exact ((PiLp.continuous_toLp 2 (fun _ : Axis => ℝ)).tendsto _).comp (tendsto_pi_nhds.mpr hcoord)

/-- Along cover points whose grid points converge to a point inside the period, the torus positions of their
images converge to the same point. -/
lemma tendsto_place {q : ℕ} {k : ℕ → ℕ} {z : ℕ → YM.Lattice.Cover} {Z : Spacetime}
    (hz : Tendsto (fun j => S.gridPoint (k j) (z j)) atTop (𝓝 Z)) (hr : ‖Z‖ < S.radius q) :
    Tendsto (fun j => S.place (YM.Lattice.wrap (S.side (k j) q) (z j))) atTop (𝓝 Z) := by
  have hev : ∀ᶠ j in atTop, ‖S.gridPoint (k j) (z j)‖ < S.radius q :=
    hz.norm.eventually (gt_mem_nhds hr)
  refine Tendsto.congr' ?_ hz
  filter_upwards [hev] with j hj
  rw [place_wrap S hj]

/-- The same for the torus position of a difference of two images. -/
lemma tendsto_place_sub {q : ℕ} {k : ℕ → ℕ} {z z' : ℕ → YM.Lattice.Cover} {Z Z' : Spacetime}
    (hz : Tendsto (fun j => S.gridPoint (k j) (z j)) atTop (𝓝 Z))
    (hz' : Tendsto (fun j => S.gridPoint (k j) (z' j)) atTop (𝓝 Z'))
    (hr : ‖Z - Z'‖ < S.radius q) :
    Tendsto (fun j => S.place (YM.Lattice.wrap (S.side (k j) q) (z j)
        - YM.Lattice.wrap (S.side (k j) q) (z' j))) atTop (𝓝 (Z - Z')) := by
  have hd : Tendsto (fun j => S.gridPoint (k j) (z j - z' j)) atTop (𝓝 (Z - Z')) := by
    simp only [gridPoint_sub]
    exact hz.sub hz'
  have h := tendsto_place S hd hr
  simpa only [map_sub] using h

end schedule

/-! ### The lattice bound in the library's terms -/

section transfer

variable {g : GaugeGroup} {C : Family g.core} {f : Extraction.Order} {S : Table C.book}

/-- The clustering bound of `WilsonFamily.ClustersUniformly` on one lattice, for fixed insertions, shape `(M, η)`
and constant `K`, written with the library's lattice moments and torus positions. -/
def LatticeBoundAt (C : Family g.core) (Δ : ℝ) {n m : ℕ} (v : Fin n → C.book.Token)
    (w : Fin m → C.book.Token) (M η K : ℝ) (N p : ℕ) : Prop :=
  ∀ (x : Fin n → YM.Lattice.Site (C.side N p)) (y : Fin m → YM.Lattice.Site (C.side N p))
    (o : YM.Lattice.Site (C.side N p)),
    (∀ i, ‖C.S.place (x i - 0)‖ ≤ M) → (∀ i j, i ≠ j → η ≤ ‖C.S.place (x i - x j)‖) →
    (∀ i, ‖C.S.place (y i - o)‖ ≤ M) → (∀ i j, i ≠ j → η ≤ ‖C.S.place (y i - y j)‖) →
    2 * M + η ≤ ‖C.S.place o‖ →
    ‖C.numeric N p (Fin.append v w) (Fin.append x y) - C.numeric N p v x * C.numeric N p w y‖
      ≤ K * Real.exp (-Δ * ‖C.S.place o‖)

/-- The bound on all large volumes and, in each, all fine lattices. -/
def LatticeBound (C : Family g.core) (Δ : ℝ) {n m : ℕ} (v : Fin n → C.book.Token)
    (w : Fin m → C.book.Token) (M η K : ℝ) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop, LatticeBoundAt C Δ v w M η K N p

/-- Uniform clustering of the public family of a construction is the lattice bound in the library's terms. -/
lemma latticeBound_of_clusters {Δ : ℝ} (h : (wilsonFamily C).ClustersUniformly Δ) {n m : ℕ} (hn : 0 < n)
    (hm : 0 < m) (v : Fin n → C.book.Token) (w : Fin m → C.book.Token) (M η : ℝ) (hM : 0 ≤ M)
    (hη : 0 < η) : ∃ K : ℝ, LatticeBound C Δ v w M η K := by
  obtain ⟨K, hK⟩ := h n m hn hm v w M η hM hη
  refine ⟨K, hK.mono fun p hp => hp.mono fun N hN x y o hx1 hx2 hy1 hy2 ho => ?_⟩
  have h3 := hN x y o ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ ho
  rw [moment_eq, moment_eq, moment_eq] at h3
  exact h3

/-- The volume limit at one configuration with no coordinate ties. -/
lemma tendsto_volume {P : ℕ → Table C.book} (hVol : f.VolumePoints C S P) {n : ℕ} {x : YM.Points n}
    (hx : x ∈ YM.generic n) (v : Fin n → C.book.Token) :
    Tendsto (fun i => (P (f.per i)).read x v) atTop (𝓝 (S.read x v)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hVol n {x} isCompact_singleton (singleton_subset_iff.mpr hx) v ε hε] with i hi
  rw [dist_eq_norm]
  exact hi x rfl

/-- The lattice points below a tuple of continuum points converge to it. -/
lemma tendsto_grid_near (C : Family g.core) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {n : ℕ}
    (X : Fin n → Spacetime) :
    Tendsto (fun j => YM.Extraction.Order.grid C (k j) (fun i => near C.S (k j) (X i))) atTop
      (𝓝 (WithLp.toLp 2 X : YM.Points n)) :=
  ((PiLp.continuous_toLp 2 (fun _ : Fin n => YM.E4)).tendsto _).comp
    (tendsto_pi_nhds.mpr fun i => tendsto_gridPoint_near C.S hk (X i))

/-! ### Mesh to zero at a fixed period -/

/-- **The mesh step.** At a period that contains the two clusters, and on whose lattices the bound holds, the
bound holds for the fixed-period table: take the lattice points below the continuum points and let the mesh go to
zero. The shape conditions are strict at the continuum configuration, so they hold for the approximants. -/
lemma mesh_step {P : ℕ → Table C.book} (hMesh : f.Meshes C P) {Δ : ℝ} {n m : ℕ}
    (v : Fin n → C.book.Token) (w : Fin m → C.book.Token) {M η K : ℝ} {q : ℕ}
    (hq : ∀ᶠ N : ℕ in atTop, LatticeBoundAt C Δ v w M η K N q)
    (x : Fin n → Spacetime) (Y : Fin m → Spacetime) (t : ℝ) (ht0 : 0 ≤ t)
    (hxM : ∀ i, ‖x i‖ < M) (hxη : ∀ i j, i ≠ j → η < ‖x i - x j‖)
    (hYM : ∀ i, ‖Y i - Hierarchy.timeShift t‖ < M) (hYη : ∀ i j, i ≠ j → η < ‖Y i - Y j‖)
    (ht : 2 * M + η < t) (hR : t + 2 * |M| + 1 < C.S.radius q)
    (hcX : (WithLp.toLp 2 (Fin.append x Y) : YM.Points (n + m)) ∈ YM.Extraction.Cyclic C.S q (n + m))
    (hcx : (WithLp.toLp 2 x : YM.Points n) ∈ YM.Extraction.Cyclic C.S q n)
    (hcY : (WithLp.toLp 2 Y : YM.Points m) ∈ YM.Extraction.Cyclic C.S q m) :
    ‖(P q).read (WithLp.toLp 2 (Fin.append x Y)) (Fin.append v w)
        - (P q).read (WithLp.toLp 2 x) v * (P q).read (WithLp.toLp 2 Y) w‖
      ≤ K * Real.exp (-Δ * t) := by
  have hk : Tendsto (fun j => f.mesh j) atTop atTop := f.mesh.cofinal
  have hnts : ‖Hierarchy.timeShift t‖ = t := by
    rw [Hierarchy.timeShift, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg ht0]
  have hMabs : M ≤ |M| := le_abs_self M
  have hM0 : 0 ≤ |M| := abs_nonneg M
  -- the approximating cover points
  have hgx : ∀ i, Tendsto (fun j => C.S.gridPoint (f.mesh j) (near C.S (f.mesh j) (x i))) atTop (𝓝 (x i)) :=
    fun i => tendsto_gridPoint_near C.S hk (x i)
  have hgY : ∀ i, Tendsto (fun j => C.S.gridPoint (f.mesh j) (near C.S (f.mesh j) (Y i))) atTop (𝓝 (Y i)) :=
    fun i => tendsto_gridPoint_near C.S hk (Y i)
  have hgo : Tendsto (fun j => C.S.gridPoint (f.mesh j) (near C.S (f.mesh j) (Hierarchy.timeShift t)))
      atTop (𝓝 (Hierarchy.timeShift t)) := tendsto_gridPoint_near C.S hk _
  -- their images on the torus
  let sx : (j : ℕ) → Fin n → YM.Lattice.Site (C.side (f.mesh j) q) :=
    fun j i => YM.Lattice.wrap _ (near C.S (f.mesh j) (x i))
  let sY : (j : ℕ) → Fin m → YM.Lattice.Site (C.side (f.mesh j) q) :=
    fun j i => YM.Lattice.wrap _ (near C.S (f.mesh j) (Y i))
  let so : (j : ℕ) → YM.Lattice.Site (C.side (f.mesh j) q) :=
    fun j => YM.Lattice.wrap _ (near C.S (f.mesh j) (Hierarchy.timeShift t))
  -- the shape conditions hold for the approximants on fine lattices
  have e1 : ∀ᶠ j in atTop, ∀ i, ‖C.S.place (sx j i - 0)‖ ≤ M := by
    refine eventually_all.mpr fun i => ?_
    have h : Tendsto (fun j => C.S.place (sx j i - 0)) atTop (𝓝 (x i)) := by
      simp only [sub_zero]
      exact tendsto_place C.S (hgx i) (by linarith [hxM i])
    exact (h.norm.eventually (gt_mem_nhds (hxM i))).mono fun j hj => hj.le
  have e2 : ∀ᶠ j in atTop, ∀ i i', i ≠ i' → η ≤ ‖C.S.place (sx j i - sx j i')‖ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun i' => ?_
    by_cases hii : i = i'
    · exact Eventually.of_forall fun j h => absurd hii h
    have hr : ‖x i - x i'‖ < C.S.radius q := by
      linarith [norm_sub_le (x i) (x i'), hxM i, hxM i']
    have h := tendsto_place_sub C.S (hgx i) (hgx i') hr
    exact (h.norm.eventually (lt_mem_nhds (hxη i i' hii))).mono fun j hj _ => hj.le
  have e3 : ∀ᶠ j in atTop, ∀ i, ‖C.S.place (sY j i - so j)‖ ≤ M := by
    refine eventually_all.mpr fun i => ?_
    have h := tendsto_place_sub C.S (hgY i) hgo (q := q) (by linarith [hYM i])
    exact (h.norm.eventually (gt_mem_nhds (hYM i))).mono fun j hj => hj.le
  have e4 : ∀ᶠ j in atTop, ∀ i i', i ≠ i' → η ≤ ‖C.S.place (sY j i - sY j i')‖ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun i' => ?_
    by_cases hii : i = i'
    · exact Eventually.of_forall fun j h => absurd hii h
    have hr : ‖Y i - Y i'‖ < C.S.radius q := by
      have e : Y i - Y i' = (Y i - Hierarchy.timeShift t) - (Y i' - Hierarchy.timeShift t) := by abel
      rw [e]
      linarith [norm_sub_le (Y i - Hierarchy.timeShift t) (Y i' - Hierarchy.timeShift t), hYM i, hYM i']
    have h := tendsto_place_sub C.S (hgY i) (hgY i') hr
    exact (h.norm.eventually (lt_mem_nhds (hYη i i' hii))).mono fun j hj _ => hj.le
  have hso : Tendsto (fun j => C.S.place (so j)) atTop (𝓝 (Hierarchy.timeShift t)) :=
    tendsto_place C.S hgo (by rw [hnts]; linarith)
  have e5 : ∀ᶠ j in atTop, 2 * M + η ≤ ‖C.S.place (so j)‖ :=
    (hso.norm.eventually (lt_mem_nhds (by rw [hnts]; exact ht))).mono fun j hj => hj.le
  -- the lattice moments converge to the fixed-period table
  have hX : Tendsto (fun j => C.numeric (f.mesh j) q (Fin.append v w) (Fin.append (sx j) (sY j))) atTop
      (𝓝 ((P q).read (WithLp.toLp 2 (Fin.append x Y)) (Fin.append v w))) := by
    have hgrid : Tendsto (fun j => YM.Extraction.Order.grid C (f.mesh j)
        (Fin.append (fun i => near C.S (f.mesh j) (x i)) (fun i => near C.S (f.mesh j) (Y i)))) atTop
        (𝓝 (WithLp.toLp 2 (Fin.append x Y) : YM.Points (n + m))) := by
      refine (tendsto_grid_near C hk (Fin.append x Y)).congr fun j => ?_
      rw [comp_append (near C.S (f.mesh j)) x Y]
    have h := YM.Extraction.Order.evaluated f C hMesh q (n + m) (Fin.append v w) _ hcX _ hgrid
    refine h.congr fun j => ?_
    rw [comp_append (YM.Lattice.wrap (C.side (f.mesh j) q))]
  have hx' : Tendsto (fun j => C.numeric (f.mesh j) q v (sx j)) atTop
      (𝓝 ((P q).read (WithLp.toLp 2 x) v)) :=
    YM.Extraction.Order.evaluated f C hMesh q n v _ hcx _ (tendsto_grid_near C hk x)
  have hY' : Tendsto (fun j => C.numeric (f.mesh j) q w (sY j)) atTop
      (𝓝 ((P q).read (WithLp.toLp 2 Y) w)) :=
    YM.Extraction.Order.evaluated f C hMesh q m w _ hcY _ (tendsto_grid_near C hk Y)
  have hrhs : Tendsto (fun j => K * Real.exp (-Δ * ‖C.S.place (so j)‖)) atTop
      (𝓝 (K * Real.exp (-Δ * t))) := by
    have h := hso.norm
    rw [hnts] at h
    exact ((Real.continuous_exp.tendsto _).comp (h.const_mul (-Δ))).const_mul K
  refine le_of_tendsto_of_tendsto (hX.sub (hx'.mul hY')).norm hrhs ?_
  filter_upwards [hk.eventually hq, e1, e2, e3, e4, e5] with j hj h1 h2 h3 h4 h5
  exact hj (sx j) (sY j) (so j) h1 h2 h3 h4 h5

/-! ### Period to infinity, at configurations with no coordinate ties -/

/-- **The bound for the limit table at configurations with no coordinate ties.** -/
theorem read_clusters_generic (hpl : f.PointLimits C S) {Δ : ℝ} {n m : ℕ} (v : Fin n → C.book.Token)
    (w : Fin m → C.book.Token) {M η K : ℝ} (hK : LatticeBound C Δ v w M η K)
    (x : Fin n → Spacetime) (Y : Fin m → Spacetime) (t : ℝ) (ht0 : 0 ≤ t)
    (hxM : ∀ i, ‖x i‖ < M) (hxη : ∀ i j, i ≠ j → η < ‖x i - x j‖)
    (hYM : ∀ i, ‖Y i - Hierarchy.timeShift t‖ < M) (hYη : ∀ i j, i ≠ j → η < ‖Y i - Y j‖)
    (ht : 2 * M + η < t)
    (hgen : (WithLp.toLp 2 (Fin.append x Y) : YM.Points (n + m)) ∈ YM.generic (n + m)) :
    ‖S.read (WithLp.toLp 2 (Fin.append x Y)) (Fin.append v w)
        - S.read (WithLp.toLp 2 x) v * S.read (WithLp.toLp 2 Y) w‖ ≤ K * Real.exp (-Δ * t) := by
  obtain ⟨P, hMesh, hVol⟩ := hpl
  have hgx : (WithLp.toLp 2 x : YM.Points n) ∈ YM.generic n := by
    intro a i j hij
    have h : Fin.append x Y (Fin.castAdd m i) a = Fin.append x Y (Fin.castAdd m j) a := by
      rw [Fin.append_left, Fin.append_left]
      exact hij
    exact Fin.castAdd_injective n m (hgen a h)
  have hgY : (WithLp.toLp 2 Y : YM.Points m) ∈ YM.generic m := by
    intro a i j hij
    have h : Fin.append x Y (Fin.natAdd n i) a = Fin.append x Y (Fin.natAdd n j) a := by
      rw [Fin.append_right, Fin.append_right]
      exact hij
    exact Fin.natAdd_injective m n (hgen a h)
  have hper : Tendsto (fun i => f.per i) atTop atTop := f.per.cofinal
  have hrow : ∀ᶠ i in atTop,
      ‖(P (f.per i)).read (WithLp.toLp 2 (Fin.append x Y)) (Fin.append v w)
          - (P (f.per i)).read (WithLp.toLp 2 x) v * (P (f.per i)).read (WithLp.toLp 2 Y) w‖
        ≤ K * Real.exp (-Δ * t) := by
    filter_upwards [hper.eventually hK,
      hper.eventually (C.S.radius_diverges.eventually (eventually_gt_atTop (t + 2 * |M| + 1))),
      hper.eventually (YM.Extraction.room C.S
        (isCompact_singleton (x := (WithLp.toLp 2 (Fin.append x Y) : YM.Points (n + m))))),
      hper.eventually (YM.Extraction.room C.S (isCompact_singleton (x := (WithLp.toLp 2 x : YM.Points n)))),
      hper.eventually (YM.Extraction.room C.S (isCompact_singleton (x := (WithLp.toLp 2 Y : YM.Points m))))]
      with i hi hR h1 h2 h3
    exact mesh_step hMesh v w hi x Y t ht0 hxM hxη hYM hYη ht hR
      ((YM.Extraction.no_wrap_tie C.S (h1 rfl)).mpr hgen)
      ((YM.Extraction.no_wrap_tie C.S (h2 rfl)).mpr hgx)
      ((YM.Extraction.no_wrap_tie C.S (h3 rfl)).mpr hgY)
  exact le_of_tendsto ((tendsto_volume hVol hgen _).sub
    ((tendsto_volume hVol hgx v).mul (tendsto_volume hVol hgY w))).norm hrow

/-! ### From configurations with no coordinate ties to all separated configurations -/

/-- **The bound for the limit table at all separated configurations.** Configurations with no coordinate ties are
dense, the strict shape conditions are open, and the table is continuous at separated configurations. -/
theorem read_clusters (hpl : f.PointLimits C S) (hsm : S.Smooth) {Δ : ℝ} {n m : ℕ}
    (v : Fin n → C.book.Token) (w : Fin m → C.book.Token) {M η K : ℝ} (hK : LatticeBound C Δ v w M η K)
    (x : Fin n → Spacetime) (Y : Fin m → Spacetime) (t : ℝ) (ht0 : 0 ≤ t)
    (hxM : ∀ i, ‖x i‖ < M) (hxη : ∀ i j, i ≠ j → η < ‖x i - x j‖)
    (hYM : ∀ i, ‖Y i - Hierarchy.timeShift t‖ < M) (hYη : ∀ i j, i ≠ j → η < ‖Y i - Y j‖)
    (ht : 2 * M + η < t)
    (hX : (WithLp.toLp 2 (Fin.append x Y) : YM.Points (n + m)) ∈ YM.conf (n + m))
    (hx : (WithLp.toLp 2 x : YM.Points n) ∈ YM.conf n)
    (hY : (WithLp.toLp 2 Y : YM.Points m) ∈ YM.conf m) :
    ‖S.read (WithLp.toLp 2 (Fin.append x Y)) (Fin.append v w)
        - S.read (WithLp.toLp 2 x) v * S.read (WithLp.toLp 2 Y) w‖ ≤ K * Real.exp (-Δ * t) := by
  let X₀ : YM.Points (n + m) := WithLp.toLp 2 (Fin.append x Y)
  let L : YM.Points (n + m) → YM.Points n := fun X => WithLp.toLp 2 fun i => X (Fin.castAdd m i)
  let R : YM.Points (n + m) → YM.Points m := fun X => WithLp.toLp 2 fun j => X (Fin.natAdd n j)
  have hLc : Continuous L :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n => YM.E4)).comp
      (continuous_pi fun i => PiLp.continuous_apply 2 (fun _ : Fin (n + m) => YM.E4) (Fin.castAdd m i))
  have hRc : Continuous R :=
    (PiLp.continuous_toLp 2 (fun _ : Fin m => YM.E4)).comp
      (continuous_pi fun j => PiLp.continuous_apply 2 (fun _ : Fin (n + m) => YM.E4) (Fin.natAdd n j))
  have hl : ∀ i, X₀ (Fin.castAdd m i) = x i := fun i => Fin.append_left x Y i
  have hr : ∀ j, X₀ (Fin.natAdd n j) = Y j := fun j => Fin.append_right x Y j
  have hL0 : L X₀ = WithLp.toLp 2 x := by
    apply PiLp.ext
    intro i
    exact hl i
  have hR0 : R X₀ = WithLp.toLp 2 Y := by
    apply PiLp.ext
    intro j
    exact hr j
  have hcont : ContinuousAt
      (fun X => ‖S.read X (Fin.append v w) - S.read (L X) v * S.read (R X) w‖) X₀ := by
    have c1 : ContinuousAt (fun X => S.read X (Fin.append v w)) X₀ :=
      (S.smooth_read hsm _).continuousOn.continuousAt ((YM.conf_open _).mem_nhds hX)
    have c2 : ContinuousAt (fun X => S.read (L X) v) X₀ :=
      ContinuousAt.comp (g := fun Z => S.read Z v)
        ((S.smooth_read hsm v).continuousOn.continuousAt ((YM.conf_open _).mem_nhds (hL0 ▸ hx)))
        hLc.continuousAt
    have c3 : ContinuousAt (fun X => S.read (R X) w) X₀ :=
      ContinuousAt.comp (g := fun Z => S.read Z w)
        ((S.smooth_read hsm w).continuousOn.continuousAt ((YM.conf_open _).mem_nhds (hR0 ▸ hY)))
        hRc.continuousAt
    exact (c1.sub (c2.mul c3)).norm
  -- the strict shape conditions hold near the configuration
  have hev : ∀ᶠ X in 𝓝 X₀,
      (∀ i, ‖X (Fin.castAdd m i)‖ < M) ∧
      (∀ i j, i ≠ j → η < ‖X (Fin.castAdd m i) - X (Fin.castAdd m j)‖) ∧
      (∀ i, ‖X (Fin.natAdd n i) - Hierarchy.timeShift t‖ < M) ∧
      (∀ i j, i ≠ j → η < ‖X (Fin.natAdd n i) - X (Fin.natAdd n j)‖) := by
    refine (eventually_all.mpr fun i => ?_).and ((eventually_all.mpr fun i => eventually_all.mpr fun j => ?_).and
      ((eventually_all.mpr fun i => ?_).and (eventually_all.mpr fun i => eventually_all.mpr fun j => ?_)))
    · have hc : Continuous fun X : YM.Points (n + m) => ‖X (Fin.castAdd m i)‖ := by fun_prop
      exact (hc.tendsto X₀).eventually (gt_mem_nhds (by rw [hl]; exact hxM i))
    · by_cases hij : i = j
      · exact Eventually.of_forall fun _ h => absurd hij h
      have hc : Continuous fun X : YM.Points (n + m) => ‖X (Fin.castAdd m i) - X (Fin.castAdd m j)‖ := by
        fun_prop
      exact ((hc.tendsto X₀).eventually (lt_mem_nhds (by rw [hl, hl]; exact hxη i j hij))).mono
        fun _ h _ => h
    · have hc : Continuous fun X : YM.Points (n + m) => ‖X (Fin.natAdd n i) - Hierarchy.timeShift t‖ := by
        fun_prop
      exact (hc.tendsto X₀).eventually (gt_mem_nhds (by rw [hr]; exact hYM i))
    · by_cases hij : i = j
      · exact Eventually.of_forall fun _ h => absurd hij h
      have hc : Continuous fun X : YM.Points (n + m) => ‖X (Fin.natAdd n i) - X (Fin.natAdd n j)‖ := by
        fun_prop
      exact ((hc.tendsto X₀).eventually (lt_mem_nhds (by rw [hr, hr]; exact hYη i j hij))).mono
        fun _ h _ => h
  haveI : (𝓝[YM.generic (n + m)] X₀).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (YM.Dash.full (n + m) X₀)
  rw [← hL0, ← hR0]
  refine le_of_tendsto (x := 𝓝[YM.generic (n + m)] X₀) (hcont.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hev, self_mem_nhdsWithin]
    with X hXs hXg
  obtain ⟨h1, h2, h3, h4⟩ := hXs
  have happ : Fin.append (fun i => X (Fin.castAdd m i)) (fun j => X (Fin.natAdd n j)) = X.ofLp := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;> simp
  have key := read_clusters_generic hpl v w hK (fun i => X (Fin.castAdd m i)) (fun j => X (Fin.natAdd n j))
    t ht0 h1 h2 h3 h4 ht (by rw [happ]; exact hXg)
  rw [happ] at key
  exact key

end transfer

/-! ### The transfer step and the terminal -/

section main

variable {g : GaugeGroup} {C : Family g.core} {p : Extraction.Order} {S : Table C.book}
variable (F : Final C p S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)

/-- **The transfer step for the submission's construction.** If the lattice family clusters uniformly in physical
units at rate `Δ`, the correlations of the mixed continuum state cluster in Euclidean time at rate `Δ`. From their
point limits (`Seed.generic`). -/
theorem hierarchy_timeClusters {Δ : ℝ} (h : (wilsonFamily C).ClustersUniformly Δ) :
    (hierarchy F Q).TimeClustersAt none Δ := by
  intro n m hn hm a b M η hM hη
  obtain ⟨K, hK⟩ := latticeBound_of_clusters h hn hm (fun i => quoteTag (a i)) (fun j => quoteTag (b j))
    (M + η / 8) (η / 2) (by positivity) (by positivity)
  refine ⟨K, fun x y t hx hy ht hxc hYc hXc => ?_⟩
  have hs := F.room.kernel.laws.toSymmetric
  have ht0 : 0 ≤ t := by linarith
  have key := read_clusters F.room.generic F.room.kernel.smooth _ _ hK x
    (fun j => y j + Hierarchy.timeShift t) t ht0
    (fun i => by linarith [hx.1 i]) (fun i j hij => by linarith [hx.2 i j hij])
    (fun i => by rw [add_sub_cancel_right]; linarith [hy.1 i])
    (fun i j hij => by rw [add_sub_add_right_eq_sub]; linarith [hy.2 i j hij])
    (by linarith) hXc hxc hYc
  have hab : S.classTokens ∘ Fin.append (fun i => quoteTag (a i)) (fun j => quoteTag (b j))
      = (Fin.append a b : Fin (n + m) → S.Tag) := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simp only [Fin.append_left, Function.comp_apply]
      exact classTokens_quoteTag (a i)
    · simp only [Fin.append_right, Function.comp_apply]
      exact classTokens_quoteTag (b i)
  have ha : (S.classTokens ∘ fun i => quoteTag (a i)) = a := funext fun i => classTokens_quoteTag (a i)
  have hb : (S.classTokens ∘ fun i => quoteTag (b i)) = b := funext fun i => classTokens_quoteTag (b i)
  have e1 := S.at_project S hs (fun _ => le_rfl) hXc
    (Fin.append (fun i => quoteTag (a i)) (fun j => quoteTag (b j)))
  have e2 := S.at_project S hs (fun _ => le_rfl) hxc (fun i => quoteTag (a i))
  have e3 := S.at_project S hs (fun _ => le_rfl) hYc (fun i => quoteTag (b i))
  rw [hab] at e1
  rw [ha] at e2
  rw [hb] at e3
  change ‖S.useAt S _ (Fin.append a b) - S.useAt S _ a * S.useAt S _ b‖ ≤ _
  rw [e1, e2, e3]
  exact key

/-- **The terminal from the clustering input alone.** For the submission's construction the Euclidean vectors
(`hierarchy_euclideanVectors`) and the transfer step (`hierarchy_timeClusters`) are proved, so the mass gap follows
from uniform clustering of the lattice family and coincidence of the phases. -/
theorem jointExistenceWithGap_of_constructedClustering (hP : ConstructedClusteringInput) :
    JointExistenceWithGap := by
  intro g hg
  obtain ⟨C, hreg, Δ, hΔ, hcl, horders⟩ := hP g hg
  refine ⟨wilsonFamily C, hreg, fun p hp => ?_⟩
  obtain ⟨q, hq, o, S, F, Q, hT, hph⟩ := horders p hp
  have hmixed : (hierarchy F Q).TimeClustersAt none Δ := hierarchy_timeClusters F Q hcl
  have hselected := hmixed.of_phasesAgree hph (hierarchy F Q).selected
  exact ⟨q, hq, hierarchy F Q, hT, Δ,
    Hierarchy.hasMassGap_of_euclideanVectors hT (hierarchy_euclideanVectors F Q) hΔ hselected⟩

end main

end YangMills
