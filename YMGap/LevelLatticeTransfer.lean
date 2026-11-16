import YMGap.ConstructedTransfer

/-!
# The continuum transfer on lattice approximants of one's choice (2026-11-15)

Tom: "Restate on the lattice", "Yes, check the transfer", "Yes, rerun it".

`ConstructedTransfer.lean` passes uniform clustering of the lattice family to the continuum correlations. Its mesh
step (`mesh_step`) approximates a continuum configuration by the lattice points just below it, and so asks for
the lattice bound at every site. The work with their descent (`ReferenceLevel.lean`) reaches only the sites that
lie on the lattice of a level (`YangMills.OnLevel`, `ClustersOnLevels`).

## What is here

* `tendsto_grid_of`: a tuple of lattice points whose grid points converge gives a convergent configuration.
* **`mesh_step_of_approximants`**: the mesh step for any sequences of lattice points converging to the continuum
  points, with the lattice bound asked only at those sequences. The proof is that of `mesh_step` with the floor
  points replaced by the given sequences; its helper lemmas (`tendsto_place`, `tendsto_place_sub`) and their
  `YM.Extraction.Order.evaluated` were already stated for arbitrary sequences.

## Not here

The rest of the rerun: (a) the approximants on a level lattice (for a configuration of points of the level-`j`
lattice, the constant sequence of its sites at the finer cutoffs, and that these sites are `OnLevel`); (b) the
volume limit at a fixed level; (c) the density of the level lattices and the continuity of the limit
correlations; (d) the terminal from `ClustersOnLevels`.

Checked alone with `lake env lean` against the existing build; no `lake build` was run.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary
open Function Set Filter
open scoped Topology Matrix.Norms.Frobenius

section transfer

variable {g : GaugeGroup} {C : Family g.core} {f : Extraction.Order} {S : Table C.book}

/-- A tuple of lattice points whose grid points converge gives a convergent configuration. -/
lemma tendsto_grid_of (C : Family g.core) {k : ℕ → ℕ} {n : ℕ} (r : ℕ → Fin n → YM.Lattice.Cover)
    (X : Fin n → Spacetime)
    (h : ∀ i, Tendsto (fun j => C.S.gridPoint (k j) (r j i)) atTop (𝓝 (X i))) :
    Tendsto (fun j => YM.Extraction.Order.grid C (k j) (r j)) atTop
      (𝓝 (WithLp.toLp 2 X : YM.Points n)) :=
  ((PiLp.continuous_toLp 2 (fun _ : Fin n => YM.E4)).tendsto _).comp (tendsto_pi_nhds.mpr fun i => h i)

/-- **The mesh step for lattice approximants of one's choice.** At a period that contains the two clusters: if
sequences of lattice points converge to the continuum points, and the lattice bound holds along those sequences
whenever they satisfy the shape conditions, the bound holds for the fixed-period table. -/
lemma mesh_step_of_approximants {P : ℕ → Table C.book} (hMesh : f.Meshes C P) {Δ : ℝ} {n m : ℕ}
    (v : Fin n → C.book.Token) (w : Fin m → C.book.Token) {M η K : ℝ} {q : ℕ}
    (rx : ℕ → Fin n → YM.Lattice.Cover) (rY : ℕ → Fin m → YM.Lattice.Cover) (ro : ℕ → YM.Lattice.Cover)
    (x : Fin n → Spacetime) (Y : Fin m → Spacetime) (t : ℝ) (ht0 : 0 ≤ t)
    (hgx0 : ∀ i, Tendsto (fun j => C.S.gridPoint (f.mesh j) (rx j i)) atTop (𝓝 (x i)))
    (hgY0 : ∀ i, Tendsto (fun j => C.S.gridPoint (f.mesh j) (rY j i)) atTop (𝓝 (Y i)))
    (hgo0 : Tendsto (fun j => C.S.gridPoint (f.mesh j) (ro j)) atTop (𝓝 (Hierarchy.timeShift t)))
    (hq : ∀ᶠ j : ℕ in atTop,
      (∀ i, ‖C.S.place (YM.Lattice.wrap (C.side (f.mesh j) q) (rx j i) - 0)‖ ≤ M) →
      (∀ i i', i ≠ i' → η ≤ ‖C.S.place (YM.Lattice.wrap (C.side (f.mesh j) q) (rx j i)
          - YM.Lattice.wrap (C.side (f.mesh j) q) (rx j i'))‖) →
      (∀ i, ‖C.S.place (YM.Lattice.wrap (C.side (f.mesh j) q) (rY j i)
          - YM.Lattice.wrap (C.side (f.mesh j) q) (ro j))‖ ≤ M) →
      (∀ i i', i ≠ i' → η ≤ ‖C.S.place (YM.Lattice.wrap (C.side (f.mesh j) q) (rY j i)
          - YM.Lattice.wrap (C.side (f.mesh j) q) (rY j i'))‖) →
      2 * M + η ≤ ‖C.S.place (YM.Lattice.wrap (C.side (f.mesh j) q) (ro j))‖ →
      ‖C.numeric (f.mesh j) q (Fin.append v w)
            (Fin.append (fun i => YM.Lattice.wrap (C.side (f.mesh j) q) (rx j i))
              (fun i => YM.Lattice.wrap (C.side (f.mesh j) q) (rY j i)))
          - C.numeric (f.mesh j) q v (fun i => YM.Lattice.wrap (C.side (f.mesh j) q) (rx j i))
            * C.numeric (f.mesh j) q w (fun i => YM.Lattice.wrap (C.side (f.mesh j) q) (rY j i))‖
        ≤ K * Real.exp (-Δ * ‖C.S.place (YM.Lattice.wrap (C.side (f.mesh j) q) (ro j))‖))
    (hxM : ∀ i, ‖x i‖ < M) (hxη : ∀ i j, i ≠ j → η < ‖x i - x j‖)
    (hYM : ∀ i, ‖Y i - Hierarchy.timeShift t‖ < M) (hYη : ∀ i j, i ≠ j → η < ‖Y i - Y j‖)
    (ht : 2 * M + η < t) (hR : t + 2 * |M| + 1 < C.S.radius q)
    (hcX : (WithLp.toLp 2 (Fin.append x Y) : YM.Points (n + m)) ∈ YM.Extraction.Cyclic C.S q (n + m))
    (hcx : (WithLp.toLp 2 x : YM.Points n) ∈ YM.Extraction.Cyclic C.S q n)
    (hcY : (WithLp.toLp 2 Y : YM.Points m) ∈ YM.Extraction.Cyclic C.S q m) :
    ‖(P q).read (WithLp.toLp 2 (Fin.append x Y)) (Fin.append v w)
        - (P q).read (WithLp.toLp 2 x) v * (P q).read (WithLp.toLp 2 Y) w‖
      ≤ K * Real.exp (-Δ * t) := by
  have happ : ∀ i : Fin (n + m), Tendsto
      (fun j => C.S.gridPoint (f.mesh j) (Fin.append (fun i => rx j i) (fun i => rY j i) i)) atTop
      (𝓝 (Fin.append x Y i)) := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa only [Fin.append_left] using hgx0 i
    · simpa only [Fin.append_right] using hgY0 i
  have hk : Tendsto (fun j => f.mesh j) atTop atTop := f.mesh.cofinal
  have hnts : ‖Hierarchy.timeShift t‖ = t := by
    rw [Hierarchy.timeShift, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg ht0]
  have hMabs : M ≤ |M| := le_abs_self M
  have hM0 : 0 ≤ |M| := abs_nonneg M
  -- the approximating cover points
  have hgx : ∀ i, Tendsto (fun j => C.S.gridPoint (f.mesh j) (rx j i)) atTop (𝓝 (x i)) :=
    hgx0
  have hgY : ∀ i, Tendsto (fun j => C.S.gridPoint (f.mesh j) (rY j i)) atTop (𝓝 (Y i)) :=
    hgY0
  have hgo : Tendsto (fun j => C.S.gridPoint (f.mesh j) (ro j))
      atTop (𝓝 (Hierarchy.timeShift t)) := hgo0
  -- their images on the torus
  let sx : (j : ℕ) → Fin n → YM.Lattice.Site (C.side (f.mesh j) q) :=
    fun j i => YM.Lattice.wrap _ (rx j i)
  let sY : (j : ℕ) → Fin m → YM.Lattice.Site (C.side (f.mesh j) q) :=
    fun j i => YM.Lattice.wrap _ (rY j i)
  let so : (j : ℕ) → YM.Lattice.Site (C.side (f.mesh j) q) :=
    fun j => YM.Lattice.wrap _ (ro j)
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
        (Fin.append (fun i => rx j i) (fun i => rY j i))) atTop
        (𝓝 (WithLp.toLp 2 (Fin.append x Y) : YM.Points (n + m))) := by
      exact tendsto_grid_of C (fun j => Fin.append (fun i => rx j i) (fun i => rY j i)) (Fin.append x Y) happ
    have h := YM.Extraction.Order.evaluated f C hMesh q (n + m) (Fin.append v w) _ hcX _ hgrid
    refine h.congr fun j => ?_
    rw [comp_append (YM.Lattice.wrap (C.side (f.mesh j) q))]
  have hx' : Tendsto (fun j => C.numeric (f.mesh j) q v (sx j)) atTop
      (𝓝 ((P q).read (WithLp.toLp 2 x) v)) :=
    YM.Extraction.Order.evaluated f C hMesh q n v _ hcx _ (tendsto_grid_of C rx x hgx0)
  have hY' : Tendsto (fun j => C.numeric (f.mesh j) q w (sY j)) atTop
      (𝓝 ((P q).read (WithLp.toLp 2 Y) w)) :=
    YM.Extraction.Order.evaluated f C hMesh q m w _ hcY _ (tendsto_grid_of C rY Y hgY0)
  have hrhs : Tendsto (fun j => K * Real.exp (-Δ * ‖C.S.place (so j)‖)) atTop
      (𝓝 (K * Real.exp (-Δ * t))) := by
    have h := hso.norm
    rw [hnts] at h
    exact ((Real.continuous_exp.tendsto _).comp (h.const_mul (-Δ))).const_mul K
  refine le_of_tendsto_of_tendsto (hX.sub (hx'.mul hY')).norm hrhs ?_
  filter_upwards [hq, e1, e2, e3, e4, e5] with j hj h1 h2 h3 h4 h5
  exact hj h1 h2 h3 h4 h5

end transfer

end YangMills
