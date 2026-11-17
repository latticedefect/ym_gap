import YMGap.LevelLatticeTransfer
import YMGap.ConstructedPhases
import YMGap.ReferenceCoupling

/-!
# The level route on the level lattices (plan B2, 2026-11-17)

Tom: "go back to your list and get everything sorted".

## Where this comes from

`ReferenceLevel.ClustersOnLevels` is uniform clustering with the insertion sites restricted to the lattice of a level
`j` (every level from some `j₀` on, one constant), and `clustersOnLevels_of_descent` proves it from the two decay
statements restricted the same way (`ProjectedDecayOn`, `ConditionalDecayOn`), which are the points their descent
`YM.Multi.rolling` covers. Its docstring records what was missing: "the passage from `ClustersOnLevels` to the
terminal", a rerun of the continuum transfer (`ConstructedTransfer`: `mesh_step`, `read_clusters_generic`,
`read_clusters`, `hierarchy_timeClusters`) with exact on-level points in place of the floor points, and a density
step. `LevelLatticeTransfer.mesh_step_of_approximants` was the first piece. This file is the rest.

## What is here

* `levelAt C p j z m`: the site of the level-`j` site `z` at every cutoff `m ≥ j`, by iterating their embedding.
  `levelAt_self`, `levelAt_succ`, `onLevelAt_levelAt` (it is on the level lattice), `place_levelAt` (its physical
  position does not move: `embeds_place`), `gridPoint_lift_levelAt`.
* `OnLevelAt C p j N x`: `OnLevel` at a cutoff `N` written without `j + k`; `LevelBody`: the bound of
  `ClustersOnLevels` at one lattice; `levelBody_of_clusters`: `ClustersOnLevels` gives it at all large `N`.
* **`read_clusters_level_generic`**: the bound for the limit table at a configuration with no coordinate ties all of
  whose points lie on the lattice of a level `j ≥ j₀`: the approximants are the on-level sites themselves, constant
  in physical position, and `mesh_step_of_approximants` takes the cutoff to infinity, then the volume.
* `isOpen_generic`, **`dense_levelGen`**: configurations with no coordinate ties on the lattice of some level
  `j ≥ j₀` are dense (the level lattices refine and the configurations with no ties are open and dense).
* **`read_clusters_level`**: the bound at all separated configurations (continuity of the limit correlations,
  `smooth_read`, as in `read_clusters`).
* **`hierarchy_timeClusters_level`**: `ClustersOnLevels` gives clustering of the mixed continuum state in Euclidean
  time; with `phasesAgree_of_uniqueHeat` the phases agree.
* **Doors**: `ConstructedLevelClustering` and `jointExistenceWithGap_of_levelClustering`; the descent on the level
  lattices, `ProjectedInputRefOn`, `ConditionalInputOn`, **`jointExistenceWithGap_of_descentOn`** (with
  `ReferenceGapAbove`).

## What is open

`ProjectedInputRefOn` and `ConditionalInputOn` (and `ReferenceGapAbove`): the same mathematics as the level route's
inputs, asked only at sites on the level lattices. No `sorry` in this file.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary
open Function Set Filter
open scoped Topology Matrix.Norms.Frobenius

namespace LevelRoute

variable {g : GaugeGroup}

/-! ### On-level sites -/

/-- **The site of a level-`j` site at every cutoff**, by iterating their embedding from level `j` up (and the site
`z` itself at `m = j`; `0` below `j`, never used). -/
def levelAt (C : Family g.core) (p j : ℕ) (z : YM.Lattice.Site (C.side j p)) :
    (m : ℕ) → YM.Lattice.Site (C.side m p)
  | 0 => if h : j = 0 then cast (congrArg (fun m => YM.Lattice.Site (C.side m p)) h) z else 0
  | m + 1 => if h : j = m + 1 then cast (congrArg (fun m => YM.Lattice.Site (C.side m p)) h) z
      else (C.path.levels.clock.op m p).ratio.embed (levelAt C p j z m)

lemma levelAt_self (C : Family g.core) (p j : ℕ) (z : YM.Lattice.Site (C.side j p)) :
    levelAt C p j z j = z := by
  cases j with
  | zero => simp [levelAt]
  | succ m => simp [levelAt]

lemma levelAt_succ (C : Family g.core) (p j : ℕ) (z : YM.Lattice.Site (C.side j p)) {m : ℕ} (hm : j ≤ m) :
    levelAt C p j z (m + 1) = (C.path.levels.clock.op m p).ratio.embed (levelAt C p j z m) := by
  simp only [levelAt]
  rw [dif_neg (by omega)]

/-- `OnLevel` at a cutoff `N`: reached from a level-`j` site by the embeddings of the steps from `j` to `N`. -/
def OnLevelAt (C : Family g.core) (p j N : ℕ) (x : YM.Lattice.Site (C.side N p)) : Prop :=
  ∃ o : ∀ m : ℕ, YM.Lattice.Site (C.side m p),
    (∀ m, j ≤ m → m < N → (C.path.levels.clock.op m p).ratio.embed (o m) = o (m + 1)) ∧ o N = x

lemma onLevelAt_levelAt (C : Family g.core) (p j : ℕ) (z : YM.Lattice.Site (C.side j p)) (N : ℕ) :
    OnLevelAt C p j N (levelAt C p j z N) :=
  ⟨levelAt C p j z, fun _ hm _ => (levelAt_succ C p j z hm).symm, rfl⟩

lemma place_levelAt_add (C : Family g.core) (p j : ℕ) (z : YM.Lattice.Site (C.side j p)) (k : ℕ) :
    C.S.place (levelAt C p j z (j + k)) = C.S.place z := by
  induction k with
  | zero => exact congrArg _ (levelAt_self C p j z)
  | succ k ih =>
    show C.S.place (levelAt C p j z (j + k + 1)) = _
    rw [levelAt_succ C p j z (Nat.le_add_right j k), C.S.embeds_place, ih]

lemma place_levelAt (C : Family g.core) (p j : ℕ) (z : YM.Lattice.Site (C.side j p)) {N : ℕ} (hN : j ≤ N) :
    C.S.place (levelAt C p j z N) = C.S.place z := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  exact place_levelAt_add C p j z k

/-- The cover point of the on-level site at cutoff `N` is at the physical position of the level-`j` point. -/
lemma gridPoint_lift_levelAt (C : Family g.core) (p j : ℕ) (c : YM.Lattice.Cover) {N : ℕ} (hN : j ≤ N)
    (hc : ‖C.S.gridPoint j c‖ < C.S.radius p) :
    C.S.gridPoint N (YM.Lattice.lift (levelAt C p j (YM.Lattice.wrap (C.side j p) c) N)) = C.S.gridPoint j c := by
  change C.S.place (levelAt C p j (YM.Lattice.wrap (C.side j p) c) N) = _
  rw [place_levelAt C p j _ hN, place_wrap C.S hc]

/-! ### The bound of `ClustersOnLevels` at one lattice -/

/-- **The bound of `ClustersOnLevels` at the lattice `(N, p)`**, for insertions on the lattice of level `j`. -/
def LevelBody (C : Family g.core) (Δ K M η : ℝ) {n m : ℕ} (v : Fin n → C.book.Token) (w : Fin m → C.book.Token)
    (j p N : ℕ) : Prop :=
  ∀ (x : Fin n → YM.Lattice.Site ((wilsonFamily C).period p * (wilsonFamily C).denominator N))
    (y : Fin m → YM.Lattice.Site ((wilsonFamily C).period p * (wilsonFamily C).denominator N))
    (o : YM.Lattice.Site ((wilsonFamily C).period p * (wilsonFamily C).denominator N)),
    (∀ i, OnLevelAt C p j N (x i)) → (∀ i, OnLevelAt C p j N (y i)) →
    (wilsonFamily C).Shaped N p M η 0 x → (wilsonFamily C).Shaped N p M η o y →
    2 * M + η ≤ ‖(wilsonFamily C).place N p o‖ →
    ‖(wilsonFamily C).finiteMoment N p (Fin.append v w) (Fin.append x y)
        - (wilsonFamily C).finiteMoment N p v x * (wilsonFamily C).finiteMoment N p w y‖
      ≤ K * Real.exp (-Δ * ‖(wilsonFamily C).place N p o‖)

/-- `ClustersOnLevels` gives the bound at all large cutoffs, level by level. -/
lemma levelBody_of_clusters {C : Family g.core} {Δ : ℝ} (h : ClustersOnLevels C Δ) {n m : ℕ} (hn : 0 < n)
    (hm : 0 < m) (v : Fin n → C.book.Token) (w : Fin m → C.book.Token) (M η : ℝ) (hM : 0 ≤ M) (hη : 0 < η) :
    ∃ (j₀ : ℕ) (K : ℝ), ∀ j, j₀ ≤ j → ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop, LevelBody C Δ K M η v w j p N := by
  obtain ⟨j₀, K, hK⟩ := h n m hn hm v w M η hM hη
  refine ⟨j₀, K, fun j hj => (hK j hj).mono fun p hp => ?_⟩
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hp
  refine eventually_atTop.mpr ⟨j + k₀, fun N hN => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right j k₀) hN)
  exact hk₀ k (by omega)

/-! ### The limit table at configurations on a level lattice -/

section transfer

variable {C : Family g.core} {f : Extraction.Order} {S : Table C.book}

/-- **The bound for the limit table at a configuration with no coordinate ties on the lattice of level `j`.** The
approximants are the on-level sites of the configuration's points, whose physical positions are the points
themselves; `mesh_step_of_approximants` takes the cutoff to infinity at each large period, then the period. -/
theorem read_clusters_level_generic (hpl : f.PointLimits C S) {Δ : ℝ} {n m : ℕ} (v : Fin n → C.book.Token)
    (w : Fin m → C.book.Token) {M η K : ℝ} {j : ℕ}
    (hK : ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop, LevelBody C Δ K M η v w j p N)
    (x : Fin n → Spacetime) (Y : Fin m → Spacetime) (cx : Fin n → YM.Lattice.Cover)
    (cY : Fin m → YM.Lattice.Cover) (hcx : ∀ i, x i = C.S.gridPoint j (cx i))
    (hcY : ∀ i, Y i = C.S.gridPoint j (cY i)) (t : ℝ) (ht0 : 0 ≤ t)
    (hxM : ∀ i, ‖x i‖ < M) (hxη : ∀ i i', i ≠ i' → η < ‖x i - x i'‖)
    (hYM : ∀ i, ‖Y i - Hierarchy.timeShift t‖ < M) (hYη : ∀ i i', i ≠ i' → η < ‖Y i - Y i'‖)
    (ht : 2 * M + η < t)
    (hgen : (WithLp.toLp 2 (Fin.append x Y) : YM.Points (n + m)) ∈ YM.generic (n + m)) :
    ‖S.read (WithLp.toLp 2 (Fin.append x Y)) (Fin.append v w)
        - S.read (WithLp.toLp 2 x) v * S.read (WithLp.toLp 2 Y) w‖ ≤ K * Real.exp (-Δ * t) := by
  obtain ⟨P, hMesh, hVol⟩ := hpl
  have hgx : (WithLp.toLp 2 x : YM.Points n) ∈ YM.generic n := by
    intro a i i' hii
    have h : Fin.append x Y (Fin.castAdd m i) a = Fin.append x Y (Fin.castAdd m i') a := by
      rw [Fin.append_left, Fin.append_left]
      exact hii
    exact Fin.castAdd_injective n m (hgen a h)
  have hgY : (WithLp.toLp 2 Y : YM.Points m) ∈ YM.generic m := by
    intro a i i' hii
    have h : Fin.append x Y (Fin.natAdd n i) a = Fin.append x Y (Fin.natAdd n i') a := by
      rw [Fin.append_right, Fin.append_right]
      exact hii
    exact Fin.natAdd_injective m n (hgen a h)
  have hper : Tendsto (fun i => f.per i) atTop atTop := f.per.cofinal
  have hmesh : Tendsto (fun j' => f.mesh j') atTop atTop := f.mesh.cofinal
  have hnts : ‖Hierarchy.timeShift t‖ = t := by
    rw [Hierarchy.timeShift, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg ht0]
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
    set q := f.per i with hq
    have hMabs : M ≤ |M| := le_abs_self M
    have hxr : ∀ i', ‖C.S.gridPoint j (cx i')‖ < C.S.radius q := fun i' => by
      rw [← hcx i']; linarith [hxM i', abs_nonneg M]
    have hYr : ∀ i', ‖C.S.gridPoint j (cY i')‖ < C.S.radius q := fun i' => by
      rw [← hcY i']
      have := norm_sub_norm_le (Y i') (Hierarchy.timeShift t)
      linarith [hYM i', abs_nonneg M]
    let rx : ℕ → Fin n → YM.Lattice.Cover := fun j' i' =>
      YM.Lattice.lift (levelAt C q j (YM.Lattice.wrap (C.side j q) (cx i')) (f.mesh j'))
    let rY : ℕ → Fin m → YM.Lattice.Cover := fun j' i' =>
      YM.Lattice.lift (levelAt C q j (YM.Lattice.wrap (C.side j q) (cY i')) (f.mesh j'))
    let ro : ℕ → YM.Lattice.Cover := fun j' => near C.S (f.mesh j') (Hierarchy.timeShift t)
    have hge : ∀ᶠ j' in atTop, j ≤ f.mesh j' := hmesh.eventually (eventually_ge_atTop j)
    have hgx0 : ∀ i', Tendsto (fun j' => C.S.gridPoint (f.mesh j') (rx j' i')) atTop (𝓝 (x i')) := fun i' =>
      tendsto_const_nhds.congr' (hge.mono fun j' hj' =>
        ((gridPoint_lift_levelAt C q j (cx i') hj' (hxr i')).trans (hcx i').symm).symm)
    have hgY0 : ∀ i', Tendsto (fun j' => C.S.gridPoint (f.mesh j') (rY j' i')) atTop (𝓝 (Y i')) := fun i' =>
      tendsto_const_nhds.congr' (hge.mono fun j' hj' =>
        ((gridPoint_lift_levelAt C q j (cY i') hj' (hYr i')).trans (hcY i').symm).symm)
    have hgo0 : Tendsto (fun j' => C.S.gridPoint (f.mesh j') (ro j')) atTop (𝓝 (Hierarchy.timeShift t)) :=
      tendsto_gridPoint_near C.S hmesh (Hierarchy.timeShift t)
    have hq' : ∀ᶠ j' : ℕ in atTop,
        (∀ i', ‖C.S.place (YM.Lattice.wrap (C.side (f.mesh j') q) (rx j' i') - 0)‖ ≤ M) →
        (∀ i' i'', i' ≠ i'' → η ≤ ‖C.S.place (YM.Lattice.wrap (C.side (f.mesh j') q) (rx j' i')
            - YM.Lattice.wrap (C.side (f.mesh j') q) (rx j' i''))‖) →
        (∀ i', ‖C.S.place (YM.Lattice.wrap (C.side (f.mesh j') q) (rY j' i')
            - YM.Lattice.wrap (C.side (f.mesh j') q) (ro j'))‖ ≤ M) →
        (∀ i' i'', i' ≠ i'' → η ≤ ‖C.S.place (YM.Lattice.wrap (C.side (f.mesh j') q) (rY j' i')
            - YM.Lattice.wrap (C.side (f.mesh j') q) (rY j' i''))‖) →
        2 * M + η ≤ ‖C.S.place (YM.Lattice.wrap (C.side (f.mesh j') q) (ro j'))‖ →
        ‖C.numeric (f.mesh j') q (Fin.append v w)
              (Fin.append (fun i' => YM.Lattice.wrap (C.side (f.mesh j') q) (rx j' i'))
                (fun i' => YM.Lattice.wrap (C.side (f.mesh j') q) (rY j' i')))
            - C.numeric (f.mesh j') q v (fun i' => YM.Lattice.wrap (C.side (f.mesh j') q) (rx j' i'))
              * C.numeric (f.mesh j') q w (fun i' => YM.Lattice.wrap (C.side (f.mesh j') q) (rY j' i'))‖
          ≤ K * Real.exp (-Δ * ‖C.S.place (YM.Lattice.wrap (C.side (f.mesh j') q) (ro j'))‖) := by
      filter_upwards [hmesh.eventually hi] with j' hj'
      intro e1 e2 e3 e4 e5
      have hon : ∀ (c : YM.Lattice.Cover), OnLevelAt C q j (f.mesh j')
          (YM.Lattice.wrap (C.side (f.mesh j') q)
            (YM.Lattice.lift (levelAt C q j (YM.Lattice.wrap (C.side j q) c) (f.mesh j')))) := fun c => by
        rw [YM.Lattice.wrap_lift]
        exact onLevelAt_levelAt C q j _ (f.mesh j')
      have key := hj' (fun i' => YM.Lattice.wrap (C.side (f.mesh j') q) (rx j' i'))
        (fun i' => YM.Lattice.wrap (C.side (f.mesh j') q) (rY j' i'))
        (YM.Lattice.wrap (C.side (f.mesh j') q) (ro j')) (fun i' => hon (cx i')) (fun i' => hon (cY i'))
        ⟨e1, e2⟩ ⟨e3, e4⟩ e5
      rw [moment_eq, moment_eq, moment_eq] at key
      exact key
    exact mesh_step_of_approximants hMesh v w rx rY ro x Y t ht0 hgx0 hgY0 hgo0 hq' hxM hxη hYM hYη ht hR
      ((YM.Extraction.no_wrap_tie C.S (h1 rfl)).mpr hgen)
      ((YM.Extraction.no_wrap_tie C.S (h2 rfl)).mpr hgx)
      ((YM.Extraction.no_wrap_tie C.S (h3 rfl)).mpr hgY)
  exact le_of_tendsto ((tendsto_volume hVol hgen _).sub
    ((tendsto_volume hVol hgx v).mul (tendsto_volume hVol hgY w))).norm hrow

end transfer

/-! ### Density of the configurations on the level lattices -/

/-- The configurations with no coordinate ties form an open set. -/
lemma isOpen_generic (n : ℕ) : IsOpen (YM.generic n) := by
  have h : YM.generic n = ⋂ a : YM.Axis, ⋂ i : Fin n, ⋂ i' : Fin n,
      {X : YM.Points n | i = i' ∨ X i a ≠ X i' a} := by
    ext X
    simp only [YM.generic, Set.mem_setOf_eq, Set.mem_iInter, Function.Injective]
    constructor
    · intro hX a i i'
      by_cases hii : i = i'
      · exact Or.inl hii
      · exact Or.inr fun he => hii (hX a he)
    · intro hX a i i' he
      rcases hX a i i' with hii | hii
      · exact hii
      · exact absurd he hii
  rw [h]
  refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun i' => ?_
  by_cases hii : i = i'
  · simp [hii]
  · have e : {X : YM.Points n | i = i' ∨ X i a ≠ X i' a} = {X | X i a ≠ X i' a} := by
      ext; simp [hii]
    rw [e]
    exact isOpen_ne_fun (by fun_prop) (by fun_prop)

/-- Configurations with no coordinate ties whose points all lie on the lattice of one level `j ≥ j₀`. -/
def LevelGen (C : Family g.core) (j₀ n : ℕ) : Set (YM.Points n) :=
  {X | X ∈ YM.generic n ∧ ∃ j, j₀ ≤ j ∧ ∃ c : Fin n → YM.Lattice.Cover, ∀ i, X i = C.S.gridPoint j (c i)}

/-- **They are dense**: the configurations with no ties are open and dense, and the lattice points below a
configuration converge to it as the level grows. -/
lemma dense_levelGen (C : Family g.core) (j₀ n : ℕ) : Dense (LevelGen C j₀ n) := by
  intro X₀
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨U', hU'U, hU'o, hX₀U'⟩ := mem_nhds_iff.mp hU
  obtain ⟨X₁, hX₁U', hX₁g⟩ := (YM.Dash.full n).inter_open_nonempty U' hU'o ⟨X₀, hX₀U'⟩
  have hV : U' ∩ YM.generic n ∈ 𝓝 X₁ := (hU'o.inter (isOpen_generic n)).mem_nhds ⟨hX₁U', hX₁g⟩
  have ht := tendsto_grid_near C (k := id) tendsto_id (fun i => X₁ i)
  obtain ⟨j, hjV, hj⟩ := ((ht.eventually hV).and (eventually_ge_atTop j₀)).exists
  exact ⟨_, hU'U hjV.1, hjV.2, j, hj, fun i => near C.S j (X₁ i), fun i => rfl⟩

/-! ### All separated configurations, and the transfer step -/

section transfer2

variable {C : Family g.core} {f : Extraction.Order} {S : Table C.book}

/-- **The bound for the limit table at all separated configurations, from the bound on the level lattices.** -/
theorem read_clusters_level (hpl : f.PointLimits C S) (hsm : S.Smooth) {Δ : ℝ} {n m : ℕ}
    (v : Fin n → C.book.Token) (w : Fin m → C.book.Token) {M η K : ℝ} {j₀ : ℕ}
    (hK : ∀ j, j₀ ≤ j → ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop, LevelBody C Δ K M η v w j p N)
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
  haveI : (𝓝[LevelGen C j₀ (n + m)] X₀).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (dense_levelGen C j₀ (n + m) X₀)
  rw [← hL0, ← hR0]
  refine le_of_tendsto (x := 𝓝[LevelGen C j₀ (n + m)] X₀) (hcont.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hev, self_mem_nhdsWithin]
    with X hXs hXg
  obtain ⟨h1, h2, h3, h4⟩ := hXs
  obtain ⟨hgen, j, hj, c, hc⟩ := hXg
  have happ : Fin.append (fun i => X (Fin.castAdd m i)) (fun j => X (Fin.natAdd n j)) = X.ofLp := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;> simp
  have key := read_clusters_level_generic hpl v w (hK j hj) (fun i => X (Fin.castAdd m i))
    (fun j => X (Fin.natAdd n j)) (fun i => c (Fin.castAdd m i)) (fun i => c (Fin.natAdd n i))
    (fun i => hc _) (fun i => hc _) t ht0 h1 h2 h3 h4 ht (by rw [happ]; exact hgen)
  rw [happ] at key
  exact key

end transfer2

section main

variable {C : Family g.core} {p : Extraction.Order} {S : Table C.book}
variable (F : Final C p S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)

/-- **The transfer step from the level lattices.** If the lattice family clusters uniformly at sites on the level
lattices (`ClustersOnLevels`), the correlations of the mixed continuum state cluster in Euclidean time. -/
theorem hierarchy_timeClusters_level {Δ : ℝ} (h : ClustersOnLevels C Δ) :
    (hierarchy F Q).TimeClustersAt none Δ := by
  intro n m hn hm a b M η hM hη
  obtain ⟨j₀, K, hK⟩ := levelBody_of_clusters h hn hm (fun i => quoteTag (a i)) (fun j => quoteTag (b j))
    (M + η / 8) (η / 2) (by positivity) (by positivity)
  refine ⟨K, fun x y t hx hy ht hxc hYc hXc => ?_⟩
  have hs := F.room.kernel.laws.toSymmetric
  have ht0 : 0 ≤ t := by linarith
  have key := read_clusters_level F.room.generic F.room.kernel.smooth _ _ hK x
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

end main

end LevelRoute

open LevelRoute

/-- **Clustering on the level lattices for the submission's construction (open).** `ConstructedUniformClustering`
with `ClustersOnLevels` in place of `ClustersUniformly`. -/
def ConstructedLevelClustering : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∃ C : Family g.core, WilsonRegularity (wilsonFamily C) ∧
    ∃ Δ : ℝ, 0 < Δ ∧ ClustersOnLevels C Δ ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ (o : Extraction.Order) (S : Table C.book) (F : Final C o S)
          (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin),
          (hierarchy F Q).Properties (p ∘ q)

/-- **The terminal from clustering on the level lattices.** The proof of
`jointExistenceWithGap_of_constructedClustering`, with the time clustering from `hierarchy_timeClusters_level` and
the coincidence of the phases from it (`phasesAgree_of_uniqueHeat`). -/
theorem jointExistenceWithGap_of_levelClustering (h : ConstructedLevelClustering) : JointExistenceWithGap := by
  intro g hg
  obtain ⟨C, hreg, Δ, hΔ, hcl, horders⟩ := h g hg
  refine ⟨wilsonFamily C, hreg, fun p hp => ?_⟩
  obtain ⟨q, hq, o, S, F, Q, hT⟩ := horders p hp
  have hmixed : (hierarchy F Q).TimeClustersAt none Δ := hierarchy_timeClusters_level F Q hcl
  have hph := phasesAgree_of_uniqueHeat F Q (uniqueHeat_of_timeClusters F Q hΔ hmixed)
  have hselected := hmixed.of_phasesAgree hph (hierarchy F Q).selected
  exact ⟨q, hq, hierarchy F Q, hT, Δ,
    Hierarchy.hasMassGap_of_euclideanVectors hT (hierarchy_euclideanVectors F Q) hΔ hselected⟩

/-- **The projected input on the level lattices, from the reference level (open).** -/
def ProjectedInputRefOn : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ Δ : ℝ, 0 < Δ → C.path.ReferenceClusters Δ → ∃ Δ' : ℝ, 0 < Δ' ∧ ProjectedDecayOn C Δ'

/-- **The conditional input on the level lattices (open).** -/
def ConditionalInputOn : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∃ Δ' : ℝ, 0 < Δ' ∧ ConditionalDecayOn C Δ'

/-- **The descent on the level lattices gives clustering on them for the construction**, with the reference-level
gap asked above `6.5·10⁵` (`final_bar_gt`). -/
theorem constructedLevelClustering_of_descentOn (hA : ReferenceGapAbove) (h1 : ProjectedInputRefOn)
    (h2 : ConditionalInputOn) : ConstructedLevelClustering := by
  intro g hg
  obtain ⟨C, -, hmakes, hreg, orders⟩ := YangMills.constructed.{0, 0} g hg 1 zero_lt_one
  obtain ⟨q₀, S₀, F₀, -⟩ := orders ⟨.full, ⟨id, strictMono_id⟩⟩
  obtain ⟨Δ, hΔ, hcl⟩ := hA g hg C hmakes (ReferenceCoupling.final_bar_gt F₀)
  obtain ⟨Δ₁, hΔ₁, hp⟩ := h1 g hg C hmakes Δ hΔ hcl
  obtain ⟨Δ₂, hΔ₂, hc⟩ := h2 g hg C hmakes
  refine ⟨C, hreg, min Δ₁ Δ₂, lt_min hΔ₁ hΔ₂, clustersOnLevels_of_descent hmakes hp hc, fun p hp' => ?_⟩
  obtain ⟨q, S, F, L, Q, M, X, core, -⟩ := orders ⟨.full, ⟨p, hp'⟩⟩
  exact ⟨q.per, q.per.monotone, _, S, F, Q, core⟩

/-- **The terminal from the descent on the level lattices.** The level route with both decay statements asked only
at the sites their descent covers. -/
theorem jointExistenceWithGap_of_descentOn (hA : ReferenceGapAbove) (h1 : ProjectedInputRefOn)
    (h2 : ConditionalInputOn) : JointExistenceWithGap :=
  jointExistenceWithGap_of_levelClustering (constructedLevelClustering_of_descentOn hA h1 h2)

end YangMills
