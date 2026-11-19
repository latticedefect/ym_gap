import YMGap.CubeSchwarz

/-!
# Clustering of the 48 copies, through their slab operators (2026-11-19)

## Where this comes from

Tom, 2026-11-19, "Yes, go on" to the third step of the chessboard. `CubeSchwarz` bounds a word's correlation, to the
power 48, by the correlation of its 48 copies at `a·g(3, 2, 1)`. The bound on the word needs the copies' vacuum part
and norm as the copies move apart (`a → ∞`): clustering of 48 groups. Two groups cluster by the unique vacuum alone.
Many groups need more, since pair clustering does not give clustering of many groups in general. Their slab
operators give it.

## The mechanism

A slab `Z` of width `d` is followed by a future word `p`, moved forward by `d + t` and across by `s`. Its vector is
`place d Z ∘ E t ∘ U s` applied to `p`'s vector (`peel`, from their `reads`, `atBirth`, `across`). As `t → ∞`,
`E t U s ψ → ⟪Ω, ψ⟫ Ω` uniformly in `s` (`tendsto_E_U`). This holds because `U` commutes with `E`, fixes `Ω` and is
unitary, with their `emerges` and the unique vacuum. Now take a chain of slabs in time order, each offset from the
one before by a time that grows without bound. Its vector tends to the product of the later groups' expectations
times the first group's vector (`chain_tendsto`), by induction over the groups through the bounded operators
`place d Z`.

The 48 copies are not in time order. They sit at `a·g(3, 2, 1)` in space, all at the word's times. The phases are
covariant under every orthogonal map (`DiagonalPositivity.expect_rotW`), so a direction of space can be turned into
time. The direction `(2, 14, 23)/27`, with `2² + 14² + 23² = 27²`, gives the 48 chambers 48 distinct integer heights
`hZ g = (2, 14, 23)·g(3, 2, 1)` (`hZ_inj`, checked by the kernel). `qturn` is a rational orthogonal map with time row
`(2, 14, 23, 0)/27`; its other rows are `(−26, 7, −2, 0)/27`, `(−7, −22, 14, 0)/27` and the time axis. Turned, the
copies are 48 groups at the times `a·hZ g/27`. Sorted (`sortedC`) and shifted into slabs of one width, consecutive
groups are at least `a/27` apart in time (`offsetsF`, `flatMap_chain`). Their homogeneity moves the chain to start at
the origin, and `chain_tendsto` gives the product.

## What is here

* `plantW` (the vector of a word, `0` off the future), `spat`, `split_time`, **`peel`**, `U_omega`,
  **`tendsto_E_U`**, `inner_omega_plantW`, `place_omega`.
* `chain`, `positive_chain`, `eventually_list`, `eventually_positive_chain`, **`chain_tendsto`**.
* `offsetsF`, `flatMap_chain`, `offsetsF_mem`, `offsetsF_map`, `exists_radius`.
* `qmat`, `qmat_mem`, **`qturn`**, `qturn_time`, `hZ`, **`hZ_inj`**, `ptE`, `move_ptE`, `qturn_ptE`, `sortedC`,
  `sortedC_perm`, `sortedC_pairwise`, `time_le_norm`.
* `rotW_carry`, `rotW_flatMap`, `distinct_of_rotW`, `config`, `time_rot_carry`, and **`cube_cluster`**. Take 48 words
  `Gw g`, each moved to `a·g(3, 2, 1)`. The expectation of the configuration tends to `∏_g ⟨Gw g⟩` as `a → ∞`. This
  holds in any chamber with a spread of slab operators, a unique vacuum, homogeneity, and covariance under the
  orthogonal maps.

## What it does not do

It gives the limit only, not a rate of clustering. Nothing here bounds a correlation: `CubeGap` uses `cube_cluster`
twice, once for the copies and once for their time pairs. Nothing here is on the lattice.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.CubeCluster

open YM YM.OS YM.Word YangMills.ParitySwap YangMills.OddFromEven YangMills.DiagonalPositivity
  YangMills.CubeChessboard YangMills.CubeSchwarz Filter Topology
open scoped NNReal InnerProductSpace

/-! ## Groups in time order, through their slab operators -/

section chain

variable {G : YM.Gauge} {C : YM.Family G} {T : YM.Table C.book} (V : YM.OS.Chamber T YM.timeAxis)
  (P : Spread V)

open Classical in
/-- The vector of a word, `0` off the future. -/
def plantW (w : C.book.Word) : V.H := if h : Positive w timeAxis then V.GNS.plant ⟨w, h⟩ else 0

lemma plantW_eq {w : C.book.Word} (h : Positive w timeAxis) : plantW V w = V.GNS.plant ⟨w, h⟩ := by
  unfold plantW
  rw [dif_pos h]

lemma plantW_val (v : Future C.book timeAxis) : plantW V v.val = V.GNS.plant v := plantW_eq V v.property

/-- The spatial part of a vector. -/
def spat (y : E4) : Cross timeAxis := ⟨y - y timeAxis • basis timeAxis, by
  show (y - y timeAxis • basis timeAxis) timeAxis = 0
  simp [basis_eq]⟩

lemma split_time (y : E4) : y = y timeAxis • basis timeAxis + (spat y).val := by
  simp [spat]

/-- **Peeling the earliest group**: a slab `Z` of width `d`, then a future word moved forward by `d + t` and across
by `s`, is the slab operator of `Z` after the transfer for the time `t` and the translation by `s`. -/
lemma peel {d : ℝ≥0} {Z : C.book.Word} (hZ : Slab timeAxis d Z) (p : Future C.book timeAxis) (t : ℝ≥0)
    (s : Cross timeAxis) :
    plantW V (Z ++ carry p.val (((d : ℝ) + t) • basis timeAxis + s.val))
      = P.place d Z (V.flow.E t (V.flow.U s (V.GNS.plant p))) := by
  rw [← V.across, ← V.atBirth, P.reads hZ]
  have he : Z ++ carry p.val (((d : ℝ) + t) • basis timeAxis + s.val)
      = (entering hZ (travel (YM.OS.over p s) t)).val := by
    simp only [entering, linked, raised, travel, YM.OS.over, paths]
    congr 2
    rw [add_smul]
    abel
  rw [he, plantW_val]

lemma U_omega (s : Cross timeAxis) : V.flow.U s V.omega = V.omega := by
  show V.flow.U s (V.GNS.plant (air timeAxis)) = V.GNS.plant (air timeAxis)
  rw [← V.across]
  rfl

/-- **The vacuum part emerges under the transfer, uniformly in the translations.** -/
lemma tendsto_E_U (hb : T.Basic) (hu : V.UniqueHeat) {ι : Type*} {l : Filter ι} {ψ : ι → V.H} {ψ₀ : V.H}
    (hψ : Tendsto ψ l (𝓝 ψ₀)) {t : ι → ℝ≥0} (ht : Tendsto t l atTop) (s : ι → Cross timeAxis) :
    Tendsto (fun i => V.flow.E (t i) (V.flow.U (s i) (ψ i))) l (𝓝 (inner ℂ V.omega ψ₀ • V.omega)) := by
  have hO : ∀ σ, V.flow.U σ (inner ℂ V.omega ψ₀ • V.omega) = inner ℂ V.omega ψ₀ • V.omega := fun σ => by
    rw [map_smul, U_omega]
  have h1 : Tendsto (fun i => V.flow.E (t i) ψ₀) l (𝓝 (inner ℂ V.omega ψ₀ • V.omega)) := by
    have := (V.flow.emerges ψ₀).comp ht
    rwa [orth_eq_of_uniqueHeat V hb hu] at this
  rw [tendsto_iff_norm_sub_tendsto_zero] at hψ h1 ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) (by simpa using hψ.add h1)
  have hc : V.flow.E (t i) (V.flow.U (s i) ψ₀) = V.flow.U (s i) (V.flow.E (t i) ψ₀) := by
    rw [← ContinuousLinearMap.comp_apply, V.flow.independent, ContinuousLinearMap.comp_apply]
  have e : V.flow.E (t i) (V.flow.U (s i) (ψ i)) - inner ℂ V.omega ψ₀ • V.omega
      = V.flow.E (t i) (V.flow.U (s i) (ψ i - ψ₀))
        + V.flow.U (s i) (V.flow.E (t i) ψ₀ - inner ℂ V.omega ψ₀ • V.omega) := by
    rw [map_sub, map_sub, map_sub, hc, hO]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ (le_of_eq (V.flow.unitary _ _)))
  calc ‖V.flow.E (t i) (V.flow.U (s i) (ψ i - ψ₀))‖ ≤ ‖V.flow.U (s i) (ψ i - ψ₀)‖ := by
        simpa using (V.flow.E (t i)).le_of_opNorm_le (V.flow.shrinks _) (V.flow.U (s i) (ψ i - ψ₀))
    _ = ‖ψ i - ψ₀‖ := V.flow.unitary _ _

/-- The vacuum part of a future word is its expectation. -/
lemma inner_omega_plantW {w : C.book.Word} (h : Positive w timeAxis) :
    inner ℂ V.omega (plantW V w) = T.expect w := by
  rw [plantW_eq V h]
  show inner ℂ (V.GNS.plant (air timeAxis)) (V.GNS.plant ⟨w, h⟩) = _
  rw [V.GNS.measure]
  simp [Table.gram, air, reflect, act, conjugate]

/-- The slab operator of `Z` on the vacuum is the vector of `Z`. -/
lemma place_omega {d : ℝ≥0} {Z : C.book.Word} (hZ : Slab timeAxis d Z) :
    P.place d Z V.omega = plantW V Z := by
  show P.place d Z (V.GNS.plant (air timeAxis)) = _
  rw [P.reads hZ, plantW_eq V hZ.2.1]
  congr 1
  apply Subtype.ext
  simp [entering, linked, raised, air, carry]

/-- **Groups in time order**: the first group, then each next group with its offset from the one before. -/
def chain : C.book.Word → List (E4 × C.book.Word) → C.book.Word
  | Z, [] => Z
  | Z, (y, Z') :: rest => Z ++ carry (chain Z' rest) y

/-- A chain of slabs of width `d`, each offset at least `d` later in time, is in the future. -/
lemma positive_chain {d : ℝ≥0} : ∀ (rest : List (E4 × C.book.Word)) (Z : C.book.Word),
    Slab timeAxis d Z → (∀ q ∈ rest, Slab timeAxis d q.2 ∧ (d : ℝ) ≤ q.1 timeAxis) →
    Positive (chain Z rest) timeAxis
  | [], Z, hZ, _ => hZ.2.1
  | (y, Z') :: rest, Z, hZ, hq => by
    have ih := positive_chain rest Z' (hq _ (List.mem_cons_self ..)).1
      (fun q hq' => hq q (List.mem_cons_of_mem _ hq'))
    have hy := (hq _ (List.mem_cons_self ..)).2
    set t : ℝ≥0 := ⟨y timeAxis - d, by simp only at hy ⊢; linarith⟩
    have hdt : ((d : ℝ) + t) = y timeAxis := by
      show (d : ℝ) + (y timeAxis - d) = y timeAxis
      ring
    have hy' : y = ((d : ℝ) + t) • basis timeAxis + (spat y).val := by
      conv_lhs => rw [split_time y]
      rw [hdt]
    show Positive (Z ++ carry (chain Z' rest) y) timeAxis
    rw [hy']
    have hf := (entering hZ (travel (YM.OS.over ⟨_, ih⟩ (spat y)) t)).property
    have he : Z ++ carry (chain Z' rest) (((d : ℝ) + t) • basis timeAxis + (spat y).val)
        = (entering hZ (travel (YM.OS.over ⟨_, ih⟩ (spat y)) t)).val := by
      simp only [entering, linked, raised, travel, YM.OS.over, paths]
      congr 2
      rw [add_smul]
      abel
    rw [he]
    exact hf

lemma eventually_list {ι α : Type*} {l : Filter ι} (L : List α) {p : α → ι → Prop}
    (h : ∀ q ∈ L, ∀ᶠ i in l, p q i) : ∀ᶠ i in l, ∀ q ∈ L, p q i := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    filter_upwards [h1, h2] with i hi1 hi2 q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hi1
    · exact hi2 q hq

/-- Eventually the chain is in the future. -/
lemma eventually_positive_chain {ι : Type*} {l : Filter ι} {d : ℝ≥0} (rest : List ((ι → E4) × C.book.Word))
    {Z : C.book.Word} (hZ : Slab timeAxis d Z) (hs : ∀ q ∈ rest, Slab timeAxis d q.2)
    (ht : ∀ q ∈ rest, Tendsto (fun i => q.1 i timeAxis) l atTop) :
    ∀ᶠ i in l, Positive (chain Z (rest.map fun q => (q.1 i, q.2))) timeAxis := by
  filter_upwards [eventually_list rest fun q hq => (ht q hq).eventually (eventually_ge_atTop (d : ℝ))] with i hi
  refine positive_chain _ Z hZ fun q hq => ?_
  obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
  exact ⟨hs q' hq', hi q' hq'⟩

include P in
/-- **Clustering of groups in time order.** If each offset grows without bound in time, the vector of the chain
tends to the product of the later groups' expectations times the vector of the first group. -/
theorem chain_tendsto (hb : T.Basic) (hu : V.UniqueHeat) {ι : Type*} {l : Filter ι} {d : ℝ≥0} :
    ∀ (rest : List ((ι → E4) × C.book.Word)) (Z : C.book.Word), Slab timeAxis d Z →
    (∀ q ∈ rest, Slab timeAxis d q.2) → (∀ q ∈ rest, Tendsto (fun i => q.1 i timeAxis) l atTop) →
    Tendsto (fun i => plantW V (chain Z (rest.map fun q => (q.1 i, q.2)))) l
      (𝓝 ((rest.map fun q => T.expect q.2).prod • plantW V Z))
  | [], Z, _, _, _ => by simpa [chain] using tendsto_const_nhds
  | (y, Z') :: rest, Z, hZ, hs, ht => by
    have hZ' : Slab timeAxis d Z' := hs _ (List.mem_cons_self ..)
    have ih := chain_tendsto hb hu rest Z' hZ' (fun q hq => hs q (List.mem_cons_of_mem _ hq))
      (fun q hq => ht q (List.mem_cons_of_mem _ hq))
    have hy : Tendsto (fun i => y i timeAxis) l atTop := ht _ (List.mem_cons_self ..)
    -- eventually every offset is at least `d` later
    have hev : ∀ᶠ i in l, ∀ q ∈ (y, Z') :: rest, (d : ℝ) ≤ q.1 i timeAxis := by
      exact eventually_list _ fun q hq => (ht q hq).eventually (eventually_ge_atTop _)
    have hpos : ∀ᶠ i in l, Positive (chain Z' (rest.map fun q => (q.1 i, q.2))) timeAxis :=
      hev.mono fun i hi => positive_chain _ Z' hZ' (by
        intro q hq
        obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
        exact ⟨hs q' (List.mem_cons_of_mem _ hq'), hi q' (List.mem_cons_of_mem _ hq')⟩)
    let t : ι → ℝ≥0 := fun i => Real.toNNReal (y i timeAxis - d)
    have htt : Tendsto t l atTop := by
      refine Real.tendsto_toNNReal_atTop.comp ?_
      exact tendsto_atTop_add_const_right _ _ hy
    have hlim := tendsto_E_U V hb hu ih htt (fun i => spat (y i))
    have hlim2 := ((P.place d Z).continuous.tendsto _).comp hlim
    have hval : P.place d Z (inner ℂ V.omega ((rest.map fun q => T.expect q.2).prod • plantW V Z') • V.omega)
        = (((y, Z') :: rest).map fun q => T.expect q.2).prod • plantW V Z := by
      rw [map_smul, place_omega V P hZ, inner_smul_right, inner_omega_plantW V hZ'.2.1, List.map_cons,
        List.prod_cons, mul_comm]
    rw [hval] at hlim2
    refine hlim2.congr' ?_
    filter_upwards [hpos, hev] with i hi hd
    have hd' : (d : ℝ) ≤ y i timeAxis := hd _ (List.mem_cons_self ..)
    have hyi : y i = ((d : ℝ) + t i) • basis timeAxis + (spat (y i)).val := by
      conv_lhs => rw [split_time (y i)]
      congr 1
      simp only [t, Real.coe_toNNReal _ (sub_nonneg.mpr hd')]
      ring_nf
    show P.place d Z (V.flow.E (t i) (V.flow.U (spat (y i)) (plantW V _))) = plantW V (chain Z _)
    simp only [List.map_cons, chain]
    rw [plantW_eq V hi, ← peel V P hZ ⟨_, hi⟩ (t i) (spat (y i)), ← hyi]

/-! ### Offsets of a list of groups -/

/-- The offsets of a list of groups, from each group to the next, with the later group. -/
def offsetsF {ι β : Type*} (f : β → C.book.Word) (pos : ι → β → E4) : β → List β → List ((ι → E4) × C.book.Word)
  | _, [] => []
  | g, h :: rest => (fun i => pos i h - pos i g, f h) :: offsetsF f pos h rest

lemma flatMap_chain {ι β : Type*} (f : β → C.book.Word) (pos : ι → β → E4) (i : ι) :
    ∀ (rest : List β) (g : β), (g :: rest).flatMap (fun k => carry (f k) (pos i k))
      = carry (chain (f g) ((offsetsF f pos g rest).map fun q => (q.1 i, q.2))) (pos i g)
  | [], g => by simp [chain, offsetsF]
  | h :: rest, g => by
    have ih := flatMap_chain f pos i rest h
    rw [List.flatMap_cons, ih]
    simp only [offsetsF, List.map_cons, chain, distribute, paths, sub_add_cancel]

lemma offsetsF_mem {ι β : Type*} (f : β → C.book.Word) (pos : ι → β → E4) {Rel : β → β → Prop} :
    ∀ (rest : List β) (g : β), (g :: rest).Pairwise Rel → ∀ q ∈ offsetsF f pos g rest,
      ∃ g' h, Rel g' h ∧ h ∈ rest ∧ q = ((fun i => pos i h - pos i g'), f h)
  | [], _, _, q, hq => by simp [offsetsF] at hq
  | h :: rest, g, hp, q, hq => by
    simp only [offsetsF, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨g, h, List.rel_of_pairwise_cons hp (List.mem_cons_self ..), List.mem_cons_self .., rfl⟩
    · obtain ⟨g', h', hr, hh', rfl⟩ := offsetsF_mem f pos rest h (List.Pairwise.of_cons hp) q hq
      exact ⟨g', h', hr, List.mem_cons_of_mem _ hh', rfl⟩

lemma offsetsF_map {ι β : Type*} (f : β → C.book.Word) (pos : ι → β → E4) (F : C.book.Word → ℂ) :
    ∀ (rest : List β) (g : β), (offsetsF f pos g rest).map (fun q => F q.2) = rest.map (F ∘ f)
  | [], _ => rfl
  | h :: rest, g => by simp [offsetsF, offsetsF_map f pos F rest h]

lemma exists_radius {β : Type*} [Fintype β] (Gw : β → C.book.Word) :
    ∃ Rr : ℝ, 0 ≤ Rr ∧ ∀ k, ∀ p ∈ Gw k, ‖p.1‖ ≤ Rr := by
  have hn : ∀ k, ∀ x ∈ (Gw k).map fun p => ‖p.1‖, 0 ≤ x := fun k x hx => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
    exact norm_nonneg _
  have h0 : ∀ k, 0 ≤ ((Gw k).map fun p => ‖p.1‖).sum := fun k => List.sum_nonneg (hn k)
  refine ⟨∑ k, ((Gw k).map fun p => ‖p.1‖).sum, Finset.sum_nonneg fun k _ => h0 k, fun k p hp => ?_⟩
  have h1 : ‖p.1‖ ≤ ((Gw k).map fun p => ‖p.1‖).sum :=
    List.single_le_sum (hn k) _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  exact h1.trans (Finset.single_le_sum (f := fun k => ((Gw k).map fun p => ‖p.1‖).sum) (fun k _ => h0 k)
    (Finset.mem_univ k))

end chain

/-! ## The turn of a generic direction into time -/

section turn

/-- **A rational orthogonal map whose time row is `(2, 14, 23, 0)/27`** (`2² + 14² + 23² = 27²`); its other rows are
`(−26, 7, −2, 0)/27`, `(−7, −22, 14, 0)/27` and the time axis. -/
def qmat : M4 := Matrix.of ![![-26/27, 7/27, -2/27, 0], ![-7/27, -22/27, 14/27, 0], ![0, 0, 0, 1],
  ![2/27, 14/27, 23/27, 0]]

lemma qmat_mem : qmat ∈ Matrix.unitaryGroup Axis ℝ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qmat, Matrix.mul_apply, Fin.sum_univ_four, Matrix.star_eq_conjTranspose] <;> norm_num

/-- The turn of the direction `(2, 14, 23)` into time. -/
def qturn : Ortho := ⟨qmat, qmat_mem⟩

lemma qturn_time (x : E4) : Ortho.move qturn x timeAxis = (2 * x 0 + 14 * x 1 + 23 * x 2) / 27 := by
  rw [show Ortho.move qturn x timeAxis = ∑ j, qmat timeAxis j * x j from rfl, Fin.sum_univ_four]
  simp [qmat, timeAxis]
  ring

/-- **The height of the chamber `g C₀`** along `(2, 14, 23)`: `27` times the time of its turned base point. -/
def hZ (g : Cube) : ℤ := 2 * (g.val.act p0) 0 + 14 * (g.val.act p0) 1 + 23 * (g.val.act p0) 2

/-- **The 48 heights are distinct** (checked by the kernel). -/
lemma hZ_inj : ∀ g h : Cube, hZ g = hZ h → g = h := by decide +kernel

/-- The base point `(3, 2, 1)` in space. -/
def ptE : E4 := WithLp.toLp 2 fun i => (p0 i : ℝ)

lemma move_ptE (g : Cube) (k : Axis) : Ortho.move g.val.ortho ptE k = ((g.val.act p0) k : ℝ) := by
  rw [Signed.ortho_move]
  show g.val.act (fun i => (p0 i : ℝ)) k = _
  unfold Signed.act
  split_ifs <;> simp

lemma qturn_ptE (g : Cube) (a : ℝ) :
    Ortho.move qturn (a • Ortho.move g.val.ortho ptE) timeAxis = a * ((hZ g : ℝ) / 27) := by
  rw [qturn_time]
  simp only [PiLp.smul_apply, smul_eq_mul, move_ptE, hZ]
  push_cast
  ring

/-- The 48 chambers in the order of their heights. -/
def sortedC : List Cube := allC.mergeSort fun g h => decide (hZ g ≤ hZ h)

lemma sortedC_perm : sortedC.Perm allC := List.mergeSort_perm _ _

lemma sortedC_pairwise : sortedC.Pairwise fun g h => hZ g < hZ h := by
  have h1 : sortedC.Pairwise fun g h => decide (hZ g ≤ hZ h) = true :=
    List.pairwise_mergeSort (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact hab.trans hbc)
      (fun a b => by simpa using le_total (hZ a) (hZ b)) allC
  have h2 : sortedC.Nodup := sortedC_perm.nodup_iff.mpr nodup_allC
  refine (h1.and h2).imp fun {g h} hgh => ?_
  obtain ⟨hle, hne⟩ := hgh
  simp only [decide_eq_true_eq] at hle
  exact lt_of_le_of_ne hle fun he => hne (hZ_inj g h he)

lemma time_le_norm (x : E4) : |x timeAxis| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x timeAxis

end turn

/-! ## Clustering of the 48 groups -/

section cube

variable {G : YM.Gauge} {C : YM.Family G} {S T : YM.Table C.book} (R : S.Rotation)
  (V : YM.OS.Chamber T YM.timeAxis) (P : Spread V)

lemma rotW_carry (K : Ortho) (X : C.book.Word) (v : E4) :
    rotW R K (carry X v) = carry (rotW R K X) (Ortho.move K v) := by
  simp only [rotW, carry, List.map_map]
  congr 1
  ext1 p
  simp [ortho_move_add]

lemma rotW_flatMap {β : Type*} (K : Ortho) (l : List β) (F : β → C.book.Word) :
    rotW R K (l.flatMap F) = l.flatMap fun k => rotW R K (F k) := by
  simp [rotW, List.map_flatMap]

lemma distinct_of_rotW (K : Ortho) {W : C.book.Word} (h : distinct (rotW R K W)) : distinct W := by
  rw [locations] at h ⊢
  have he : (rotW R K W).map Prod.fst = (W.map Prod.fst).map (Ortho.move K) := by
    simp [rotW, List.map_map, Function.comp_def]
  rw [he] at h
  exact h.of_map _

/-- The configuration of 48 groups: the group `Gw g` moved to `a · g(3, 2, 1)`. -/
def config (Gw : Cube → C.book.Word) (a : ℝ) : C.book.Word :=
  allC.flatMap fun k => carry (Gw k) (a • Ortho.move k.val.ortho ptE)

lemma time_rot_carry (K : Ortho) (X : C.book.Word) (c : ℝ) {p : C.book.Plant}
    (hp : p ∈ carry (rotW R K X) (c • basis timeAxis)) :
    ∃ q ∈ X, p.1 timeAxis = Ortho.move K q.1 timeAxis + c := by
  simp only [carry, rotW, List.map_map, List.mem_map, Function.comp_apply] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact ⟨q, hq, by simp [basis_eq]⟩

include R P in
/-- **Clustering of 48 groups.** Groups `Gw g`, each moved to `a · g(3, 2, 1)`: as `a → ∞` the expectation of the
configuration tends to the product of the groups' expectations. The turn `qturn` puts the 48 groups at the 48
distinct heights `a · hZ g / 27` in time; in that order their slab operators factor (`chain_tendsto`). -/
theorem cube_cluster (hb : T.Basic) (hu : V.UniqueHeat) (HT : T.Homogeneous) (hr : T.respects S)
    (hO : R.Oriented T) (Gw : Cube → C.book.Word) (hG : ∀ k, distinct (Gw k)) :
    Tendsto (fun a : ℝ => T.expect (config Gw a)) atTop (𝓝 (∏ k, T.expect (Gw k))) := by
  have hs := hb.toSymmetric
  obtain ⟨Rr, hR0, hR⟩ := exists_radius Gw
  set f : Cube → C.book.Word := fun k => carry (rotW R qturn (Gw k)) ((Rr + 1) • basis timeAxis) with hf
  set d : ℝ≥0 := ⟨2 * Rr + 2, by positivity⟩ with hd
  have hslab : ∀ k, Slab timeAxis d (f k) := by
    intro k
    have htime : ∀ p ∈ f k, 1 ≤ p.1 timeAxis ∧ p.1 timeAxis ≤ 2 * Rr + 1 := by
      intro p hp
      obtain ⟨q, hq, he⟩ := time_rot_carry R qturn (Gw k) (Rr + 1) hp
      have h1 := time_le_norm (Ortho.move qturn q.1)
      rw [Ortho.move_norm] at h1
      have h2 := hR k q hq
      rw [he]
      constructor <;> linarith [abs_le.mp (h1.trans h2)]
    refine ⟨?_, ⟨still (distinct_rotW R qturn (hG k)) _, fun p hp => ?_⟩, fun p hp => ?_⟩
    · rw [← NNReal.coe_pos]
      show (0 : ℝ) < 2 * Rr + 2
      linarith
    · linarith [(htime p hp).1]
    · show p.1 timeAxis < 2 * Rr + 2
      linarith [(htime p hp).2]
  set pos : ℝ → Cube → E4 := fun a k =>
    Ortho.move qturn (a • Ortho.move k.val.ortho ptE) - (Rr + 1) • basis timeAxis with hpos
  have hpos_time : ∀ a k, pos a k timeAxis = a * ((hZ k : ℝ) / 27) - (Rr + 1) := by
    intro a k
    simp [pos, qturn_ptE, basis_eq]
  have hrot : ∀ a, rotW R qturn (config Gw a) = allC.flatMap fun k => carry (f k) (pos a k) := by
    intro a
    rw [config, rotW_flatMap]
    congr 1
    funext k
    rw [rotW_carry, hf, paths]
    congr 1
    simp [pos]
  obtain ⟨g0, rest, hsort⟩ : ∃ g0 rest, sortedC = g0 :: rest :=
    List.exists_cons_of_ne_nil (List.ne_nil_of_mem (sortedC_perm.mem_iff.mpr (mem_allC one)))
  have hpw : (g0 :: rest).Pairwise fun g h => hZ g < hZ h := hsort ▸ sortedC_pairwise
  set offs := offsetsF f pos g0 rest with hoffs
  have hoffs_slab : ∀ q ∈ offs, Slab timeAxis d q.2 := fun q hq => by
    obtain ⟨g', h, -, -, rfl⟩ := offsetsF_mem f pos _ _ hpw q hq
    exact hslab h
  have hoffs_t : ∀ q ∈ offs, Tendsto (fun a => q.1 a timeAxis) atTop atTop := by
    intro q hq
    obtain ⟨g', h, hlt, -, rfl⟩ := offsetsF_mem f pos _ _ hpw q hq
    have hlt' : (hZ g' : ℝ) < hZ h := by exact_mod_cast hlt
    have hc : (0 : ℝ) < ((hZ h : ℝ) - hZ g') / 27 := by
      apply div_pos _ (by norm_num)
      linarith
    have e : (fun a => (pos a h - pos a g') timeAxis) = fun a => a * (((hZ h : ℝ) - hZ g') / 27) := by
      funext a
      rw [PiLp.sub_apply, hpos_time, hpos_time]
      ring
    show Tendsto (fun a => (pos a h - pos a g') timeAxis) atTop atTop
    rw [e]
    exact tendsto_id.atTop_mul_const hc
  have hlim := chain_tendsto V P hb hu offs (f g0) (hslab g0) hoffs_slab hoffs_t
  have hev := eventually_positive_chain (l := atTop) offs (hslab g0) hoffs_slab hoffs_t
  have hlim2 := Filter.Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := V.omega)) hlim
  have hexp : ∀ k, T.expect (f k) = T.expect (Gw k) := fun k => by
    rw [hf, invariance HT (distinct_rotW R qturn (hG k)), expect_rotW R hs hr hO qturn (hG k)]
  have hval : inner ℂ V.omega ((offs.map fun q => T.expect q.2).prod • plantW V (f g0)) = ∏ k, T.expect (Gw k) := by
    rw [inner_smul_right, inner_omega_plantW V (hslab g0).2.1, hoffs, offsetsF_map f pos T.expect rest g0]
    have hp : ((g0 :: rest).map (T.expect ∘ f)).prod = (allC.map (T.expect ∘ f)).prod := by
      rw [← hsort]
      exact (sortedC_perm.map _).prod_eq
    rw [List.map_cons, List.prod_cons] at hp
    rw [mul_comm, show T.expect (f g0) = (T.expect ∘ f) g0 from rfl, hp, allC, Finset.prod_map_toList]
    exact Finset.prod_congr rfl fun k _ => hexp k
  rw [hval] at hlim2
  refine hlim2.congr' ?_
  filter_upwards [hev] with a ha
  rw [inner_omega_plantW V ha]
  have hfl := flatMap_chain f pos a rest g0
  rw [← hsort] at hfl
  have hd1 : distinct (sortedC.flatMap fun k => carry (f k) (pos a k)) := by
    rw [hfl]
    exact still ha.1 _
  have hperm : (sortedC.flatMap fun k => carry (f k) (pos a k)).Perm (allC.flatMap fun k => carry (f k) (pos a k)) :=
    sortedC_perm.flatMap_right _
  have hd2 : distinct (allC.flatMap fun k => carry (f k) (pos a k)) := by
    rw [locations] at hd1 ⊢
    exact (hperm.map Prod.fst).nodup_iff.mp hd1
  have hd3 : distinct (config Gw a) := distinct_of_rotW R qturn (by rw [hrot]; exact hd2)
  rw [← expect_rotW R hs hr hO qturn hd3, hrot, T.order hs hd1 hperm, hfl, invariance HT ha.1]

end cube

end YangMills.CubeCluster
