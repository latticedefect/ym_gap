import YMGap.MixedToSelected

/-!
# The vacua of the mixed theory are fixed by the cube (2026-11-19)

## Where this comes from

Tom, 2026-11-19: "Line A on A₁g". Line A ends in the lattice gap inequality, which is the gap of the mixed theory
(`latticeGapAbove_iff_gapAbove`), because the lattice measures see only the mixed state. The A₁g door
(`CubeGap`) is a statement about the selected phase. A gap on one sector of the mixed theory passes to the selected
phase only if the vacua of the mixed theory lie in that sector. This file proves that for the cube: no vacuum of
the mixed theory breaks the cubic symmetry.

## The mechanism

Every phase `x` of their decomposition receives the character on slab words (`Selection.Certificate.chosen`), and
its table is mirror-invariant (`RealSpin.mirror` of the phase's hierarchy). So `χₓ` takes the same value on the slot
of a word and on the slot of its image under any spatial signed permutation (`character_act`). Let `B` be the
difference of the two slots. Every character vanishes on `B`, and their `Out.ground` gives
`‖B Ω‖² = ⟪Ω, B*B Ω⟫ = ∫ |χₓ(B)|² dμ = 0`. Now `B Ω` is the difference of the ground parts of the two words'
vectors (`slot_omega0`), so a spatial move does not change the ground part of any word's vector (`orth_plant_move`).
Then `P_D ∘ R = P_D` on the dense planted vectors, hence everywhere, and `R` maps the ground space into itself
(`rep_E`). So `R v = P_D R v = P_D v = v` for every ground vector `v` (**`ground_fixed`**).

## What is here

* `move_time_spatial`, `slab_act`, `exists_slab`: words in slabs, moved.
* `character_act`, `slot_omega0`, `orth_plant_move`, and **`ground_fixed`**: every vector of the ground space of the
  mixed chamber is fixed by every spatial signed permutation.

## What it does not do

It does not say the ground space is one line: `VacuumUnique` stays open. It says only that the cube acts trivially
on whatever vacua there are. Nothing here is on the lattice.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.GroundCube

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary YM.OS YM.Word YangMills.ParitySwap YangMills.CubeCluster
  Filter Topology MeasureTheory
open scoped NNReal InnerProductSpace

/-! ## Words in slabs, moved by a spatial signed permutation -/

section words

variable {G : Gauge} {L : Register G}

lemma move_time_spatial {s : Signed} (hs : Spatial s) (x : E4) :
    Ortho.move s.ortho x timeAxis = x timeAxis := by
  rw [Signed.ortho_move]
  show s.act x.ofLp timeAxis = x timeAxis
  unfold Signed.act
  rw [hs.perm_symm, hs.flip]
  rfl

lemma slab_act {s : Signed} (hs : Spatial s) {d : ℝ≥0} {w : L.Word} (h : Slab timeAxis d w) :
    Slab timeAxis d (act s w) := by
  refine ⟨h.1, ?_, fun p hp => ?_⟩
  · have := acts_positive s hs.flip h.2.1
    rwa [hs.perm] at this
  · simp only [act, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    show Ortho.move s.ortho q.1 timeAxis < d
    rw [move_time_spatial hs]
    exact h.2.2 q hq

/-- A future word lies in a slab. -/
lemma exists_slab (W : Future L timeAxis) : ∃ d : ℝ≥0, Slab timeAxis d W.val := by
  classical
  have hh : ∀ᶠ t : ℝ≥0 in atTop, ∀ i ∈ W.val, i.1 timeAxis < (t : ℝ) := by
    have hu i (_ : i ∈ W.val) : ∀ᶠ t : ℝ≥0 in atTop, i.1 timeAxis < (t : ℝ) :=
      (NNReal.tendsto_coe_atTop.mpr (tendsto_id (x := (atTop : Filter ℝ≥0)))).eventually
        (eventually_gt_atTop _)
    simpa using (eventually_all_finset W.val.toFinset).mpr (fun i hi => hu i (by simpa using hi))
  obtain ⟨c, hcb, hc0⟩ := (hh.and (eventually_gt_atTop 0)).exists
  exact ⟨c, hc0, W.property, hcb⟩

end words

/-! ## The mixed theory -/

section main

variable {g : GaugeGroup} {C : Family g.core} {p : Extraction.Order} {S : Table C.book} (F : Final C p S)

/-- **Every phase gives a moved slab word the value of the word.** The phase's table receives the character on
slab words (their `Selection.Certificate.chosen`) and is mirror-invariant (`RealSpin.mirror` of its hierarchy). -/
lemma character_act (x : F.α.space.X) {s : Signed} (hs : Spatial s) {d : ℝ≥0} {w : C.book.Word}
    (h : Slab timeAxis d w) :
    F.α.space.character x (F.α.unselected.slot (act s w) d (slab_act hs h))
      = F.α.space.character x (F.α.unselected.slot w d h) := by
  have key : ∀ (u : C.book.Word) (hu : Slab timeAxis d u),
      F.α.space.character x (F.α.unselected.slot u d hu) = (F.α.ensemble x).expect u := by
    intro u hu
    have h0 : Slab timeAxis d (carry u 0) := by rw [rest]; exact hu
    rw [F.phase.phase.chosen x u hu.2.1.1 0 d h0, slot_congr F.α.unselected (rest u) d h0 hu]
  rw [key, key, acts_read s (F.phase.phase.states x).spin h.2.1.1]

/-- The atom of a slab word on the vacuum is the ground part of the word's vector. -/
lemma slot_omega0 {d : ℝ≥0} {w : C.book.Word} (h : Slab timeAxis d w) :
    ((F.α.unselected.slot w d h).val F.α.room.omega0 : F.α.room.H)
      = F.α.room.flow.orth (F.α.room.GNS.plant ⟨w, h.2.1⟩) := by
  show (F.α.room.D.orthogonalProjectionOnto (F.α.unselected.place d w F.α.room.omega) : F.α.room.H) = _
  rw [place_omega F.α.room F.α.unselected h, plantW_eq F.α.room h.2.1]
  rfl

/-- **A spatial signed permutation does not move the ground part of a word's vector.** The difference `B` of the
two atoms has every character zero, so `‖B Ω‖² = ⟪Ω, B*B Ω⟫ = ∫ |χ(B)|² dμ = 0` (their `Out.ground`). -/
lemma orth_plant_move {s : Signed} (hs : Spatial s) (W : Future C.book timeAxis) :
    F.α.room.flow.orth (F.α.room.GNS.plant (move s hs W)) = F.α.room.flow.orth (F.α.room.GNS.plant W) := by
  obtain ⟨d, h⟩ := exists_slab W
  have h' := slab_act hs h
  set B := F.α.unselected.slot (act s W.val) d h' - F.α.unselected.slot W.val d h with hBdef
  have hχ : ∀ x, F.α.space.character x B = 0 := fun x => by
    rw [hBdef, map_sub, character_act F x hs h, sub_self]
  have hint : inner ℂ F.α.room.omega0 ((star B * B).val F.α.room.omega0) = 0 := by
    rw [← F.phase.phase.decomposition.ground]
    simp [map_mul, map_star, hχ]
  have hBB : inner ℂ F.α.room.omega0 ((star B * B).val F.α.room.omega0)
      = inner ℂ (B.val F.α.room.omega0) (B.val F.α.room.omega0) := by
    show inner ℂ F.α.room.omega0 ((star B.val) (B.val F.α.room.omega0)) = _
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have hB0 : B.val F.α.room.omega0 = 0 := by
    rw [hint] at hBB
    exact inner_self_eq_zero.mp hBB.symm
  have hsub : ((B.val F.α.room.omega0 : F.α.room.D) : F.α.room.H)
      = F.α.room.flow.orth (F.α.room.GNS.plant ⟨act s W.val, h'.2.1⟩)
        - F.α.room.flow.orth (F.α.room.GNS.plant ⟨W.val, h.2.1⟩) := by
    rw [hBdef]
    show (((F.α.unselected.slot (act s W.val) d h').val F.α.room.omega0
      - (F.α.unselected.slot W.val d h).val F.α.room.omega0 : F.α.room.D) : F.α.room.H) = _
    rw [Submodule.coe_sub, slot_omega0 F h', slot_omega0 F h]
  rw [hB0, Submodule.coe_zero] at hsub
  exact (sub_eq_zero.mp hsub.symm)

/-- **The vacua of the mixed theory are fixed by every spatial signed permutation**: the cubic symmetry is not
broken among them. -/
theorem ground_fixed {s : Signed} (hs : Spatial s) {v : F.α.room.H} (hv : v ∈ F.α.room.D) :
    rep F.α.room F.room.kernel.spin s hs v = v := by
  have hcl : F.α.room.flow.orth.comp (rep F.α.room F.room.kernel.spin s hs) = F.α.room.flow.orth := by
    apply F.α.room.GNS.by_bud
    intro W
    rw [ContinuousLinearMap.comp_apply, rep_plant]
    exact orth_plant_move F hs W
  have hmem : rep F.α.room F.room.kernel.spin s hs v ∈ F.α.room.D := by
    refine (F.α.room.flow.fixed _).2 fun t => ?_
    rw [← rep_E, (F.α.room.flow.fixed v).1 hv t]
  have h1 : F.α.room.flow.orth (rep F.α.room F.room.kernel.spin s hs v)
      = rep F.α.room F.room.kernel.spin s hs v :=
    F.α.room.D.starProjection_eq_self_iff.mpr hmem
  have h2 : F.α.room.flow.orth v = v := F.α.room.D.starProjection_eq_self_iff.mpr hv
  rw [← h1, ← ContinuousLinearMap.comp_apply, hcl, h2]

end main

end YangMills.GroundCube
