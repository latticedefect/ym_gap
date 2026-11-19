import YMGap.CubeGap
import YMGap.LossContraction

/-!
# The open statement against the cube-invariant gap (2026-11-19)

## Where this comes from

Tom, 2026-11-19: "Compare with the sorry". `CubeGap` reaches the terminal from `SelectedCubeGap`: the gap of the
selected phase on the vectors fixed by the 48 symmetries of the spatial cube. The `sorry` is
`WordLossContraction`, a statement about single words of the mixed state. This file compares the two.

## The comparison

* **The `sorry` implies the cube-invariant gap**, on every family with a reader
  (`selectedCubeGapRead_of_wordLossContraction`). It gives more: the gap of the whole selected phase, on every
  vector orthogonal to its vacuum (`selectedGapRead_of_wordLossContraction`). The cube door uses one sector of that.
* `SelectedCubeGap` implies its reader form (`selectedCubeGapRead_of_selectedCubeGap`). The reader form already
  gives the terminal (`jointExistenceWithGap_of_selectedCubeGapRead`).

So `SelectedCubeGapRead` sits between the `sorry` and the terminal: it is implied by the `sorry`, and it is a door.
The reader is needed because the `sorry` quantifies over families and their readers, while `SelectedCubeGap`
quantifies over families alone. A reader is data: their construction (`YangMills.constructed`) supplies one for each
family the terminal uses, and none is built for an arbitrary family.

## The mechanism

The `sorry` gives decay of single words in the mixed state (`mixedDiagonalDecay_of_lossContraction`). That decay
makes one step contract every vector of the mixed chamber off its ground space
(`contracts_off_ground_of_groundDecaying`). The selected phase is a character of their algebra of compressed slab
operators (`Selection.Certificate.chosen`). The character is bounded and multiplicative. The compression of
"word, time `t`, word" differs from the product of the two compressions by a term the mixed contraction makes small
(`atom_sandwich_sub_le`). In `PhaseGap` this gave decay for the hierarchy's time-ordered words. Here the same
argument runs for every future word in the selected chamber (`selected_plant_decay`). So every planted vector
decays, and the planted vectors are dense. One step then contracts everything off the ground space of the selected
chamber (`contracts_off_ground_of_plants`). With the unique vacuum of the selected phase (their `heat`), that is
everything orthogonal to the vacuum (`selectedGap_of_off_ground`).

## What is here

* `contracts_off_ground_of_plants`: in any chamber, decay of every planted vector is a contraction off the ground
  space.
* `selected_plant_decay`, **`selectedGap_of_off_ground`**, **`selectedGap_of_mixedLossContraction`**: the mixed
  contraction, and then the `sorry` on one family, give the gap of the whole selected phase.
* `SelectedGapRead`, `SelectedCubeGapRead`, **`selectedGapRead_of_wordLossContraction`**,
  `selectedCubeGapRead_of_selectedGapRead`, **`selectedCubeGapRead_of_wordLossContraction`**,
  `selectedCubeGapRead_of_selectedCubeGap`, and the door **`jointExistenceWithGap_of_selectedCubeGapRead`**.

## What it does not do

The converse is not shown, and these objects do not suggest one. The cube gap is about the selected phase alone.
The `sorry` is about the mixed state, which mixes every phase, and uniqueness of the mixed vacuum (`VacuumUnique`) is
open. The other doors (lines A and B) are not compared here. Nothing here is on the lattice.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.MixedToSelected

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary YM.OS YM.Word YangMills.CubeGap YangMills.OddFromEven
  Filter Topology
open scoped NNReal InnerProductSpace

/-! ## A chamber: decay of every planted vector is a contraction off the ground space -/

section chamber

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book} {V : YM.OS.Chamber S YM.timeAxis}

/-- **If every planted vector decays at the rate `Δ`, one step contracts everything off the ground space** by
`e^{−Δℓ}`: the vectors that decay form a subspace, the planted vectors span a dense one, and the inequality is
closed (the argument of `contracts_off_ground_of_groundDecaying`, with all future words). -/
theorem contracts_off_ground_of_plants {Δ : ℝ}
    (h : ∀ v : Future C.book timeAxis, V.GNS.plant v ∈ groundDecaying V Δ) (ℓ : ℝ≥0) (v : V.H)
    (hv : V.flow.orth v = 0) : ‖V.flow.E ℓ v‖ ≤ Real.exp (-Δ * (ℓ : ℝ)) * ‖v‖ := by
  have hspan : Submodule.span ℂ (Set.range V.GNS.plant) ≤ groundDecaying V Δ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, rfl⟩
    exact h w
  have hclosed : IsClosed {z : V.H | ‖V.flow.E ℓ (offGround V z)‖
      ≤ Real.exp (-Δ * (ℓ : ℝ)) * ‖offGround V z‖} :=
    isClosed_le ((V.flow.E ℓ).continuous.comp continuous_offGround).norm
      (continuous_const.mul continuous_offGround.norm)
  have hmem := closure_minimal (fun z hz => by
    obtain ⟨K, t₀, hK⟩ := hspan hz
    exact norm_E_le_of_eventually hK ℓ) hclosed (V.GNS.dense v)
  have hmem' : ‖V.flow.E ℓ (offGround V v)‖ ≤ Real.exp (-Δ * (ℓ : ℝ)) * ‖offGround V v‖ := hmem
  rwa [offGround_of_orth hv] at hmem'

end chamber

/-! ## The selected phase from the mixed theory -/

section main

variable {g : GaugeGroup} {C : Family g.core} {p : Extraction.Order} {S : Table C.book} (F : Final C p S)

/-- **Contraction off the ground space of the mixed theory makes every word of the selected phase decay**, in the
selected phase's own chamber: the argument of `diagonalDecay_of_off_ground` (their characters of the compressed slab
operators), for every future word. -/
theorem selected_plant_decay {ℓ : ℝ≥0} {w : ℝ}
    (hc : ∀ v : F.α.room.H, F.α.room.flow.orth v = 0 → ‖F.α.room.flow.E ℓ v‖ ≤ w * ‖v‖)
    (hℓ : 0 < ℓ) (hw0 : 0 < w) (hw1 : w < 1) (W : Future C.book timeAxis) :
    F.α.leaps.GNS.plant W ∈ groundDecaying F.α.leaps (-Real.log w / ℓ) := by
  classical
  have hΔ : 0 < -Real.log w / ℓ := div_pos (neg_pos.mpr (Real.log_neg hw0 hw1)) (by exact_mod_cast hℓ)
  -- a slab containing the word
  have hh : ∀ᶠ t : ℝ≥0 in atTop, ∀ i ∈ W.val, i.1 YM.timeAxis < (t : ℝ) := by
    have hu i (_ : i ∈ W.val) : ∀ᶠ t : ℝ≥0 in atTop, i.1 YM.timeAxis < (t : ℝ) :=
      (NNReal.tendsto_coe_atTop.mpr (tendsto_id (x := (atTop : Filter ℝ≥0)))).eventually
        (eventually_gt_atTop _)
    simpa using (eventually_all_finset W.val.toFinset).mpr (fun i hi => hu i (by simpa using hi))
  obtain ⟨c, hcb, hc0⟩ := (hh.and (eventually_gt_atTop 0)).exists
  have hSb : YM.OS.Slab YM.timeAxis c W.val := ⟨hc0, W.property, hcb⟩
  have hSu := YM.OS.mirrorsSlab hSb
  -- the character of the phase is bounded
  obtain ⟨Cξ, hCξ0, hCξ⟩ := character_sub_mul_le ↥F.α.room.D F.α.unselected.algebra
    (F.α.space.character F.α.atPoint) (F.phase.phase.decomposition.values F.α.atPoint)
  refine mem_groundDecaying_of_inner hΔ
    (K := Cξ * (‖F.α.unselected.place c (YM.OS.opposite YM.timeAxis c W.val)‖
      * ‖F.α.unselected.place c W.val‖ * (2 * w⁻¹))) (t₀ := 1)
    (c := F.α.space.character F.α.atPoint (F.α.unselected.slot _ c hSu)
      * F.α.space.character F.α.atPoint (F.α.unselected.slot _ c hSb)) fun t ht1 => ?_
  have htpos : (0 : ℝ≥0) < t := by
    rw [← NNReal.coe_pos]
    exact lt_of_lt_of_le one_pos ht1
  have hSw := YM.OS.connects hSu
    (YM.OS.connects (YM.OS.vacuum_width (L := C.book) (a := YM.timeAxis) htpos) hSb)
  have hd : YM.Word.distinct (YM.Word.reflect W.val YM.timeAxis ++ (YM.OS.travel W t).val) :=
    YM.Word.twoSides W.property (YM.OS.travel W t).property
  have hE : YM.Word.carry (YM.Word.reflect W.val YM.timeAxis ++ (YM.OS.travel W t).val)
        (((c : ℝ≥0) : ℝ) • YM.basis YM.timeAxis)
      = YM.OS.linked YM.timeAxis c (YM.OS.opposite YM.timeAxis c W.val)
          (YM.OS.linked YM.timeAxis t [] W.val) := by
    simp [YM.OS.linked, YM.OS.opposite, YM.OS.raised, YM.OS.travel, YM.Word.carry]
  have hval : inner ℂ (F.α.leaps.GNS.plant W) (F.α.leaps.flow.E t (F.α.leaps.GNS.plant W))
      = F.α.space.character F.α.atPoint (F.α.unselected.slot _ _ hSw) := by
    rw [← F.α.leaps.atBirth, F.α.leaps.GNS.measure]
    have h2 := F.phase.phase.chosen F.α.atPoint _ hd _ _ (hE ▸ hSw)
    rw [slot_congr F.α.unselected hE _ (hE ▸ hSw) hSw] at h2
    exact h2
  rw [hval]
  have hrem := atom_sandwich_sub_le F.α.unselected hc hℓ hw0 hw1 hSu hSb htpos
  calc ‖F.α.space.character F.α.atPoint (F.α.unselected.slot _ _ hSw)
          - F.α.space.character F.α.atPoint (F.α.unselected.slot _ c hSu)
            * F.α.space.character F.α.atPoint (F.α.unselected.slot _ c hSb)‖
      ≤ Cξ * ‖F.α.unselected.atom (YM.OS.linked YM.timeAxis c
            (YM.OS.opposite YM.timeAxis c W.val) (YM.OS.linked YM.timeAxis t [] W.val)) (c + (t + c))
          - F.α.unselected.atom (YM.OS.opposite YM.timeAxis c W.val) c
            * F.α.unselected.atom W.val c‖ := hCξ _ _ _
    _ ≤ Cξ * (‖F.α.unselected.place c (YM.OS.opposite YM.timeAxis c W.val)‖
        * ‖F.α.unselected.place c W.val‖ * (2 * (w⁻¹ * Real.exp (-(-Real.log w / ℓ) * t)))) :=
        mul_le_mul_of_nonneg_left hrem hCξ0
    _ = Cξ * (‖F.α.unselected.place c (YM.OS.opposite YM.timeAxis c W.val)‖
        * ‖F.α.unselected.place c W.val‖ * (2 * w⁻¹)) * Real.exp (-(-Real.log w / ℓ) * t) := by ring

/-- **The gap of the whole selected phase from the mixed one.** Contraction off the ground space of the mixed
theory, by `w` in one step `ℓ`, contracts every vector of the selected phase orthogonal to its vacuum by `w`. -/
theorem selectedGap_of_off_ground {ℓ : ℝ≥0} {w : ℝ}
    (hc : ∀ v : F.α.room.H, F.α.room.flow.orth v = 0 → ‖F.α.room.flow.E ℓ v‖ ≤ w * ‖v‖)
    (hℓ : 0 < ℓ) (hw0 : 0 < w) (hw1 : w < 1) (y : F.α.leaps.H) (hy : inner ℂ F.α.leaps.omega y = 0) :
    ‖F.α.leaps.flow.E ℓ y‖ ≤ w * ‖y‖ := by
  have hb := (F.phase.phase.states F.α.atPoint).laws
  have horth : F.α.leaps.flow.orth y = 0 := by
    rw [orth_eq_of_uniqueHeat F.α.leaps hb F.phase.phase.heat, hy, zero_smul]
  have h := contracts_off_ground_of_plants (selected_plant_decay F hc hℓ hw0 hw1) ℓ y horth
  have he : -(-Real.log w / ℓ) * (ℓ : ℝ) = Real.log w := by
    have hℓ' : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne'
    field_simp
  rwa [he, Real.exp_log hw0] at h

variable (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)

/-- **The open statement on one family gives the gap of its whole selected phase.** -/
theorem selectedGap_of_mixedLossContraction {s κ : ℝ} (hs : 0 < s) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (h : (hierarchy F Q).MixedLossContraction starTag s κ) :
    ∃ (ℓ : ℝ≥0) (w : ℝ), 0 < ℓ ∧ 0 < w ∧ w < 1 ∧
      ∀ y : F.α.leaps.H, inner ℂ F.α.leaps.omega y = 0 → ‖F.α.leaps.flow.E ℓ y‖ ≤ w * ‖y‖ := by
  have hd := mixedDiagonalDecay_of_lossContraction F Q hs hκ0 hκ1 h
  have hΔ : 0 < -Real.log κ / s := div_pos (neg_pos.mpr (Real.log_neg hκ0 hκ1)) hs
  have hs' := F.room.kernel.laws.toSymmetric
  have hc : ∀ v : F.α.room.H, F.α.room.flow.orth v = 0 →
      ‖F.α.room.flow.E 1 v‖ ≤ Real.exp (-(-Real.log κ / s) * ((1 : ℝ≥0) : ℝ)) * ‖v‖ :=
    contracts_off_ground_of_groundDecaying hs' F.room.kernel.smooth
      (fun n a x hx => plant_mem_groundDecaying F Q hΔ hd a x hx) 1
  have hw0 : 0 < Real.exp (-(-Real.log κ / s) * ((1 : ℝ≥0) : ℝ)) := Real.exp_pos _
  have hw1 : Real.exp (-(-Real.log κ / s) * ((1 : ℝ≥0) : ℝ)) < 1 := by
    have hlt : Real.exp (-(-Real.log κ / s) * ((1 : ℝ≥0) : ℝ)) < Real.exp 0 :=
      Real.exp_lt_exp.mpr (by simpa using hΔ)
    rwa [Real.exp_zero] at hlt
  exact ⟨1, _, one_pos, hw0, hw1, selectedGap_of_off_ground F hc one_pos hw0 hw1⟩

end main

/-! ## The comparison -/

/-- **The gap of the whole selected phase, on the families with a reader.** For every family with the data of the
construction and a reader, one step contracts every vector of the selected phase orthogonal to its vacuum. -/
def SelectedGapRead : Prop :=
  ∀ (g : GaugeGroup), g.IsSimple → ∀ (C : YM.Family g.core) (o : YM.Extraction.Order) (S : YM.Table C.book)
    (F : YM.Spec.Final C o S), Reader F.sector.derivatives F.sector.turns F.room.kernel.spin →
      ∃ (ℓ : ℝ≥0) (κ : ℝ), 0 < ℓ ∧ 0 < κ ∧ κ < 1 ∧
        ∀ y : F.α.leaps.H, inner ℂ F.α.leaps.omega y = 0 → ‖F.α.leaps.flow.E ℓ y‖ ≤ κ * ‖y‖

/-- **The gap of the cube-invariant sector, on the families with a reader** (`CubeGap.SelectedCubeGap` asked only
of the families the terminal uses: those with a reader). -/
def SelectedCubeGapRead : Prop :=
  ∀ (g : GaugeGroup), g.IsSimple → ∀ (C : YM.Family g.core) (o : YM.Extraction.Order) (S : YM.Table C.book)
    (F : YM.Spec.Final C o S), Reader F.sector.derivatives F.sector.turns F.room.kernel.spin →
      ∃ (ℓ : ℝ≥0) (κ : ℝ), 0 < ℓ ∧ 0 < κ ∧ κ < 1 ∧
        CubeGap F.α.leaps (F.phase.phase.states F.α.atPoint).spin ℓ κ

/-- **The open statement gives the gap of the whole selected phase.** -/
theorem selectedGapRead_of_wordLossContraction (h : WordLossContraction) : SelectedGapRead := by
  intro g hg C o S F Q
  obtain ⟨s, κ, hs, hκ0, hκ1, hc⟩ := h g hg C o S F Q
  exact selectedGap_of_mixedLossContraction F Q hs hκ0 hκ1 hc

/-- The cube-invariant sector is part of the whole. -/
theorem selectedCubeGapRead_of_selectedGapRead (h : SelectedGapRead) : SelectedCubeGapRead := by
  intro g hg C o S F Q
  obtain ⟨ℓ, κ, hℓ, hκ0, hκ1, hc⟩ := h g hg C o S F Q
  exact ⟨ℓ, κ, hℓ, hκ0, hκ1, fun y _ hy0 => hc y hy0⟩

/-- **The open statement implies the cube-invariant gap**, on every family with a reader. -/
theorem selectedCubeGapRead_of_wordLossContraction (h : WordLossContraction) : SelectedCubeGapRead :=
  selectedCubeGapRead_of_selectedGapRead (selectedGapRead_of_wordLossContraction h)

/-- The cube-invariant gap asked of every family implies it on the families with a reader. -/
theorem selectedCubeGapRead_of_selectedCubeGap (h : SelectedCubeGap) : SelectedCubeGapRead :=
  fun g hg C o S F _ => h g hg C o S F

/-- **The door from the reader form**: the terminal needs the cube-invariant gap only on the families with a
reader. -/
theorem jointExistenceWithGap_of_selectedCubeGapRead (h : SelectedCubeGapRead) : JointExistenceWithGap := by
  intro g hg
  obtain ⟨C, -, -, hreg, orders⟩ := YangMills.constructed.{0, 0} g hg 1 zero_lt_one
  refine ⟨wilsonFamily C, hreg, fun p hp => ?_⟩
  obtain ⟨q, S, F, L, Q, M, X, core, -⟩ := orders ⟨.full, ⟨p, hp⟩⟩
  obtain ⟨ℓ, κ, hℓ, hκ0, hκ1, hc⟩ := h g hg C _ S F Q
  obtain ⟨Δ, hΔ⟩ := hasMassGap_of_cubeGap F Q core hℓ hκ0 hκ1 hc
  exact ⟨q.per, q.per.monotone, hierarchy F Q, core, Δ, hΔ⟩

end YangMills.MixedToSelected
