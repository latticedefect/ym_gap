import YMGap.ReferenceLevel

/-!
# The descent to the reference level in two stages (2026-11-22)

Tom, 2026-11-22: "Yes, build it" (after "Look at LevelTransfer").

**Why.** `LevelSpacing` showed that their multi-insertion descent (`YM.Multi.Rolling`) reaches, for a group of physical
separation `η`, the levels from some `j₀(η)` on, and not level `0`. `LevelTransfer`, read the same day, is the slab gap
at a fine level from the one at level `0`; by their exact identity `covariance_descent` it asks, for every bounded local
observable, both the locality of the descent and the decay of the conditional covariance between the two levels. So the
door restated at level `j` (`LevelLocality`) asks more than the door at level `0` (`ProjectedLocality`). The better
route keeps the level-`0` door and splits its `DescentLocal` in two stages: their `Rolling` from the cutoff down to
`j₀`, which is exact and gives their readout there, and the descent of that readout from `j₀` to `0`. The second stage
asks only the locality of the descent (no conditional decay beyond `ConditionalInput`), for the readouts.

**What is proved.**
* `condC_sub`, **`condDown_sub`**: their one-step and many-step conditional expectations are additive on bounded
  measurable observables (their library had the scalar rule, `condDown_const_mul`, and the contraction,
  `condDown_norm_le`).
* **`condDown_comp`**: descending over `k + r` levels is descending over the top `r` levels, then over `k` more, for any
  family of observables indexed by the level.
* **`condDown_readout_split`**: for their `Rolling` down to level `i`, the descent from the cutoff to level `0` of the
  readout of a group at the cutoff level is the scaling factor times the descent from `i` to `0` of the group's readout
  at level `i` (their `condDown_modeReadout` for the top stage).
* **`condDown_insertions_split`**: the same for the product of the insertions at the cutoff (their `modeReadout_top`).
* **`condDown_insertions_approx`**: if the readout at level `i` is within `ε` of a bounded measurable `Φ` at every
  field, the level-`0` conditional expectation of the product of the insertions is within `‖c‖ ε` of `c` times the
  descent of `Φ` from `i` to `0`, with `c` the inverse scaling factor, at every field.

**What `DescentLocal` now asks**, for groups whose points are carried from the level-`j₀` lattice
(`LevelSpacing.rolling_of_separated` gives their `Rolling` there):
1. the readout at level `j₀` within `K e^{−κ r}` of a bounded function reading near the group, at every field. Proved at
   fields with no large-field flags (`QuietReadout.modeReadout_quiet_local`); open at fields with flags.
2. the descent from `j₀` to `0` of such a function within `K e^{−κ r}` of a bounded function reading near the group at
   level `0`: **the locality of the descent between two fixed levels**, uniformly in the cutoff and in `j₀`, for
   observables that are themselves local up to tails. Open; their library bounds the effective action of each step
   (`History.Selected.represents`), not the locality of the conditional expectations.
3. the geometry: cover number and lattice separation at level `j₀` to physical distance at level `0`.
Points of the finest lattice not carried from the level-`j₀` lattice are outside their `Rolling`.
-/

set_option autoImplicit false
noncomputable section

namespace YM.RG.History

open MeasureTheory Filter
open Lattice Wilson

variable {G : Gauge} (A : History G)

/-! ## 1. Additivity and composition of the descent -/

/-- **One step of the descent is additive** on bounded measurable observables. -/
theorem condC_sub (h : A.Selected) {N p k : ℕ} (hk : k < N) {Φ Ψ : Config G (A.S.side (k + 1) p) → ℂ}
    (hΦ : Measurable Φ) (hΨ : Measurable Ψ) {M₁ M₂ : ℝ} (h1 : ∀ U, ‖Φ U‖ ≤ M₁) (h2 : ∀ U, ‖Ψ U‖ ≤ M₂)
    (V : Config G (A.S.side k p)) :
    A.condC N p k (fun U => Φ U - Ψ U) V = A.condC N p k Φ V - A.condC N p k Ψ V := by
  have hker := A.levels.transition_mass k p (A.β N p (k + 1))
  have hint := A.eval_integrable h (p := p) (Nat.succ_le_of_lt hk)
  have hΦe : Integrable (fun U => Φ U * ((A.rep N p (k + 1)).eval U : ℂ)) (prior G (A.S.side (k + 1) p)) :=
    hint.ofReal.bdd_smul M₁ hΦ.aestronglyMeasurable (Eventually.of_forall h1)
  have hΨe : Integrable (fun U => Ψ U * ((A.rep N p (k + 1)).eval U : ℂ)) (prior G (A.S.side (k + 1) p)) :=
    hint.ofReal.bdd_smul M₂ hΨ.aestronglyMeasurable (Eventually.of_forall h2)
  have s1 := StepData.push_slice hker V _ hΦe
  have s2 := StepData.push_slice hker V _ hΨe
  have key : (A.levels.clock.op k p).push (A.β N p (k + 1))
        (fun U => (Φ U - Ψ U) * ((A.rep N p (k + 1)).eval U : ℂ)) V
      = (A.levels.clock.op k p).push (A.β N p (k + 1)) (fun U => Φ U * ((A.rep N p (k + 1)).eval U : ℂ)) V
        - (A.levels.clock.op k p).push (A.β N p (k + 1))
          (fun U => Ψ U * ((A.rep N p (k + 1)).eval U : ℂ)) V := by
    unfold StepData.push
    rw [← integral_sub s1 s2]
    congr 1
    funext U
    simp only [sub_mul, smul_sub]
  simp only [condC]
  rw [key, sub_div]

/-- **The descent is additive** on bounded measurable observables, over any number of levels. -/
theorem condDown_sub (h : A.Selected) {N p j : ℕ} (k : ℕ) (hk : j + k ≤ N)
    {Φ Ψ : Config G (A.S.side (j + k) p) → ℂ} (hΦ : Measurable Φ) (hΨ : Measurable Ψ)
    {M₁ M₂ : ℝ} (h1 : ∀ U, ‖Φ U‖ ≤ M₁) (h2 : ∀ U, ‖Ψ U‖ ≤ M₂) :
    A.condDown N p j k (fun U => Φ U - Ψ U)
      = fun V => A.condDown N p j k Φ V - A.condDown N p j k Ψ V := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [A.condDown_succ]
    have e : A.condC N p (j + k) (fun U => Φ U - Ψ U)
        = fun V => A.condC N p (j + k) Φ V - A.condC N p (j + k) Ψ V :=
      funext (A.condC_sub h (show j + k < N by omega) hΦ hΨ h1 h2)
    refine (congrArg (A.condDown N p j k) e).trans ?_
    exact ih (by omega) (A.condC_measurable h (show j + k < N by omega) hΦ)
      (A.condC_measurable h (show j + k < N by omega) hΨ)
      (A.condC_norm_le h (show j + k < N by omega) hΦ h1) (A.condC_norm_le h (show j + k < N by omega) hΨ h2)

/-- **Descending over `k + r` levels is descending over the top `r` levels, then over `k` more**, for a family of
observables indexed by the level. -/
theorem condDown_comp (N p j k : ℕ) :
    ∀ (r : ℕ) (F : ∀ m, Config G (A.S.side m p) → ℂ),
      A.condDown N p j (k + r) (F (j + (k + r))) = A.condDown N p j k (A.condDown N p (j + k) r (F (j + k + r))) := by
  intro r
  induction r with
  | zero => intro F; rfl
  | succ r ih =>
    intro F
    show A.condDown N p j (k + r) (A.condC N p (j + (k + r)) (F (j + (k + r) + 1)))
      = A.condDown N p j k (A.condDown N p (j + k) r (A.condC N p (j + k + r) (F (j + k + r + 1))))
    exact ih (fun m => A.condC N p m (F (m + 1)))

end YM.RG.History

namespace YM.Multi

open RG Wilson Lattice Marker MeasureTheory Filter

variable {G : Gauge} {V : Type} [Fintype V] [DecidableEq V] {R : Census V} {C : Family G}
  {d p k i N : ℕ} {v : V → C.label d} {o : ∀ j, V → Site (C.side j p)} {D : ∀ j, Roll C R p j}

/-! ## 2. The two stages -/

/-- **The descent of a readout to level `0`, in two stages.** For their `Rolling` down to level `i`, the descent from
the level `i + r` to level `0` of the readout of a group at that level is the inverse scaling factor of the top stage
times the descent from `i` to `0` of the group's readout at level `i`. -/
theorem condDown_readout_split (hc : C.path.Selected) (hY : Rolling C R v o k i N D) (t : R.Mode) (r : ℕ)
    (hr : i + r ≤ N) :
    C.path.condDown N p 0 (i + r) (modeReadout C R D N (0 + (i + r)) t)
      = fun W => (scaleTo C d (0 + i) (0 + i + r) ^ t.val.card)⁻¹
          * C.path.condDown N p 0 i (modeReadout C R D N (0 + i) t) W := by
  refine (C.path.condDown_comp N p 0 i r (fun m => modeReadout C R D N m t)).trans ?_
  show C.path.condDown N p 0 i (C.path.condDown N p (0 + i) r (modeReadout C R D N (0 + i + r) t)) = _
  rw [condDown_modeReadout hc hY t (j := 0 + i) (by omega) r (by omega)]
  exact C.path.condDown_const_mul N p 0 _ i _

/-- **The descent of the insertions to level `0`, in two stages.** At the cutoff `0 + (i + r)` the readout of a group
is the product of its insertions with their normalisation (their `modeReadout_top`); so its descent to level `0` is
the inverse scaling factor times the descent from `i` to `0` of the group's readout at level `i`. -/
theorem condDown_insertions_split (H : C.Makes) {r : ℕ} (hY : Rolling C R v o k i (0 + (i + r)) D)
    (hx : C.ref d ≤ 0 + (i + r)) (t : R.Mode) :
    C.path.condDown (0 + (i + r)) p 0 (i + r)
        (fun U => ∏ x ∈ t.val, ((C.S.a (0 + (i + r)) : ℂ) ^ d * C.O (0 + (i + r)) p (v x) (o (0 + (i + r)) x) U))
      = fun W => (scaleTo C d (0 + i) (0 + i + r) ^ t.val.card)⁻¹
          * C.path.condDown (0 + (i + r)) p 0 i (modeReadout C R D (0 + (i + r)) (0 + i) t) W := by
  have e : (fun U => ∏ x ∈ t.val,
      ((C.S.a (0 + (i + r)) : ℂ) ^ d * C.O (0 + (i + r)) p (v x) (o (0 + (i + r)) x) U))
      = modeReadout C R D (0 + (i + r)) (0 + (i + r)) t :=
    funext fun U => (modeReadout_top H hY hx t U).symm
  rw [e]
  exact condDown_readout_split H.wilson hY t r (by omega)

/-- **The first stage costs nothing beyond the readout's own approximation.** If the readout of a group at level `i`
is within `ε` of a bounded measurable `Φ` at every field, then at every field the level-`0` conditional expectation of
the product of the insertions is within `‖c‖ ε` of `c` times the descent of `Φ` from `i` to `0`, where `c` is the
inverse scaling factor of the top stage. -/
theorem condDown_insertions_approx (H : C.Makes) {r : ℕ} (hY : Rolling C R v o k i (0 + (i + r)) D)
    (hx : C.ref d ≤ 0 + (i + r)) (t : R.Mode) {Φ : Config G (C.side (0 + i) p) → ℂ} (hΦ : Measurable Φ)
    {B ε : ℝ} (hB : ∀ U, ‖Φ U‖ ≤ B)
    (hε : ∀ U, ‖modeReadout C R D (0 + (i + r)) (0 + i) t U - Φ U‖ ≤ ε) (W : Config G (C.side 0 p)) :
    ‖C.path.condDown (0 + (i + r)) p 0 (i + r)
        (fun U => ∏ x ∈ t.val, ((C.S.a (0 + (i + r)) : ℂ) ^ d * C.O (0 + (i + r)) p (v x) (o (0 + (i + r)) x) U)) W
      - (scaleTo C d (0 + i) (0 + i + r) ^ t.val.card)⁻¹ * C.path.condDown (0 + (i + r)) p 0 i Φ W‖
      ≤ ‖(scaleTo C d (0 + i) (0 + i + r) ^ t.val.card)⁻¹‖ * ε := by
  rw [condDown_insertions_split H hY hx t]
  obtain ⟨hm, M, hM⟩ := modeReadout_regular H hY hx t (j := 0 + i) (by omega) (by omega)
  have hsub := C.path.condDown_sub H.wilson (N := 0 + (i + r)) (p := p) (j := 0) i (by omega) hm hΦ hM hB
  have hdiff : C.path.condDown (0 + (i + r)) p 0 i (modeReadout C R D (0 + (i + r)) (0 + i) t) W
      - C.path.condDown (0 + (i + r)) p 0 i Φ W
      = C.path.condDown (0 + (i + r)) p 0 i (fun U => modeReadout C R D (0 + (i + r)) (0 + i) t U - Φ U) W := by
    rw [hsub]
  have hbound : ‖C.path.condDown (0 + (i + r)) p 0 i
      (fun U => modeReadout C R D (0 + (i + r)) (0 + i) t U - Φ U) W‖ ≤ ε :=
    C.path.condDown_norm_le H.wilson i (by omega) (hm.sub hΦ) hε W
  show ‖(scaleTo C d (0 + i) (0 + i + r) ^ t.val.card)⁻¹
        * C.path.condDown (0 + (i + r)) p 0 i (modeReadout C R D (0 + (i + r)) (0 + i) t) W
      - (scaleTo C d (0 + i) (0 + i + r) ^ t.val.card)⁻¹ * C.path.condDown (0 + (i + r)) p 0 i Φ W‖ ≤ _
  rw [← mul_sub, hdiff, norm_mul]
  exact mul_le_mul_of_nonneg_left hbound (norm_nonneg _)

end YM.Multi
