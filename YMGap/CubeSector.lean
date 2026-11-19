import YMGap.GroundCube

/-!
# The gap of the mixed cube-invariant sector passes to the selected phase (2026-11-19)

## Where this comes from

Tom, 2026-11-19: "Line A on A₁g". Line A's chain ends in the gap inequality of the mixed theory on every vector
(`LatticeGapAbove`, equivalently `GapAbove F.α.room`). The A₁g door (`CubeGap.SelectedCubeGap`) needs a gap only on
the cube-invariant vectors of the selected phase. This file passes a gap on the cube-invariant vectors of the mixed
theory to the selected phase. So line A has to deliver the gap inequality only on the mixed cube-invariant sector.

## The mechanism

On a sector closed under the transfer, the gap inequality contracts the sector off the ground space, vector by
vector (`contracts_of_gapAboveOn`). The transfer then converges to the ground projection on the sector at the
sector's rate (`norm_E_sub_orth_le_on`). The sector must also be closed under removing the ground part, and it is,
because the vacua are cube-fixed (`GroundCube.ground_fixed`, `room_fixed_off`).

Their slab operators are covariant: `place(g·w) ∘ R_g = R_g ∘ place(w)` (`place_rep`). On a ground vector `x`, which
`R_g` fixes, the 48 moved slab operators are therefore the 48 images of one: `∑_g place(g·w) x = ∑_g R_g(place(w) x)`
(`sum_place_ground`), and that sum is cube-invariant (`cubeFixed_sum`). The selected correlation of the sum of the
48 images of a word is the character of a sum of sandwiches (`selected_pair`). The sum minus the product of its
compressions is `∑ P_D place(opp)(e^{−tH} − P_D) ∑ place`, applied only to cube-invariant vectors
(`atom_sandwich_apply`). A continuous character is bounded by the operator norm of the sum (`character_sum_bound`,
stated on an abstract Hilbert space: on the chamber's types the sums time out). So the 48 images of every word decay
in the selected phase (`family_decay`, `selected_fixed_decay`). Their sums are the projection of the dense planted
vectors onto the cube-invariant sector, so the selected cube-invariant sector contracts off its ground space
(`selected_fixed_contract`). With the selected vacuum unique (their `heat`), that is `CubeGap`.

## What is here

* The sector: `GapAboveOn`, **`contracts_of_gapAboveOn`**, `gapAboveOn_mono`, `norm_E_nsmul_on`,
  `norm_E_on_le_exp`, `norm_E_sub_orth_le_on`.
* Covariance: **`place_rep`**, `cubeFixed_sum`.
* The selected phase: `selected_pair`, `atom_sandwich_apply`, `character_sum_bound`, `family_decay`,
  `room_fixed_off`, `sum_place_ground`, `selected_fixed_decay`, **`selected_fixed_contract`**, `cubeGap_of_room`,
  **`cubeGap_of_gapAboveOn`**.
* The door: **`MixedCubeGap`** (open), `selectedCubeGap_of_mixedCubeGap`, **`jointExistenceWithGap_of_mixedCubeGap`**,
  and **`mixedCubeGap_of_oneScaleGap`**: it is weaker than `OneScaleGap`.

## What it does not do

`MixedCubeGap` is open. Its lattice form, the lattice gap inequality on cube-symmetric combinations of tests, is not
written: it needs the cube's action on their past tests and the covariance of their lattice pairs. Line A's bridge
from the A₁g part of the slice spectrum is not written either. The thermal part of that bridge stays a statement
about every state, since the trace at the period runs over every sector. Nothing here is on the lattice.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.CubeSector

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary YM.OS YM.Word YangMills.ParitySwap YangMills.CubeCluster
  YangMills.CubeGap YangMills.CubeChessboard YangMills.CubeSchwarz YangMills.GroundCube YangMills.MixedToSelected
  Filter Topology
open scoped NNReal InnerProductSpace

/-! ## A sector closed under the transfer -/

section sector

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book} {V : YM.OS.Chamber S YM.timeAxis}

/-- The gap inequality on the vectors of a sector. -/
def GapAboveOn (V : YM.OS.Chamber S YM.timeAxis) (Pr : V.H → Prop) (ℓ : ℝ≥0) (κ : ℝ) : Prop :=
  ∀ u : V.H, Pr u → 0 ≤ κ * ‖u‖ ^ 2 - (1 + κ) * ‖V.flow.E ℓ u‖ ^ 2 + ‖V.flow.E (ℓ + ℓ) u‖ ^ 2

/-- **The gap inequality on a sector closed under the transfer contracts the sector off the ground space**
(the argument of `contracts_off_ground_of_gapAbove`, vector by vector). -/
theorem contracts_of_gapAboveOn {Pr : V.H → Prop} (hPE : ∀ (t : ℝ≥0) y, Pr y → Pr (V.flow.E t y))
    {ℓ : ℝ≥0} {κ : ℝ} (hℓ : 0 < ℓ) (h : GapAboveOn V Pr ℓ κ) (v : V.H) (hP : Pr v)
    (hv : V.flow.orth v = 0) : ‖V.flow.E ℓ v‖ ^ 2 ≤ κ * ‖v‖ ^ 2 := by
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ → ℝ, ∀ k, c k = ‖V.flow.E (k • ℓ) v‖ ^ 2 := ⟨_, fun _ => rfl⟩
  have hstep : ∀ k, 0 ≤ κ * c k - (1 + κ) * c (k + 1) + c (k + 2) := by
    intro k
    have hk := h (V.flow.E (k • ℓ) v) (hPE _ _ hP)
    have e1 : V.flow.E ℓ (V.flow.E (k • ℓ) v) = V.flow.E ((k + 1) • ℓ) v := by
      rw [← ContinuousLinearMap.comp_apply, ← V.flow.time, succ_nsmul']
    have e2 : V.flow.E (ℓ + ℓ) (V.flow.E (k • ℓ) v) = V.flow.E ((k + 2) • ℓ) v := by
      rw [← ContinuousLinearMap.comp_apply, ← V.flow.time]
      congr 2
      rw [add_nsmul, two_nsmul, add_comm]
    rw [e1, e2] at hk
    rw [hcdef, hcdef, hcdef]
    exact hk
  obtain ⟨d, hddef⟩ : ∃ d : ℕ → ℝ, ∀ k, d k = c (k + 1) - κ * c k := ⟨_, fun _ => rfl⟩
  have hmono : Monotone d := monotone_nat_of_le_succ fun k => by
    have := hstep k
    rw [hddef, hddef]
    linarith
  have htime : Tendsto (fun k : ℕ => k • ℓ) atTop atTop := tendsto_id.atTop_nsmul_const hℓ
  have htend : Tendsto (fun k : ℕ => V.flow.E (k • ℓ) v) atTop (𝓝 0) := by
    have he := V.flow.emerges v
    rw [hv] at he
    exact he.comp htime
  have hc0 : Tendsto c atTop (𝓝 0) := by
    have := (htend.norm).pow 2
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
    exact this.congr fun k => (hcdef k).symm
  have hd0 : Tendsto d atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => c (k + 1)) atTop (𝓝 0) := hc0.comp (tendsto_add_atTop_nat 1)
    have h2 := h1.sub (hc0.const_mul κ)
    simp only [mul_zero, sub_zero] at h2
    exact h2.congr fun k => (hddef k).symm
  have hd : d 0 ≤ 0 := hmono.ge_of_tendsto hd0 0
  rw [hddef, hcdef, hcdef, zero_nsmul, V.flow.eZero, zero_add, one_nsmul] at hd
  simpa using hd

/-- The gap inequality is weaker for a larger `κ`. -/
lemma gapAboveOn_mono {Pr : V.H → Prop} {ℓ : ℝ≥0} {κ κ' : ℝ} (hκ : κ ≤ κ') (h : GapAboveOn V Pr ℓ κ) :
    GapAboveOn V Pr ℓ κ' := by
  intro u hu
  have h1 := h u hu
  have h2 : ‖V.flow.E ℓ u‖ ≤ ‖u‖ :=
    ((V.flow.E ℓ).le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg _) (V.flow.shrinks _))
  have h3 : ‖V.flow.E ℓ u‖ ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  nlinarith

lemma norm_E_nsmul_on {Pr : V.H → Prop} (hPE : ∀ (t : ℝ≥0) y, Pr y → Pr (V.flow.E t y)) {ℓ : ℝ≥0} {w : ℝ}
    (hw : 0 ≤ w) (hc : ∀ v : V.H, Pr v → V.flow.orth v = 0 → ‖V.flow.E ℓ v‖ ≤ w * ‖v‖) (k : ℕ) (v : V.H)
    (hP : Pr v) (hv : V.flow.orth v = 0) : ‖V.flow.E (k • ℓ) v‖ ≤ w ^ k * ‖v‖ := by
  induction k generalizing v with
  | zero => simp [V.flow.eZero]
  | succ k ih =>
    rw [succ_nsmul, V.flow.time, ContinuousLinearMap.comp_apply]
    have h1 := ih (V.flow.E ℓ v) (hPE _ _ hP) (by rw [orth_E]; exact hv)
    calc ‖V.flow.E (k • ℓ) (V.flow.E ℓ v)‖ ≤ w ^ k * ‖V.flow.E ℓ v‖ := h1
      _ ≤ w ^ k * (w * ‖v‖) := mul_le_mul_of_nonneg_left (hc v hP hv) (pow_nonneg hw k)
      _ = w ^ (k + 1) * ‖v‖ := by ring

theorem norm_E_on_le_exp {Pr : V.H → Prop} (hPE : ∀ (t : ℝ≥0) y, Pr y → Pr (V.flow.E t y)) {ℓ : ℝ≥0}
    {w : ℝ} (hc : ∀ v : V.H, Pr v → V.flow.orth v = 0 → ‖V.flow.E ℓ v‖ ≤ w * ‖v‖) (hℓ : 0 < ℓ)
    (hw0 : 0 < w) (hw1 : w < 1) (t : ℝ≥0) (u : V.H) (hP : Pr u) (hu : V.flow.orth u = 0) :
    ‖V.flow.E t u‖ ≤ w⁻¹ * Real.exp (-(-Real.log w / ℓ) * t) * ‖u‖ := by
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊(t : ℝ) / (ℓ : ℝ)⌋₊ := ⟨_, rfl⟩
  have hkle : (k : ℝ) ≤ (t : ℝ) / ℓ := by rw [hk]; exact Nat.floor_le (by positivity)
  have hklt : (t : ℝ) / ℓ < k + 1 := by rw [hk]; exact Nat.lt_floor_add_one _
  have hcoe : ((k • ℓ : ℝ≥0) : ℝ) = k * ℓ := by simp [nsmul_eq_mul]
  have hkt : k • ℓ ≤ t := by
    rw [← NNReal.coe_le_coe, hcoe]
    calc (k : ℝ) * ℓ ≤ ((t : ℝ) / ℓ) * ℓ := mul_le_mul_of_nonneg_right hkle hℓ'.le
      _ = t := by field_simp
  have h1 : ‖V.flow.E t u‖ ≤ ‖V.flow.E (k • ℓ) u‖ := by
    have hsplit : V.flow.E t u = V.flow.E (t - k • ℓ) (V.flow.E (k • ℓ) u) := by
      rw [← ContinuousLinearMap.comp_apply, ← V.flow.time, tsub_add_cancel_of_le hkt]
    rw [hsplit]
    exact ((V.flow.E _).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (V.flow.shrinks _))
  have h2 := norm_E_nsmul_on hPE hw0.le hc k u hP hu
  have hlog : Real.log w < 0 := Real.log_neg hw0 hw1
  have h3 : w ^ k ≤ w⁻¹ * Real.exp (-(-Real.log w / ℓ) * t) := by
    have e1 : w ^ k = Real.exp (k * Real.log w) := by rw [Real.exp_nat_mul, Real.exp_log hw0]
    have e2 : w⁻¹ * Real.exp (-(-Real.log w / ℓ) * t) = Real.exp (((t : ℝ) / ℓ - 1) * Real.log w) := by
      rw [← Real.exp_log (inv_pos.mpr hw0), Real.log_inv, ← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [e1, e2, Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_right (by linarith) hlog.le
  calc ‖V.flow.E t u‖ ≤ ‖V.flow.E (k • ℓ) u‖ := h1
    _ ≤ w ^ k * ‖u‖ := h2
    _ ≤ w⁻¹ * Real.exp (-(-Real.log w / ℓ) * t) * ‖u‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg u)

/-- **On a sector the transfer converges to the ground projection at the rate of the sector's gap.** -/
theorem norm_E_sub_orth_le_on {Pr : V.H → Prop} (hPE : ∀ (t : ℝ≥0) y, Pr y → Pr (V.flow.E t y))
    (hPoff : ∀ y, Pr y → Pr (y - V.flow.orth y)) {ℓ : ℝ≥0} {w : ℝ}
    (hc : ∀ v : V.H, Pr v → V.flow.orth v = 0 → ‖V.flow.E ℓ v‖ ≤ w * ‖v‖) (hℓ : 0 < ℓ) (hw0 : 0 < w)
    (hw1 : w < 1) (t : ℝ≥0) (y : V.H) (hP : Pr y) :
    ‖V.flow.E t y - V.flow.orth y‖ ≤ 2 * (w⁻¹ * Real.exp (-(-Real.log w / ℓ) * t)) * ‖y‖ := by
  have hv : V.flow.orth (y - V.flow.orth y) = 0 := by rw [map_sub, orth_orth, sub_self]
  have he : V.flow.E t y - V.flow.orth y = V.flow.E t (y - V.flow.orth y) := by rw [map_sub, E_orth]
  have hn : ‖y - V.flow.orth y‖ ≤ 2 * ‖y‖ := by
    have h1 : ‖V.flow.orth y‖ ≤ ‖y‖ := V.flow.ground.norm_starProjection_apply_le y
    calc ‖y - V.flow.orth y‖ ≤ ‖y‖ + ‖V.flow.orth y‖ := norm_sub_le _ _
      _ ≤ 2 * ‖y‖ := by linarith
  have hpos : 0 ≤ w⁻¹ * Real.exp (-(-Real.log w / ℓ) * t) := by positivity
  rw [he]
  calc ‖V.flow.E t (y - V.flow.orth y)‖
      ≤ w⁻¹ * Real.exp (-(-Real.log w / ℓ) * t) * ‖y - V.flow.orth y‖ :=
        norm_E_on_le_exp hPE hc hℓ hw0 hw1 t _ (hPoff y hP) hv
    _ ≤ w⁻¹ * Real.exp (-(-Real.log w / ℓ) * t) * (2 * ‖y‖) := mul_le_mul_of_nonneg_left hn hpos
    _ = 2 * (w⁻¹ * Real.exp (-(-Real.log w / ℓ) * t)) * ‖y‖ := by ring

end sector

/-! ## The slab operators are covariant under the cube -/

section covariant

variable {G : YM.Gauge} {C : YM.Family G} {T : YM.Table C.book} (V : YM.OS.Chamber T YM.timeAxis)
  (H : T.RealSpin) (P : Spread V)

/-- **A slab operator moved by a spatial signed permutation.** -/
lemma place_rep {s : Signed} (hs : Spatial s) {d : ℝ≥0} {w : C.book.Word} (h : Slab timeAxis d w) :
    (P.place d (act s w)).comp (rep V H s hs) = (rep V H s hs).comp (P.place d w) := by
  apply V.GNS.by_bud
  intro q
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, rep_plant, P.reads (slab_act hs h),
    P.reads h, rep_plant]
  congr 1
  apply Subtype.ext
  show act s w ++ raised timeAxis d (act s q.val) = act s (w ++ raised timeAxis d q.val)
  rw [YangMills.ThreeMirrors.act_append', raised, raised, act_carry, ortho_move_smul, ParitySwap.move_basis hs]

/-- The 48 images of a vector, summed, are cube-invariant. -/
lemma cubeFixed_sum (v : V.H) : CubeFixed V H (∑ g : Cube, rep V H g.val (cube_spatial g) v) := by
  intro h
  rw [map_sum]
  have hcomp : ∀ g : Cube, rep V H h.val (cube_spatial h) (rep V H g.val (cube_spatial g) v)
      = rep V H (cubeMul h g).val (cube_spatial (cubeMul h g)) v := fun g => by
    rw [← ContinuousLinearMap.comp_apply, rep_comp]
    rfl
  simp only [hcomp]
  have hinj : Function.Injective (cubeMul h) := fun a b hab =>
    Subtype.ext (mul_left_cancel (congrArg Subtype.val hab))
  exact Fintype.sum_bijective (cubeMul h) ((Finite.injective_iff_bijective).mp hinj) _ _ fun _ => rfl

end covariant

/-! ## The selected phase from the mixed cube-invariant sector -/

section main

variable {g : GaugeGroup} {C : Family g.core} {p : Extraction.Order} {S : Table C.book} (F : Final C p S)

/-- A selected pair of future words in a common slab, as the character of their sandwich. -/
lemma selected_pair {c : ℝ≥0} {u v : Future C.book timeAxis} (hu : Slab timeAxis c u.val)
    (hv : Slab timeAxis c v.val) {t : ℝ≥0} (ht : 0 < t) :
    inner ℂ (F.α.leaps.GNS.plant u) (F.α.leaps.flow.E t (F.α.leaps.GNS.plant v))
      = F.α.space.character F.α.atPoint (F.α.unselected.slot _ _
          (connects (mirrorsSlab hu) (connects (vacuum_width (L := C.book) (a := timeAxis) ht) hv))) := by
  have hSw := connects (mirrorsSlab hu) (connects (vacuum_width (L := C.book) (a := timeAxis) ht) hv)
  have hd : distinct (reflect u.val timeAxis ++ (YM.OS.travel v t).val) :=
    twoSides u.property (YM.OS.travel v t).property
  have hE : carry (reflect u.val timeAxis ++ (YM.OS.travel v t).val) (((c : ℝ≥0) : ℝ) • basis timeAxis)
      = linked timeAxis c (opposite timeAxis c u.val) (linked timeAxis t [] v.val) := by
    simp [linked, opposite, raised, YM.OS.travel, carry]
  rw [← F.α.leaps.atBirth, F.α.leaps.GNS.measure]
  have h2 := F.phase.phase.chosen F.α.atPoint _ hd _ _ (hE ▸ hSw)
  rw [slot_congr F.α.unselected hE _ (hE ▸ hSw) hSw] at h2
  exact h2

/-- The difference of a sandwich and the product of its two atoms, on a ground vector. -/
lemma atom_sandwich_apply {c : ℝ≥0} {u v : C.book.Word} (hu : Slab timeAxis c u) (hv : Slab timeAxis c v)
    {t : ℝ≥0} (ht : 0 < t) (x : F.α.room.D) :
    (F.α.unselected.atom (linked timeAxis c (opposite timeAxis c u) (linked timeAxis t [] v)) (c + (t + c))
        - F.α.unselected.atom (opposite timeAxis c u) c * F.α.unselected.atom v c) x
      = F.α.room.D.orthogonalProjectionOnto (F.α.unselected.place c (opposite timeAxis c u)
          (F.α.room.flow.E t (F.α.unselected.place c v x) - F.α.room.flow.orth (F.α.unselected.place c v x))) := by
  simp only [YM.OS.Spread.atom, sub_apply, mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
    place_sandwich F.α.unselected (mirrorsSlab hu) hv ht, Submodule.subtypeL_apply, map_sub,
    Submodule.starProjection_apply]

end main

/-! ## A character on a sum of sandwiches -/

section character

variable (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-- A continuous character, on a double sum of differences of an element and a product, is bounded by the
operator norm of the sum. Stated for an abstract Hilbert space, as `character_bound` is. -/
theorem character_sum_bound (A : StarSubalgebra ℂ (X →L[ℂ] X)) (χ : A →⋆ₐ[ℂ] ℂ) (hχ : Continuous χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] (a : ι → ι → A) (b c : ι → A),
      ‖∑ i, ∑ j, (χ (a i j) - χ (b i) * χ (c j))‖
        ≤ K * ‖∑ i, ∑ j, ((a i j : X →L[ℂ] X) - (b i : X →L[ℂ] X) * (c j : X →L[ℂ] X))‖ := by
  obtain ⟨K, hK0, hK⟩ := character_bound X A χ hχ
  refine ⟨K, hK0, fun {ι} _ a b c => ?_⟩
  have h1 : ∑ i, ∑ j, (χ (a i j) - χ (b i) * χ (c j)) = χ (∑ i, ∑ j, (a i j - b i * c j)) := by
    simp only [map_sum, map_sub, map_mul]
  have h2 : ((∑ i, ∑ j, (a i j - b i * c j) : A) : X →L[ℂ] X)
      = ∑ i, ∑ j, ((a i j : X →L[ℂ] X) - (b i : X →L[ℂ] X) * (c j : X →L[ℂ] X)) := by
    simp only [AddSubmonoidClass.coe_finsetSum]
    rfl
  rw [h1, ← h2]
  exact hK _

end character

/-! ## The selected correlation of a sum of words -/

section family

variable {g : GaugeGroup} {C : Family g.core} {p : Extraction.Order} {S : Table C.book} (F : Final C p S)

/-- **The selected correlation of a finite sum of words converges, at the rate the mixed theory gives the sum of
their slab operators on the ground space.** -/
theorem family_decay {ι : Type} [Fintype ι] {c : ℝ≥0} (u : ι → Future C.book timeAxis)
    (hu : ∀ i, Slab timeAxis c (u i).val) (ε : ℝ≥0 → ℝ) (hε0 : ∀ t, 0 ≤ ε t)
    (hε : ∀ t : ℝ≥0, 0 < t → ∀ x : F.α.room.D,
      ‖F.α.room.flow.E t (∑ j, F.α.unselected.place c (u j).val x)
        - F.α.room.flow.orth (∑ j, F.α.unselected.place c (u j).val x)‖ ≤ ε t * ‖x‖) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ c0 : ℂ, ∀ t : ℝ≥0, 0 < t →
      ‖inner ℂ (∑ i, F.α.leaps.GNS.plant (u i)) (F.α.leaps.flow.E t (∑ i, F.α.leaps.GNS.plant (u i))) - c0‖
        ≤ K * ε t := by
  obtain ⟨Cξ, hCξ0, hCξ⟩ := character_sum_bound ↥F.α.room.D F.α.unselected.algebra
    (F.α.space.character F.α.atPoint) (F.phase.phase.decomposition.values F.α.atPoint)
  refine ⟨Cξ * ∑ i, ‖F.α.unselected.place c (opposite timeAxis c (u i).val)‖, by positivity,
    ∑ i, ∑ j, F.α.space.character F.α.atPoint (F.α.unselected.slot _ c (mirrorsSlab (hu i)))
      * F.α.space.character F.α.atPoint (F.α.unselected.slot _ c (hu j)), fun t ht => ?_⟩
  have hval : inner ℂ (∑ i, F.α.leaps.GNS.plant (u i)) (F.α.leaps.flow.E t (∑ i, F.α.leaps.GNS.plant (u i)))
      - ∑ i, ∑ j, F.α.space.character F.α.atPoint (F.α.unselected.slot _ c (mirrorsSlab (hu i)))
        * F.α.space.character F.α.atPoint (F.α.unselected.slot _ c (hu j))
      = ∑ i, ∑ j, (F.α.space.character F.α.atPoint (F.α.unselected.slot _ _
          (connects (mirrorsSlab (hu i)) (connects (vacuum_width (L := C.book) (a := timeAxis) ht) (hu j))))
        - F.α.space.character F.α.atPoint (F.α.unselected.slot _ c (mirrorsSlab (hu i)))
          * F.α.space.character F.α.atPoint (F.α.unselected.slot _ c (hu j))) := by
    have hpair : ∀ i j, inner ℂ (F.α.leaps.GNS.plant (u i)) (F.α.leaps.flow.E t (F.α.leaps.GNS.plant (u j)))
        = F.α.space.character F.α.atPoint (F.α.unselected.slot _ _
          (connects (mirrorsSlab (hu i)) (connects (vacuum_width (L := C.book) (a := timeAxis) ht) (hu j)))) :=
      fun i j => selected_pair F (hu i) (hu j) ht
    have hsum : inner ℂ (∑ i, F.α.leaps.GNS.plant (u i)) (F.α.leaps.flow.E t (∑ i, F.α.leaps.GNS.plant (u i)))
        = ∑ i, ∑ j, F.α.space.character F.α.atPoint (F.α.unselected.slot _ _
          (connects (mirrorsSlab (hu i)) (connects (vacuum_width (L := C.book) (a := timeAxis) ht) (hu j)))) := by
      rw [map_sum, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      exact Finset.sum_congr rfl fun j _ => hpair i j
    rw [hsum]
    simp only [Finset.sum_sub_distrib]
  have hε0' := hε0 t
  have hnorm : ‖∑ i, ∑ j, (F.α.unselected.atom (linked timeAxis c (opposite timeAxis c (u i).val)
          (linked timeAxis t [] (u j).val)) (c + (t + c))
        - F.α.unselected.atom (opposite timeAxis c (u i).val) c * F.α.unselected.atom (u j).val c)‖
      ≤ (∑ i, ‖F.α.unselected.place c (opposite timeAxis c (u i).val)‖) * ε t := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    have hXx : (∑ i, ∑ j, (F.α.unselected.atom (linked timeAxis c (opposite timeAxis c (u i).val)
          (linked timeAxis t [] (u j).val)) (c + (t + c))
        - F.α.unselected.atom (opposite timeAxis c (u i).val) c * F.α.unselected.atom (u j).val c)) x
        = ∑ i, F.α.room.D.orthogonalProjectionOnto (F.α.unselected.place c (opposite timeAxis c (u i).val)
            (F.α.room.flow.E t (∑ j, F.α.unselected.place c (u j).val x)
              - F.α.room.flow.orth (∑ j, F.α.unselected.place c (u j).val x))) := by
      simp only [sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [atom_sandwich_apply F (hu i) (hu _) ht, map_sum, map_sub, Finset.sum_sub_distrib]
    rw [hXx]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    calc ‖F.α.room.D.orthogonalProjectionOnto (F.α.unselected.place c (opposite timeAxis c (u i).val)
            (F.α.room.flow.E t (∑ j, F.α.unselected.place c (u j).val x)
              - F.α.room.flow.orth (∑ j, F.α.unselected.place c (u j).val x)))‖
        ≤ ‖F.α.unselected.place c (opposite timeAxis c (u i).val)
            (F.α.room.flow.E t (∑ j, F.α.unselected.place c (u j).val x)
              - F.α.room.flow.orth (∑ j, F.α.unselected.place c (u j).val x))‖ :=
          (F.α.room.D.orthogonalProjectionOnto.le_opNorm _).trans
            (mul_le_of_le_one_left (norm_nonneg _) F.α.room.D.orthogonalProjectionOnto_norm_le)
      _ ≤ ‖F.α.unselected.place c (opposite timeAxis c (u i).val)‖
            * ‖F.α.room.flow.E t (∑ j, F.α.unselected.place c (u j).val x)
              - F.α.room.flow.orth (∑ j, F.α.unselected.place c (u j).val x)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖F.α.unselected.place c (opposite timeAxis c (u i).val)‖ * (ε t * ‖x‖) :=
          mul_le_mul_of_nonneg_left (hε t ht x) (norm_nonneg _)
      _ = ‖F.α.unselected.place c (opposite timeAxis c (u i).val)‖ * ε t * ‖x‖ := by ring
  rw [hval]
  have hb := hCξ (fun i j => F.α.unselected.slot _ _
      (connects (mirrorsSlab (hu i)) (connects (vacuum_width (L := C.book) (a := timeAxis) ht) (hu j))))
    (fun i => F.α.unselected.slot _ c (mirrorsSlab (hu i))) (fun j => F.α.unselected.slot _ c (hu j))
  calc _ ≤ Cξ * ‖∑ i, ∑ j, (F.α.unselected.atom (linked timeAxis c (opposite timeAxis c (u i).val)
          (linked timeAxis t [] (u j).val)) (c + (t + c))
        - F.α.unselected.atom (opposite timeAxis c (u i).val) c * F.α.unselected.atom (u j).val c)‖ := hb
    _ ≤ Cξ * ((∑ i, ‖F.α.unselected.place c (opposite timeAxis c (u i).val)‖) * ε t) :=
        mul_le_mul_of_nonneg_left hnorm hCξ0
    _ = Cξ * (∑ i, ‖F.α.unselected.place c (opposite timeAxis c (u i).val)‖) * ε t := by ring

end family


/-! ## The cube-invariant sector: from the mixed theory to the selected phase -/

section cube

variable {g : GaugeGroup} {C : Family g.core} {p : Extraction.Order} {S : Table C.book} (F : Final C p S)

lemma room_fixed_off {y : F.α.room.H} (hy : CubeFixed F.α.room F.room.kernel.spin y) :
    CubeFixed F.α.room F.room.kernel.spin (y - F.α.room.flow.orth y) := fun h => by
  rw [map_sub, hy h, ground_fixed F (cube_spatial h) (F.α.room.flow.ground.starProjection_apply_mem y)]

/-- On a ground vector the 48 moved slab operators are the 48 images of one: the vacua are cube-fixed. -/
lemma sum_place_ground {d : ℝ≥0} {w : C.book.Word} (h : Slab timeAxis d w) (x : F.α.room.D) :
    ∑ k : Cube, F.α.unselected.place d (act k.val w) (x : F.α.room.H)
      = ∑ k : Cube, rep F.α.room F.room.kernel.spin k.val (cube_spatial k) (F.α.unselected.place d w x) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  have hx : rep F.α.room F.room.kernel.spin k.val (cube_spatial k) (x : F.α.room.H) = x :=
    ground_fixed F (cube_spatial k) x.2
  conv_lhs => rw [← hx]
  rw [← ContinuousLinearMap.comp_apply, place_rep F.α.room F.room.kernel.spin F.α.unselected (cube_spatial k) h,
    ContinuousLinearMap.comp_apply]

/-- **The 48 images of a word decay in the selected phase**, at the rate of the gap of the mixed cube-invariant
sector. -/
theorem selected_fixed_decay {ℓ : ℝ≥0} {w : ℝ}
    (hc : ∀ v : F.α.room.H, CubeFixed F.α.room F.room.kernel.spin v → F.α.room.flow.orth v = 0 →
      ‖F.α.room.flow.E ℓ v‖ ≤ w * ‖v‖)
    (hℓ : 0 < ℓ) (hw0 : 0 < w) (hw1 : w < 1) (W : Future C.book timeAxis) :
    (∑ k : Cube, F.α.leaps.GNS.plant (move k.val (cube_spatial k) W))
      ∈ groundDecaying F.α.leaps (-Real.log w / ℓ) := by
  have hΔ : 0 < -Real.log w / ℓ := div_pos (neg_pos.mpr (Real.log_neg hw0 hw1)) (by exact_mod_cast hℓ)
  obtain ⟨c, hcW⟩ := exists_slab W
  set u : Cube → Future C.book timeAxis := fun k => move k.val (cube_spatial k) W with hu_def
  have hu : ∀ k, Slab timeAxis c (u k).val := fun k => slab_act (cube_spatial k) hcW
  set Pn := ‖F.α.unselected.place c W.val‖ with hPn
  set ε : ℝ≥0 → ℝ := fun t => 2 * (w⁻¹ * Real.exp (-(-Real.log w / ℓ) * t)) * (48 * Pn) with hε_def
  have hε0 : ∀ t, 0 ≤ ε t := fun t => by positivity
  have hε : ∀ t : ℝ≥0, 0 < t → ∀ x : F.α.room.D,
      ‖F.α.room.flow.E t (∑ j, F.α.unselected.place c (u j).val x)
        - F.α.room.flow.orth (∑ j, F.α.unselected.place c (u j).val x)‖ ≤ ε t * ‖x‖ := by
    intro t _ x
    have hsum : ∑ j, F.α.unselected.place c (u j).val x
        = ∑ k : Cube, rep F.α.room F.room.kernel.spin k.val (cube_spatial k) (F.α.unselected.place c W.val x) :=
      sum_place_ground F hcW x
    rw [hsum]
    have hfix := cubeFixed_sum F.α.room F.room.kernel.spin (F.α.unselected.place c W.val x)
    have h1 := norm_E_sub_orth_le_on (Pr := CubeFixed F.α.room F.room.kernel.spin)
      (fun t y hy => cubeFixed_E F.α.room F.room.kernel.spin t hy) (fun y hy => room_fixed_off F hy) hc hℓ hw0 hw1
      t _ hfix
    have h2 : ‖∑ k : Cube, rep F.α.room F.room.kernel.spin k.val (cube_spatial k)
        (F.α.unselected.place c W.val x)‖ ≤ 48 * (Pn * ‖x‖) := by
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_rep]
      rw [Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul]
      push_cast
      exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by norm_num)
    calc _ ≤ 2 * (w⁻¹ * Real.exp (-(-Real.log w / ℓ) * t)) * ‖∑ k : Cube, rep F.α.room F.room.kernel.spin k.val
          (cube_spatial k) (F.α.unselected.place c W.val x)‖ := h1
      _ ≤ 2 * (w⁻¹ * Real.exp (-(-Real.log w / ℓ) * t)) * (48 * (Pn * ‖x‖)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ε t * ‖x‖ := by rw [hε_def]; ring
  obtain ⟨K, hK0, c0, hK⟩ := family_decay F u hu ε hε0 hε
  have hz : (∑ k : Cube, F.α.leaps.GNS.plant (move k.val (cube_spatial k) W)) = ∑ k, F.α.leaps.GNS.plant (u k) :=
    rfl
  rw [hz]
  refine mem_groundDecaying_of_inner hΔ (K := K * (2 * w⁻¹ * (48 * Pn))) (t₀ := 1) (c := c0) fun t ht1 => ?_
  have htpos : (0 : ℝ≥0) < t := by
    rw [← NNReal.coe_pos]
    exact lt_of_lt_of_le one_pos ht1
  calc _ ≤ K * ε t := hK t htpos
    _ = K * (2 * w⁻¹ * (48 * Pn)) * Real.exp (-(-Real.log w / ℓ) * t) := by rw [hε_def]; ring

/-- **The gap of the mixed cube-invariant sector contracts the selected cube-invariant sector off its ground
space**: the 48 images of every word decay, and their sums are dense among the cube-invariant vectors. -/
theorem selected_fixed_contract {ℓ : ℝ≥0} {w : ℝ}
    (hc : ∀ v : F.α.room.H, CubeFixed F.α.room F.room.kernel.spin v → F.α.room.flow.orth v = 0 →
      ‖F.α.room.flow.E ℓ v‖ ≤ w * ‖v‖)
    (hℓ : 0 < ℓ) (hw0 : 0 < w) (hw1 : w < 1) (v : F.α.leaps.H)
    (hv : CubeFixed F.α.leaps (F.phase.phase.states F.α.atPoint).spin v) (hv0 : F.α.leaps.flow.orth v = 0) :
    ‖F.α.leaps.flow.E ℓ v‖ ≤ w * ‖v‖ := by
  set HT := (F.phase.phase.states F.α.atPoint).spin with hHT
  set Pc : F.α.leaps.H →L[ℂ] F.α.leaps.H := (48⁻¹ : ℂ) • ∑ k : Cube, rep F.α.leaps HT k.val (cube_spatial k)
    with hPc
  set Δ := -Real.log w / ℓ with hΔ
  have hspan : Submodule.span ℂ (Set.range F.α.leaps.GNS.plant)
      ≤ (groundDecaying F.α.leaps Δ).comap Pc.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨W, rfl⟩
    show Pc (F.α.leaps.GNS.plant W) ∈ groundDecaying F.α.leaps Δ
    have e : Pc (F.α.leaps.GNS.plant W)
        = (48⁻¹ : ℂ) • ∑ k : Cube, F.α.leaps.GNS.plant (move k.val (cube_spatial k) W) := by
      rw [hPc, smul_apply, sum_apply]
      simp only [rep_plant]
    rw [e]
    exact Submodule.smul_mem _ _ (selected_fixed_decay F hc hℓ hw0 hw1 W)
  have hclosed : IsClosed {z : F.α.leaps.H | ‖F.α.leaps.flow.E ℓ (offGround F.α.leaps (Pc z))‖
      ≤ Real.exp (-Δ * (ℓ : ℝ)) * ‖offGround F.α.leaps (Pc z)‖} :=
    isClosed_le (((F.α.leaps.flow.E ℓ).continuous.comp continuous_offGround).comp Pc.continuous).norm
      (continuous_const.mul (continuous_offGround.comp Pc.continuous).norm)
  have hmem := closure_minimal (fun z hz => by
    obtain ⟨K, t₀, hK⟩ := hspan hz
    exact norm_E_le_of_eventually hK ℓ) hclosed (F.α.leaps.GNS.dense v)
  have hPv : Pc v = v := by
    rw [hPc, smul_apply, sum_apply, Finset.sum_congr rfl fun k _ => hv k, Finset.sum_const, Finset.card_univ, card_cube, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    norm_num
  have hmem' : ‖F.α.leaps.flow.E ℓ (offGround F.α.leaps (Pc v))‖
      ≤ Real.exp (-Δ * (ℓ : ℝ)) * ‖offGround F.α.leaps (Pc v)‖ := hmem
  rw [hPv, offGround_of_orth hv0] at hmem'
  have he : -Δ * (ℓ : ℝ) = Real.log w := by
    have hℓ' : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne'
    rw [hΔ]
    field_simp
  rwa [he, Real.exp_log hw0] at hmem'

/-- **The gap of the selected cube-invariant sector from the mixed one.** -/
theorem cubeGap_of_room {ℓ : ℝ≥0} {w : ℝ}
    (hc : ∀ v : F.α.room.H, CubeFixed F.α.room F.room.kernel.spin v → F.α.room.flow.orth v = 0 →
      ‖F.α.room.flow.E ℓ v‖ ≤ w * ‖v‖)
    (hℓ : 0 < ℓ) (hw0 : 0 < w) (hw1 : w < 1) :
    CubeGap F.α.leaps (F.phase.phase.states F.α.atPoint).spin ℓ w := fun y hy hy0 =>
  selected_fixed_contract F hc hℓ hw0 hw1 y hy
    (orth_eq_zero_of_uniqueHeat (F.phase.phase.states F.α.atPoint).laws F.phase.phase.heat hy0)

/-- **The gap inequality on the mixed cube-invariant sector gives the gap of the selected one**, at `√κ`. -/
theorem cubeGap_of_gapAboveOn {ℓ : ℝ≥0} {κ : ℝ} (hℓ : 0 < ℓ) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (h : GapAboveOn F.α.room (CubeFixed F.α.room F.room.kernel.spin) ℓ κ) :
    CubeGap F.α.leaps (F.phase.phase.states F.α.atPoint).spin ℓ (Real.sqrt κ) := by
  have hc : ∀ v : F.α.room.H, CubeFixed F.α.room F.room.kernel.spin v → F.α.room.flow.orth v = 0 →
      ‖F.α.room.flow.E ℓ v‖ ≤ Real.sqrt κ * ‖v‖ := by
    intro v hv hv0
    have h2 := contracts_of_gapAboveOn (fun t y hy => cubeFixed_E F.α.room F.room.kernel.spin t hy) hℓ h v hv hv0
    rw [← Real.sqrt_sq (norm_nonneg (F.α.room.flow.E ℓ v)), ← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul hκ0.le]
    exact Real.sqrt_le_sqrt h2
  have hs0 : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ0
  have hs1 : Real.sqrt κ < 1 := by
    calc Real.sqrt κ < Real.sqrt 1 := Real.sqrt_lt_sqrt hκ0.le hκ1
      _ = 1 := Real.sqrt_one
  exact cubeGap_of_room F hc hℓ hs0 hs1

end cube

/-! ## The door -/

/-- **The gap of the cube-invariant sector of the mixed theory (open).** For every family with the data of the
construction, the gap inequality at some step `ℓ > 0` with `κ < 1` on the vectors of the mixed theory fixed by the
48 spatial signed permutations. Nothing is asked of the other sectors. -/
def MixedCubeGap : Prop :=
  ∀ (g : GaugeGroup), g.IsSimple → ∀ (C : YM.Family g.core) (o : YM.Extraction.Order) (S : YM.Table C.book)
    (F : YM.Spec.Final C o S), ∃ (ℓ : ℝ≥0) (κ : ℝ), 0 < ℓ ∧ 0 < κ ∧ κ < 1 ∧
      GapAboveOn F.α.room (CubeFixed F.α.room F.room.kernel.spin) ℓ κ

/-- **The mixed cube-invariant gap gives the selected one.** -/
theorem selectedCubeGap_of_mixedCubeGap (h : MixedCubeGap) : SelectedCubeGap := by
  intro g hg C o S F
  obtain ⟨ℓ, κ, hℓ, hκ0, hκ1, hc⟩ := h g hg C o S F
  have hs0 : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ0
  have hs1 : Real.sqrt κ < 1 := by
    calc Real.sqrt κ < Real.sqrt 1 := Real.sqrt_lt_sqrt hκ0.le hκ1
      _ = 1 := Real.sqrt_one
  exact ⟨ℓ, Real.sqrt κ, hℓ, hs0, hs1, cubeGap_of_gapAboveOn F hℓ hκ0 hκ1 hc⟩

/-- **The door**: the gap of the cube-invariant sector of the mixed theory gives the terminal. -/
theorem jointExistenceWithGap_of_mixedCubeGap (h : MixedCubeGap) : JointExistenceWithGap :=
  jointExistenceWithGap_of_selectedCubeGap (selectedCubeGap_of_mixedCubeGap h)

/-- **The mixed cube-invariant gap is weaker than the gap statement** (`OneScaleGap`, all vectors). -/
theorem mixedCubeGap_of_oneScaleGap (h : OneScaleGap) : MixedCubeGap := by
  intro g hg C o S F
  obtain ⟨ℓ, κ, hℓ, hκ0, hκ1, hlat⟩ := h g hg C o S F
  have hga : GapAbove F.α.room ℓ κ := (latticeGapAbove_iff_gapAbove F).mp hlat
  have hon : GapAboveOn F.α.room (CubeFixed F.α.room F.room.kernel.spin) ℓ κ := fun u _ => hga u
  refine ⟨ℓ, max κ (1 / 2), hℓ, lt_max_of_lt_right (by norm_num), max_lt hκ1 (by norm_num),
    gapAboveOn_mono (le_max_left _ _) hon⟩

end YangMills.CubeSector
