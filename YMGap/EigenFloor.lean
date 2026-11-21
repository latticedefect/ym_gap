import YMGap.FirstFlip
import YMGap.FiniteVolumeGap

/-!
# The first eigenvector is flat link by link, in every volume (2026-11-21)

## Where this comes from

Tom, 2026-11-21, after the spatial expansion was summed (`SpatialSum`): "eginevalues". The bounds with the plaquettes
on that do not depend on the volume (`FirstFlip.abs_weight2_word_le_uniform`, `SpatialSum.partial_clustering`) are for
the step divided by its mass at the earlier slice. Their step is the symmetric kernel `heat = D · kin · D` on `L²`, and
its eigenvalues are those of the step in the frame of the first eigenvector `Ω` (`SpectralTriple`, `TripleRatio`,
`TripleJoin`: the gap is a Poincaré inequality in that frame, with a door to the ratio). `FirstFlip` says what is
missing between the two: "The comparison of the two is the first eigenvector, which is not controlled." The record has
the eigenvector's existence, positivity and continuity (`PositiveEigenfunction`, `FiniteVolumeGap`) and nothing on how
it varies.

## What is here

When one link of a slice moves, the kernel moves by a bounded factor, whatever the volume: the temporal plaquette on
that link has weight in `[e^{−2β}, 1]`, and at most `3 · (pairs of directions)` spatial plaquettes pass through it,
each with price in `[0, 2]`.

* `connect_update_of_ne`; **`exp_transition_update_ge`**, **`kinR_update_ge`**: the kinetic weight and the kinetic
  kernel lose at most the factor `e^{−2β}` when one link of the later slice moves.
* **`evenPart_update_ge`**: the half weight of the potential loses at most `e^{−β · 3 · pairs}`
  (`FirstFlip.potential_osc`, `faces_through_card_le`).
* `linkFloor a β = e^{−2β − β · 3 · pairs}`; **`heatR_update_ge`**, **`heatR_update_left_ge`**: the kernel loses at most
  the factor `linkFloor` when one link moves, in either argument (`EigenRatio.heatR_symm`).
* **`eigenfunction_link_floor`**: a nonnegative continuous eigenfunction with a positive eigenvalue satisfies
  `linkFloor · Ω(X) ≤ Ω(X′)` whenever `X′` differs from `X` in one link. (The eigenfunction is the kernel integrated
  against itself, and the kernel has the floor in its first argument.)
* **`exists_flat_eigenfunction`**: for `β ≥ 0`, in every volume, their transfer operator has a positive continuous
  eigenfunction with a positive eigenvalue and that floor.

## What it gives

The first eigenvector is flat up to the factor `linkFloor` per link, with a constant that depends on `β` and the
dimension and not on the volume. So the step in the vacuum's frame, `λ⁻¹ Ω(X)⁻¹ heat(X, Y) Ω(Y)`, is the one-step law
of `FirstFlip` tilted once more by a function whose logarithm moves by at most `−log linkFloor` when a link moves:
the eigenvector is controlled link by link.

## What it is not

* **Not a gap.** A floor for each link, however uniform, does not give a rate that survives the volume unless the
  floor is near one (`FirstFlip`, "What is not here": the links that are not refreshed fail to percolate only then).
* **Not small.** `linkFloor = e^{−(2 + 3·pairs)β}`: in four dimensions `e^{−11β}`; at the family's coupling it is of
  the order `e^{−10⁷}`.
* **Not written:** the first flip of a word for the step in the vacuum's frame (the bound of
  `FirstFlip.abs_weight2_word_le_uniform` with `Ω` in the weight and the temporal gauge field integrated), which this
  floor gives with the constant `1 − e^{−2β − 3·pairs·β} · linkFloor`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.EigenFloor

open MeasureTheory YM YM.Lattice YM.Slice Function
open YangMills.LatticeLetter YangMills.PlaquetteLetter YangMills.LetterFlip
open YangMills.SliceTensor YangMills.SliceGaussLaw YangMills.KineticSlice YangMills.FirstEigenvalue
open YangMills.EigenRatio YangMills.FiniteVolumeGap YangMills.SpatialFirstOrder YangMills.FirstFlip
open YangMills.WordHolonomy
open scoped BigOperators

variable (G : Gauge) {n : Side} (a : Axis)

/-- The temporal plaquette on a link reads the later slice only at that link. -/
lemma connect_update_of_ne (X Y : Leaf G a n) (u : Thread G a n) {v p : Tile a n} (hp : p ≠ v) (y : G.El) :
    connect a X (update Y v y) u p = connect a X Y u p := by
  unfold connect
  rw [update_of_ne hp]

/-- **The kinetic weight loses at most `e^{−2β}` when one link of the later slice moves.** -/
lemma exp_transition_update_ge {β : ℝ} (hβ : 0 ≤ β) (X Y : Leaf G a n) (u : Thread G a n) (v : Tile a n)
    (y : G.El) :
    Real.exp (-(2 * β)) * Real.exp (-β * transition a X Y u)
      ≤ Real.exp (-β * transition a X (update Y v y) u) := by
  rw [exp_transition, exp_transition]
  have e1 : ∏ p, linkWeight G β (connect a X Y u p)
      = linkWeight G β (connect a X Y u v)
        * ∏ p ∈ Finset.univ.erase v, linkWeight G β (connect a X Y u p) :=
    (Finset.mul_prod_erase Finset.univ (fun p => linkWeight G β (connect a X Y u p)) (Finset.mem_univ v)).symm
  have hrest : ∏ p ∈ Finset.univ.erase v, linkWeight G β (connect a X (update Y v y) u p)
      = ∏ p ∈ Finset.univ.erase v, linkWeight G β (connect a X Y u p) :=
    Finset.prod_congr rfl fun p hp => by
      rw [connect_update_of_ne G a X Y u (Finset.ne_of_mem_erase hp) y]
  have e2 : ∏ p, linkWeight G β (connect a X (update Y v y) u p)
      = linkWeight G β (connect a X (update Y v y) u v)
        * ∏ p ∈ Finset.univ.erase v, linkWeight G β (connect a X Y u p) := by
    rw [← hrest]
    exact (Finset.mul_prod_erase Finset.univ (fun p => linkWeight G β (connect a X (update Y v y) u p))
      (Finset.mem_univ v)).symm
  rw [e1, e2]
  have hR : 0 ≤ ∏ p ∈ Finset.univ.erase v, linkWeight G β (connect a X Y u p) :=
    Finset.prod_nonneg fun p _ => (linkWeight_pos G β _).le
  have h1 := linkWeight_le_one G hβ (connect a X Y u v)
  have h2 := exp_le_linkWeight G hβ (connect a X (update Y v y) u v)
  have hc : 0 ≤ Real.exp (-(2 * β)) := (Real.exp_pos _).le
  calc Real.exp (-(2 * β)) * (linkWeight G β (connect a X Y u v)
        * ∏ p ∈ Finset.univ.erase v, linkWeight G β (connect a X Y u p))
      ≤ Real.exp (-(2 * β)) * (1 * ∏ p ∈ Finset.univ.erase v, linkWeight G β (connect a X Y u p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hR) hc
    _ = Real.exp (-(2 * β)) * ∏ p ∈ Finset.univ.erase v, linkWeight G β (connect a X Y u p) := by
        rw [one_mul]
    _ ≤ linkWeight G β (connect a X (update Y v y) u v)
        * ∏ p ∈ Finset.univ.erase v, linkWeight G β (connect a X Y u p) :=
        mul_le_mul_of_nonneg_right h2 hR

lemma continuous_transition_thread (X Y : Leaf G a n) : Continuous fun u : Thread G a n => transition a X Y u := by
  unfold transition connect
  fun_prop

/-- **The kinetic kernel loses at most `e^{−2β}` when one link of the later slice moves.** -/
lemma kinR_update_ge {β : ℝ} (hβ : 0 ≤ β) (X Y : Leaf G a n) (v : Tile a n) (y : G.El) :
    Real.exp (-(2 * β)) * kinR G a β X Y ≤ kinR G a β X (update Y v y) := by
  unfold kinR
  rw [← integral_const_mul]
  refine integral_mono (integrable_compact _ ?_) (integrable_compact _ ?_)
    fun u => exp_transition_update_ge G a hβ X Y u v y
  · exact continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_transition_thread G a X Y)))
  · exact Real.continuous_exp.comp (continuous_const.mul (continuous_transition_thread G a X _))

/-- **The half weight of the potential loses at most `e^{−β · 3 · pairs}` when one link moves.** -/
lemma evenPart_update_ge {β : ℝ} (hβ : 0 ≤ β) (Y : Leaf G a n) (v : Tile a n) (y : G.El) :
    Real.exp (-(β * (3 * (Fintype.card (Pair a) : ℝ)))) * evenPart a β Y ≤ evenPart a β (update Y v y) := by
  have hV : potential a (update Y v y) ≤ potential a Y + 2 * (3 * (Fintype.card (Pair a) : ℝ)) := by
    rw [potential_eq G a, potential_eq G a]
    have h := potential_osc G (fun f : SmallFace a n => faceWord a f) v Y y (Y v)
    rw [update_eq_self] at h
    have hN : ((Finset.univ.filter fun f : SmallFace a n => v ∈ (faceWord a f).map Prod.fst).card : ℝ)
        ≤ 3 * (Fintype.card (Pair a) : ℝ) := by exact_mod_cast faces_through_card_le a v
    linarith
  unfold evenPart
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  nlinarith [mul_le_mul_of_nonneg_left hV hβ]

/-- **The floor of one link**: `e^{−2β − β · 3 · (pairs of directions)}`. -/
def linkFloor (β : ℝ) : ℝ := Real.exp (-(2 * β)) * Real.exp (-(β * (3 * (Fintype.card (Pair a) : ℝ))))

lemma linkFloor_pos (β : ℝ) : 0 < linkFloor a β := mul_pos (Real.exp_pos _) (Real.exp_pos _)

/-- **The kernel loses at most the factor `linkFloor` when one link of the later slice moves.** -/
lemma heatR_update_ge {β : ℝ} (hβ : 0 ≤ β) (X Y : Leaf G a n) (v : Tile a n) (y : G.El) :
    linkFloor a β * heatR G a β X Y ≤ heatR G a β X (update Y v y) := by
  unfold heatR linkFloor
  have hE : 0 ≤ evenPart a β X := (evenPart_pos G a β X).le
  have hK := kinR_update_ge G a hβ X Y v y
  have hD := evenPart_update_ge G a hβ Y v y
  have hK0 : 0 ≤ kinR G a β X Y := kinR_nonneg G a β X Y
  have hD0 : 0 ≤ evenPart a β Y := (evenPart_pos G a β Y).le
  have hc1 : 0 ≤ Real.exp (-(2 * β)) := (Real.exp_pos _).le
  have hc2 : 0 ≤ Real.exp (-(β * (3 * (Fintype.card (Pair a) : ℝ)))) := (Real.exp_pos _).le
  have hprod : (Real.exp (-(2 * β)) * kinR G a β X Y)
        * (Real.exp (-(β * (3 * (Fintype.card (Pair a) : ℝ)))) * evenPart a β Y)
      ≤ kinR G a β X (update Y v y) * evenPart a β (update Y v y) :=
    mul_le_mul hK hD (mul_nonneg hc2 hD0) ((mul_nonneg hc1 hK0).trans hK)
  calc Real.exp (-(2 * β)) * Real.exp (-(β * (3 * (Fintype.card (Pair a) : ℝ))))
        * (evenPart a β X * kinR G a β X Y * evenPart a β Y)
      = evenPart a β X * ((Real.exp (-(2 * β)) * kinR G a β X Y)
          * (Real.exp (-(β * (3 * (Fintype.card (Pair a) : ℝ)))) * evenPart a β Y)) := by ring
    _ ≤ evenPart a β X * (kinR G a β X (update Y v y) * evenPart a β (update Y v y)) :=
        mul_le_mul_of_nonneg_left hprod hE
    _ = evenPart a β X * kinR G a β X (update Y v y) * evenPart a β (update Y v y) := by ring

/-- **The same in the first argument**, by the symmetry of the kernel. -/
lemma heatR_update_left_ge {β : ℝ} (hβ : 0 ≤ β) (X Y : Leaf G a n) (v : Tile a n) (x : G.El) :
    linkFloor a β * heatR G a β X Y ≤ heatR G a β (update X v x) Y := by
  rw [← heatR_symm G a β (update X v x) Y, ← heatR_symm G a β X Y]
  exact heatR_update_ge G a hβ Y X v x

/-- **The first eigenvector is flat link by link.** A nonnegative continuous eigenfunction of the kernel with a
positive eigenvalue loses at most the factor `linkFloor` when one link moves, in every volume. -/
theorem eigenfunction_link_floor {β : ℝ} (hβ : 0 ≤ β) {Ω : Leaf G a n → ℝ} {lam : ℝ} (hΩc : Continuous Ω)
    (hΩ0 : ∀ X, 0 ≤ Ω X) (hlam : 0 < lam)
    (heq : ∀ X, ∫ Y, heatR G a β X Y * Ω Y ∂(trans n G a) = lam * Ω X)
    (X : Leaf G a n) (v : Tile a n) (x : G.El) :
    linkFloor a β * Ω X ≤ Ω (update X v x) := by
  have hcont : ∀ Z : Leaf G a n, Continuous fun Y : Leaf G a n => heatR G a β Z Y * Ω Y := fun Z =>
    ((continuous_heatR G a β).comp (continuous_const.prodMk continuous_id)).mul hΩc
  have h1 : linkFloor a β * (lam * Ω X) ≤ lam * Ω (update X v x) := by
    rw [← heq X, ← heq (update X v x), ← integral_const_mul]
    refine integral_mono (integrable_compact _ (continuous_const.mul (hcont X)))
      (integrable_compact _ (hcont _)) fun Y => ?_
    show linkFloor a β * (heatR G a β X Y * Ω Y) ≤ heatR G a β (update X v x) Y * Ω Y
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (heatR_update_left_ge G a hβ X Y v x) (hΩ0 Y)
  have h2 : lam * (linkFloor a β * Ω X) ≤ lam * Ω (update X v x) := by
    rw [mul_left_comm]
    exact h1
  exact le_of_mul_le_mul_left h2 hlam

/-- **Their transfer operator has a positive eigenfunction that is flat link by link**, for `β ≥ 0`, in every
volume. -/
theorem exists_flat_eigenfunction {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (Ω : Leaf G a n → ℝ) (lam : ℝ), Continuous Ω ∧ (∀ X, 0 < Ω X) ∧ 0 < lam ∧
      (∀ X, transfer a β (fun Y => (Ω Y : ℂ)) X = ((lam * Ω X : ℝ) : ℂ)) ∧
      ∀ (X : Leaf G a n) (v : Tile a n) (x : G.El), linkFloor a β * Ω X ≤ Ω (update X v x) := by
  obtain ⟨Ω, lam, hc, hpos, hlam, heq⟩ := exists_positive_eigenfunction G a (n := n) hβ
  refine ⟨Ω, lam, hc, hpos, hlam, heq, fun X v x => ?_⟩
  refine eigenfunction_link_floor G a hβ hc (fun Z => (hpos Z).le) hlam (fun Z => ?_) X v x
  have h := heq Z
  rw [transfer_ofReal] at h
  exact Complex.ofReal_injective h

end YangMills.EigenFloor
