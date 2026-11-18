import YMGap.TorusLattice

/-!
# The four-period extension of their partition functions (plan T6), and the clock on their lattice (2026-11-18)

Third of three modules (Tom, 2026-11-18: "Yes, build it"; "Yes, here"). `TorusLeaf.lean` has the transfer kernel on a
cross-section with any three periods, positive and continuous, with the defect of its cyclic integrals nonnegative
and squaring. `TorusLattice.lean` has the lattice with four periods and the identity
`boxZ G x β = gZ G a (rest a x) β (x a)` along every axis `a`. This module puts them together.

## What is here

* `torusL G β x`: the logarithm of the partition function of the torus whose period in the direction `i` is `x i`
  (zero if a period is zero). The direction `0` is their time axis (`axisOf`).
* **`torusL_line`**: along any direction the function is the line of a cross-section,
  `torusL (update x i M) = gL G a (rest a …) β M`, by the cyclic identity along the axis of that direction. The
  cross-section does not change along the line.
* **`torus_positivity`**: `TraceDoublingFour.Positivity (torusL G β)` for `β ≥ 0`: in every direction, at every
  box, the defect of doubling the period is nonnegative and squares from `1/4` down. No symmetry under permutations
  of the periods is used: each direction has its own kernel.
* **`torus_agrees`**: on the boxes with a cubic cross-section, `torusL (box N m) = log (periodZ timeAxis β N)`:
  their partition functions, through `TorusLeaf.gZ_const`.
* **`torus_cubicExtension`**: `CubicRoute.CubicExtension G β (torusL G β)`. **The plan's T6 is done.**

## What it gives on their lattice, with no hypothesis but the start

`CubicRoute.lean` proved its statements for an extension taken as a hypothesis. They now hold for their partition
functions:

* **`cubicStart_iff`**: the cubic start of the extension at the side `n` is
  `16 log Z(n) − log Z(2n) ≤ 4⁻⁷` for their partition functions of the tori of sides `n` and `2n` at the same
  coupling (`WilsonCubicStart`).
* **`wilson_clock`**: from that inequality at one side `n₀`, the time defect at the torus's own period at the side
  `2ᵏ n₀` is at most `4⁻⁵ (1/16)^{2ᵏ}`, for every `k`.
* **`wilson_ratio`**: and every eigenvalue of the time transfer spectrum over the cube of side `2ᵏ n₀`, other than
  the top one, is at most `exp(−log 16 / n₀)` times it.

So at a fixed coupling: one inequality between two of their partition functions gives a gap of the transfer spectrum
in every volume `2ᵏ n₀`, of size `log 16 / n₀` per lattice step.

## What it does not give

The inequality itself: `WilsonCubicStart` is not proved at any coupling of their family, and on the exact `ℤ₂`
tori the cube of side two is above the threshold at every coupling tried (`scratch_small_torus/RESULTS.md`). The
door along the family: their schedule's sides are four times odd numbers, so a start cube of bounded physical size
reached by doublings does not exist along it (`CubicChess.quarter_le_of_dyadic`); the route along their own blocks
(`BlockRoute`, `BlockPeriod`) needs the box recursion for an odd factor in every direction, which
`TraceDoublingFour` does not have (doubling only). With this extension that recursion has its lattice: the tori
with periods `x` and `b · x` in any set of directions exist, and each direction has its kernel.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TorusExtension

open Function Set Filter MeasureTheory
open YM YM.Lattice YM.Wilson YM.Slice
open YangMills.SliceGaussLaw YangMills.TorusLeaf YangMills.TorusLattice
open YangMills.TraceDoublingFour YangMills.CubicClock YangMills.CubicRoute YangMills.TimeDefectRoute

variable (G : Gauge) (β : ℝ)

/-- The lattice axis that carries the direction `i` of the four periods: the direction `0` is their time axis. -/
def axisOf : Equiv.Perm Axis := Equiv.swap (0 : Axis) YM.timeAxis

lemma axisOf_zero : axisOf 0 = YM.timeAxis := Equiv.swap_apply_left _ _

/-- The periods of the torus, axis by axis, from four positive numbers. -/
def periodsOf (x : Fin 4 → ℕ) (h : ∀ i, 0 < x i) : Axis → Side := fun j => ⟨x (axisOf.symm j), h _⟩

/-- **The logarithm of the partition function of the torus whose period in the direction `i` is `x i`**; zero if
a period is zero. -/
def torusL (x : Fin 4 → ℕ) : ℝ :=
  if h : ∀ i, 0 < x i then Real.log (boxZ G (periodsOf x h) β) else 0

lemma torusL_of_not_pos {x : Fin 4 → ℕ} (h : ¬ ∀ i, 0 < x i) : torusL G β x = 0 := by
  unfold torusL
  rw [dif_neg h]

lemma not_pos_update {x : Fin 4 → ℕ} (h : ¬ ∀ j, 0 < x j) (i : Fin 4) :
    ¬ ∀ j, 0 < Function.update x i (2 * x i) j := by
  intro hall
  apply h
  intro j
  by_cases hj : j = i
  · subst hj
    have := hall j
    rw [Function.update_self] at this
    omega
  · have := hall j
    rwa [Function.update_of_ne hj] at this

/-- **Along any direction the function is the line of a cross-section.** For positive periods `x`, the direction
`i` and the lattice axis `a` that carries it: `torusL (update x i M) = gL G a (rest a x) β M` for every `M`. -/
theorem torusL_line {x : Fin 4 → ℕ} (hx : ∀ i, 0 < x i) (i : Fin 4) (a : Axis) (ha : axisOf i = a) (M : ℕ) :
    torusL G β (Function.update x i M) = gL G a (rest a (periodsOf x hx)) β M := by
  subst ha
  rcases Nat.eq_zero_or_pos M with h0 | hM
  · subst h0
    have hnot : ¬ ∀ j, 0 < Function.update x i 0 j := fun h => by simpa using h i
    unfold torusL gL
    rw [dif_neg hnot, if_pos rfl]
  · have hpos : ∀ j, 0 < Function.update x i M j := by
      intro j
      by_cases hj : j = i
      · subst hj
        simpa using hM
      · rw [Function.update_of_ne hj]
        exact hx j
    have hrest : rest (axisOf i) (periodsOf (Function.update x i M) hpos)
        = rest (axisOf i) (periodsOf x hx) := by
      funext j
      apply PNat.eq
      show Function.update x i M (axisOf.symm j.val) = x (axisOf.symm j.val)
      refine Function.update_of_ne ?_ _ _
      intro e
      have h' := congrArg axisOf e
      rw [Equiv.apply_symm_apply] at h'
      exact j.property h'
    have hper : ((periodsOf (Function.update x i M) hpos) (axisOf i)).val = M := by
      show Function.update x i M (axisOf.symm (axisOf i)) = M
      simp
    have hZ := boxZ_eq_gZ (G := G) (x := periodsOf (Function.update x i M) hpos) (axisOf i) β
    rw [hrest, hper] at hZ
    unfold torusL gL
    rw [dif_pos hpos, if_neg hM.ne']
    congr 1
    have hre := congrArg Complex.re hZ
    rw [Complex.ofReal_re] at hre
    exact hre

/-- **The positivity of the extension in every direction**, for `β ≥ 0`. -/
theorem torus_positivity (hβ : 0 ≤ β) : Positivity (torusL G β) where
  nonneg i x := by
    by_cases hx : ∀ j, 0 < x j
    · have h1 := torusL_line G β hx i (axisOf i) rfl (x i)
      rw [Function.update_eq_self] at h1
      unfold D
      rw [h1, torusL_line G β hx i (axisOf i) rfl (2 * x i)]
      exact gL_nonneg (axisOf i) β hβ (x i)
    · unfold D
      rw [torusL_of_not_pos G β hx, torusL_of_not_pos G β (not_pos_update hx i)]
      norm_num
  sq i x hD := by
    by_cases hx : ∀ j, 0 < x j
    · have h1 := torusL_line G β hx i (axisOf i) rfl (x i)
      rw [Function.update_eq_self] at h1
      have h2 := torusL_line G β hx i (axisOf i) rfl (2 * x i)
      have h4 := torusL_line G β hx i (axisOf i) rfl (2 * (2 * x i))
      unfold D at hD ⊢
      rw [h1, h2] at hD
      rw [Function.update_self, Function.update_idem, h2, h4, h1]
      exact gL_sq (axisOf i) β hβ (x i) hD
    · have hx' := not_pos_update hx i
      have hx'' := not_pos_update hx' i
      unfold D
      rw [torusL_of_not_pos G β hx, torusL_of_not_pos G β hx', torusL_of_not_pos G β hx'']
      norm_num

/-- **On the boxes with a cubic cross-section the extension is their partition function** with time period `N`
over the spatial torus of side `m`. -/
theorem torus_agrees (m : Side) (N : ℕ) (hN : 0 < N) :
    torusL G β (CubicRoute.box N m) = Real.log (periodZ (G := G) (n := m) YM.timeAxis β N).re := by
  have hx : ∀ i : Fin 4, 0 < (fun _ : Fin 4 => (m : ℕ)) i := fun _ => m.pos
  have h := torusL_line G β hx 0 YM.timeAxis axisOf_zero N
  have hrest : rest YM.timeAxis (periodsOf (fun _ : Fin 4 => (m : ℕ)) hx) = fun _ => m := by
    funext j
    exact PNat.eq rfl
  rw [hrest] at h
  unfold CubicRoute.box
  rw [h]
  unfold gL
  rw [if_neg hN.ne', gZ_const]

/-- **The four-period extension of their partition functions** (the plan's T6): the logarithm of the partition
function of the torus with any four periods agrees with theirs on the boxes with a cubic cross-section and has the
positivity of `TraceDoublingFour` in the four directions. -/
theorem torus_cubicExtension (hβ : 0 ≤ β) : CubicExtension G β (torusL G β) :=
  ⟨fun m N hN => torus_agrees G β m N hN, torus_positivity G β hβ⟩

/-! ### On their lattice, with no hypothesis but the start -/

/-- The cubic start of the extension is the inequality between their two partition functions. -/
theorem cubicStart_iff (hβ : 0 ≤ β) (n : Side) :
    CubicStart (torusL G β) (n : ℕ) ↔ WilsonCubicStart G β n :=
  cubicStart_iff_wilson (torus_cubicExtension G β hβ) n

/-- **The clock on their lattice.** If `16 log Z(n₀) − log Z(2n₀) ≤ 4⁻⁷` for their partition functions at the
coupling `β ≥ 0`, then at the side `2ᵏ n₀` the time defect at the torus's own period is at most
`4⁻⁵ (1/16)^{2ᵏ}`. -/
theorem wilson_clock (hβ : 0 ≤ β) {n₀ : Side} (h0 : WilsonCubicStart G β n₀) (k : ℕ) {n : Side}
    (hn : (n : ℕ) = 2 ^ k * n₀) :
    SliceDoubling.defect (G := G) (n := n) YM.timeAxis β (n : ℕ) ≤ (1 / 4 : ℝ) ^ 5 * (1 / 16 : ℝ) ^ (2 ^ k) :=
  defect_own_period_le (torus_cubicExtension G β hβ) hn ((cubicStart_iff G β hβ n₀).mpr h0)

/-- **The gap in every doubled volume from one inequality between two partition functions.** Under the same
start, every eigenvalue of the time transfer spectrum over the cube of side `2ᵏ n₀`, other than the top one, is at
most `exp(−log 16 / n₀)` times it. -/
theorem wilson_ratio (hβ : 0 ≤ β) {n₀ : Side} (h0 : WilsonCubicStart G β n₀) (k : ℕ) {n : Side}
    (hn : (n : ℕ) = 2 ^ k * n₀) :
    SliceRatio G β n (Real.exp (-(Real.log 16 / (n₀ : ℕ)))) :=
  sliceRatio_of_cubicStart hβ (torus_cubicExtension G β hβ) n₀.pos hn ((cubicStart_iff G β hβ n₀).mpr h0)

end YangMills.TorusExtension
