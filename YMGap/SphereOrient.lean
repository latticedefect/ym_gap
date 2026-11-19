import YMGap.SphereCerts

/-!
# The orientations of the nineteen Fano spheres (2026-11-18)

## Where this comes from

Tom, 2026-11-18: "Finish the coefficient".

The real parts of the plaquette action and of the loop expand each sphere's integrand over the `2⁸` orientations of its
eight words. `YMGap/SphereCerts.lean` has a consistent orientation and its run; `YMGap/SphereValue.lean` kills an
orientation in which some link is used twice the same way, when the centre has an `ω` with `ω² ≠ 1`. This file checks,
for each of the nineteen, that the consistent orientations are exactly the one found and its complement, that every
other orientation uses some link twice the same way, and that the complement has a run too.

## What is here

* `signs n`: the `2ⁿ` lists of `n` signs. `netW`, `netSys`: the net forward use of a link. `flipS`: the complement.
* `certFlip k L`: the run for the complementary orientation.
* `OrientOk k L`, **`sphere_orients`** (the kernel's, by plane): eight words; the run of the complement is a `Chain` to
  empty words with six more links than words; and every orientation is the one found, its complement, or uses some link
  with net `±2`.

## What is not here

* The expansion of the real parts and the sum (next) (since: `SevenNonzero.prod_ret_eq`,
  `SevenNonzero.sphere_integral`, `SevenNonzero.coefficient_eq`).
-/

set_option autoImplicit false

namespace YangMills.SphereOrient

open YangMills.SphereRun YangMills.SpatialClosedSet YangMills.SphereCerts

variable {κ : Type*} [DecidableEq κ]

/-- The `2ⁿ` lists of `n` signs. -/
def signs : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (signs n).flatMap fun σ => [true :: σ, false :: σ]

/-- The net forward use of the link `e` in a word. -/
def netW (e : κ) (w : Word κ) : ℤ := (w.map fun p => if p.1 = e then (if p.2 then (1 : ℤ) else -1) else 0).sum

/-- The same over a system. -/
def netSys (e : κ) (S : List (Word κ)) : ℤ := (S.map (netW e)).sum

/-- The complementary orientation. -/
def flipS (σ : List Bool) : List Bool := σ.map (!·)

/-- The run for the complementary orientation. -/
def certFlip (k : Fin 6) (L : List Face) : Option (List (SphereRun.Step Link) × List (Word Link)) :=
  autoRun (orientW (flipS (orientOf (sys k L))) (sys k L))
    (allLinksOf (orientW (flipS (orientOf (sys k L))) (sys k L)))

/-- What the kernel checks of the orientations of one sphere. -/
def OrientOk (k : Fin 6) (L : List Face) : Prop :=
  (sys k L).length = 8 ∧ (orientOf (sys k L)).length = 8 ∧
    (match certFlip k L with
      | some (sts, T) => Chain (orientW (flipS (orientOf (sys k L))) (sys k L)) sts T ∧ T.all (·.isEmpty) = true ∧
          links sts = T.length + 6
      | none => False) ∧
    ∀ σ ∈ signs 8, (σ = orientOf (sys k L) ∨ σ = flipS (orientOf (sys k L))) ∨
      ∃ e ∈ allLinksOf (sys k L), netSys e (orientW σ (sys k L)) = 2 ∨ netSys e (orientW σ (sys k L)) = -2

instance (k : Fin 6) (L : List Face) : Decidable (OrientOk k L) := by
  unfold OrientOk
  cases certFlip k L with
  | none => infer_instance
  | some p => infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma sphere_orients_0 : ∀ L ∈ ClosedSeven.closedSeven 0, OrientOk 0 L := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma sphere_orients_1 : ∀ L ∈ ClosedSeven.closedSeven 1, OrientOk 1 L := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma sphere_orients_2 : ∀ L ∈ ClosedSeven.closedSeven 2, OrientOk 2 L := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma sphere_orients_3 : ∀ L ∈ ClosedSeven.closedSeven 3, OrientOk 3 L := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma sphere_orients_4 : ∀ L ∈ ClosedSeven.closedSeven 4, OrientOk 4 L := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma sphere_orients_5 : ∀ L ∈ ClosedSeven.closedSeven 5, OrientOk 5 L := by decide +kernel

/-- **The orientations of every Fano sphere are checked.** -/
theorem sphere_orients : ∀ k : Fin 6, ∀ L ∈ ClosedSeven.closedSeven k, OrientOk k L := by
  intro k
  fin_cases k
  · exact sphere_orients_0
  · exact sphere_orients_1
  · exact sphere_orients_2
  · exact sphere_orients_3
  · exact sphere_orients_4
  · exact sphere_orients_5

end YangMills.SphereOrient
