import YMGap.SphereRun
import YMGap.ClosedSeven

/-!
# The runs of the nineteen Fano spheres (2026-11-18)

## Where this comes from

Tom, 2026-11-18: "Yes, continue" (step three of the nonzero coefficient of order seven).

`YMGap/SphereRun.lean` reduces a product of traces of words by a run of fusions, splittings and rotations
(`Chain`, `Chain.value`). `YMGap/ClosedSeven.lean` finds the nineteen closed sets of seven on the coarse loop of
`1 + i + j`, each with the loop a sphere (`closedSeven_sphere`). This file computes a run for each of them and has the
kernel check it.

## What is here

* `autoStep`, `autoRun`: a step for one link (a fusion when it lies on two words, a splitting, after a rotation if
  needed, when it lies twice on one), and the run over all the links. They are not proved correct; their output is
  checked.
* `revW`, `orientW`, `consistent`, `orientOf`: the reversal of a word, the words oriented by signs, the test that
  every link appears once each way, and a search over the `2⁸` orientations.
* `sys k L`: the seven plaquettes of `L` and the coarse loop; `oriented k L`: consistently oriented; `cert k L`: the run.
* **`sphere_certs`** (the kernel's): for every one of the nineteen, the orientation is consistent, the run is a
  `Chain` ending in empty words, and the number of links integrated exceeds the number of empty words by six:
  `20` and `14` in four planes, `19` and `13` in the two where the coarse loop has ten links. So each sphere's
  oriented product of eight traces integrates to `d^{−6} = d^{2−8}` (with `SphereRun.Chain.value`, once the words
  are carried to a finite type of links).

## What is not here

* The carrying of the runs to a finite region of links (an injective map of the links), the real parts of the
  action and the loop (`2⁸` orientations, the inconsistent ones zero for `SU(N)`, `N ≥ 3`), and the sum over the
  nineteen (next) (since: `SphereValue.value_map`, `SphereValue.integral_prodTr_eq_zero`, `SphereOrient.sphere_orients`,
  `SevenNonzero.sphere_integral`, `SevenNonzero.coefficient_eq`).
-/

set_option autoImplicit false

namespace YangMills.SphereCerts

open YangMills.SphereRun YangMills.SpatialClosedSet

variable {κ : Type*} [DecidableEq κ]
def hasLink (e : κ) (w : Word κ) : Bool := w.any fun p => p.1 == e
def autoStep (S : List (Word κ)) (e : κ) : Option (List (SphereRun.Step κ) × List (Word κ)) :=
  let R := S.filter fun w => !hasLink e w
  match S.filter (hasLink e) with
  | [w1, w2] =>
    let i1 := w1.findIdx (fun p => p.1 == e)
    let i2 := w2.findIdx (fun p => p.1 == e)
    match w1[i1]?, w2[i2]? with
    | some (_, true), some (_, false) =>
      let st := SphereRun.Step.fuse R (w1.take i1) (w1.drop (i1+1)) (w2.take i2) (w2.drop (i2+1)) e
      some ([st], st.tgt)
    | some (_, false), some (_, true) =>
      let st := SphereRun.Step.fuse R (w2.take i2) (w2.drop (i2+1)) (w1.take i1) (w1.drop (i1+1)) e
      some ([st], st.tgt)
    | _, _ => none
  | [w] =>
    let i := w.findIdx (fun p => p.1 == e)
    match w[i]? with
    | some (_, true) =>
      let rest := w.drop (i+1)
      let j := rest.findIdx (fun p => p.1 == e)
      let st := SphereRun.Step.split R (w.take i) (rest.take j) (rest.drop (j+1)) e
      some ([st], st.tgt)
    | some (_, false) =>
      let rest := w.drop (i+1)
      let j := rest.findIdx (fun p => p.1 == e)
      let k := i + 1 + j
      let r := SphereRun.Step.rot R (w.take k) (w.drop k)
      let w' := w.drop k ++ w.take k
      let rest' := w'.drop 1
      let j' := rest'.findIdx (fun p => p.1 == e)
      let st := SphereRun.Step.split R [] (rest'.take j') (rest'.drop (j'+1)) e
      some ([r, st], st.tgt)
    | none => none
  | _ => none
def autoRun : List (Word κ) → List κ → Option (List (SphereRun.Step κ) × List (Word κ))
  | S, [] => some ([], S)
  | S, e :: es => match autoStep S e with
    | none => none
    | some (sts, S') => match autoRun S' es with
      | none => none
      | some (sts', T) => some (sts ++ sts', T)
def allLinksOf (S : List (Word κ)) : List κ := (S.flatMap fun w => w.map Prod.fst).dedup
def revW (w : Word κ) : Word κ := w.reverse.map fun p => (p.1, !p.2)
def orientW (σ : List Bool) (S : List (Word κ)) : List (Word κ) := List.zipWith (fun b w => if b then w else revW w) σ S
def consistent (S : List (Word κ)) : Bool :=
  (allLinksOf S).all fun e =>
    let os := ((S.flatMap id).filter fun p => p.1 == e).map Prod.snd
    os.length == 2 && os.contains true && os.contains false
def bits (n m : ℕ) : List Bool := (List.range m).map fun i => n.testBit i
def orientOf (S : List (Word κ)) : List Bool :=
  ((List.range (2 ^ S.length)).map fun n => bits n S.length).find? (fun σ => consistent (orientW σ S)) |>.getD []

/-- The seven plaquettes of `L` and the coarse loop of the plane `k`, as words of `ℤ⁴`. -/
def sys (k : Fin 6) (L : List Face) : List (Word Link) := L.map faceWord ++ [coarseLoop k]

/-- Consistently oriented. -/
def oriented (k : Fin 6) (L : List Face) : List (Word Link) := orientW (orientOf (sys k L)) (sys k L)

/-- The run. -/
def cert (k : Fin 6) (L : List Face) : Option (List (SphereRun.Step Link) × List (Word Link)) :=
  autoRun (oriented k L) (allLinksOf (oriented k L))

/-- What the kernel checks of one sphere. -/
def CertOk (k : Fin 6) (L : List Face) : Prop :=
  consistent (oriented k L) = true ∧
    match cert k L with
    | some (sts, T) => Chain (oriented k L) sts T ∧ T.all (·.isEmpty) = true ∧ links sts = T.length + 6
    | none => False

instance (k : Fin 6) (L : List Face) : Decidable (CertOk k L) := by
  unfold CertOk
  cases cert k L with
  | none => infer_instance
  | some p => infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma sphere_certs_0 : ∀ L ∈ ClosedSeven.closedSeven 0, CertOk 0 L := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma sphere_certs_1 : ∀ L ∈ ClosedSeven.closedSeven 1, CertOk 1 L := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma sphere_certs_2 : ∀ L ∈ ClosedSeven.closedSeven 2, CertOk 2 L := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma sphere_certs_3 : ∀ L ∈ ClosedSeven.closedSeven 3, CertOk 3 L := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma sphere_certs_4 : ∀ L ∈ ClosedSeven.closedSeven 4, CertOk 4 L := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma sphere_certs_5 : ∀ L ∈ ClosedSeven.closedSeven 5, CertOk 5 L := by decide +kernel

/-- **The run of every Fano sphere is checked**: consistent orientation, a `Chain` to empty words, and six more links
integrated than empty words left. -/
theorem sphere_certs : ∀ k : Fin 6, ∀ L ∈ ClosedSeven.closedSeven k, CertOk k L := by
  intro k
  fin_cases k
  · exact sphere_certs_0
  · exact sphere_certs_1
  · exact sphere_certs_2
  · exact sphere_certs_3
  · exact sphere_certs_4
  · exact sphere_certs_5

end YangMills.SphereCerts
