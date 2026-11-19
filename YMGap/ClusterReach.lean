import YMGap.TorusClusters

/-!
# A cluster with a nonzero Ursell coefficient has a linked support (2026-11-19)

## Where this comes from

Step 4c of the dual `ℤ/2` start (Tom: "prove both"; plan `scratch_dualstart/PLAN.md`). The clusters that are not near
the face they are rooted at reach far; their cover number, which their tail bound pays for, is then large.

## What is here

* `Linked U`: any two sites of `U` are joined by steps of separation at most one inside `U`.
* **`linked_union`**: if the supports of a family are linked and each is joined to the first by a chain of meeting
  supports (`Ac.chain`), the union is linked.
* **`card_ge_sep`**: a linked set holding `a` and `b` has at least `separation a b + 1` sites.
* `card_le_coverNumber`: with radius `0`, the cover number is at least the size.
* **`reach`**: for a cluster with nonzero coefficient, two faces `f`, `p` of its polymers give
  `separation f.1 p.1 + 1 ≤ coverNumber 0 (unionOf polySupp z)`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.ClosedGas

open YM YM.Lattice YM.Lattice.Corona Finset Relation YangMills.Z2Torus YM.Push.AbsoluteSums
open scoped Classical

/-- Any two sites are joined by steps of separation at most one inside the set. -/
def Linked {m : Side} (U : Support m) : Prop :=
  ∀ x ∈ U, ∀ x' ∈ U, ReflTransGen (fun u v : Site m => u ∈ U ∧ v ∈ U ∧ separation u v ≤ 1) x x'

lemma linked_mono {m : Side} {U V : Support m} (hUV : U ⊆ V) {x x' : Site m}
    (h : ReflTransGen (fun u v : Site m => u ∈ U ∧ v ∈ U ∧ separation u v ≤ 1) x x') :
    ReflTransGen (fun u v : Site m => u ∈ V ∧ v ∈ V ∧ separation u v ≤ 1) x x' := by
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail a b _ hab ih => exact ih.tail ⟨hUV hab.1, hUV hab.2.1, hab.2.2⟩

/-- **A union of linked sets chained by meetings is linked.** -/
theorem linked_union {m : Side} {α : Type*} [Fintype α] (S : Option α → Support m) (hS : ∀ j, Linked (S j))
    (hne : (S none).Nonempty) (hc : ∀ j, Ac.chain S univ none j) : Linked (univ.biUnion S) := by
  set U := univ.biUnion S with hU
  have hsub : ∀ j, S j ⊆ U := fun j x hx => mem_biUnion.mpr ⟨j, mem_univ _, hx⟩
  -- every point of a chained support is joined to every point of the first support
  have key : ∀ j, ∀ x₀ ∈ S none, ∀ x ∈ S j,
      ReflTransGen (fun u v : Site m => u ∈ U ∧ v ∈ U ∧ separation u v ≤ 1) x₀ x := by
    intro j
    have hch := hc j
    induction hch with
    | refl => intro x₀ hx₀ x hx; exact linked_mono (hsub none) (hS none x₀ hx₀ x hx)
    | @tail k i _ hki ih =>
      intro x₀ hx₀ x hx
      obtain ⟨-, -, c, hcK, hcI⟩ := hki
      exact (ih x₀ hx₀ c hcK).trans (linked_mono (hsub i) (hS i c hcI x hx))
  intro x hx x' hx'
  obtain ⟨j, -, hj⟩ := mem_biUnion.mp hx
  obtain ⟨j', -, hj'⟩ := mem_biUnion.mp hx'
  obtain ⟨x₀, hx₀⟩ := hne
  have hsym : ∀ a b, (fun u v : Site m => u ∈ U ∧ v ∈ U ∧ separation u v ≤ 1) a b →
      (fun u v : Site m => u ∈ U ∧ v ∈ U ∧ separation u v ≤ 1) b a :=
    fun a b ⟨ha, hb, h⟩ => ⟨hb, ha, by rw [separation_comm]; exact h⟩
  exact (rtg_symm hsym (key j x₀ hx₀ x hj)).trans (key j' x₀ hx₀ x' hj')

/-- **A linked set holding `a` and `b` has at least `separation a b + 1` sites.** -/
theorem card_ge_sep {m : Side} {U : Support m} (hU : Linked U) {a b : Site m} (ha : a ∈ U) (hb : b ∈ U) :
    separation a b + 1 ≤ U.card := by
  -- every value between `0` and `separation a b` is taken on `U`
  have hval : ∀ v, ReflTransGen (fun u v : Site m => u ∈ U ∧ v ∈ U ∧ separation u v ≤ 1) a v →
      ∀ k ≤ separation a v, ∃ u ∈ U, separation a u = k := by
    intro v hv
    induction hv with
    | refl => intro k hk; exact ⟨a, ha, by simp at hk ⊢; omega⟩
    | @tail c d _ hcd ih =>
      intro k hk
      by_cases hk' : k ≤ separation a c
      · exact ih k hk'
      · have t := separation_triangle a c d
        have : separation a d = k := by have := hcd.2.2; omega
        exact ⟨d, hcd.2.1, this⟩
  have himg : range (separation a b + 1) ⊆ U.image (separation a) := by
    intro k hk
    obtain ⟨u, hu, he⟩ := hval b (hU a ha b hb) k (Nat.lt_succ_iff.mp (mem_range.mp hk))
    exact mem_image.mpr ⟨u, hu, he⟩
  calc separation a b + 1 = (range (separation a b + 1)).card := (card_range _).symm
    _ ≤ (U.image (separation a)).card := card_le_card himg
    _ ≤ U.card := card_image_le

/-- With radius `0`, the cover number is at least the size. -/
lemma card_le_coverNumber {m : Side} (X : Support m) : X.card ≤ coverNumber 0 X := by
  obtain ⟨D, hD, hc⟩ := coverNumber_realized 0 X
  rw [← hc]
  have h1 := hD.1
  rw [halo_zero] at h1
  exact card_le_card h1

open Trees Graph Ursell in
/-- **A cluster with a nonzero coefficient reaches far only with a large cover number**: two faces `f`, `p` of its
polymers give `separation f.1 p.1 + 1 ≤ coverNumber 0 (unionOf polySupp z)`. -/
theorem reach {m : Side} {k : ℕ} (z : Tuple (Poly m) k) (hco : coefficient (Clash m) z ≠ 0)
    {j i : Option (Fin k)} {f p : Face (Per m)} (hf : f ∈ (z j).1) (hp : p ∈ (z i).1) :
    separation f.1 p.1 + 1 ≤ coverNumber 0 (unionOf (polySupp m) z) := by
  let T := pot (Clash m) z
  have hg : (connectedGroups T).Nonempty := by
    by_contra hh; rw [not_nonempty_iff_eq_empty] at hh
    exact hco (by change ∑ i ∈ connectedGroups T, alternating i = 0; rw [hh, sum_empty])
  obtain ⟨s, hs⟩ := hg
  obtain ⟨hk, hs⟩ := belongs.mp hs
  obtain ⟨par, d, hpar⟩ := Breadth.build (Graph.link s) (fun _ => 0) (hs none)
  have hh : Graph.sprouts T par := ⟨Breadth.growth_ranked hpar.toGrowth,
    fun i => ⟨(hpar.edges i).1, hk (hpar.edges i).2⟩⟩
  have hsp := spanned (Clash m) (polySupp m) (tests m) hh
  have hinst : installed (polySupp m) (polySupp m (z none)) (z ∘ some) = fun j => polySupp m (z j) := by
    funext j; cases j <;> rfl
  have hc : ∀ j, Ac.chain (fun j => polySupp m (z j)) univ none j := by
    intro j; have := rooted_paths (polySupp m) hsp j; rwa [hinst] at this
  have hL : Linked (unionOf (polySupp m) z) :=
    linked_union (fun j => polySupp m (z j)) (fun j => linked m (z j)) (supp_nonempty m (z none)) hc
  have hfU : f.1 ∈ unionOf (polySupp m) z := mem_biUnion.mpr ⟨j, mem_univ _, base_mem m hf⟩
  have hpU : p.1 ∈ unionOf (polySupp m) z := mem_biUnion.mpr ⟨i, mem_univ _, base_mem m hp⟩
  exact (card_ge_sep hL hfU hpU).trans (card_le_coverNumber _)

end YangMills.ClosedGas
