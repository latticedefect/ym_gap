import Mathlib

/-!
# Lattice animals: connected sets through a point number at most `D^{2(k−1)}` (2026-11-19)

## Where this comes from

Tom, 2026-11-19, "Yes, prove it" (the two-component counterexample to line A's start). The Peierls bound for the
`ℤ/2` vortex sheets needs the classical count of connected sets: in a graph whose neighbours of a vertex are among
`|ι|` candidates, the connected sets of size `k` through a fixed vertex number at most `|ι|^{2(k−1)}`, whatever the
size of the graph.

## What is here

General: a type `P`, a symmetric adjacency `A`, and a candidate map `nb : P → ι → P` with every neighbour among the
candidates.

* `Conn A γ`: any two points of `γ` are joined by a chain of adjacent points of `γ`.
* `visit v c`, `endAt v c`: the points visited and the end point of the walk from `v` that takes the candidates `c`.
* **`exists_exit`**: if `S ⊆ γ`, `S` contains a point of `γ`, `S ≠ γ` and `γ` is connected, an adjacent pair leaves `S`
  within `γ`.
* **`exists_cover`**: a connected `γ ∋ v` is the set visited by a closed walk from `v` with exactly `2(|γ| − 1)` steps
  (grow the walk by detours `a → b → a`; no spanning tree is used).
* **`card_conn_le`**: the connected sets through `v` of size `k` number at most `|ι|^{2(k−1)}`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.Animals

open Finset

variable {P ι : Type*} [DecidableEq P] [Fintype ι]

/-- `γ` is connected for `A`: any two points are joined by a chain inside `γ`. -/
def Conn (A : P → P → Prop) (γ : Finset P) : Prop :=
  ∀ p ∈ γ, ∀ p' ∈ γ, Relation.ReflTransGen (fun a b => A a b ∧ a ∈ γ ∧ b ∈ γ) p p'

/-- The points visited by the walk from `v` along the candidates `c`. -/
def visit (nb : P → ι → P) : P → List ι → Finset P
  | v, [] => {v}
  | v, i :: c => insert v (visit nb (nb v i) c)

/-- The end point of that walk. -/
def endAt (nb : P → ι → P) : P → List ι → P
  | v, [] => v
  | v, i :: c => endAt nb (nb v i) c

lemma mem_visit_self (nb : P → ι → P) (v : P) (c : List ι) : v ∈ visit nb v c := by
  cases c <;> simp [visit]

lemma visit_append (nb : P → ι → P) (v : P) (c₁ c₂ : List ι) :
    visit nb v (c₁ ++ c₂) = visit nb v c₁ ∪ visit nb (endAt nb v c₁) c₂ := by
  induction c₁ generalizing v with
  | nil =>
    simp only [List.nil_append, visit, endAt, singleton_union]
    exact (insert_eq_of_mem (mem_visit_self nb v c₂)).symm
  | cons i c ih =>
    simp only [List.cons_append, visit, endAt, ih, insert_union]

lemma endAt_append (nb : P → ι → P) (v : P) (c₁ c₂ : List ι) :
    endAt nb v (c₁ ++ c₂) = endAt nb (endAt nb v c₁) c₂ := by
  induction c₁ generalizing v with
  | nil => rfl
  | cons i c ih => exact ih _

/-- A visited point is the end of a prefix. -/
lemma exists_prefix (nb : P → ι → P) (v : P) (c : List ι) {a : P} (ha : a ∈ visit nb v c) :
    ∃ c₁ c₂, c = c₁ ++ c₂ ∧ endAt nb v c₁ = a := by
  induction c generalizing v with
  | nil =>
    simp only [visit, mem_singleton] at ha
    exact ⟨[], [], rfl, ha.symm⟩
  | cons i c ih =>
    simp only [visit, mem_insert] at ha
    rcases ha with rfl | ha
    · exact ⟨[], i :: c, rfl, rfl⟩
    · obtain ⟨c₁, c₂, h, he⟩ := ih (nb v i) ha
      exact ⟨i :: c₁, c₂, by rw [h]; rfl, he⟩

/-- **An exit**: a chain from inside `S` to outside leaves `S` through an adjacent pair. -/
theorem exists_exit (A : P → P → Prop) {γ S : Finset P} (hγ : Conn A γ) (hS : S ⊆ γ) {v : P} (hv : v ∈ S)
    (hne : S ≠ γ) : ∃ a ∈ S, ∃ b ∈ γ, b ∉ S ∧ A a b := by
  obtain ⟨w, hwγ, hwS⟩ : ∃ w ∈ γ, w ∉ S := by
    by_contra h
    push Not at h
    exact hne (Subset.antisymm hS h)
  have hch := hγ v (hS hv) w hwγ
  have key : ∀ y, Relation.ReflTransGen (fun a b => A a b ∧ a ∈ γ ∧ b ∈ γ) v y → y ∉ S →
      ∃ a ∈ S, ∃ b ∈ γ, b ∉ S ∧ A a b := by
    intro y hy
    induction hy with
    | refl => intro h; exact absurd hv h
    | @tail y' z _ hyz ih =>
      intro hz
      by_cases hy' : y' ∈ S
      · exact ⟨y', hy', z, hyz.2.2, hz, hyz.1⟩
      · exact ih hy'
  exact key w hch hwS

/-- **A closed covering walk**: a connected `γ ∋ v` is visited exactly by a closed walk of `2(|γ| − 1)` steps. -/
theorem exists_cover (A : P → P → Prop) (nb : P → ι → P) (hA : ∀ a b, A a b → A b a)
    (hnb : ∀ a b, A a b → ∃ i, nb a i = b) {γ : Finset P} (hγ : Conn A γ) {v : P} (hv : v ∈ γ) :
    ∃ c : List ι, c.length = 2 * (γ.card - 1) ∧ visit nb v c = γ ∧ endAt nb v c = v := by
  -- grow: for every `m`, a covered `S ⊆ γ` with `|S| = min (m + 1) |γ|`
  have grow : ∀ m : ℕ, m + 1 ≤ γ.card → ∃ c : List ι, c.length = 2 * m ∧ visit nb v c ⊆ γ ∧
      (visit nb v c).card = m + 1 ∧ endAt nb v c = v := by
    intro m
    induction m with
    | zero => intro _; exact ⟨[], rfl, by simpa [visit] using hv, by simp [visit], rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨c, hlen, hsub, hcard, hend⟩ := ih (by omega)
      have hne : visit nb v c ≠ γ := by intro h; rw [h] at hcard; omega
      obtain ⟨a, ha, b, hb, hbS, hab⟩ := exists_exit A hγ hsub (mem_visit_self nb v c) hne
      obtain ⟨c₁, c₂, hc, hc₁⟩ := exists_prefix nb v c ha
      obtain ⟨i, hi⟩ := hnb a b hab
      obtain ⟨j, hj⟩ := hnb b a (hA a b hab)
      refine ⟨c₁ ++ (i :: j :: c₂), ?_, ?_, ?_, ?_⟩
      · rw [hc] at hlen; simp only [List.length_append, List.length_cons] at hlen ⊢; omega
      · have : visit nb v (c₁ ++ (i :: j :: c₂)) = insert b (visit nb v c) := by
          rw [hc, visit_append, visit_append, hc₁]
          simp only [visit, hi, hj]
          ext x; simp only [mem_union, mem_insert]
          constructor
          · rintro (h | h | h | h)
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (h ▸ mem_visit_self nb a c₂))
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
          · rintro (h | h | h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr h))
        rw [this]
        exact insert_subset hb hsub
      · have : visit nb v (c₁ ++ (i :: j :: c₂)) = insert b (visit nb v c) := by
          rw [hc, visit_append, visit_append, hc₁]
          simp only [visit, hi, hj]
          ext x; simp only [mem_union, mem_insert]
          constructor
          · rintro (h | h | h | h)
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (h ▸ mem_visit_self nb a c₂))
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
          · rintro (h | h | h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr h))
        rw [this, card_insert_of_notMem hbS, hcard]
      · rw [endAt_append, hc₁]
        simp only [endAt, hi, hj]
        rw [hc, endAt_append, hc₁] at hend
        exact hend
  have hpos : 1 ≤ γ.card := card_pos.mpr ⟨v, hv⟩
  obtain ⟨c, hlen, hsub, hcard, hend⟩ := grow (γ.card - 1) (by omega)
  refine ⟨c, hlen, eq_of_subset_of_card_le hsub (by omega), hend⟩

/-- **The count of lattice animals.** -/
theorem card_conn_le (A : P → P → Prop) (nb : P → ι → P) (hA : ∀ a b, A a b → A b a)
    (hnb : ∀ a b, A a b → ∃ i, nb a i = b) (v : P) (F : Finset (Finset P))
    (hF : ∀ γ ∈ F, Conn A γ ∧ v ∈ γ) (k : ℕ) :
    (F.filter fun γ => γ.card = k).card ≤ Fintype.card ι ^ (2 * (k - 1)) := by
  classical
  have hsub : F.filter (fun γ => γ.card = k) ⊆
      (univ : Finset (Fin (2 * (k - 1)) → ι)).image fun f => visit nb v (List.ofFn f) := by
    intro γ hγ
    obtain ⟨hγF, hk⟩ := mem_filter.mp hγ
    obtain ⟨hc, hv⟩ := hF γ hγF
    obtain ⟨c, hlen, hvis, -⟩ := exists_cover A nb hA hnb hc hv
    refine mem_image.mpr ⟨fun t => c.get ⟨t.val, by rw [hlen, hk]; exact t.isLt⟩, mem_univ _, ?_⟩
    have hl : (List.ofFn fun t : Fin (2 * (k - 1)) => c.get ⟨t.val, by rw [hlen, hk]; exact t.isLt⟩) = c := by
      apply List.ext_get
      · simp [hlen, hk]
      · intro i h1 h2; simp
    rw [hl, hvis]
  calc (F.filter fun γ => γ.card = k).card
      ≤ ((univ : Finset (Fin (2 * (k - 1)) → ι)).image fun f => visit nb v (List.ofFn f)).card := card_le_card hsub
    _ ≤ (univ : Finset (Fin (2 * (k - 1)) → ι)).card := card_image_le
    _ = Fintype.card ι ^ (2 * (k - 1)) := by rw [card_univ, Fintype.card_fun, Fintype.card_fin]

end YangMills.Animals
