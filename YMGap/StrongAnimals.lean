import YMGap.StrongArea

/-!
# Confinement at strong coupling, part 2, stage three: the lattice-animal count and the area law (2026-11-22)

Tom, 2026-11-22: "we know the area law for teh RXt and we have the torus on the vertexs", then "yeah where you were
going before". Stage two (`StrongArea.wilson_rect_le_area`) bounds the `R × T` rectangle by its witnesses, each of at
least `R · min(T, l − T)` plaquettes. Here they are counted, uniformly in the side `l`, and the sum is closed.

**The count.** A witness `A` of a loop `γ` is a set of plaquettes each reached from a plaquette touching the loop
through plaquettes sharing a link. Add the positions `0, …, |γ| − 1` of the loop as vertices, joined in a path, and
join a plaquette to the **first** position of the loop on one of its links. In this graph every plaquette has at most
`120 + 1` neighbours (`card_shares_le`: at most `4 · 30` plaquettes share a link with it, since at most `30` contain a
given link, `card_plaqsAt_le`) and every position at most `30 + 2`. The set `A` together with all positions is
reached from position `0` (`reach_withLoop`), and a set of `s` vertices reached from `v` is the vertex set of a walk
of `2(s − 1)` steps from `v` (`Animals.exists_walk`: grow it one vertex at a time, each by a detour out and back). So
the witnesses of size `s` number at most `121^{2(s + |γ| − 1)}` (`card_witness_le`). Nothing here depends on `l`.

**What is proved.**
* `Animals.IsWalk`, `Animals.walks`, `card_walks_le`, `mem_walks`, `detour`, `exists_walk`, **`card_le_walks`**: on
  a finite graph with symmetric neighbour sets of size at most `D`, the sets of `s` vertices reached from `v` within
  themselves number at most `D^{2(s − 1)}`.
* **`card_witness_le`**: for every nonempty loop `γ`, `#{A ∈ connectedWitness q γ : |A| = s} ≤ 121^{2(s + |γ| − 1)}`.
* **`wilson_rect_area_law`**: at strong coupling, `121² (e^{2β} − 1) ≤ 1/2`, for every gauge group with a scalar
  centre element of prime order `q` whose phase is a primitive `q`-th root of unity, every side `l`, every rectangle
  with `1 ≤ R ≤ l` and `T < l`:

    `|⟨W(R × T)⟩| ≤ 2 · 121^{4(R + T)} · (121² (e^{2β} − 1))^{R · min(T, l − T)}`.

  **`wilson_rect_area_law_half`**: for `2T ≤ l` the exponent is the area `R T`. This is the area law, with string
  tension `σ = −log(121² (e^{2β} − 1)) > 0` and a perimeter term `4 log 121 · (R + T)`, uniform in the volume: the
  Osterwalder–Seiler theorem (1978) on the public lattice, with no open hypothesis.

**What it is not.** The constant `121` is crude (the plaquettes sharing a link with a plaquette number `1 + 4 · 5 = 21`
in four dimensions), and the range of `β` is a small neighbourhood of `0`. It says nothing about weak coupling, where
the continuum limit lives: the crossover is the open part, as before.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

/-! ## 1. Walks on a finite graph -/

namespace YangMills.Animals

variable {V : Type*} [DecidableEq V]

/-- A walk from `a` along the list `w` of the vertices after `a`: each is a neighbour of the one before. -/
def IsWalk (nbr : V → Finset V) : V → List V → Prop
  | _, [] => True
  | a, b :: w => b ∈ nbr a ∧ IsWalk nbr b w

/-- The walks of `n` steps from `v`, as the lists of the vertices after `v`. -/
def walks (nbr : V → Finset V) : ℕ → V → Finset (List V)
  | 0, _ => {[]}
  | n + 1, v => (nbr v).biUnion fun u => (walks nbr n u).image (List.cons u)

/-- **At most `D^n` walks of `n` steps** when every vertex has at most `D` neighbours. -/
theorem card_walks_le (nbr : V → Finset V) {D : ℕ} (hD : ∀ x, (nbr x).card ≤ D) (n : ℕ) (v : V) :
    (walks nbr n v).card ≤ D ^ n := by
  induction n generalizing v with
  | zero => simp [walks]
  | succ n ih =>
    rw [walks]
    calc ((nbr v).biUnion fun u => (walks nbr n u).image (List.cons u)).card
        ≤ ∑ u ∈ nbr v, ((walks nbr n u).image (List.cons u)).card := Finset.card_biUnion_le
      _ ≤ ∑ u ∈ nbr v, D ^ n := Finset.sum_le_sum fun u _ => Finset.card_image_le.trans (ih u)
      _ = (nbr v).card * D ^ n := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ D * D ^ n := Nat.mul_le_mul_right _ (hD v)
      _ = D ^ (n + 1) := by ring

theorem mem_walks (nbr : V → Finset V) (w : List V) : ∀ v : V, IsWalk nbr v w → w ∈ walks nbr w.length v := by
  induction w with
  | nil => intro v _; simp [walks]
  | cons b w ih =>
    intro v hw
    rw [List.length_cons, walks]
    exact Finset.mem_biUnion.mpr ⟨b, hw.1, Finset.mem_image.mpr ⟨w, ih b hw.2, rfl⟩⟩

/-- **A detour**: a walk through `x` extends by two steps, out to a neighbour `y` and back, to a walk through `y`. -/
theorem detour (nbr : V → Finset V) {x y : V} (hy : y ∈ nbr x) (hx : x ∈ nbr y) (w : List V) :
    ∀ v : V, IsWalk nbr v w → x ∈ v :: w →
      ∃ w', IsWalk nbr v w' ∧ w'.length = w.length + 2 ∧ (v :: w').toFinset = insert y (v :: w).toFinset := by
  induction w with
  | nil =>
    intro v _ hmem
    have hv : x = v := List.mem_singleton.mp hmem
    subst hv
    refine ⟨[y, x], ⟨hy, hx, trivial⟩, rfl, ?_⟩
    ext a
    simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
    tauto
  | cons b w ih =>
    intro v hw hmem
    obtain ⟨hb, hw'⟩ := hw
    by_cases hv : x = v
    · subst hv
      refine ⟨y :: x :: b :: w, ⟨hy, hx, hb, hw'⟩, by simp, ?_⟩
      ext a
      simp only [List.toFinset_cons, Finset.mem_insert]
      tauto
    · have hmem' : x ∈ b :: w := by
        rcases List.mem_cons.mp hmem with h | h
        · exact absurd h hv
        · exact h
      obtain ⟨w', hw'', hlen, hset⟩ := ih b hw' hmem'
      refine ⟨b :: w', ⟨hb, hw''⟩, by simp [hlen], ?_⟩
      simp only [List.toFinset_cons] at hset ⊢
      rw [hset]
      exact Finset.insert_comm _ _ _

/-- A chain from inside `B` to outside `B` has a step from inside to outside. -/
theorem frontier {r : V → V → Prop} {B : Finset V} {v a : V} (h : Relation.ReflTransGen r v a) (hv : v ∈ B)
    (ha : a ∉ B) : ∃ b c, b ∈ B ∧ c ∉ B ∧ r b c := by
  induction h with
  | refl => exact absurd hv ha
  | @tail b c _ hbc ih =>
    by_cases hb : b ∈ B
    · exact ⟨b, c, hb, ha, hbc⟩
    · exact ih hb

/-- **A set reached from `v` within itself is the vertex set of a walk of `2(|A| − 1)` steps from `v`.** -/
theorem exists_walk (nbr : V → Finset V) (hsymm : ∀ x y, y ∈ nbr x → x ∈ nbr y) {A : Finset V} {v : V}
    (hv : v ∈ A) (hA : ∀ a ∈ A, Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ b ∈ nbr a) v a) :
    ∃ w, IsWalk nbr v w ∧ w.length = 2 * (A.card - 1) ∧ (v :: w).toFinset = A := by
  suffices key : ∀ t, ∀ B : Finset V, B ⊆ A → (A \ B).card = t →
      (∃ w, IsWalk nbr v w ∧ w.length = 2 * (B.card - 1) ∧ (v :: w).toFinset = B) →
      ∃ w, IsWalk nbr v w ∧ w.length = 2 * (A.card - 1) ∧ (v :: w).toFinset = A from
    key _ {v} (Finset.singleton_subset_iff.mpr hv) rfl ⟨[], trivial, by simp, by simp⟩
  intro t
  induction t with
  | zero =>
    intro B hB ht hw
    have hAB : A = B :=
      Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp ht)) hB
    subst hAB
    exact hw
  | succ t ih =>
    rintro B hB ht ⟨w, hw, hlen, hset⟩
    obtain ⟨a, ha⟩ : (A \ B).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨haA, haB⟩ := Finset.mem_sdiff.mp ha
    have hvB : v ∈ B := by rw [← hset]; simp
    obtain ⟨b, c, hb, hc, -, hcA, hcb⟩ := frontier (hA a haA) hvB haB
    have hbw : b ∈ v :: w := by rw [← List.mem_toFinset, hset]; exact hb
    obtain ⟨w', hw', hlen', hset'⟩ := detour nbr hcb (hsymm _ _ hcb) w v hw hbw
    have hB1 : 1 ≤ B.card := Finset.card_pos.mpr ⟨v, hvB⟩
    refine ih (insert c B) (Finset.insert_subset hcA hB) ?_ ⟨w', hw', ?_, by rw [hset', hset]⟩
    · rw [Finset.sdiff_insert, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hcA, hc⟩), ht]
      rfl
    · rw [hlen', hlen, Finset.card_insert_of_notMem hc]
      omega

/-- **The lattice-animal count**: on a graph with symmetric neighbour sets of size at most `D`, the sets of `s`
vertices containing `v` and reached from `v` within themselves number at most `D^{2(s − 1)}`. -/
theorem card_le_walks (nbr : V → Finset V) (hsymm : ∀ x y, y ∈ nbr x → x ∈ nbr y) {D : ℕ}
    (hD : ∀ x, (nbr x).card ≤ D) (v : V) (𝒜 : Finset (Finset V)) (s : ℕ)
    (h𝒜 : ∀ A ∈ 𝒜, v ∈ A ∧ A.card = s ∧
      ∀ a ∈ A, Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ b ∈ nbr a) v a) :
    𝒜.card ≤ D ^ (2 * (s - 1)) := by
  have hsub : 𝒜 ⊆ (walks nbr (2 * (s - 1)) v).image (fun w => (v :: w).toFinset) := by
    intro A hA
    obtain ⟨hv, hs, hr⟩ := h𝒜 A hA
    obtain ⟨w, hw, hlen, hset⟩ := exists_walk nbr hsymm hv hr
    refine Finset.mem_image.mpr ⟨w, ?_, hset⟩
    rw [← hs, ← hlen]
    exact mem_walks nbr w v hw
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (card_walks_le nbr hD _ v))

end YangMills.Animals

namespace YangMills.StrongConfinement

open MeasureTheory
open scoped BigOperators
open YangMills.Animals

variable {g : GaugeGroup} {l : ℕ+}

/-! ## 2. Degrees on the lattice -/

open Classical in
/-- The plaquettes containing a link. -/
def plaqsAt (e : Site l × Axis) : Finset (Site l × Directions) := Finset.univ.filter fun p => e ∈ plaqLinks p

/-- The base site of a link of a plaquette is a corner: `0`, `e_a` or `e_b` from the plaquette's base. -/
theorem mem_plaqLinks {e : Site l × Axis} {p : Site l × Directions} (h : e ∈ plaqLinks p) :
    e.1 - p.1 = 0 ∨ e.1 - p.1 = Pi.single p.2.val.1 1 ∨ e.1 - p.1 = Pi.single p.2.val.2 1 := by
  simp only [plaqLinks, pathLinks, square, List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
    Finset.mem_insert, Finset.notMem_empty, or_false, Step.link] at h
  rcases h with h | h | h | h <;> subst h <;> simp

/-- **At most `30` plaquettes contain a link**: a plaquette containing `(y, i)` is fixed by its plane and the offset
`y − x ∈ {0, e_0, …, e_3}` of its base `x`. -/
theorem card_plaqsAt_le (e : Site l × Axis) : (plaqsAt e).card ≤ 30 := by
  classical
  let offs : Finset (Site l) := insert 0 (Finset.univ.image fun c : Axis => (Pi.single c 1 : Site l))
  have hoffs : offs.card ≤ 5 := by
    refine (Finset.card_insert_le _ _).trans ?_
    have : (Finset.univ.image fun c : Axis => (Pi.single c 1 : Site l)).card ≤ 4 :=
      Finset.card_image_le.trans (by simp)
    omega
  have hdir : (Finset.univ : Finset Directions).card = 6 := by rw [Finset.card_univ]; decide
  calc (plaqsAt e).card ≤ ((Finset.univ : Finset Directions) ×ˢ offs).card := by
        refine Finset.card_le_card_of_injOn (fun p => (p.2, e.1 - p.1)) ?_ ?_
        · intro p hp
          have hp' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
          refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩)
          show e.1 - p.1 ∈ offs
          rcases mem_plaqLinks hp' with h | h | h
          · rw [h]; exact Finset.mem_insert_self _ _
          · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        · intro p _ p' _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (sub_right_injective h.2) h.1
    _ = 6 * offs.card := by rw [Finset.card_product, hdir]
    _ ≤ 30 := by omega

open Classical in
/-- **At most `120` plaquettes share a link with a plaquette**: four links, at most `30` plaquettes on each. -/
theorem card_shares_le (p : Site l × Directions) : (Finset.univ.filter (Shares p)).card ≤ 120 := by
  have hsub : Finset.univ.filter (Shares p) ⊆ (plaqLinks p).biUnion plaqsAt := by
    intro p' hp'
    obtain ⟨e, he, he'⟩ := (Finset.mem_filter.mp hp').2
    exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'⟩⟩
  have hlinks : (plaqLinks p).card ≤ 4 := by
    unfold plaqLinks pathLinks
    exact (List.toFinset_card_le _).trans (by simp [square])
  calc _ ≤ ((plaqLinks p).biUnion plaqsAt).card := Finset.card_le_card hsub
    _ ≤ ∑ e ∈ plaqLinks p, (plaqsAt e).card := Finset.card_biUnion_le
    _ ≤ ∑ e ∈ plaqLinks p, 30 := Finset.sum_le_sum fun e _ => card_plaqsAt_le e
    _ = (plaqLinks p).card * 30 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 120 := by omega

/-! ## 3. The graph of the plaquettes and the positions of the loop -/

section Graph

variable (γ : List (Step l))

/-- `i` is the first position of the loop on a link of `p`. -/
def IsFirst (p : Site l × Directions) (i : Fin γ.length) : Prop :=
  (γ.get i).link ∈ plaqLinks p ∧ ∀ j : Fin γ.length, j < i → (γ.get j).link ∉ plaqLinks p

open Classical in
/-- **The neighbours**: plaquettes sharing a link; a plaquette and the first position of the loop on its links;
consecutive positions of the loop. -/
def nbr : (Site l × Directions) ⊕ Fin γ.length → Finset ((Site l × Directions) ⊕ Fin γ.length)
  | .inl p => (Finset.univ.filter (Shares p)).disjSum (Finset.univ.filter (IsFirst γ p))
  | .inr i => (Finset.univ.filter fun p => IsFirst γ p i).disjSum
      (Finset.univ.filter fun j : Fin γ.length => i.val + 1 = j.val ∨ j.val + 1 = i.val)

theorem nbr_symm (x y : (Site l × Directions) ⊕ Fin γ.length) (h : y ∈ nbr γ x) : x ∈ nbr γ y := by
  rcases x with p | i <;> rcases y with p' | j <;>
    simp only [nbr, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, Finset.mem_filter, Finset.mem_univ,
      true_and] at h ⊢
  · obtain ⟨e, he, he'⟩ := h
    exact ⟨e, he', he⟩
  · exact h
  · exact h
  · omega

/-- **Every vertex has at most `121` neighbours.** -/
theorem card_nbr_le (x : (Site l × Directions) ⊕ Fin γ.length) : (nbr γ x).card ≤ 121 := by
  classical
  rcases x with p | i
  · simp only [nbr, Finset.card_disjSum]
    have h1 := card_shares_le p
    have h2 : (Finset.univ.filter (IsFirst γ p)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi j hj
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      rcases lt_trichotomy i j with h | h | h
      · exact absurd hi'.1 (hj'.2 i h)
      · exact h
      · exact absurd hj'.1 (hi'.2 j h)
    convert Nat.add_le_add h1 h2 using 1
  · simp only [nbr, Finset.card_disjSum]
    have h1 : (Finset.univ.filter fun p => IsFirst γ p i).card ≤ 30 := by
      refine (Finset.card_le_card fun p hp => ?_).trans (card_plaqsAt_le (γ.get i).link)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
    have h2 : (Finset.univ.filter fun j : Fin γ.length => i.val + 1 = j.val ∨ j.val + 1 = i.val).card ≤ 2 := by
      calc _ ≤ ({i.val + 1, i.val - 1} : Finset ℕ).card := by
            refine Finset.card_le_card_of_injOn (fun j => j.val) ?_ (fun a _ b _ h => Fin.ext h)
            intro j hj
            have := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
            omega
        _ ≤ 2 := Finset.card_le_two
    have : (Finset.univ.filter fun p => IsFirst γ p i).card
        + (Finset.univ.filter fun j : Fin γ.length => i.val + 1 = j.val ∨ j.val + 1 = i.val).card ≤ 121 := by
      omega
    convert this using 2

/-- **A witness together with the loop is reached from the loop's first position.** -/
theorem reach_withLoop (hγ : 0 < γ.length) {A : Finset (Site l × Directions)} (hA : ∀ p ∈ A, Reach γ A p) :
    ∀ a ∈ A.disjSum (Finset.univ : Finset (Fin γ.length)),
      Relation.ReflTransGen (fun a b => a ∈ A.disjSum (Finset.univ : Finset (Fin γ.length)) ∧
        b ∈ A.disjSum (Finset.univ : Finset (Fin γ.length)) ∧ b ∈ nbr γ a) (Sum.inr ⟨0, hγ⟩) a := by
  classical
  have hpos : ∀ k (hk : k < γ.length), Relation.ReflTransGen
      (fun a b => a ∈ A.disjSum (Finset.univ : Finset (Fin γ.length)) ∧
        b ∈ A.disjSum (Finset.univ : Finset (Fin γ.length)) ∧ b ∈ nbr γ a)
      (Sum.inr ⟨0, hγ⟩) (Sum.inr ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero => intro hk; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk
      refine (ih (by omega)).tail ⟨Finset.inr_mem_disjSum.mpr (Finset.mem_univ _),
        Finset.inr_mem_disjSum.mpr (Finset.mem_univ _), ?_⟩
      simp [nbr]
  rintro (p | i) ha
  · have hpA := Finset.inl_mem_disjSum.mp ha
    obtain ⟨p₀, hp₀, ⟨e, he, heγ⟩, hr⟩ := hA p hpA
    have hne : (Finset.univ.filter fun i : Fin γ.length => (γ.get i).link ∈ plaqLinks p₀).Nonempty := by
      unfold pathLinks at heγ
      obtain ⟨s, hs, hse⟩ := List.mem_map.mp (List.mem_toFinset.mp heγ)
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hs
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hi, hse]; exact he⟩⟩
    have hfirst : IsFirst γ p₀ ((Finset.univ.filter fun i : Fin γ.length =>
        (γ.get i).link ∈ plaqLinks p₀).min' hne) := by
      refine ⟨(Finset.mem_filter.mp (Finset.min'_mem _ hne)).2, fun j hj hjl => ?_⟩
      have := Finset.min'_le (Finset.univ.filter fun i : Fin γ.length => (γ.get i).link ∈ plaqLinks p₀) j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjl⟩)
      exact absurd hj (not_lt.mpr this)
    set i₀ := (Finset.univ.filter fun i : Fin γ.length => (γ.get i).link ∈ plaqLinks p₀).min' hne
    have h1 := hpos i₀.val i₀.isLt
    have h2 : Sum.inr i₀ ∈ A.disjSum (Finset.univ : Finset (Fin γ.length)) ∧
        Sum.inl p₀ ∈ A.disjSum (Finset.univ : Finset (Fin γ.length)) ∧ Sum.inl p₀ ∈ nbr γ (Sum.inr i₀) := by
      refine ⟨Finset.inr_mem_disjSum.mpr (Finset.mem_univ _), Finset.inl_mem_disjSum.mpr hp₀, ?_⟩
      simp only [nbr, Finset.inl_mem_disjSum, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hfirst
    have h3 := Relation.ReflTransGen.lift (p := fun a b => a ∈ A.disjSum (Finset.univ : Finset (Fin γ.length)) ∧
        b ∈ A.disjSum (Finset.univ : Finset (Fin γ.length)) ∧ b ∈ nbr γ a) Sum.inl
      (fun a b (hab : a ∈ A ∧ b ∈ A ∧ Shares a b) => ⟨Finset.inl_mem_disjSum.mpr hab.1,
        Finset.inl_mem_disjSum.mpr hab.2.1, by
        simp only [nbr, Finset.inl_mem_disjSum, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hab.2.2⟩) p₀ p hr
    exact (h1.tail h2).trans h3
  · exact hpos i.val i.isLt

/-- **The witnesses of each size, counted**: for every nonempty loop,
`#{A ∈ connectedWitness q γ : |A| = s} ≤ 121^{2(s + |γ| − 1)}`, uniformly in the side `l`. -/
theorem card_witness_le (q : ℕ) [Fact q.Prime] (hγ : 0 < γ.length) (s : ℕ) :
    ((connectedWitness (l := l) q γ).filter fun A => A.card = s).card ≤ 121 ^ (2 * (s + γ.length - 1)) := by
  classical
  have hinj : Set.InjOn (fun A : Finset (Site l × Directions) => A.disjSum (Finset.univ : Finset (Fin γ.length)))
      ↑((connectedWitness (l := l) q γ).filter fun A => A.card = s) := by
    intro A _ B _ h
    ext p
    have := congrArg (fun S => Sum.inl p ∈ S) h
    simpa only [Finset.inl_mem_disjSum, eq_iff_iff] using this
  rw [← Finset.card_image_of_injOn hinj]
  refine card_le_walks (nbr γ) (nbr_symm γ) (card_nbr_le γ) (Sum.inr ⟨0, hγ⟩) _ _ ?_
  intro A' hA'
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
  obtain ⟨hAw, hcard⟩ := Finset.mem_filter.mp hA
  rw [connectedWitness, Finset.mem_filter] at hAw
  refine ⟨Finset.inr_mem_disjSum.mpr (Finset.mem_univ _), ?_, reach_withLoop γ hγ hAw.2.1⟩
  rw [Finset.card_disjSum, Finset.card_univ, Fintype.card_fin, hcard]

end Graph

/-! ## 4. The area law -/

theorem rect_length (R T : ℕ) : (rect l R T).length = 2 * (R + T) := by
  simp [rect]
  ring

section AreaLaw

variable (q : ℕ) [Fact q.Prime]

/-- **The area law at strong coupling** (Osterwalder–Seiler). For every gauge group with a scalar centre element of
prime order `q` whose phase is a primitive `q`-th root of unity, at every `β > 0` with `121² (e^{2β} − 1) ≤ 1/2`,
on the torus of every side `l`, every rectangle with `1 ≤ R ≤ l`, `T < l`:
`|⟨W(R × T)⟩| ≤ 2 · 121^{4(R + T)} · (121² (e^{2β} − 1))^{R · min(T, l − T)}`. -/
theorem wilson_rect_area_law (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    {β : ℝ} (hβ : 0 < β) {z : g.image} {ω : ℂ} (hz : IsScalar z ω) (hzq : z ^ q = 1)
    (hω : ∀ j : ℤ, ω ^ j = 1 → (q : ℤ) ∣ j) (hsmall : (121 : ℝ) ^ 2 * (Real.exp (2 * β) - 1) ≤ 1 / 2)
    {R T : ℕ} (hR0 : 0 < R) (hR : R ≤ l.val) (hT : T < l.val) :
    ‖∫ U, wilsonLoop U (rect l R T) ∂wilsonLaw g l β haar‖
      ≤ 2 * (121 : ℝ) ^ (4 * (R + T)) * ((121 : ℝ) ^ 2 * (Real.exp (2 * β) - 1)) ^ (R * min T (l.val - T)) := by
  classical
  have hx0 : 0 ≤ Real.exp (2 * β) - 1 := by
    rw [sub_nonneg]
    exact Real.one_le_exp (by positivity)
  have hy0 : 0 ≤ (121 : ℝ) ^ 2 * (Real.exp (2 * β) - 1) := by positivity
  have hn : (rect l R T).length = 2 * (R + T) := rect_length R T
  have hγ : 0 < (rect l R T).length := by omega
  refine (wilson_le_connected q haar hβ hz hzq hω _).trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
    (t := Finset.range (Fintype.card (Site l × Directions) + 1))
    (fun A _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ A)))]
  calc ∑ s ∈ Finset.range (Fintype.card (Site l × Directions) + 1),
        ∑ A ∈ (connectedWitness (l := l) q (rect l R T)).filter (fun A => A.card = s),
          (Real.exp (2 * β) - 1) ^ A.card
      = ∑ s ∈ Finset.range (Fintype.card (Site l × Directions) + 1),
          (((connectedWitness (l := l) q (rect l R T)).filter fun A => A.card = s).card : ℝ)
            * (Real.exp (2 * β) - 1) ^ s := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.mp hA).2], Finset.sum_const,
          nsmul_eq_mul]
    _ ≤ ∑ s ∈ Finset.range (Fintype.card (Site l × Directions) + 1),
          if R * min T (l.val - T) ≤ s then
            (121 : ℝ) ^ (2 * (rect l R T).length) * ((121 : ℝ) ^ 2 * (Real.exp (2 * β) - 1)) ^ s
          else 0 := by
        refine Finset.sum_le_sum fun s _ => ?_
        split_ifs with has
        · have hc : (((connectedWitness (l := l) q (rect l R T)).filter fun A => A.card = s).card : ℝ)
              ≤ (121 : ℝ) ^ (2 * (s + (rect l R T).length - 1)) := by
            exact_mod_cast card_witness_le (rect l R T) q hγ s
          have hpow : (121 : ℝ) ^ (2 * (s + (rect l R T).length - 1))
              ≤ (121 : ℝ) ^ (2 * (rect l R T).length) * ((121 : ℝ) ^ 2) ^ s := by
            rw [← pow_mul, ← pow_add]
            exact pow_le_pow_right₀ (by norm_num) (by omega)
          calc _ ≤ (121 : ℝ) ^ (2 * (s + (rect l R T).length - 1)) * (Real.exp (2 * β) - 1) ^ s := by
                gcongr
            _ ≤ (121 : ℝ) ^ (2 * (rect l R T).length) * ((121 : ℝ) ^ 2) ^ s * (Real.exp (2 * β) - 1) ^ s := by
                gcongr
            _ = _ := by rw [mul_pow]; ring
        · have h0 : ((connectedWitness (l := l) q (rect l R T)).filter fun A => A.card = s) = ∅ := by
            refine Finset.filter_eq_empty_iff.mpr ?_
            intro A hA hc
            have := area_le_card q hR hT hA
            omega
          rw [h0, Finset.card_empty, Nat.cast_zero, zero_mul]
    _ = ∑ s ∈ Finset.Ico (R * min T (l.val - T)) (Fintype.card (Site l × Directions) + 1),
          (121 : ℝ) ^ (2 * (rect l R T).length) * ((121 : ℝ) ^ 2 * (Real.exp (2 * β) - 1)) ^ s := by
        rw [← Finset.sum_filter]
        congr 1
        ext s
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
    _ = (121 : ℝ) ^ (2 * (rect l R T).length)
          * ∑ s ∈ Finset.Ico (R * min T (l.val - T)) (Fintype.card (Site l × Directions) + 1),
            ((121 : ℝ) ^ 2 * (Real.exp (2 * β) - 1)) ^ s := by rw [Finset.mul_sum]
    _ ≤ (121 : ℝ) ^ (2 * (rect l R T).length)
          * (((121 : ℝ) ^ 2 * (Real.exp (2 * β) - 1)) ^ (R * min T (l.val - T))
            / (1 - (121 : ℝ) ^ 2 * (Real.exp (2 * β) - 1))) := by
        gcongr
        exact geom_sum_Ico_le_of_lt_one hy0 (by linarith)
    _ ≤ (121 : ℝ) ^ (2 * (rect l R T).length)
          * (2 * ((121 : ℝ) ^ 2 * (Real.exp (2 * β) - 1)) ^ (R * min T (l.val - T))) := by
        gcongr
        rw [div_le_iff₀ (by linarith)]
        nlinarith [pow_nonneg hy0 (R * min T (l.val - T))]
    _ = _ := by rw [hn]; ring

/-- **The area law for `2T ≤ l`**: the exponent is the area,
`|⟨W(R × T)⟩| ≤ 2 · 121^{4(R + T)} · (121² (e^{2β} − 1))^{R T}`. -/
theorem wilson_rect_area_law_half (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    {β : ℝ} (hβ : 0 < β) {z : g.image} {ω : ℂ} (hz : IsScalar z ω) (hzq : z ^ q = 1)
    (hω : ∀ j : ℤ, ω ^ j = 1 → (q : ℤ) ∣ j) (hsmall : (121 : ℝ) ^ 2 * (Real.exp (2 * β) - 1) ≤ 1 / 2)
    {R T : ℕ} (hR0 : 0 < R) (hR : R ≤ l.val) (hT : 2 * T ≤ l.val) (hT0 : 0 < T) :
    ‖∫ U, wilsonLoop U (rect l R T) ∂wilsonLaw g l β haar‖
      ≤ 2 * (121 : ℝ) ^ (4 * (R + T)) * ((121 : ℝ) ^ 2 * (Real.exp (2 * β) - 1)) ^ (R * T) := by
  have h := wilson_rect_area_law q haar hβ hz hzq hω hsmall hR0 hR (T := T) (by omega)
  rwa [Nat.min_eq_left (by omega)] at h

end AreaLaw

end YangMills.StrongConfinement
