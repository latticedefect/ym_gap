import YMGap.Z2Vacua
import YMGap.Z2Animals

/-!
# Peierls: odd flux through a coordinate torus is rare, uniformly in the size of the torus (2026-11-19)

## Where this comes from

Tom, 2026-11-19, "Yes, prove it" (the two-component counterexample to line A's start). `vacuum_bound` leaves
`log Peven`: the closed plaquette fields at weight `y^{|ω|}` must have even flux through the six coordinate tori with
probability near one, whatever the side `n`. This is the Peierls argument for the vortex sheets of a deconfined
`ℤ/2` field.

## What is here

* `Adj n`: two faces bound a common cube; `nb n`: the `486` candidate neighbours of a face (offsets in `{−1, 0, 1}⁴`,
  any type). `adj_symm`, **`adj_nb`**.
* `comp ω p₀`: the faces of the support of `ω` joined to `p₀` inside it. **`comp_closed`**: on a closed `ω` its
  indicator is closed (the faces of a cube in the support are pairwise adjacent). `comp_conn`.
* **`exists_odd_piece`**: a closed field with odd flux through `torus q 0` contains a connected closed piece with
  odd flux (peel components, induction on the support).
* **`piece_card_ge`**: a closed piece with odd flux meets every translate `torus q t`, so it has at least `n²` faces
  (`flux_invariant`).
* **`oddSum_le`**: `∑_{ω closed, odd} y^{|ω|} ≤ G · closedSum` with `G` the weight of the connected sets through
  the torus of at least `n²` faces; **`G_le`**: `G ≤ 4 C y` for `C y ≤ 1/2`, `C = 486²` (lattice animals).
* **`Peven_ge`**: `1 − 24 C y ≤ Peven n y`, for every `n`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.Z2Torus

open YM YM.Lattice Finset Matrix YangMills.Z2Poisson YangMills.Animals Classical

variable (n : Side)

/-! ## The face graph -/

/-- Two distinct faces of a common cube. -/
def Adj (p p' : Face (Per n)) : Prop := p ≠ p' ∧ ∃ c : Cube n, d2 n c p ≠ 0 ∧ d2 n c p' ≠ 0

lemma adj_symm (p p' : Face (Per n)) : Adj n p p' → Adj n p' p := by
  rintro ⟨h, c, h1, h2⟩; exact ⟨Ne.symm h, c, h2, h1⟩

/-- The candidate offsets. -/
abbrev Cand := (Axis → Fin 3) × PlaqAxes

def offs (o : Axis → Fin 3) : Site n := fun a => ((o a : ℕ) : ZMod n.val) - 1

/-- The candidate neighbours of a face. -/
def nb (p : Face (Per n)) (i : Cand) : Face (Per n) := (p.1 + offs n i.1, i.2)

lemma card_cand : Fintype.card Cand = 486 := by
  simp [Cand, Fintype.card_prod, Fintype.card_fun, card_plaqAxes]

lemma d2_ne_zero {c : Cube n} {p : Face (Per n)} (h : d2 n c p ≠ 0) :
    ∃ ε : ZMod n.val, (ε = 0 ∨ ε = 1) ∧ ∃ j : Axis, p.1 = c.1 + ε • e n j := by
  by_cases h0 : InQ c.2 p.2
  · simp [d2, h0] at h
  · by_cases h1 : p.1 = c.1
    · exact ⟨0, Or.inl rfl, 0, by simp [h1]⟩
    · by_cases h2 : p.1 = c.1 + e n (thirdAx c.2 p.2)
      · exact ⟨1, Or.inr rfl, thirdAx c.2 p.2, by simp [h2]⟩
      · simp [d2, h0, h1, h2] at h

lemma coord_cases {ε : ZMod n.val} (hε : ε = 0 ∨ ε = 1) (j a : Axis) :
    (ε • e n j) a = 0 ∨ (ε • e n j) a = 1 := by
  simp only [Pi.smul_apply, e, Pi.single_apply, smul_eq_mul]
  rcases hε with rfl | rfl <;> split_ifs <;> simp

lemma adj_nb (p p' : Face (Per n)) (h : Adj n p p') : ∃ i : Cand, nb n p i = p' := by
  obtain ⟨-, c, h1, h2⟩ := h
  obtain ⟨ε, hε, j, hj⟩ := d2_ne_zero n h1
  obtain ⟨ε', hε', j', hj'⟩ := d2_ne_zero n h2
  set d : Site n := p'.1 - p.1 with hd
  have hdv : ∀ a, d a = 0 ∨ d a = 1 ∨ d a = -1 := by
    intro a
    have hda : d a = (ε' • e n j') a - (ε • e n j) a := by
      simp only [hd, hj, hj', Pi.sub_apply, Pi.add_apply]; ring
    rcases coord_cases n hε j a with h | h <;> rcases coord_cases n hε' j' a with h' | h' <;>
      rw [hda, h, h'] <;> simp
  let o : Axis → Fin 3 := fun a => if d a = 1 then 2 else if d a = 0 then 1 else 0
  refine ⟨(o, p'.2), ?_⟩
  have ho : offs n o = d := by
    funext a
    show (((o a : Fin 3) : ℕ) : ZMod n.val) - 1 = d a
    by_cases h1 : d a = 1
    · have : o a = 2 := by simp only [o, if_pos h1]
      rw [this, h1, show ((2 : Fin 3) : ℕ) = 2 from rfl]; push_cast; ring
    · by_cases h0 : d a = 0
      · have : o a = 1 := by simp only [o, if_neg h1, if_pos h0]
        rw [this, h0, show ((1 : Fin 3) : ℕ) = 1 from rfl]; push_cast; ring
      · have : o a = 0 := by simp only [o, if_neg h1, if_neg h0]
        have hm : d a = -1 := by
          rcases hdv a with h | h | h
          · exact absurd h h0
          · exact absurd h h1
          · exact h
        rw [this, hm, show ((0 : Fin 3) : ℕ) = 0 from rfl]; push_cast; ring
  simp only [nb, ho, hd, add_sub_cancel]

/-! ## Components of the support -/

def supp (ω : Face (Per n) → ZMod 2) : Finset (Face (Per n)) := univ.filter fun p => ω p ≠ 0

def ind (γ : Finset (Face (Per n))) : Face (Per n) → ZMod 2 := fun p => if p ∈ γ then 1 else 0

lemma ind_supp (ω : Face (Per n) → ZMod 2) : ind n (supp n ω) = ω := by
  funext p
  simp only [ind, supp, mem_filter, mem_univ, true_and]
  rcases zmod2_cases (ω p) with h | h <;> simp [h]

lemma wt_ind (γ : Finset (Face (Per n))) : wt (ind n γ) = γ.card := by
  unfold wt ind
  congr 1
  ext p; simp

/-- The step relation inside a set. -/
def Step (S : Finset (Face (Per n))) (a b : Face (Per n)) : Prop := Adj n a b ∧ a ∈ S ∧ b ∈ S

/-- The faces of `S` joined to `p₀` inside `S`. -/
def comp (S : Finset (Face (Per n))) (p₀ : Face (Per n)) : Finset (Face (Per n)) :=
  S.filter fun p => Relation.ReflTransGen (Step n S) p₀ p

lemma comp_sub (S : Finset (Face (Per n))) (p₀ : Face (Per n)) : comp n S p₀ ⊆ S := filter_subset _ _

lemma mem_comp_self {S : Finset (Face (Per n))} {p₀ : Face (Per n)} (h : p₀ ∈ S) : p₀ ∈ comp n S p₀ :=
  mem_filter.mpr ⟨h, Relation.ReflTransGen.refl⟩

lemma rtg_symm {α : Type*} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail y z _ hyz ih => exact (Relation.ReflTransGen.single (hr y z hyz)).trans ih

lemma comp_conn {S : Finset (Face (Per n))} {p₀ : Face (Per n)} : Conn (Adj n) (comp n S p₀) := by
  have lift : ∀ x, Relation.ReflTransGen (Step n S) p₀ x →
      Relation.ReflTransGen (fun a b => Adj n a b ∧ a ∈ comp n S p₀ ∧ b ∈ comp n S p₀) p₀ x := by
    intro x hx
    induction hx with
    | refl => exact Relation.ReflTransGen.refl
    | @tail y z hy hyz ih =>
      refine ih.tail ⟨hyz.1, mem_filter.mpr ⟨hyz.2.1, hy⟩, mem_filter.mpr ⟨hyz.2.2, hy.tail hyz⟩⟩
  intro p hp p' hp'
  have h1 := lift p (mem_filter.mp hp).2
  have h2 := lift p' (mem_filter.mp hp').2
  have hsym : ∀ a b, (fun a b => Adj n a b ∧ a ∈ comp n S p₀ ∧ b ∈ comp n S p₀) a b →
      (fun a b => Adj n a b ∧ a ∈ comp n S p₀ ∧ b ∈ comp n S p₀) b a := by
    rintro a b ⟨h, ha, hb⟩; exact ⟨adj_symm n a b h, hb, ha⟩
  exact (rtg_symm hsym h1).trans h2

lemma dot_d2_row (c : Cube n) (ω : Face (Per n) → ZMod 2) : (d2 n *ᵥ ω) c = ∑ p, d2 n c p * ω p := rfl

/-- **A component of the support of a closed field is closed.** -/
theorem comp_closed {ω : Face (Per n) → ZMod 2} (hω : d2 n *ᵥ ω = 0) (p₀ : Face (Per n)) :
    d2 n *ᵥ ind n (comp n (supp n ω) p₀) = 0 := by
  funext c
  rw [dot_d2_row, Pi.zero_apply]
  by_cases hex : ∃ p, d2 n c p ≠ 0 ∧ p ∈ comp n (supp n ω) p₀
  · obtain ⟨p, hp, hpc⟩ := hex
    have hall : ∀ p', d2 n c p' * ind n (comp n (supp n ω) p₀) p' = d2 n c p' * ω p' := by
      intro p'
      by_cases hc' : d2 n c p' = 0
      · simp [hc']
      · by_cases hs : ω p' = 0
        · have : p' ∉ comp n (supp n ω) p₀ := fun h =>
            (mem_filter.mp (comp_sub n _ _ h)).2 hs
          simp [ind, this, hs]
        · have hp'S : p' ∈ supp n ω := mem_filter.mpr ⟨mem_univ _, hs⟩
          have hpS : p ∈ supp n ω := comp_sub n _ _ hpc
          have hin : p' ∈ comp n (supp n ω) p₀ := by
            by_cases heq : p = p'
            · exact heq ▸ hpc
            · refine mem_filter.mpr ⟨hp'S, (mem_filter.mp hpc).2.tail ⟨⟨heq, c, hp, hc'⟩, hpS, hp'S⟩⟩
          rcases zmod2_cases (ω p') with h | h
          · exact absurd h hs
          · simp [ind, hin, h]
    rw [sum_congr rfl fun p' _ => hall p', ← dot_d2_row, hω, Pi.zero_apply]
  · push Not at hex
    refine sum_eq_zero fun p' _ => ?_
    by_cases hc' : d2 n c p' = 0
    · simp [hc']
    · simp [ind, hex p' hc']

lemma mem_supp (ω : Face (Per n) → ZMod 2) (p : Face (Per n)) : p ∈ supp n ω ↔ ω p ≠ 0 := by
  simp [supp]

lemma sub_ind_comp (ω : Face (Per n) → ZMod 2) (p₀ : Face (Per n)) :
    supp n (ω - ind n (comp n (supp n ω) p₀)) = supp n ω \ comp n (supp n ω) p₀ := by
  ext p
  rw [mem_sdiff, mem_supp, mem_supp, Pi.sub_apply]
  by_cases hc : p ∈ comp n (supp n ω) p₀
  · have hs : ω p ≠ 0 := (mem_supp n ω p).mp (comp_sub n _ _ hc)
    rcases zmod2_cases (ω p) with h | h
    · exact absurd h hs
    · simp only [ind, if_pos hc, h, sub_self, ne_eq, not_true_eq_false, false_iff, not_and, not_not]
      exact fun _ => hc
  · simp only [ind, if_neg hc, sub_zero, ne_eq]
    exact ⟨fun h => ⟨h, hc⟩, fun h => h.1⟩

/-- **An odd piece**: a closed field with odd flux contains a connected closed piece with odd flux. -/
theorem exists_odd_piece (q : PlaqAxes) : ∀ m : ℕ, ∀ ω : Face (Per n) → ZMod 2, (supp n ω).card = m →
    d2 n *ᵥ ω = 0 → torus n q 0 ⬝ᵥ ω = 1 →
    ∃ γ : Finset (Face (Per n)), Conn (Adj n) γ ∧ γ ⊆ supp n ω ∧ d2 n *ᵥ ind n γ = 0 ∧
      torus n q 0 ⬝ᵥ ind n γ = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro ω hm hω hodd
    obtain ⟨p₀, hp₀⟩ : ∃ p₀, p₀ ∈ supp n ω := by
      by_contra h
      push Not at h
      have : ω = 0 := by
        funext p; by_contra hp; exact h p (mem_filter.mpr ⟨mem_univ _, hp⟩)
      rw [this, dotProduct_zero] at hodd; exact absurd hodd (by decide)
    set γ := comp n (supp n ω) p₀ with hγ
    have hγc := comp_closed n hω p₀
    rcases zmod2_cases (torus n q 0 ⬝ᵥ ind n γ) with h0 | h1
    · set ω' := ω - ind n γ with hω'
      have hω'c : d2 n *ᵥ ω' = 0 := by rw [hω', mulVec_sub, hω, hγc, sub_zero]
      have hω'o : torus n q 0 ⬝ᵥ ω' = 1 := by rw [hω', dotProduct_sub, hodd, h0, sub_zero]
      have hsupp : supp n ω' = supp n ω \ γ := sub_ind_comp n ω p₀
      have hlt : (supp n ω').card < m := by
        rw [hsupp, ← hm]
        exact card_lt_card ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hp₀)).2 (mem_comp_self n hp₀)⟩
      obtain ⟨γ', h1, h2, h3, h4⟩ := ih _ hlt ω' rfl hω'c hω'o
      exact ⟨γ', h1, h2.trans (hsupp ▸ sdiff_subset), h3, h4⟩
    · exact ⟨γ, comp_conn n, comp_sub n _ _, hγc, h1⟩

/-- **The piece meets every translate**, so it has at least `n²` faces. -/
theorem piece_card_ge (q : PlaqAxes) (γ : Finset (Face (Per n))) (hc : d2 n *ᵥ ind n γ = 0)
    (hodd : torus n q 0 ⬝ᵥ ind n γ = 1) : n.val ^ 2 ≤ γ.card := by
  obtain ⟨hA, hB, hAB, hall⟩ := comp_spec q
  have hmeet : ∀ t : Site n, ∃ p ∈ γ, p.2 = q ∧ Plane n q t p.1 := by
    intro t
    have h := flux_invariant n hc q t
    rw [hodd] at h
    rw [dot_torus] at h
    by_contra hno
    push Not at hno
    have : (∑ x : Site n, if Plane n q t x then ind n γ (x, q) else 0) = 0 := by
      refine sum_eq_zero fun x _ => ?_
      split_ifs with hx
      · simp only [ind]; split_ifs with hm
        · exact absurd hx (hno _ hm rfl)
        · rfl
      · rfl
    rw [this] at h; exact absurd h (by decide)
  -- the translates by the two coordinates off `q`
  let tr : ZMod n.val × ZMod n.val → Site n := fun ab =>
    Function.update (Function.update 0 (compA q) ab.1) (compB q) ab.2
  let pick : ZMod n.val × ZMod n.val → Face (Per n) := fun ab => Classical.choose (hmeet (tr ab))
  have hpick : ∀ ab, pick ab ∈ γ ∧ (pick ab).2 = q ∧ Plane n q (tr ab) (pick ab).1 :=
    fun ab => by
      obtain ⟨h1, h2⟩ := Classical.choose_spec (hmeet (tr ab))
      exact ⟨h1, h2⟩
  have hinj : Set.InjOn pick (univ : Finset (ZMod n.val × ZMod n.val)) := by
    rintro ⟨a, b⟩ - ⟨a', b'⟩ - he
    have h1 := (hpick (a, b)).2.2
    have h2 := (hpick (a', b')).2.2
    rw [he] at h1
    have ea := (h1 (compA q) hA).symm.trans (h2 (compA q) hA)
    have eb := (h1 (compB q) hB).symm.trans (h2 (compB q) hB)
    simp only [tr, Function.update_apply, if_neg hAB, ↓reduceIte, if_neg (Ne.symm hAB)] at ea eb
    rw [ea, eb]
  have := card_le_card_of_injOn pick (t := γ) (fun ab _ => (hpick ab).1) hinj
  rw [card_univ, Fintype.card_prod, ZMod.card] at this
  rw [sq]; exact this

/-! ## The Peierls sum -/

lemma supp_sub_ind {ω : Face (Per n) → ZMod 2} {γ : Finset (Face (Per n))} (hγ : γ ⊆ supp n ω) :
    supp n (ω - ind n γ) = supp n ω \ γ := by
  ext p
  rw [mem_sdiff, mem_supp, mem_supp, Pi.sub_apply]
  by_cases hc : p ∈ γ
  · have hs : ω p ≠ 0 := (mem_supp n ω p).mp (hγ hc)
    rcases zmod2_cases (ω p) with h | h
    · exact absurd h hs
    · simp only [ind, if_pos hc, h, sub_self, ne_eq, not_true_eq_false, false_iff, not_and, not_not]
      exact fun _ => hc
  · simp only [ind, if_neg hc, sub_zero, ne_eq]
    exact ⟨fun h => ⟨h, hc⟩, fun h => h.1⟩

lemma wt_eq_card_supp (ω : Face (Per n) → ZMod 2) : wt ω = (supp n ω).card := rfl

/-- The closed fields with odd flux through `torus q 0`. -/
def oddSet (q : PlaqAxes) : Finset (Face (Per n) → ZMod 2) :=
  (closedSet n).filter fun ω => torus n q 0 ⬝ᵥ ω = 1

/-- The connected sets through the torus of type `q` with at least `n²` faces. -/
def bigConn (q : PlaqAxes) : Finset (Finset (Face (Per n))) :=
  univ.filter fun γ => Conn (Adj n) γ ∧ (∃ p ∈ γ, p.2 = q ∧ Plane n q 0 p.1) ∧ n.val ^ 2 ≤ γ.card

/-- Their weight. -/
def G (q : PlaqAxes) (y : ℝ) : ℝ := ∑ γ ∈ bigConn n q, y ^ γ.card

lemma piece_spec (q : PlaqAxes) {ω : Face (Per n) → ZMod 2} (hω : ω ∈ oddSet n q) :
    ∃ γ : Finset (Face (Per n)), γ ∈ bigConn n q ∧ γ ⊆ supp n ω ∧ d2 n *ᵥ ind n γ = 0 := by
  obtain ⟨hcl, hodd⟩ := mem_filter.mp hω
  have hcl' : d2 n *ᵥ ω = 0 := (mem_filter.mp hcl).2
  obtain ⟨γ, hconn, hsub, hγc, hγo⟩ := exists_odd_piece n q _ ω rfl hcl' hodd
  refine ⟨γ, mem_filter.mpr ⟨mem_univ _, hconn, ?_, piece_card_ge n q γ hγc hγo⟩, hsub, hγc⟩
  by_contra hno
  push Not at hno
  have : torus n q 0 ⬝ᵥ ind n γ = 0 := by
    refine sum_eq_zero fun p _ => ?_
    simp only [torus, ind]
    split_ifs with h1 h2
    · exact absurd h1.2 (hno p h2 h1.1)
    · simp
    · simp
    · simp
  rw [this] at hγo; exact absurd hγo (by decide)

set_option maxHeartbeats 1000000 in
/-- **The Peierls injection**: odd closed fields weigh at most `G · closedSum`. -/
theorem oddSum_le (q : PlaqAxes) {y : ℝ} (hy : 0 ≤ y) :
    ∑ ω ∈ oddSet n q, y ^ wt ω ≤ G n q y * closedSum n y := by
  let pc : (Face (Per n) → ZMod 2) → Finset (Face (Per n)) := fun ω =>
    if h : ω ∈ oddSet n q then Classical.choose (piece_spec n q h) else ∅
  have hpc : ∀ ω ∈ oddSet n q, pc ω ∈ bigConn n q ∧ pc ω ⊆ supp n ω ∧ d2 n *ᵥ ind n (pc ω) = 0 := by
    intro ω hω
    simp only [pc, dif_pos hω]
    exact Classical.choose_spec (piece_spec n q hω)
  let φ : (Face (Per n) → ZMod 2) → Finset (Face (Per n)) × (Face (Per n) → ZMod 2) :=
    fun ω => (pc ω, ω - ind n (pc ω))
  have hinj : Set.InjOn φ (oddSet n q : Set _) := by
    intro ω _ ω' _ h
    have h1 : pc ω = pc ω' := congrArg Prod.fst h
    have h2 : ω - ind n (pc ω) = ω' - ind n (pc ω') := congrArg Prod.snd h
    rw [h1] at h2
    exact sub_left_inj.mp h2
  have hmaps : ∀ ω ∈ oddSet n q, φ ω ∈ bigConn n q ×ˢ closedSet n := by
    intro ω hω
    obtain ⟨h1, -, h3⟩ := hpc ω hω
    have hcl : d2 n *ᵥ ω = 0 := (mem_filter.mp (mem_filter.mp hω).1).2
    refine mem_product.mpr ⟨h1, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    rw [mulVec_sub, hcl, h3, sub_zero]
  have hw : ∀ ω ∈ oddSet n q, y ^ wt ω = y ^ (φ ω).1.card * y ^ wt (φ ω).2 := by
    intro ω hω
    obtain ⟨-, h2, -⟩ := hpc ω hω
    show y ^ wt ω = y ^ (pc ω).card * y ^ wt (ω - ind n (pc ω))
    rw [← pow_add, wt_eq_card_supp, wt_eq_card_supp, supp_sub_ind n h2]
    congr 1
    rw [add_comm, card_sdiff_add_card_eq_card h2]
  calc ∑ ω ∈ oddSet n q, y ^ wt ω
      = ∑ ω ∈ oddSet n q, y ^ (φ ω).1.card * y ^ wt (φ ω).2 := sum_congr rfl hw
    _ = ∑ x ∈ (oddSet n q).image φ, y ^ x.1.card * y ^ wt x.2 :=
        (sum_image (f := fun x => y ^ x.1.card * y ^ wt x.2) hinj).symm
    _ ≤ ∑ x ∈ bigConn n q ×ˢ closedSet n, y ^ x.1.card * y ^ wt x.2 := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => by positivity
        intro x hx
        obtain ⟨ω, hω, rfl⟩ := mem_image.mp hx
        exact hmaps ω hω
    _ = G n q y * closedSum n y := by rw [sum_product, G, closedSum, sum_mul_sum]

lemma pow4_le_two_pow_sq (m : ℕ) : m ^ 4 ≤ 2 ^ (m ^ 2) := by
  rcases Nat.lt_or_ge m 4 with h | h
  · interval_cases m <;> norm_num
  · have h1 : m ^ 4 ≤ (2 ^ m) ^ 4 := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 4
    have h2 : (2 ^ m) ^ 4 ≤ 2 ^ (m ^ 2) := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    exact h1.trans h2

/-- **The weight of the big connected sets**: `G ≤ 4 C y` for `C y ≤ 1/2`, `C = 486²`, whatever `n`. -/
theorem G_le (q : PlaqAxes) {y : ℝ} (hy : 0 ≤ y) (hCy : (486 : ℝ) ^ 2 * y ≤ 1 / 2) :
    G n q y ≤ 4 * (486 ^ 2 * y) := by
  set C : ℝ := 486 ^ 2 with hC
  set x : ℝ := C * y with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by linarith
  set T0 : Finset (Face (Per n)) := univ.filter fun p => p.2 = q ∧ Plane n q 0 p.1 with hT0
  let F : Face (Per n) → Finset (Finset (Face (Per n))) := fun p₀ =>
    univ.filter fun γ => Conn (Adj n) γ ∧ p₀ ∈ γ ∧ n.val ^ 2 ≤ γ.card
  -- the union bound
  have h1 : G n q y ≤ ∑ p₀ ∈ T0, ∑ γ ∈ F p₀, y ^ γ.card := by
    have hstep : ∀ γ ∈ bigConn n q, y ^ γ.card ≤ ∑ p₀ ∈ T0, if p₀ ∈ γ then y ^ γ.card else 0 := by
      intro γ hγ
      obtain ⟨-, -, ⟨p, hp, hpq, hpl⟩, -⟩ := mem_filter.mp hγ
      have hpT : p ∈ T0 := mem_filter.mpr ⟨mem_univ _, hpq, hpl⟩
      calc y ^ γ.card = if p ∈ γ then y ^ γ.card else 0 := by rw [if_pos hp]
        _ ≤ _ := single_le_sum (f := fun p₀ => if p₀ ∈ γ then y ^ γ.card else 0)
            (fun _ _ => by split_ifs <;> positivity) hpT
    calc G n q y ≤ ∑ γ ∈ bigConn n q, ∑ p₀ ∈ T0, if p₀ ∈ γ then y ^ γ.card else 0 := sum_le_sum hstep
      _ = ∑ p₀ ∈ T0, ∑ γ ∈ bigConn n q, if p₀ ∈ γ then y ^ γ.card else 0 := sum_comm
      _ ≤ ∑ p₀ ∈ T0, ∑ γ ∈ F p₀, y ^ γ.card := by
        refine sum_le_sum fun p₀ _ => ?_
        rw [← sum_filter]
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
        intro γ hγ
        obtain ⟨hγb, hp₀⟩ := mem_filter.mp hγ
        obtain ⟨-, hconn, -, hcard⟩ := mem_filter.mp hγb
        exact mem_filter.mpr ⟨mem_univ _, hconn, hp₀, hcard⟩
  -- one anchor
  have h2 : ∀ p₀, ∑ γ ∈ F p₀, y ^ γ.card ≤ 2 * x ^ (n.val ^ 2) := by
    intro p₀
    set N := Fintype.card (Face (Per n)) with hN
    have hmaps : ∀ γ ∈ F p₀, γ.card ∈ Ico (n.val ^ 2) (N + 1) := by
      intro γ hγ
      obtain ⟨-, -, -, hc⟩ := mem_filter.mp hγ
      exact mem_Ico.mpr ⟨hc, Nat.lt_succ_of_le (card_le_univ γ)⟩
    rw [← sum_fiberwise_of_maps_to hmaps]
    have hk : ∀ k ∈ Ico (n.val ^ 2) (N + 1),
        ∑ γ ∈ (F p₀).filter (fun γ => γ.card = k), y ^ γ.card ≤ x ^ k := by
      intro k _
      rw [sum_congr rfl fun γ hγ => by rw [(mem_filter.mp hγ).2], sum_const, nsmul_eq_mul]
      have hcnt := card_conn_le (Adj n) (nb n) (adj_symm n) (adj_nb n) p₀ (F p₀)
        (fun γ hγ => ⟨(mem_filter.mp hγ).2.1, (mem_filter.mp hγ).2.2.1⟩) k
      rw [card_cand] at hcnt
      have hc' : (((F p₀).filter fun γ => γ.card = k).card : ℝ) ≤ 486 ^ (2 * k) := by
        have : (486 : ℕ) ^ (2 * (k - 1)) ≤ 486 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast hcnt.trans this
      calc (((F p₀).filter fun γ => γ.card = k).card : ℝ) * y ^ k ≤ 486 ^ (2 * k) * y ^ k :=
            mul_le_mul_of_nonneg_right hc' (by positivity)
        _ = x ^ k := by rw [hx, hC, mul_pow, ← pow_mul]
    calc ∑ k ∈ Ico (n.val ^ 2) (N + 1), ∑ γ ∈ (F p₀).filter (fun γ => γ.card = k), y ^ γ.card
        ≤ ∑ k ∈ Ico (n.val ^ 2) (N + 1), x ^ k := sum_le_sum hk
      _ ≤ x ^ (n.val ^ 2) / (1 - x) := geom_sum_Ico_le_of_lt_one hx0 hx1
      _ ≤ 2 * x ^ (n.val ^ 2) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [pow_nonneg hx0 (n.val ^ 2)]
  -- the anchors
  have hT : (T0.card : ℝ) ≤ n.val ^ 4 := by
    have : T0.card ≤ Fintype.card (Site n) := by
      refine card_le_card_of_injOn (fun p => p.1) (t := univ) (fun _ _ => mem_univ _) ?_
      rintro ⟨a, qa⟩ ha ⟨b, qb⟩ hb hab
      have e1 := (mem_filter.mp ha).2.1
      have e2 := (mem_filter.mp hb).2.1
      simp only at hab e1 e2
      rw [hab, e1, e2]
    rw [site_card] at this; exact_mod_cast this
  have hpow : (n.val : ℝ) ^ 4 * x ^ (n.val ^ 2) ≤ 2 * x := by
    have hn : 1 ≤ n.val ^ 2 := Nat.one_le_pow _ _ n.pos
    have hxle : x ^ (n.val ^ 2) ≤ x * (1 / 2) ^ (n.val ^ 2 - 1) := by
      rw [show n.val ^ 2 = (n.val ^ 2 - 1) + 1 by omega, pow_succ, mul_comm]
      simp only [Nat.add_sub_cancel]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 (by linarith) _) hx0
    have h24 : ((n.val : ℝ) ^ 4) ≤ 2 ^ (n.val ^ 2) := by exact_mod_cast pow4_le_two_pow_sq n.val
    have e : (2 : ℝ) ^ (n.val ^ 2) * (1 / 2) ^ (n.val ^ 2 - 1) = 2 := by
      rw [show n.val ^ 2 = (n.val ^ 2 - 1) + 1 by omega, pow_succ]
      simp only [Nat.add_sub_cancel]
      rw [mul_comm, ← mul_assoc, ← mul_pow]; norm_num
    calc (n.val : ℝ) ^ 4 * x ^ (n.val ^ 2) ≤ 2 ^ (n.val ^ 2) * (x * (1 / 2) ^ (n.val ^ 2 - 1)) :=
          mul_le_mul h24 hxle (by positivity) (by positivity)
      _ = x * (2 ^ (n.val ^ 2) * (1 / 2) ^ (n.val ^ 2 - 1)) := by ring
      _ = 2 * x := by rw [e]; ring
  calc G n q y ≤ ∑ p₀ ∈ T0, ∑ γ ∈ F p₀, y ^ γ.card := h1
    _ ≤ ∑ _p₀ ∈ T0, 2 * x ^ (n.val ^ 2) := sum_le_sum fun p₀ _ => h2 p₀
    _ = T0.card * (2 * x ^ (n.val ^ 2)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ n.val ^ 4 * (2 * x ^ (n.val ^ 2)) := mul_le_mul_of_nonneg_right hT (by positivity)
    _ = 2 * ((n.val : ℝ) ^ 4 * x ^ (n.val ^ 2)) := by ring
    _ ≤ 2 * (2 * x) := by linarith
    _ = 4 * (486 ^ 2 * y) := by rw [hx, hC]; ring

/-- **Peierls**: the closed fields have even flux through all six tori with probability at least `1 − 24 C y`,
whatever `n`. -/
theorem Peven_ge {y : ℝ} (hy : 0 < y) (hCy : (486 : ℝ) ^ 2 * y ≤ 1 / 2) :
    1 - 24 * (486 ^ 2 * y) ≤ Peven n y := by
  have hcl := closedSum_pos n hy
  have hsplit : closedSum n y = evenSum n y + ∑ ω ∈ (closedSet n).filter (fun ω => ¬ AllEven n ω), y ^ wt ω := by
    rw [closedSum, evenSum, sum_filter_add_sum_filter_not]
  have hodd : ∑ ω ∈ (closedSet n).filter (fun ω => ¬ AllEven n ω), y ^ wt ω
      ≤ ∑ q : PlaqAxes, ∑ ω ∈ oddSet n q, y ^ wt ω := by
    have hstep : ∀ ω ∈ (closedSet n).filter (fun ω => ¬ AllEven n ω),
        y ^ wt ω ≤ ∑ q : PlaqAxes, if ω ∈ oddSet n q then y ^ wt ω else 0 := by
      intro ω hω
      obtain ⟨hc, hne⟩ := mem_filter.mp hω
      simp only [AllEven, not_forall] at hne
      obtain ⟨q, hq⟩ := hne
      have hq1 : torus n q 0 ⬝ᵥ ω = 1 := by
        rcases zmod2_cases (torus n q 0 ⬝ᵥ ω) with h | h
        · exact absurd h hq
        · exact h
      have hmem : ω ∈ oddSet n q := mem_filter.mpr ⟨hc, hq1⟩
      calc y ^ wt ω = if ω ∈ oddSet n q then y ^ wt ω else 0 := by rw [if_pos hmem]
        _ ≤ _ := single_le_sum (f := fun q => if ω ∈ oddSet n q then y ^ wt ω else 0)
            (fun _ _ => by split_ifs <;> positivity) (mem_univ q)
    calc _ ≤ ∑ ω ∈ (closedSet n).filter (fun ω => ¬ AllEven n ω),
          ∑ q : PlaqAxes, (if ω ∈ oddSet n q then y ^ wt ω else 0) := sum_le_sum hstep
      _ = ∑ q : PlaqAxes, ∑ ω ∈ (closedSet n).filter (fun ω => ¬ AllEven n ω),
          (if ω ∈ oddSet n q then y ^ wt ω else 0) := sum_comm
      _ ≤ ∑ q : PlaqAxes, ∑ ω ∈ oddSet n q, y ^ wt ω := by
        refine sum_le_sum fun q _ => ?_
        rw [← sum_filter]
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
        intro ω hω
        exact (mem_filter.mp hω).2
  have hbound : ∑ q : PlaqAxes, ∑ ω ∈ oddSet n q, y ^ wt ω ≤ 24 * (486 ^ 2 * y) * closedSum n y := by
    calc ∑ q : PlaqAxes, ∑ ω ∈ oddSet n q, y ^ wt ω ≤ ∑ q : PlaqAxes, G n q y * closedSum n y :=
          sum_le_sum fun q _ => oddSum_le n q hy.le
      _ ≤ ∑ _q : PlaqAxes, 4 * (486 ^ 2 * y) * closedSum n y :=
          sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (G_le n q hy.le hCy) hcl.le
      _ = 24 * (486 ^ 2 * y) * closedSum n y := by rw [sum_const, card_univ, card_plaqAxes]; ring
  rw [Peven, le_div_iff₀ hcl]
  linarith

end YangMills.Z2Torus
