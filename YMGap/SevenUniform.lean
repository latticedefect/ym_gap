import YMGap.SevenNonzero
import YM.Push.ABSOLUTE_SUMS.Animals

/-!
# The term of order seven with a constant uniform in the volume (2026-11-18)

## Where this comes from

Tom, 2026-11-18: "now make the constant uniform in the volume".

`YMGap/SevenTerm.lean` gives `|⟨φ(hol γ)⟩_s − ∫ φ − (−s/2)^k termA| ≤ K |s|^{k+1}` with `K` growing exponentially in
the number of plaquettes of the region (`abs_tilt_sub_term_le`): it expands the whole weight over all sets of
plaquettes. This file removes the growth.

## The argument

* **The part of a set of plaquettes linked to the word.** For a set `A`, `cl A` is the set of its plaquettes joined
  to the word by a chain in `A`, each sharing a link with the next, the first sharing a link with the word. The
  rest, `A \ cl A`, shares no link with `cl A` or with the word (`sdiff_cl_subset_Q`); `cl (cl A) = cl A`; and a set
  `K` with `cl K = K` and any set `A₁` of plaquettes clear of `K` and of the word have `cl (K ∪ A₁) = K`
  (`cl_union`). So every set of plaquettes is, in one way, a linked set and a clear set (`sum_regroup`).
* **The clear part factors out** of the Haar integral (`integral_mul_ignores`, from `kinStep_mul` at zero
  temporal coupling), and summed over the clear sets it gives the partition function of the plaquettes clear of
  `K`: `⟨ψ⟩ = Σ_{K linked} w(K) · Z(Q_K) / Z`.
* **The ratio** `Z(Q_K) / Z` lies between `e^{∓|s|M m/2}`, `m` the number of plaquettes not clear of `K`: the
  weights are positive, and each missing factor `e^{−s v_p/2}` lies between `e^{∓|s|M/2}`. No volume enters.
* **The count.** The linked sets of `n` plaquettes, with the word as a root, are linked sets of `n + 1` vertices
  of a graph of degree at most `D'`; there are at most `(D'²)^{n+1}` of them (their
  `YM.Push.AbsoluteSums.Animals.animals`, by spanning walks).
* So the sets of fewer than `k` plaquettes give nothing (no closed subset), those of `k` give the term of order `k`
  up to `O(|s|^{k+1})`, and the larger ones a geometric tail of order `|s|^{k+1}`, all with constants that depend on
  `M`, `Mφ`, `k`, the number `T` of plaquettes touching the word and the number `D` of plaquettes meeting a
  plaquette, and not on the region.

## What is here

* `lnk`, `Adj`, `Touch`, `Step`, `Reach`, **`cl`**, `Qset`, `linked`; `cl_cl`, **`sdiff_cl_subset_Q`**,
  **`cl_union`**, **`sum_regroup`**: the decomposition of a set of plaquettes into its linked and clear parts.
* `nbr`, `root`, `linked_root`, **`card_linked_le`**: the count of the linked sets of `n` plaquettes,
  `≤ (D'²)^{n+1}`, by their `YM.Push.AbsoluteSums.Animals.animals`.
* **`integral_mul_ignores`**, **`integral_split`**: the clear part factors out of the Haar integral. `Zp` (the
  partition function of a set of plaquettes), `Zp_pos`, `Zp_ratio`, **`ratio_bound`**.
* `deg`, `lam`, `Kunif`, `card_sdiff_Q_le`, `geom_tail`; **`abs_tilt_sub_term_le_uniform`**: for any finite family
  of plaquettes and links, if every closed set has at least `k` plaquettes, at most `T` plaquettes touch the word and
  at most `D` meet any plaquette, then for `|s| ≤ 1`, `|s| M ≤ 2`, `|s| · lam M T D ≤ 1/2`:
  `|⟨φ(hol γ)⟩_s − ∫ φ − (−s/2)^k termA| ≤ Kunif M Mφ k T D · |s|^{k+1}`.
* In a finite region of `ℤ⁴`: `length_around`, `card_on_link_le` (a link is on at most six plaquettes),
  **`card_touch_le`** (at most 72 plaquettes touch the coarse loop), **`card_adj_le`** (at most 24 meet a
  plaquette); **`coarse_seven_term_uniform`**: `SevenTerm.coarse_seven_term` with a constant and a radius that do not
  depend on `L` or `F`; **`coarse_loop_seven_uniform_of`**, **`coarse_loop_seven_uniform_su`** (`SU(N)`, `N ≥ 3`),
  **`coarse_loop_seven_uniform_su2`**, **`coarse_loop_seven_uniform_u`** (`U(N)`, `N ≥ 1`): the tilted mean of `ret`
  on the coarse loop is `(s/2)⁷ · #(closed sets of seven) · c + O(|s|⁸)`, the `O` uniform in the volume.

## What is not here

* **Good constants.** For the coarse loop with the Wilson price (`M = 2`, `Mφ = 1`, `T = 72`, `D = 24`) the radius
  is `|s| ≤ 1/(2λ)` with `λ = lam 2 72 24 = 72² e · e^{25} ≈ 1.0 · 10¹⁵`, and `Kunif 2 1 7 72 24 ≈ 4.3 · 10¹⁵⁵`: the
  animal count with the word as a vertex of degree 72, and the exponents bounded with `|s| ≤ 1`. The order-seven
  term dominates the remainder only for `|s|` below about `10⁻¹⁶⁰`. Uniform, not sharp.
* **Not built on the cluster bound of this folder.** `cluster_bound` (`ClusterBound.lean`) and `covariance_bound`
  (`Clustering.lean`) (2026-11-15) bound covariances of `wilsonLaw` on their torus uniformly in the volume, one
  plaquette at a time, with `κ ≤ 21` (`PlaquetteCount`), for `|β| < 3.9 · 10⁻³`, with no counting of connected sets.
  They bound a covariance; they do not give a mean to a fixed order with its coefficient, and they are on their torus,
  not on a region of `ℤ⁴`. Their recursion, carried to this expansion, is `YMGap/SevenTree.lean`: radius `1/452`,
  constant `≈ 4.3 · 10²¹`.
* The Haar kinetic law only (zero temporal coupling); one half-step; no infinite-volume limit is stated (the
  uniformity is what one would need for it).
* Nothing on the levels below their reference coupling, nor on `WordLossContraction`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.SevenUniform

open MeasureTheory YM Function Relation
open YangMills.LatticeLetter YangMills.KineticDoeblin YangMills.SliceTensor YangMills.WordHolonomy
open YangMills.WordHalfStep YangMills.SpatialFirstOrder YangMills.SpatialCluster YangMills.SpatialClosedSet
open YangMills.SevenTerm
open scoped BigOperators

/-! ### The part of a set of plaquettes linked to the word -/

section combinatorics

open Classical

variable {ι I : Type*} [DecidableEq ι] (π : I → List (ι × Bool)) (γ : List (ι × Bool))

/-- The links of a plaquette. -/
def lnk (p : I) : Finset ι := ((π p).map Prod.fst).toFinset

/-- Two plaquettes share a link. -/
def Adj (p q : I) : Prop := (lnk π p ∩ lnk π q).Nonempty

/-- A plaquette shares a link with the word. -/
def Touch (p : I) : Prop := (lnk π p ∩ (γ.map Prod.fst).toFinset).Nonempty

/-- One step of a chain inside `A`. -/
def Step (A : Finset I) (a b : I) : Prop := a ∈ A ∧ b ∈ A ∧ Adj π a b

/-- `p` is joined to the word by a chain inside `A`. -/
def Reach (A : Finset I) (p : I) : Prop := ∃ q ∈ A, Touch π γ q ∧ ReflTransGen (Step π A) q p

/-- **The part of `A` linked to the word.** -/
def cl (A : Finset I) : Finset I := A.filter (Reach π γ A)

/-- The plaquettes clear of `K` and of the word. -/
def Qset [Fintype I] (K : Finset I) : Finset I :=
  Finset.univ.filter fun p => p ∉ K ∧ ¬ Touch π γ p ∧ ∀ q ∈ K, ¬ Adj π p q

variable {π γ}

lemma adj_comm {p q : I} : Adj π p q ↔ Adj π q p := by
  unfold Adj
  rw [Finset.inter_comm]

lemma cl_subset (A : Finset I) : cl π γ A ⊆ A := Finset.filter_subset _ _

lemma mem_of_reflTransGen {A : Finset I} {q p : I} (hq : q ∈ A) (h : ReflTransGen (Step π A) q p) : p ∈ A := by
  induction h with
  | refl => exact hq
  | tail _ hs _ => exact hs.2.1

lemma step_mono {A B : Finset I} (hAB : A ⊆ B) {a b : I} (h : Step π A a b) : Step π B a b :=
  ⟨hAB h.1, hAB h.2.1, h.2.2⟩

/-- `cl (cl A) = cl A`. -/
lemma cl_cl (A : Finset I) : cl π γ (cl π γ A) = cl π γ A := by
  apply Finset.Subset.antisymm (cl_subset _)
  intro p hp
  have hp' := hp
  simp only [cl, Finset.mem_filter] at hp'
  obtain ⟨hpA, q, hqA, hqT, hqp⟩ := hp'
  have hqcl : q ∈ cl π γ A := Finset.mem_filter.mpr ⟨hqA, q, hqA, hqT, ReflTransGen.refl⟩
  have key : ∀ x, ReflTransGen (Step π A) q x → ReflTransGen (Step π (cl π γ A)) q x := by
    intro x hx
    induction hx with
    | refl => exact ReflTransGen.refl
    | tail h hs ih =>
      rename_i b c
      have hb : b ∈ cl π γ A := Finset.mem_filter.mpr ⟨hs.1, q, hqA, hqT, h⟩
      have hc : c ∈ cl π γ A := Finset.mem_filter.mpr ⟨hs.2.1, q, hqA, hqT, h.tail hs⟩
      exact ih.tail ⟨hb, hc, hs.2.2⟩
  exact Finset.mem_filter.mpr ⟨hp, q, hqcl, hqT, key p hqp⟩

/-- **The rest of `A` is clear of its linked part and of the word.** -/
lemma sdiff_cl_subset_Q [Fintype I] (A : Finset I) : A \ cl π γ A ⊆ Qset π γ (cl π γ A) := by
  intro p hp
  obtain ⟨hpA, hpcl⟩ := Finset.mem_sdiff.mp hp
  have hnr : ¬ Reach π γ A p := fun h => hpcl (Finset.mem_filter.mpr ⟨hpA, h⟩)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpcl, fun ht => hnr ⟨p, hpA, ht, ReflTransGen.refl⟩, ?_⟩
  intro q hq hadj
  obtain ⟨hqA, r, hrA, hrT, hrq⟩ := Finset.mem_filter.mp hq
  exact hnr ⟨r, hrA, hrT, hrq.tail ⟨hqA, hpA, adj_comm.mp hadj⟩⟩

/-- **A linked set and a clear set: the linked part of their union is the linked set.** -/
lemma cl_union [Fintype I] {K A₁ : Finset I} (hK : cl π γ K = K) (hA : A₁ ⊆ Qset π γ K) :
    cl π γ (K ∪ A₁) = K := by
  have hQ : ∀ p ∈ A₁, p ∉ K ∧ ¬ Touch π γ p ∧ ∀ q ∈ K, ¬ Adj π p q := fun p hp =>
    (Finset.mem_filter.mp (hA hp)).2
  ext p
  constructor
  · intro hp
    obtain ⟨-, q, hq, hqT, hqp⟩ := Finset.mem_filter.mp hp
    have hqK : q ∈ K := by
      rcases Finset.mem_union.mp hq with h | h
      · exact h
      · exact absurd hqT (hQ q h).2.1
    have key : ∀ x, ReflTransGen (Step π (K ∪ A₁)) q x → x ∈ K := by
      intro x hx
      induction hx with
      | refl => exact hqK
      | tail hr hs ih =>
        rename_i b c
        rcases Finset.mem_union.mp hs.2.1 with h | h
        · exact h
        · exact absurd (adj_comm.mp hs.2.2) ((hQ c h).2.2 b ih)
    exact key p hqp
  · intro hp
    have hp' : p ∈ cl π γ K := by rw [hK]; exact hp
    obtain ⟨-, q, hq, hqT, hqp⟩ := Finset.mem_filter.mp hp'
    refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hp, q, Finset.mem_union_left _ hq, hqT, ?_⟩
    exact ReflTransGen.mono (fun a b h => step_mono Finset.subset_union_left h) _ _ hqp

/-- The linked sets. -/
def linked [Fintype I] : Finset (Finset I) := (Finset.univ : Finset I).powerset.filter fun K => cl π γ K = K

variable (π γ) in
/-- **Every set of plaquettes is, in one way, a linked set and a clear set.** -/
lemma sum_regroup [Fintype I] {β : Type*} [AddCommMonoid β] (Fs : Finset I → β) :
    ∑ A ∈ (Finset.univ : Finset I).powerset, Fs A
      = ∑ K ∈ linked (π := π) (γ := γ), ∑ A₁ ∈ (Qset π γ K).powerset, Fs (K ∪ A₁) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun A => ⟨cl π γ A, A \ cl π γ A⟩) (fun x => x.1 ∪ x.2) ?_ ?_ ?_ ?_ ?_
  · intro A _
    simp only [Finset.mem_sigma, linked, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨⟨Finset.subset_univ _, cl_cl A⟩, sdiff_cl_subset_Q A⟩
  · intro x _
    exact Finset.mem_powerset.mpr (Finset.subset_univ _)
  · intro A _
    exact Finset.union_sdiff_of_subset (cl_subset A)
  · intro x hx
    obtain ⟨hK, hA⟩ := Finset.mem_sigma.mp hx
    have hK' : cl π γ x.1 = x.1 := (Finset.mem_filter.mp hK).2
    have hA' : x.2 ⊆ Qset π γ x.1 := Finset.mem_powerset.mp hA
    have hdisj : Disjoint x.1 x.2 := Finset.disjoint_right.mpr fun p hp => (Finset.mem_filter.mp (hA' hp)).2.1
    have e1 : cl π γ (x.1 ∪ x.2) = x.1 := cl_union hK' hA'
    show (⟨cl π γ (x.1 ∪ x.2), (x.1 ∪ x.2) \ cl π γ (x.1 ∪ x.2)⟩ : Σ _ : Finset I, Finset I) = x
    rw [e1, Finset.union_sdiff_cancel_left hdisj]
  · intro A _
    show Fs A = Fs (cl π γ A ∪ A \ cl π γ A)
    rw [Finset.union_sdiff_of_subset (cl_subset A)]

end combinatorics

/-! ### The count of linked sets, by their spanning walks -/

section count

open Classical

variable {ι I : Type*} [DecidableEq ι] [Fintype I] (π : I → List (ι × Bool)) (γ : List (ι × Bool))

/-- The graph of the plaquettes and the word: the word (`none`) is joined to the plaquettes that touch it, and two
plaquettes are joined when they share a link. -/
def nbr : Option I → Finset (Option I)
  | none => (Finset.univ.filter fun q => Touch π γ q).map Function.Embedding.some
  | some p => (Finset.univ.filter fun q => Adj π p q).map Function.Embedding.some
      ∪ (if Touch π γ p then {none} else ∅)

lemma some_mem_nbr_none (q : I) : some q ∈ nbr π γ none ↔ Touch π γ q := by
  simp [nbr]

lemma none_not_mem_nbr_none : none ∉ nbr π γ none := by
  simp [nbr]

lemma some_mem_nbr_some (p q : I) : some q ∈ nbr π γ (some p) ↔ Adj π p q := by
  by_cases h : Touch π γ p <;> simp [nbr, h]

lemma none_mem_nbr_some (p : I) : none ∈ nbr π γ (some p) ↔ Touch π γ p := by
  by_cases h : Touch π γ p <;> simp [nbr, h]

lemma nbr_symm {x y : Option I} (h : x ∈ nbr π γ y) : y ∈ nbr π γ x := by
  cases x with
  | none =>
    cases y with
    | none => exact absurd h (none_not_mem_nbr_none π γ)
    | some q => exact (some_mem_nbr_none π γ q).mpr ((none_mem_nbr_some π γ q).mp h)
  | some p =>
    cases y with
    | none => exact (none_mem_nbr_some π γ p).mpr ((some_mem_nbr_none π γ p).mp h)
    | some q => exact (some_mem_nbr_some π γ p q).mpr (adj_comm.mp ((some_mem_nbr_some π γ q p).mp h))

lemma card_nbr_le {T D : ℕ} (hT : (Finset.univ.filter fun q => Touch π γ q).card ≤ T)
    (hD : ∀ p, (Finset.univ.filter fun q => Adj π p q).card ≤ D) (x : Option I) :
    (nbr π γ x).card ≤ max T (D + 1) := by
  cases x with
  | none =>
    simp only [nbr, Finset.card_map]
    exact hT.trans (le_max_left _ _)
  | some p =>
    simp only [nbr]
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_map]
    have h1 : (if Touch π γ p then ({none} : Finset (Option I)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have := hD p
    omega

omit [DecidableEq ι] [Fintype I] in
lemma rtg_symm {α : Type*} {r : α → α → Prop} (h : ∀ a b, r a b → r b a) {a b : α}
    (hab : ReflTransGen r a b) : ReflTransGen r b a := by
  induction hab with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact (ReflTransGen.single (h _ _ hbc)).trans ih

/-- The linked set with the word as a root. -/
def root (K : Finset I) : Finset (Option I) := insert none (K.map Function.Embedding.some)

omit [Fintype I] in
lemma card_root (K : Finset I) : (root K).card = K.card + 1 := by
  unfold root
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]

omit [Fintype I] in
lemma root_injective : Function.Injective (root (I := I)) := by
  intro K K' h
  ext p
  have e : some p ∈ root K ↔ some p ∈ root K' := by rw [h]
  simpa [root] using e

/-- **A linked set, rooted at the word, is linked in the graph** (their `Animals.Linked`). -/
lemma linked_root {K : Finset I} (hK : cl π γ K = K) :
    YM.Push.AbsoluteSums.Animals.Linked (nbr π γ) (root K) := by
  set R : Option I → Option I → Prop := fun a b => a ∈ root K ∧ b ∈ root K ∧ b ∈ nbr π γ a with hR
  have hsymm : ∀ a b, R a b → R b a := fun a b h => ⟨h.2.1, h.1, nbr_symm π γ h.2.2⟩
  have hnone : none ∈ root K := Finset.mem_insert_self _ _
  have hsome : ∀ p ∈ K, some p ∈ root K := fun p hp =>
    Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hp)
  have hfrom : ∀ x ∈ root K, ReflTransGen R none x := by
    intro x hx
    cases x with
    | none => exact ReflTransGen.refl
    | some p =>
      have hp : p ∈ K := by simpa [root] using hx
      have hp' : p ∈ cl π γ K := by rw [hK]; exact hp
      obtain ⟨-, q, hq, hqT, hqp⟩ := Finset.mem_filter.mp hp'
      have h1 : ReflTransGen R none (some q) :=
        ReflTransGen.single ⟨hnone, hsome q hq, (some_mem_nbr_none π γ q).mpr hqT⟩
      have h2 : ReflTransGen R (some q) (some p) :=
        ReflTransGen.lift some (fun a b (h : Step π K a b) =>
          (⟨hsome a h.1, hsome b h.2.1, (some_mem_nbr_some π γ a b).mpr h.2.2⟩ : R (some a) (some b))) _ _ hqp
      exact h1.trans h2
  intro i hi j hj
  exact (rtg_symm hsymm (hfrom i hi)).trans (hfrom j hj)

/-- **The number of linked sets of `n` plaquettes** is at most `(D'²)^{n+1}`, `D' = max T (D + 1)`, with `T` the
number of plaquettes that touch the word and `D` the number that meet a plaquette. -/
theorem card_linked_le {T D : ℕ} (hT : (Finset.univ.filter fun q => Touch π γ q).card ≤ T)
    (hD : ∀ p, (Finset.univ.filter fun q => Adj π p q).card ≤ D) (n : ℕ) :
    ((linked (π := π) (γ := γ)).filter fun K => K.card = n).card ≤ ((max T (D + 1)) ^ 2) ^ (n + 1) := by
  have h := YM.Push.AbsoluteSums.Animals.animals (nbr π γ) (fun h => nbr_symm π γ h)
    (le_trans (by omega) (le_max_right T (D + 1))) (card_nbr_le π γ hT hD)
    (((linked (π := π) (γ := γ)).filter fun K => K.card = n).image root) {none} (n + 1) (by
      intro a ha
      obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hKl, hKn⟩ := Finset.mem_filter.mp hK
      refine ⟨by rw [card_root, hKn], linked_root π γ (Finset.mem_filter.mp hKl).2, none,
        Finset.mem_insert_self _ _, Finset.mem_singleton_self _⟩)
  rw [Finset.card_image_of_injective _ root_injective, Finset.card_singleton, one_mul] at h
  exact h

end count

/-! ### The Haar integral: the clear part factors out -/

section measure

open Classical

variable (G : Gauge) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Under the Haar law, functions of disjoint sets of links are independent** (`kinStep_mul` at zero temporal
coupling). -/
lemma integral_mul_ignores (S : Set ι) {f g : (ι → G.El) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfS : ∀ u, u ∉ S → Ignores G f u) (hgS : ∀ u, u ∈ S → Ignores G g u) :
    ∫ Y, f Y * g Y ∂(law G ι) = (∫ Y, f Y ∂(law G ι)) * ∫ Y, g Y ∂(law G ι) := by
  have h := kinStep_mul G le_rfl S hf hg hfS hgS (fun _ => 1)
  simpa only [kinStep_zero] using h

omit [Fintype ι] in
lemma not_mem_lnk {I : Type*} {π : I → List (ι × Bool)} {p : I} {u : ι} (h : u ∉ lnk π p) :
    ∀ r ∈ π p, r.1 ≠ u :=
  fun r hr hru => h (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, hru⟩))

omit [Fintype ι] in
lemma ignores_prod {I : Type*} (π : I → List (ι × Bool)) (g : I → G.El → ℝ) (A : Finset I) {u : ι}
    (h : ∀ p ∈ A, u ∉ lnk π p) : Ignores G (fun Y => ∏ p ∈ A, g p (hol G (π p) Y)) u := by
  intro X x
  refine Finset.prod_congr rfl fun p hp => ?_
  show g p (hol G (π p) (update X u x)) = g p (hol G (π p) X)
  rw [hol_update_of_ne G (π p) (not_mem_lnk (h p hp))]

omit [Fintype ι] in
lemma ignores_word (γ : List (ι × Bool)) (ψ : G.El → ℝ) {u : ι} (h : u ∉ (γ.map Prod.fst).toFinset) :
    Ignores G (fun Y => ψ (hol G γ Y)) u := by
  intro X x
  show ψ (hol G γ (update X u x)) = ψ (hol G γ X)
  rw [hol_update_of_ne G γ (fun r hr hru => h (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, hru⟩)))]

omit [Fintype ι] in
lemma ignores_mul {f g : (ι → G.El) → ℝ} {u : ι} (hf : Ignores G f u) (hg : Ignores G g u) :
    Ignores G (fun Y => f Y * g Y) u := fun X x => by
  show f (update X u x) * g (update X u x) = f X * g X
  rw [hf X x, hg X x]

/-- **The clear part factors out of the Haar integral.** -/
theorem integral_split {I : Type*} [Fintype I] (π : I → List (ι × Bool)) (g : I → G.El → ℝ)
    (hg : ∀ p, Continuous (g p)) {ψ : G.El → ℝ} (hψ : Continuous ψ) (γ : List (ι × Bool)) (K A₁ : Finset I)
    (hA : A₁ ⊆ Qset π γ K) :
    ∫ Y, (∏ p ∈ K ∪ A₁, g p (hol G (π p) Y)) * ψ (hol G γ Y) ∂(law G ι)
      = (∫ Y, (∏ p ∈ K, g p (hol G (π p) Y)) * ψ (hol G γ Y) ∂(law G ι))
        * ∫ Y, ∏ p ∈ A₁, g p (hol G (π p) Y) ∂(law G ι) := by
  have hQ : ∀ p ∈ A₁, p ∉ K ∧ ¬ Touch π γ p ∧ ∀ q ∈ K, ¬ Adj π p q := fun p hp =>
    (Finset.mem_filter.mp (hA hp)).2
  have hdisj : Disjoint K A₁ := Finset.disjoint_right.mpr fun p hp => (hQ p hp).1
  have hc : ∀ A : Finset I, Continuous fun Y : ι → G.El => ∏ p ∈ A, g p (hol G (π p) Y) := fun A =>
    continuous_finsetProd _ fun p _ => (hg p).comp (continuous_hol G (π p))
  have e : ∀ Y : ι → G.El, (∏ p ∈ K ∪ A₁, g p (hol G (π p) Y)) * ψ (hol G γ Y)
      = ((∏ p ∈ K, g p (hol G (π p) Y)) * ψ (hol G γ Y)) * ∏ p ∈ A₁, g p (hol G (π p) Y) := fun Y => by
    rw [Finset.prod_union hdisj]
    ring
  simp_rw [e]
  refine integral_mul_ignores G {u | u ∈ (γ.map Prod.fst).toFinset ∨ ∃ q ∈ K, u ∈ lnk π q}
    ((hc K).mul (hψ.comp (continuous_hol G γ))) (hc A₁) ?_ ?_
  · intro u hu
    simp only [Set.mem_setOf_eq, not_or, not_exists, not_and] at hu
    exact ignores_mul G (ignores_prod G π g K fun q hq => hu.2 q hq) (ignores_word G γ ψ hu.1)
  · intro u hu
    refine ignores_prod G π g A₁ fun p hp hup => ?_
    rcases hu with hγu | ⟨q, hq, huq⟩
    · exact (hQ p hp).2.1 ⟨u, Finset.mem_inter.mpr ⟨hup, hγu⟩⟩
    · exact (hQ p hp).2.2 q hq ⟨u, Finset.mem_inter.mpr ⟨hup, huq⟩⟩

/-- The partition function of a set of plaquettes. -/
def Zp {I : Type*} (v : I → G.El → ℝ) (π : I → List (ι × Bool)) (s : ℝ) (P : Finset I) : ℝ :=
  ∫ Y, ∏ p ∈ P, Real.exp (-s * v p (hol G (π p) Y) / 2) ∂(law G ι)

omit [Fintype ι] [DecidableEq ι] in
lemma prod_exp_mem {I : Type*} (v : I → G.El → ℝ) {M : ℝ} (hM : ∀ p y, |v p y| ≤ M)
    (π : I → List (ι × Bool)) (s : ℝ) (P : Finset I) (Y : ι → G.El) :
    Real.exp (-(|s| * M * P.card / 2)) ≤ ∏ p ∈ P, Real.exp (-s * v p (hol G (π p) Y) / 2) ∧
      ∏ p ∈ P, Real.exp (-s * v p (hol G (π p) Y) / 2) ≤ Real.exp (|s| * M * P.card / 2) := by
  have hx : ∀ p, |-s * v p (hol G (π p) Y) / 2| ≤ |s| * M / 2 := fun p => by
    rw [abs_div, abs_mul, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have := mul_le_mul_of_nonneg_left (hM p (hol G (π p) Y)) (abs_nonneg s)
    linarith
  rw [← Real.exp_sum]
  have hsum : |∑ p ∈ P, -s * v p (hol G (π p) Y) / 2| ≤ |s| * M * P.card / 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ p ∈ P, |-s * v p (hol G (π p) Y) / 2| ≤ ∑ _p ∈ P, |s| * M / 2 := Finset.sum_le_sum fun p _ => hx p
      _ = |s| * M * P.card / 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  constructor
  · exact Real.exp_le_exp.mpr (by linarith [neg_abs_le (∑ p ∈ P, -s * v p (hol G (π p) Y) / 2)])
  · exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) hsum)

omit [Fintype ι] [DecidableEq ι] in
lemma continuous_prod_exp {I : Type*} (v : I → G.El → ℝ) (hv : ∀ p, Continuous (v p))
    (π : I → List (ι × Bool)) (s : ℝ) (P : Finset I) :
    Continuous fun Y : ι → G.El => ∏ p ∈ P, Real.exp (-s * v p (hol G (π p) Y) / 2) :=
  continuous_finsetProd _ fun p _ =>
    Real.continuous_exp.comp ((continuous_const.mul ((hv p).comp (continuous_hol G (π p)))).div_const 2)

omit [DecidableEq ι] in
lemma Zp_pos {I : Type*} (v : I → G.El → ℝ) (hv : ∀ p, Continuous (v p)) {M : ℝ} (hM : ∀ p y, |v p y| ≤ M)
    (π : I → List (ι × Bool)) (s : ℝ) (P : Finset I) : 0 < Zp G v π s P := by
  unfold Zp
  have h := integral_mono (μ := law G ι) (integrable_const (Real.exp (-(|s| * M * P.card / 2))))
    (integrable_compact _ (continuous_prod_exp G v hv π s P)) fun Y => (prod_exp_mem G v hM π s P Y).1
  simp only [integral_const, smul_eq_mul] at h
  rw [show (law G ι).real Set.univ = 1 by simp, one_mul] at h
  exact lt_of_lt_of_le (Real.exp_pos _) h

omit [DecidableEq ι] in
/-- **The ratio of partition functions**: removing the plaquettes outside `P` changes the partition function by a
factor between `e^{∓|s| M m/2}`, `m` their number. -/
lemma Zp_ratio {I : Type*} [Fintype I] (v : I → G.El → ℝ) (hv : ∀ p, Continuous (v p)) {M : ℝ}
    (hM : ∀ p y, |v p y| ≤ M) (π : I → List (ι × Bool)) (s : ℝ) (P : Finset I) :
    Real.exp (-(|s| * M * (Finset.univ \ P).card / 2)) * Zp G v π s P ≤ Zp G v π s Finset.univ ∧
      Zp G v π s Finset.univ ≤ Real.exp (|s| * M * (Finset.univ \ P).card / 2) * Zp G v π s P := by
  have e : ∀ Y : ι → G.El, ∏ p ∈ (Finset.univ : Finset I), Real.exp (-s * v p (hol G (π p) Y) / 2)
      = (∏ p ∈ P, Real.exp (-s * v p (hol G (π p) Y) / 2))
        * ∏ p ∈ Finset.univ \ P, Real.exp (-s * v p (hol G (π p) Y) / 2) := fun Y => by
    rw [← Finset.compl_eq_univ_sdiff, Finset.prod_mul_prod_compl]
  have hP := continuous_prod_exp G v hv π s P
  have hpos : ∀ Y : ι → G.El, 0 < ∏ p ∈ P, Real.exp (-s * v p (hol G (π p) Y) / 2) := fun Y =>
    Finset.prod_pos fun p _ => Real.exp_pos _
  unfold Zp
  simp_rw [e]
  constructor
  · rw [← integral_const_mul]
    refine integral_mono (integrable_compact _ (continuous_const.mul hP))
      (integrable_compact _ (hP.mul (continuous_prod_exp G v hv π s _))) fun Y => ?_
    have h := (prod_exp_mem G v hM π s (Finset.univ \ P) Y).1
    nlinarith [hpos Y]
  · rw [← integral_const_mul]
    refine integral_mono (integrable_compact _ (hP.mul (continuous_prod_exp G v hv π s _)))
      (integrable_compact _ (continuous_const.mul hP)) fun Y => ?_
    have h := (prod_exp_mem G v hM π s (Finset.univ \ P) Y).2
    nlinarith [hpos Y]

omit [DecidableEq ι] in
/-- **The ratio is `1` up to `m e^m`**, and at most `e^m`, with `m = |s| M (number of plaquettes removed)/2`. -/
lemma ratio_bound {I : Type*} [Fintype I] (v : I → G.El → ℝ) (hv : ∀ p, Continuous (v p)) {M : ℝ}
    (hM : ∀ p y, |v p y| ≤ M) (π : I → List (ι × Bool)) (s : ℝ) (P : Finset I) :
    |Zp G v π s P / Zp G v π s Finset.univ - 1|
        ≤ (|s| * M * (Finset.univ \ P).card / 2) * Real.exp (|s| * M * (Finset.univ \ P).card / 2) ∧
      |Zp G v π s P / Zp G v π s Finset.univ| ≤ Real.exp (|s| * M * (Finset.univ \ P).card / 2) := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = |s| * M * (Finset.univ \ P).card / 2 := ⟨_, rfl⟩
  rw [← hm]
  obtain ⟨h1, h2⟩ := Zp_ratio G v hv hM π s P
  rw [← hm] at h1 h2
  have hZ := Zp_pos G v hv hM π s (Finset.univ : Finset I)
  have hZP := Zp_pos G v hv hM π s P
  have hlo : Real.exp (-m) ≤ Zp G v π s P / Zp G v π s Finset.univ := by
    rw [le_div_iff₀ hZ]
    have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-m)).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
    linarith
  have hhi : Zp G v π s P / Zp G v π s Finset.univ ≤ Real.exp m := by
    rw [div_le_iff₀ hZ]
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos m).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
    linarith
  have hm0 : 0 ≤ m := by
    have := Real.exp_pos (-m)
    by_contra hneg
    have hneg' : m < 0 := lt_of_not_ge hneg
    have h3 : Real.exp m < Real.exp (-m) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hexp := abs_exp_sub_one_le m
  rw [abs_of_nonneg hm0] at hexp
  have he1 : m ≤ Real.exp m - 1 := by linarith [Real.add_one_le_exp m]
  have he2 : 1 - Real.exp (-m) ≤ m := by linarith [Real.add_one_le_exp (-m)]
  have hexp' : Real.exp m - 1 ≤ m * Real.exp m := by
    have := le_abs_self (Real.exp m - 1)
    linarith
  refine ⟨?_, ?_⟩
  · rw [abs_le]
    constructor <;> linarith
  · rw [abs_of_pos (div_pos hZP hZ)]
    exact hhi

end measure

/-! ### The term of order `k`, uniformly in the volume -/

section uniform

open Classical

variable (G : Gauge) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The degree of the rooted graph, `D' = max T (D + 1)`. -/
def deg (T D : ℕ) : ℝ := ((max T (D + 1) : ℕ) : ℝ)

/-- The rate of the tail: `D'² · (M/2) e^{M/2} · e^{M(1+D)/2}`. -/
def lam (M : ℝ) (T D : ℕ) : ℝ := deg T D ^ 2 * (M / 2 * Real.exp (M / 2)) * Real.exp (M * (1 + D) / 2)

/-- **The constant, uniform in the volume**: it depends on `M`, `Mφ`, `k`, `T` and `D` only. -/
def Kunif (M Mφ : ℝ) (k T D : ℕ) : ℝ :=
  2 * Mφ * (deg T D ^ 2) ^ (k + 1)
      * ((M / 2 * Real.exp (M / 2) + M ^ 2 / 4) ^ k
        + (M / 2 * Real.exp (M / 2)) ^ k * (M * (k + T + k * D) / 2) * Real.exp (M * (k + T + k * D) / 2))
    + 4 * Mφ * Real.exp (M * T / 2) * deg T D ^ 2 * lam M T D ^ (k + 1)

omit [Fintype ι] in
/-- The plaquettes not clear of `K`: those of `K`, those that touch the word, those that meet `K`. -/
lemma card_sdiff_Q_le {I : Type*} [Fintype I] (π : I → List (ι × Bool)) (γ : List (ι × Bool)) {T D : ℕ}
    (hT : (Finset.univ.filter fun q => Touch π γ q).card ≤ T)
    (hD : ∀ p, (Finset.univ.filter fun q => Adj π p q).card ≤ D) (K : Finset I) :
    (Finset.univ \ Qset π γ K).card ≤ K.card + T + K.card * D := by
  have hsub : Finset.univ \ Qset π γ K ⊆ (K ∪ Finset.univ.filter fun q => Touch π γ q)
      ∪ K.biUnion fun q => Finset.univ.filter fun p => Adj π q p := by
    intro p hp
    have hpQ : p ∉ Qset π γ K := (Finset.mem_sdiff.mp hp).2
    by_cases h1 : p ∈ K
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
    by_cases h2 : Touch π γ p
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
    have h3 : ∃ q ∈ K, Adj π p q := by
      by_contra h
      exact hpQ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, fun q hq ha => h ⟨q, hq, ha⟩⟩)
    obtain ⟨q, hq, ha⟩ := h3
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, adj_comm.mp ha⟩⟩)
  calc (Finset.univ \ Qset π γ K).card
      ≤ ((K ∪ Finset.univ.filter fun q => Touch π γ q)
          ∪ K.biUnion fun q => Finset.univ.filter fun p => Adj π q p).card := Finset.card_le_card hsub
    _ ≤ (K ∪ Finset.univ.filter fun q => Touch π γ q).card
          + (K.biUnion fun q => Finset.univ.filter fun p => Adj π q p).card := Finset.card_union_le _ _
    _ ≤ (K.card + T) + K.card * D := by
        refine add_le_add ((Finset.card_union_le _ _).trans (add_le_add le_rfl hT)) ?_
        refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun q _ => hD q).trans ?_)
        rw [Finset.sum_const, smul_eq_mul]

omit G in
lemma geom_tail {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (k N : ℕ) :
    ∑ n ∈ Finset.Ico (k + 1) N, q ^ n ≤ 2 * q ^ (k + 1) := by
  refine (geom_sum_Ico_le_of_lt_one hq0 (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [pow_nonneg hq0 (k + 1)]

set_option maxHeartbeats 1000000 in
/-- **The term of order `k`, with a constant uniform in the volume.** If every closed set on the word has at least
`k` plaquettes, at most `T` plaquettes touch the word and at most `D` meet any plaquette, then for `|s| ≤ 1`,
`|s| M ≤ 2` and `|s| λ ≤ 1/2`:

  `|⟨φ(hol γ)⟩_s − ∫ φ − (−s/2)^k · termA| ≤ Kunif · |s|^{k+1}`,

with `λ = lam M T D` and `Kunif = Kunif M Mφ k T D`, which do not depend on the number of plaquettes or links. -/
theorem abs_tilt_sub_term_le_uniform {I : Type*} [Fintype I] (v : I → G.El → ℝ)
    (hv : ∀ p, Continuous (v p)) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ p y, |v p y| ≤ M)
    (π : I → List (ι × Bool)) (hπ : ∀ p, ((π p).map Prod.fst).Nodup) {φ : G.El → ℝ} (hφ : Continuous φ)
    {Mφ : ℝ} (hMφ : ∀ y, |φ y| ≤ Mφ) (γ : List (ι × Bool)) (hγ : (γ.map Prod.fst).Nodup) (k : ℕ)
    (hk : ∀ C : Finset I, ClosedOn π γ C → k ≤ C.card) {T D : ℕ}
    (hT : (Finset.univ.filter fun q => Touch π γ q).card ≤ T)
    (hD : ∀ p, (Finset.univ.filter fun q => Adj π p q).card ≤ D)
    {s : ℝ} (hs : |s| ≤ 1) (hsM : |s| * M ≤ 2) (hsl : |s| * lam M T D ≤ 1 / 2) (X : ι → G.El) :
    |tilt G 0 s (fun Y => ∑ p, v p (hol G (π p) Y)) (fun Y => φ (hol G γ Y)) X - ∫ y, φ y ∂G.probHaar
        - (-s / 2) ^ k * termA G v π φ γ k| ≤ Kunif M Mφ k T D * |s| ^ (k + 1) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ∫ y, φ y ∂G.probHaar := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = M / 2 * Real.exp (M / 2) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = M ^ 2 / 4 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = deg T D := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; exact mul_nonneg (by linarith) (Real.exp_pos _).le
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hd0 : 0 ≤ d := by rw [hd, deg]; positivity
  have hMa : M / 2 ≤ a := by
    rw [ha]; exact le_mul_of_one_le_right (by linarith) (Real.one_le_exp (by linarith))
  have hMφ0 : 0 ≤ Mφ := le_trans (abs_nonneg _) (hMφ 1)
  have hcb : |c| ≤ Mφ := by
    rw [hc]
    have h := norm_integral_le_of_norm_le_const (μ := G.probHaar) (f := φ) (C := Mφ)
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hMφ y)
    rw [Real.norm_eq_abs] at h
    simpa [measure_univ] using h
  have hphic : ∀ Y : ι → G.El, |φ (hol G γ Y) - c| ≤ 2 * Mφ := fun Y => by
    have := abs_sub (φ (hol G γ Y)) c
    linarith [hMφ (hol G γ Y)]
  have hs0 : 0 ≤ |s| := abs_nonneg s
  -- the factors
  obtain ⟨f, hfdef⟩ : ∃ f : I → G.El → ℝ, f = fun p y => Real.exp (-s * v p y / 2) - 1 := ⟨_, rfl⟩
  have hf : ∀ p, Continuous (f p) := fun p => by
    rw [hfdef]
    exact (Real.continuous_exp.comp ((continuous_const.mul (hv p)).div_const 2)).sub continuous_const
  obtain ⟨y, hydef⟩ : ∃ y : I → G.El → ℝ, y = fun p z => -s * v p z / 2 := ⟨_, rfl⟩
  have hyc : ∀ p, Continuous (y p) := fun p => by
    rw [hydef]; exact (continuous_const.mul (hv p)).div_const 2
  have hx : ∀ p z, |y p z| ≤ |s| * (M / 2) := by
    intro p z
    rw [hydef]
    simp only
    rw [abs_div, abs_mul, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have := mul_le_mul_of_nonneg_left (hM p z) hs0
    linarith
  have hfb : ∀ p z, |f p z| ≤ |s| * a := by
    intro p z
    have hx' : |y p z| ≤ M / 2 := (hx p z).trans (by nlinarith)
    have e : f p z = Real.exp (y p z) - 1 := by rw [hfdef, hydef]
    rw [e]
    refine (abs_exp_sub_one_le _).trans ?_
    calc |y p z| * Real.exp |y p z| ≤ (|s| * (M / 2)) * Real.exp (M / 2) :=
          mul_le_mul (hx p z) (Real.exp_le_exp.mpr hx') (Real.exp_pos _).le (mul_nonneg hs0 (by linarith))
      _ = |s| * a := by rw [ha]; ring
  have hyb : ∀ p z, |y p z| ≤ |s| * a := fun p z => (hx p z).trans (mul_le_mul_of_nonneg_left hMa hs0)
  have hrb : ∀ p z, |f p z - y p z| ≤ |s| ^ 2 * b := by
    intro p z
    have e : f p z = Real.exp (y p z) - 1 := by rw [hfdef, hydef]
    rw [e]
    have h1 : |y p z| ≤ 1 := (hx p z).trans (by nlinarith)
    refine (abs_exp_sub_one_sub_le' h1).trans ?_
    have e2 : (y p z) ^ 2 = s ^ 2 * (v p z) ^ 2 / 4 := by rw [hydef]; ring
    have hv2 : (v p z) ^ 2 ≤ M ^ 2 := by
      have h3 : |v p z| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hM p z) 2
      rwa [sq_abs] at h3
    rw [e2, sq_abs, hb]
    nlinarith [sq_nonneg s]
  have hwc : Continuous fun Y : ι → G.El => φ (hol G γ Y) := hφ.comp (continuous_hol G γ)
  have hprodc : ∀ (g : I → G.El → ℝ), (∀ p, Continuous (g p)) → ∀ A : Finset I,
      Continuous fun Y : ι → G.El => ∏ p ∈ A, g p (hol G (π p) Y) := fun g hg A =>
    continuous_finsetProd _ fun p _ => (hg p).comp (continuous_hol G (π p))
  have hintw : ∀ (g : I → G.El → ℝ), (∀ p, Continuous (g p)) → ∀ A : Finset I,
      Integrable (fun Y : ι → G.El => (∏ p ∈ A, g p (hol G (π p) Y)) * (φ (hol G γ Y) - c)) (law G ι) :=
    fun g hg A => integrable_compact _ ((hprodc g hg A).mul (hwc.sub continuous_const))
  have hintp : ∀ A : Finset I, Integrable (fun Y : ι → G.El => ∏ p ∈ A, f p (hol G (π p) Y)) (law G ι) :=
    fun A => integrable_compact _ (hprodc f hf A)
  -- the pieces
  obtain ⟨w, hwdef⟩ : ∃ w : Finset I → ℝ,
      w = fun A => ∫ Y, (∏ p ∈ A, f p (hol G (π p) Y)) * (φ (hol G γ Y) - c) ∂(law G ι) := ⟨_, rfl⟩
  obtain ⟨Yk, hYk⟩ : ∃ Yk : Finset I → ℝ,
      Yk = fun A => ∫ Y, (∏ p ∈ A, y p (hol G (π p) Y)) * (φ (hol G γ Y) - c) ∂(law G ι) := ⟨_, rfl⟩
  have hone : ∀ (Y : ι → G.El) (P : Finset I), ∏ p ∈ P, Real.exp (-s * v p (hol G (π p) Y) / 2)
      = ∑ A ∈ P.powerset, ∏ p ∈ A, f p (hol G (π p) Y) := by
    intro Y P
    rw [← Finset.prod_one_add, hfdef]
    simp only [add_sub_cancel]
  -- the tilt as a numerator over the partition function
  have hZ := Zp_pos G v hv hM π s (Finset.univ : Finset I)
  have hEc := continuous_prod_exp G v hv π s (Finset.univ : Finset I)
  have htilt : tilt G 0 s (fun Y => ∑ p, v p (hol G (π p) Y)) (fun Y => φ (hol G γ Y)) X - c
      = (∫ Y, (∏ p, Real.exp (-s * v p (hol G (π p) Y) / 2)) * (φ (hol G γ Y) - c) ∂(law G ι))
        / Zp G v π s Finset.univ := by
    have hwexp : ∀ Y : ι → G.El, Real.exp (-s * (∑ p, v p (hol G (π p) Y)) / 2)
        = ∏ p, Real.exp (-s * v p (hol G (π p) Y) / 2) := by
      intro Y
      rw [← Real.exp_sum]
      congr 1
      rw [Finset.mul_sum, Finset.sum_div]
    unfold tilt
    rw [kinStep_zero, kinStep_zero]
    simp_rw [hwexp]
    have e1 : ∫ Y, (∏ p, Real.exp (-s * v p (hol G (π p) Y) / 2)) * (φ (hol G γ Y) - c) ∂(law G ι)
        = ∫ Y, (∏ p, Real.exp (-s * v p (hol G (π p) Y) / 2)) * φ (hol G γ Y) ∂(law G ι)
          - (∫ Y, ∏ p, Real.exp (-s * v p (hol G (π p) Y) / 2) ∂(law G ι)) * c := by
      simp_rw [mul_sub]
      rw [integral_sub, integral_mul_const]
      · exact integrable_compact _ (hEc.mul hwc)
      · exact integrable_compact _ (hEc.mul continuous_const)
    rw [e1]
    have hZ' : (∫ Y, ∏ p, Real.exp (-s * v p (hol G (π p) Y) / 2) ∂(law G ι)) = Zp G v π s Finset.univ := rfl
    rw [hZ']
    field_simp
  -- the numerator, over the linked sets
  have hN : ∫ Y, (∏ p, Real.exp (-s * v p (hol G (π p) Y) / 2)) * (φ (hol G γ Y) - c) ∂(law G ι)
      = ∑ K ∈ linked (π := π) (γ := γ), w K * Zp G v π s (Qset π γ K) := by
    simp_rw [hone _ Finset.univ, Finset.sum_mul]
    rw [integral_finsetSum _ fun A _ => hintw f hf A]
    rw [sum_regroup π γ]
    refine Finset.sum_congr rfl fun K _ => ?_
    have hA : ∀ A₁ ∈ (Qset π γ K).powerset,
        ∫ Y, (∏ p ∈ K ∪ A₁, f p (hol G (π p) Y)) * (φ (hol G γ Y) - c) ∂(law G ι)
          = w K * ∫ Y, ∏ p ∈ A₁, f p (hol G (π p) Y) ∂(law G ι) := fun A₁ hA₁ => by
      rw [hwdef]
      exact integral_split G π f hf (ψ := fun z => φ z - c) (hφ.sub continuous_const) γ K A₁
        (Finset.mem_powerset.mp hA₁)
    rw [Finset.sum_congr rfl hA, ← Finset.mul_sum]
    congr 1
    unfold Zp
    simp_rw [hone _ (Qset π γ K)]
    rw [integral_finsetSum _ fun A _ => hintp A]
  -- the term of order `k`, over the linked sets of `k` plaquettes
  have hterm : (-s / 2) ^ k * termA G v π φ γ k
      = ∑ K ∈ (linked (π := π) (γ := γ)).filter (fun K => K.card = k), Yk K := by
    unfold termA
    rw [← hc, Finset.mul_sum]
    have e1 : ∀ S ∈ (Finset.univ : Finset I).powersetCard k,
        (-s / 2) ^ k * ∫ Y, (∏ p ∈ S, v p (hol G (π p) Y)) * (φ (hol G γ Y) - c) ∂(law G ι) = Yk S := by
      intro S hS
      have hSk := (Finset.mem_powersetCard.mp hS).2
      rw [← integral_const_mul]
      simp only [hYk]
      congr 1
      funext Y
      rw [← mul_assoc]
      congr 1
      rw [← hSk, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      simp only [hydef]
      exact Finset.prod_congr rfl fun p _ => by ring
    rw [Finset.sum_congr rfl e1]
    have e2 : (linked (π := π) (γ := γ)).filter (fun K => K.card = k)
        = ((Finset.univ : Finset I).powersetCard k).filter fun S => cl π γ S = S := by
      ext S
      simp only [linked, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard, Finset.subset_univ,
        true_and]
      tauto
    rw [e2, Finset.sum_filter_of_ne]
    intro S hS hne
    by_contra hcl
    apply hne
    have hSk := (Finset.mem_powersetCard.mp hS).2
    have hlt : (cl π γ S).card < k :=
      hSk ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨cl_subset S, hcl⟩)
    have h0 := integral_prod_mul_sub G π hπ y hyc hφ γ hγ (cl π γ S) fun C hC hclC => by
      have := hk C hclC
      have := Finset.card_le_card hC
      omega
    rw [← hc] at h0
    have h := integral_split G π y hyc (ψ := fun z => φ z - c) (hφ.sub continuous_const) γ (cl π γ S)
      (S \ cl π γ S) (sdiff_cl_subset_Q S)
    rw [Finset.union_sdiff_of_subset (cl_subset S)] at h
    simp only [hYk]
    rw [h, h0, zero_mul]
  -- the bounds on each linked set
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = |s| * a * Real.exp (M * (1 + D) / 2) := ⟨_, rfl⟩
  obtain ⟨Ck, hCk⟩ : ∃ Ck : ℝ, Ck = (a + b) ^ k
      + a ^ k * (M * (k + T + k * D) / 2) * Real.exp (M * (k + T + k * D) / 2) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hxdef]; exact mul_nonneg (mul_nonneg hs0 ha0) (Real.exp_pos _).le
  have hCk0 : 0 ≤ Ck := by
    rw [hCk]
    refine add_nonneg (pow_nonneg (add_nonneg ha0 hb0) _) (mul_nonneg (mul_nonneg (pow_nonneg ha0 _) ?_)
      (Real.exp_pos _).le)
    exact div_nonneg (mul_nonneg hM0 (by positivity)) (by norm_num)
  have hw0 : ∀ K : Finset I, K.card < k → w K = 0 := fun K hK => by
    have h0 := integral_prod_mul_sub G π hπ f hf hφ γ hγ K fun C hC hclC => by
      have := hk C hclC
      have := Finset.card_le_card hC
      omega
    rw [← hc] at h0
    simp only [hwdef]
    exact h0
  have hwb : ∀ K : Finset I, |w K| ≤ 2 * Mφ * (|s| * a) ^ K.card := fun K => by
    simp only [hwdef]
    apply abs_integral_law_le G
    intro Y
    rw [abs_mul, Finset.abs_prod]
    calc (∏ p ∈ K, |f p (hol G (π p) Y)|) * |φ (hol G γ Y) - c| ≤ (|s| * a) ^ K.card * (2 * Mφ) := by
          refine mul_le_mul ?_ (hphic Y) (abs_nonneg _) (pow_nonneg (mul_nonneg hs0 ha0) _)
          rw [← Finset.prod_const]
          exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p _ => hfb p _
      _ = 2 * Mφ * (|s| * a) ^ K.card := by ring
  have hwY : ∀ K : Finset I, K.card = k → |w K - Yk K| ≤ 2 * Mφ * |s| ^ (k + 1) * (a + b) ^ k := fun K hK => by
    simp only [hwdef, hYk]
    rw [← integral_sub (hintw f hf K) (hintw y hyc K)]
    apply abs_integral_law_le G
    intro Y
    rw [← sub_mul, abs_mul]
    have h1 := abs_prod_sub_prod_le K (fun p => f p (hol G (π p) Y)) (fun p => y p (hol G (π p) Y)) ha0 hb0 hs0 hs
      (fun p _ => hyb p _) (fun p _ => hrb p _)
    rw [hK] at h1
    calc |∏ p ∈ K, f p (hol G (π p) Y) - ∏ p ∈ K, y p (hol G (π p) Y)| * |φ (hol G γ Y) - c|
        ≤ (|s| ^ (k + 1) * (a + b) ^ k) * (2 * Mφ) :=
          mul_le_mul h1 (hphic Y) (abs_nonneg _)
            (mul_nonneg (pow_nonneg hs0 _) (pow_nonneg (add_nonneg ha0 hb0) _))
      _ = 2 * Mφ * |s| ^ (k + 1) * (a + b) ^ k := by ring
  have hρ : ∀ K : Finset I,
      |Zp G v π s (Qset π γ K) / Zp G v π s Finset.univ - 1|
          ≤ (|s| * M * (K.card + T + K.card * D) / 2) * Real.exp (M * (K.card + T + K.card * D) / 2) ∧
        |Zp G v π s (Qset π γ K) / Zp G v π s Finset.univ| ≤ Real.exp (M * (K.card + T + K.card * D) / 2) := by
    intro K
    obtain ⟨h1, h2⟩ := ratio_bound G v hv hM π s (Qset π γ K)
    have hc' : ((Finset.univ \ Qset π γ K).card : ℝ) ≤ K.card + T + K.card * D := by
      exact_mod_cast card_sdiff_Q_le π γ hT hD K
    have hpos : (0 : ℝ) ≤ M * (K.card + T + K.card * D) := mul_nonneg hM0 (by positivity)
    have hm1 : |s| * M * ((Finset.univ \ Qset π γ K).card : ℝ) / 2 ≤ |s| * M * (K.card + T + K.card * D) / 2 := by
      have := mul_le_mul_of_nonneg_left hc' (mul_nonneg hs0 hM0)
      linarith
    have hm2 : |s| * M * (K.card + T + K.card * D) / 2 ≤ M * (K.card + T + K.card * D) / 2 := by
      have := mul_le_mul_of_nonneg_right hs hpos
      nlinarith
    have he := Real.exp_le_exp.mpr (hm1.trans hm2)
    refine ⟨h1.trans ?_, h2.trans he⟩
    exact mul_le_mul hm1 he (Real.exp_pos _).le
      (div_nonneg (mul_nonneg (mul_nonneg hs0 hM0) (by positivity)) (by norm_num))
  have hK : ∀ K ∈ linked (π := π) (γ := γ),
      |w K * (Zp G v π s (Qset π γ K) / Zp G v π s Finset.univ) - (if K.card = k then Yk K else 0)|
        ≤ (if K.card = k then 2 * Mφ * |s| ^ (k + 1) * Ck else 0)
          + (if k < K.card then 2 * Mφ * Real.exp (M * T / 2) * x ^ K.card else 0) := by
    intro K _
    obtain ⟨hρ1, hρ2⟩ := hρ K
    generalize Zp G v π s (Qset π γ K) / Zp G v π s Finset.univ = ρ at hρ1 hρ2 ⊢
    have hwn : 0 ≤ 2 * Mφ * (|s| * a) ^ K.card :=
      mul_nonneg (mul_nonneg (by norm_num) hMφ0) (pow_nonneg (mul_nonneg hs0 ha0) _)
    rcases lt_trichotomy K.card k with hlt | heq | hgt
    · rw [hw0 K hlt, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp
    · rw [if_pos heq, if_pos heq, if_neg (by omega), add_zero]
      have e : w K * ρ - Yk K = w K * (ρ - 1) + (w K - Yk K) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have h1 := hwb K
      have h2 := hwY K heq
      rw [heq] at h1 hρ1 hwn
      calc |w K| * |ρ - 1| + |w K - Yk K|
          ≤ 2 * Mφ * (|s| * a) ^ k * ((|s| * M * (k + T + k * D) / 2) * Real.exp (M * (k + T + k * D) / 2))
            + 2 * Mφ * |s| ^ (k + 1) * (a + b) ^ k := add_le_add (mul_le_mul h1 hρ1 (abs_nonneg _) hwn) h2
        _ = 2 * Mφ * |s| ^ (k + 1) * Ck := by rw [hCk, mul_pow]; ring
    · rw [if_neg (by omega), if_neg (by omega), if_pos hgt, zero_add, sub_zero, abs_mul]
      have h1 := hwb K
      have hexp : Real.exp (M * (K.card + T + K.card * D) / 2)
          = Real.exp (M * T / 2) * Real.exp (M * (1 + D) / 2) ^ K.card := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
      rw [hexp] at hρ2
      calc |w K| * |ρ| ≤ 2 * Mφ * (|s| * a) ^ K.card
            * (Real.exp (M * T / 2) * Real.exp (M * (1 + D) / 2) ^ K.card) :=
            mul_le_mul h1 hρ2 (abs_nonneg _) hwn
        _ = 2 * Mφ * Real.exp (M * T / 2) * x ^ K.card := by rw [hxdef, mul_pow, mul_pow]; ring
  -- the count
  have hcount : ∀ n, (((linked (π := π) (γ := γ)).filter fun K => K.card = n).card : ℝ) ≤ (d ^ 2) ^ (n + 1) := by
    intro n
    have h := card_linked_le π γ hT hD n
    rw [hd, deg]
    exact_mod_cast h
  have hfirst : ∑ K ∈ (linked (π := π) (γ := γ)).filter (fun K => K.card = k), 2 * Mφ * |s| ^ (k + 1) * Ck
      ≤ (d ^ 2) ^ (k + 1) * (2 * Mφ * |s| ^ (k + 1) * Ck) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hcount k)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMφ0) (pow_nonneg hs0 _)) hCk0)
  have hE0 : 0 ≤ 2 * Mφ * Real.exp (M * T / 2) := mul_nonneg (mul_nonneg (by norm_num) hMφ0) (Real.exp_pos _).le
  have hlam0 : 0 ≤ lam M T D := by
    unfold lam
    exact mul_nonneg (mul_nonneg (by positivity) (ha ▸ ha0)) (Real.exp_pos _).le
  have hsecond : ∑ K ∈ (linked (π := π) (γ := γ)).filter (fun K => k < K.card),
        2 * Mφ * Real.exp (M * T / 2) * x ^ K.card
      ≤ 2 * (2 * Mφ * Real.exp (M * T / 2) * d ^ 2) * (|s| * lam M T D) ^ (k + 1) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Ico (k + 1) (Fintype.card I + 1)) (by
      intro K hK
      have h1 := (Finset.mem_filter.mp hK).2
      have h2 := Finset.card_le_univ K
      exact Finset.mem_Ico.mpr ⟨h1, by omega⟩)]
    have hinner : ∀ n ∈ Finset.Ico (k + 1) (Fintype.card I + 1),
        ∑ K ∈ ((linked (π := π) (γ := γ)).filter fun K => k < K.card).filter (fun K => K.card = n),
            2 * Mφ * Real.exp (M * T / 2) * x ^ K.card
          ≤ (2 * Mφ * Real.exp (M * T / 2) * d ^ 2) * (d ^ 2 * x) ^ n := by
      intro n _
      rw [Finset.sum_congr rfl fun K hK => by rw [(Finset.mem_filter.mp hK).2], Finset.sum_const, nsmul_eq_mul]
      have hc1 : ((((linked (π := π) (γ := γ)).filter fun K => k < K.card).filter fun K => K.card = n).card : ℝ)
          ≤ (d ^ 2) ^ (n + 1) := by
        refine le_trans ?_ (hcount n)
        exact_mod_cast Finset.card_le_card fun K hK => by
          simp only [Finset.mem_filter] at hK ⊢
          exact ⟨hK.1.1, hK.2⟩
      calc _ ≤ (d ^ 2) ^ (n + 1) * (2 * Mφ * Real.exp (M * T / 2) * x ^ n) :=
            mul_le_mul_of_nonneg_right hc1 (mul_nonneg hE0 (pow_nonneg hx0 _))
        _ = (2 * Mφ * Real.exp (M * T / 2) * d ^ 2) * (d ^ 2 * x) ^ n := by ring
    refine (Finset.sum_le_sum hinner).trans ?_
    rw [← Finset.mul_sum]
    have hq : d ^ 2 * x = |s| * lam M T D := by rw [hxdef, lam, ← hd, ← ha]; ring
    rw [hq]
    have hg := geom_tail (mul_nonneg hs0 hlam0) hsl k (Fintype.card I + 1)
    calc (2 * Mφ * Real.exp (M * T / 2) * d ^ 2) * ∑ n ∈ Finset.Ico (k + 1) (Fintype.card I + 1),
          (|s| * lam M T D) ^ n
        ≤ (2 * Mφ * Real.exp (M * T / 2) * d ^ 2) * (2 * (|s| * lam M T D) ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left hg (mul_nonneg hE0 (pow_nonneg hd0 _))
      _ = 2 * (2 * Mφ * Real.exp (M * T / 2) * d ^ 2) * (|s| * lam M T D) ^ (k + 1) := by ring
  -- the sum
  rw [← hc, htilt, hN, hterm, Finset.sum_div]
  simp_rw [mul_div_assoc]
  rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hK).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  refine (add_le_add hfirst hsecond).trans (le_of_eq ?_)
  rw [Kunif, ← hd, ← ha, ← hb, ← hCk, mul_pow]
  ring

end uniform

/-! ### The coarse plaquette of `1 + i + j` in a finite region of `ℤ⁴` -/

section region

open Classical

variable (G : Gauge) (L : Finset Link) (F : Finset Face) (hF : ∀ f ∈ F, ∀ r ∈ faceWord f, r.1 ∈ L)

omit G in
lemma length_around (u : Link) : (around u).length = 6 := by
  obtain ⟨x, μ⟩ := u
  fin_cases μ <;> simp [around, others]

lemma mem_lnk_region {p : {f : Face // f ∈ F}} {u : {u : Link // u ∈ L}} :
    u ∈ lnk (regionWord L F hF) p ↔ u.1 ∈ faceLinks p.1 := by
  unfold lnk regionWord
  rw [List.mem_toFinset, mem_restrictWord, faceWord_links]

/-- **A link of the region lies on at most six plaquettes of the region.** -/
lemma card_on_link_le (u : {u : Link // u ∈ L}) :
    (Finset.univ.filter fun q : {f : Face // f ∈ F} => u ∈ lnk (regionWord L F hF) q).card ≤ 6 := by
  refine (Finset.card_le_card_of_injOn Subtype.val (t := (around u.1).toFinset) ?_ ?_).trans ?_
  · intro q hq
    have hq' := (Finset.mem_filter.mp hq).2
    rw [mem_lnk_region] at hq'
    exact List.mem_toFinset.mpr (mem_around hq')
  · intro q _ q' _ h
    exact Subtype.ext h
  · exact (List.toFinset_card_le _).trans (length_around u.1).le

lemma card_lnk_region_le (p : {f : Face // f ∈ F}) : (lnk (regionWord L F hF) p).card ≤ 4 := by
  unfold lnk
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_map]
  unfold regionWord restrictWord
  rw [List.length_pmap]
  have := congrArg List.length (faceWord_links p.1)
  rw [List.length_map] at this
  rw [this]
  simp [faceLinks]

lemma card_loop_le (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) :
    (((restrictWord L (coarseLoop k) hk).map Prod.fst).toFinset).card ≤ 12 := by
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_map]
  unfold restrictWord
  rw [List.length_pmap, coarseLoop_length]
  split_ifs <;> omega

/-- **The plaquettes over a set of links**: at most six per link. -/
lemma card_over_le (B : Finset {u : Link // u ∈ L}) :
    (B.biUnion fun u => Finset.univ.filter fun q : {f : Face // f ∈ F} => u ∈ lnk (regionWord L F hF) q).card
      ≤ B.card * 6 := by
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun u _ => card_on_link_le L F hF u).trans ?_)
  rw [Finset.sum_const, smul_eq_mul]

/-- **At most 72 plaquettes of the region touch the coarse loop.** -/
lemma card_touch_le (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) :
    (Finset.univ.filter fun q => Touch (regionWord L F hF) (restrictWord L (coarseLoop k) hk) q).card ≤ 72 := by
  refine (Finset.card_le_card (t := ((restrictWord L (coarseLoop k) hk).map Prod.fst).toFinset.biUnion
    fun u => Finset.univ.filter fun q => u ∈ lnk (regionWord L F hF) q) ?_).trans
    ((card_over_le L F hF _).trans ?_)
  · intro q hq
    obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hq).2
    obtain ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu
    exact Finset.mem_biUnion.mpr ⟨u, hu2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1⟩⟩
  · have := card_loop_le L k hk
    omega

/-- **At most 24 plaquettes of the region meet a plaquette** (itself included). -/
lemma card_adj_le (p : {f : Face // f ∈ F}) :
    (Finset.univ.filter fun q => Adj (regionWord L F hF) p q).card ≤ 24 := by
  refine (Finset.card_le_card (t := (lnk (regionWord L F hF) p).biUnion
    fun u => Finset.univ.filter fun q => u ∈ lnk (regionWord L F hF) q) ?_).trans
    ((card_over_le L F hF _).trans ?_)
  · intro q hq
    obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hq).2
    obtain ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu
    exact Finset.mem_biUnion.mpr ⟨u, hu1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2⟩⟩
  · have := card_lnk_region_le L F hF p
    omega

/-- **The term of order seven of the coarse plaquette, with a constant uniform in the volume.** On any finite set
`L` of links of `ℤ⁴` holding the coarse loop of `1 + i + j`, with one coupling `s` on every plaquette of any finite
set `F` of plaquettes of `L`, `|v_p| ≤ M`, `|φ| ≤ Mφ`, `|s| ≤ 1`, `|s| M ≤ 2` and `|s| λ ≤ 1/2`
(`λ = lam M 72 24`): the tilted mean is `∫ φ + (−s/2)⁷ · termA` up to `Kunif M Mφ 7 72 24 · |s|⁸`. Neither `λ` nor
the constant depends on `L` or `F`. -/
theorem coarse_seven_term_uniform (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L)
    (v : {f : Face // f ∈ F} → G.El → ℝ) (hv : ∀ p, Continuous (v p)) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ p y, |v p y| ≤ M) {φ : G.El → ℝ} (hφ : Continuous φ) {Mφ : ℝ} (hMφ : ∀ y, |φ y| ≤ Mφ)
    {s : ℝ} (hs : |s| ≤ 1) (hsM : |s| * M ≤ 2) (hsl : |s| * lam M 72 24 ≤ 1 / 2)
    (X : {u : Link // u ∈ L} → G.El) :
    |tilt G 0 s (fun Y => ∑ p, v p (hol G (regionWord L F hF p) Y))
        (fun Y => φ (hol G (restrictWord L (coarseLoop k) hk) Y)) X - ∫ y, φ y ∂G.probHaar
        - (-s / 2) ^ 7 * termA G v (regionWord L F hF) φ (restrictWord L (coarseLoop k) hk) 7|
      ≤ Kunif M Mφ 7 72 24 * |s| ^ 8 :=
  abs_tilt_sub_term_le_uniform G v hv hM0 hM (regionWord L F hF) (regionWord_nodup L F hF) hφ hMφ _
    (restrictWord_nodup L hk (coarseLoop_nodup k)) 7 (seven_le_card_region L F hF k hk)
    (card_touch_le L F hF k hk) (card_adj_le L F hF) hs hsM hsl X

/-- **The coarse loop first moves at order seven, uniformly in the volume**, for any group, given the value `c` of
every Fano sphere and the mean zero of `ret`: with the Wilson action on the plaquettes of `F`, `|s| ≤ 1` and
`|s| λ ≤ 1/2` (`λ = lam 2 72 24`), the tilted mean of `ret` on the coarse loop is
`(s/2)⁷ · #(closed sets of seven) · c` up to `Kunif 2 1 7 72 24 · |s|⁸`, a constant that does not depend on `L` or
`F`. -/
theorem coarse_loop_seven_uniform_of (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) (c : ℝ)
    (hsph : SevenNonzero.SphereValueIs G L k c) (hret : ∫ g, ret G g ∂G.probHaar = 0) {s : ℝ} (hs : |s| ≤ 1)
    (hsl : |s| * lam 2 72 24 ≤ 1 / 2) (X : {u : Link // u ∈ L} → G.El) :
    |SpatialFirstOrder.tilt G 0 s (fun Y => ∑ p, G.price (hol G (regionWord L F hF p) Y))
        (fun Y => ret G (hol G (restrictWord L (coarseLoop k) hk) Y)) X
        - (s / 2) ^ 7 * (((Finset.univ : Finset {f : Face // f ∈ F}).powersetCard 7 |>.filter fun S =>
          ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S).card : ℝ) * c|
      ≤ Kunif 2 1 7 72 24 * |s| ^ 8 := by
  have hprice : ∀ y : G.El, |G.price y| ≤ 2 := fun y => by
    have h := ret_mem G y
    simp only [ret] at h
    exact abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩
  have h := coarse_seven_term_uniform G L F hF k hk (fun _ => G.price) (fun _ => G.continuous_price)
    (M := 2) (by norm_num) (fun _ y => hprice y) (continuous_ret _) (Mφ := 1)
    (fun y => abs_le.mpr (ret_mem _ y)) hs (by linarith [hs]) hsl X
  rw [SevenNonzero.coefficient_eq_of G L F hF k hk c hsph hret, hret, sub_zero] at h
  convert h using 3
  ring

/-- **For `SU(N)`, `N ≥ 3`, uniformly in the volume.** -/
theorem coarse_loop_seven_uniform_su (n : ℕ) (hn : 2 ≤ n) (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) {s : ℝ}
    (hs : |s| ≤ 1) (hsl : |s| * lam 2 72 24 ≤ 1 / 2) (X : {u : Link // u ∈ L} → (SpecialUnitary.suGauge n).El) :
    |SpatialFirstOrder.tilt (SpecialUnitary.suGauge n) 0 s
        (fun Y => ∑ p, (SpecialUnitary.suGauge n).price (hol (SpecialUnitary.suGauge n) (regionWord L F hF p) Y))
        (fun Y => ret (SpecialUnitary.suGauge n)
          (hol (SpecialUnitary.suGauge n) (restrictWord L (coarseLoop k) hk) Y)) X
        - (s / 2) ^ 7 * (((Finset.univ : Finset {f : Face // f ∈ F}).powersetCard 7 |>.filter fun S =>
          ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S).card : ℝ)
          * SevenNonzero.surfaceValue (SpecialUnitary.suGauge n)|
      ≤ Kunif 2 1 7 72 24 * |s| ^ 8 := by
  obtain ⟨z, ω, hz, hω, hω2⟩ := SevenNonzero.exists_central_su_sq n hn
  exact coarse_loop_seven_uniform_of _ L F hF k hk _
    (SevenNonzero.sphereValueIs_center _ L (SpecialUnitary.scalarCommutant_suGauge n) hz hω hω2 k)
    (SevenNonzero.integral_ret_eq_zero _ hz (SevenNonzero.ne_one_of_sq_ne_one hω2)) hs hsl X

/-- **For `SU(2)`, uniformly in the volume**: the value of a sphere is `(1/2)¹⁴`. -/
theorem coarse_loop_seven_uniform_su2 (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) {s : ℝ} (hs : |s| ≤ 1)
    (hsl : |s| * lam 2 72 24 ≤ 1 / 2) (X : {u : Link // u ∈ L} → (SpecialUnitary.suGauge 1).El) :
    |SpatialFirstOrder.tilt (SpecialUnitary.suGauge 1) 0 s
        (fun Y => ∑ p, (SpecialUnitary.suGauge 1).price (hol (SpecialUnitary.suGauge 1) (regionWord L F hF p) Y))
        (fun Y => ret (SpecialUnitary.suGauge 1)
          (hol (SpecialUnitary.suGauge 1) (restrictWord L (coarseLoop k) hk) Y)) X
        - (s / 2) ^ 7 * (((Finset.univ : Finset {f : Face // f ∈ F}).powersetCard 7 |>.filter fun S =>
          ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S).card : ℝ) * (1 / 2) ^ 14|
      ≤ Kunif 2 1 7 72 24 * |s| ^ 8 :=
  coarse_loop_seven_uniform_of _ L F hF k hk _ (SevenNonzero.sphereValueIs_su2 L k) SevenNonzero.integral_ret_su2
    hs hsl X

/-- **For `U(N)`, `N ≥ 1`, uniformly in the volume.** -/
theorem coarse_loop_seven_uniform_u (n : ℕ) (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) {s : ℝ}
    (hs : |s| ≤ 1) (hsl : |s| * lam 2 72 24 ≤ 1 / 2)
    (X : {u : Link // u ∈ L} → (UnitaryCommutant.unitaryGauge n).El) :
    |SpatialFirstOrder.tilt (UnitaryCommutant.unitaryGauge n) 0 s
        (fun Y => ∑ p, (UnitaryCommutant.unitaryGauge n).price
          (hol (UnitaryCommutant.unitaryGauge n) (regionWord L F hF p) Y))
        (fun Y => ret (UnitaryCommutant.unitaryGauge n)
          (hol (UnitaryCommutant.unitaryGauge n) (restrictWord L (coarseLoop k) hk) Y)) X
        - (s / 2) ^ 7 * (((Finset.univ : Finset {f : Face // f ∈ F}).powersetCard 7 |>.filter fun S =>
          ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S).card : ℝ)
          * SevenNonzero.surfaceValue (UnitaryCommutant.unitaryGauge n)|
      ≤ Kunif 2 1 7 72 24 * |s| ^ 8 := by
  obtain ⟨z, ω, hz, hω, hω2⟩ := SevenNonzero.exists_central_unitary_sq n
  exact coarse_loop_seven_uniform_of _ L F hF k hk _
    (SevenNonzero.sphereValueIs_center _ L (UnitaryCommutant.scalarCommutant_unitaryGauge n) hz hω hω2 k)
    (SevenNonzero.integral_ret_eq_zero _ hz (SevenNonzero.ne_one_of_sq_ne_one hω2)) hs hsl X

end region

end YangMills.SevenUniform
