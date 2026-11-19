import YMGap.SevenUniform

/-!
# The term of order seven, uniform in the volume, by the cluster induction (2026-11-18)

## Where this comes from

Tom, 2026-11-18: "Yes, try it" (the cluster-bound recursion of `ClusterBound.lean`, for sharper constants than
`YMGap/SevenUniform.lean`).

`SevenUniform` makes the constant of the order-seven expansion uniform in the volume by counting the linked sets of
plaquettes (their `Animals.animals`, `(72²)^{n+1}`), and its ratio of partition functions carries `e^{|s|M m/2}`. Its
radius is `≈ 5 · 10⁻¹⁶`. `ClusterBound.cluster_bound` closes an induction on the plaquettes instead: one plaquette
touching the support is removed at a time, the term with its activity gains `δ` and enlarges the support, and the
induction closes when `λ + δ θ^κ ≤ λ θ`. This file does the same for the sum over linked sets.

## The argument

* **Nonnegative activities.** The potential is shifted by a constant, `v' = v − a` with `s a = |s| M`: the tilt does
  not change (`tilt_shift`), and every factor `e^{−s v'_p/2} = e^{x}`, `x ∈ [0, |s| M]`, is at least one. So the
  partition function of a set of plaquettes grows with the set (`Zp_mono`), and every ratio `Z(Q_K)/Z` lies in
  `(0, 1]`.
* **The tree inequality** (`tree_bound`): for any set function `Z` that grows with the set, any set `Q` of plaquettes
  and any set `X` of links, `Σ_{K ⊆ Q linked to X} μ^{|K|} Z(Q_K) ≤ θ^{t} Z(Q)`, `t` the number of plaquettes of `Q`
  touching `X`, whenever `1 + μ θ^κ ≤ θ` and every plaquette meets at most `κ` others. A plaquette `p` of `Q` touching
  `X` is either outside `K` (then `K` is linked to `X` inside `Q \ {p}`), or in `K` (then `K \ {p}` is linked to
  `X ∪ links(p)` inside `Q \ {p}`, `linkedX_erase`, `linkedX_insert`, `QX_erase`). The first has one touching plaquette
  fewer, the second gains `μ` and at most `κ` touching plaquettes. No counting.
* With `θ = 1 + 1/κ`, `μ = 1/(eκ)`: `Σ_K μ^{|K|} Z(Q_K)/Z ≤ e^{T/κ}`. The sets of `k` plaquettes are paid by
  `μ^{−k}`, the larger ones by `(eκδ)^{k+1}` with `δ = e^{|s|M} − 1`.

## What is here

* `TouchX`, `ReachX`, `LinkedX`, `QX` (relative to a set of links and an ambient set of plaquettes);
  `touchX_union_iff`, **`linkedX_erase`**, **`linkedX_insert`**, **`QX_erase`**, `QX_of_touch`, `linkedX_eq_empty`,
  `QX_empty`; **`tree_bound`**, the cluster induction for the sum over linked sets.
* `linked_eq`, `Qset_eq`, `touch_eq`: the word as the set of its links.
* **`tilt_sub_eq_sum`** (the decomposition of `SevenUniform`, for any bounded potential), **`term_eq_linked`**
  (`(−s/2)^k termA` is the sum over the linked sets of `k` plaquettes), **`integral_prod_add_const`** (a constant added
  to every factor of a set of `k` plaquettes does not change its term), **`tilt_shift`**, **`Zp_mono`**.
* `C7`, `Ktree`, `theta_pow_le`; **`abs_tilt_sub_term_le_tree`**: if every closed set has at least `k` plaquettes,
  at most `T` touch the word and each meets at most `κ` others, then for `|s| ≤ 1`, `|s| M ≤ 1`,
  `|s| M (k + T + k(κ + 1)) ≤ 1`, `e² κ M |s| ≤ 1`:
  `|⟨φ(hol γ)⟩_s − ∫ φ − (−s/2)^k termA| ≤ Ktree M Mφ k T κ · |s|^{k+1}`.
* In a finite region of `ℤ⁴`: **`card_adj_ne_le`** (a plaquette meets at most 20 others, the true count; it was 24 with
  itself in `SevenUniform`), `exp_two_lt`; **`coarse_seven_term_tree`**; **`coarse_loop_seven_tree_of`**, `_su`
  (`SU(N)`, `N ≥ 3`), `_su2`, `_u` (`U(N)`, `N ≥ 1`): for `|s| ≤ 1/452`, the tilted mean of `ret` on the coarse loop
  is `(s/2)⁷ · #(closed sets of seven) · c` up to `Ktree 2 1 7 72 20 · |s|⁸`.

## The constants

For the coarse loop with the Wilson price (`M = 2`, `Mφ = 1`, `k = 7`, `T = 72`, `κ = 20`): the radius is
`|s| ≤ 1/452 ≈ 2.2 · 10⁻³` and `Ktree 2 1 7 72 20 ≈ 4.3 · 10²¹`, against `≈ 4.9 · 10⁻¹⁶` and `≈ 4.3 · 10¹⁵⁵` in
`SevenUniform`. The radius is set by `|s| M (k + T + k(κ + 1)) ≤ 1`, the ratio of partition functions on the sets of
seven; the constant by `(e² κ M)⁸ ≈ 5.8 · 10¹⁹`. The order-seven term dominates the remainder for `|s|` below about
`10⁻²⁸` for `SU(2)` (`c = 2⁻¹⁴`) and `3 · 10⁻³³` for `SU(3)` (`c = 2 (1/6)⁸ (1/3)⁶`), against about `10⁻¹⁶²` before.

## What is not here

* Sharp constants. The ratio on the sets of seven is bounded through the number of plaquettes not clear of them, and
  `θ`, `μ` are not optimised; `ClusterBound` has `|β| < 3.9 · 10⁻³` for covariances, of the same order as the radius
  here. Optimised in `YMGap/SevenOpt.lean`: radius `1/60`, constant `≈ 1.48 · 10¹⁵`.
* The Haar kinetic law only (zero temporal coupling); one half-step; no infinite-volume limit is stated.
* Nothing on the levels below their reference coupling, nor on `WordLossContraction`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.SevenTree

open MeasureTheory YM Function Relation
open YangMills.LatticeLetter YangMills.KineticDoeblin YangMills.SliceTensor YangMills.WordHolonomy
open YangMills.WordHalfStep YangMills.SpatialFirstOrder YangMills.SpatialCluster YangMills.SpatialClosedSet
open YangMills.SevenTerm YangMills.SevenUniform
open scoped BigOperators

/-! ### Linked sets relative to a set of links -/

section relative

open Classical

variable {ι I : Type*} [DecidableEq ι] (π : I → List (ι × Bool))

/-- A plaquette has a link in `X`. -/
def TouchX (X : Finset ι) (p : I) : Prop := (lnk π p ∩ X).Nonempty

/-- `p` is joined to `X` by a chain inside `A`. -/
def ReachX (X : Finset ι) (A : Finset I) (p : I) : Prop :=
  ∃ q ∈ A, TouchX π X q ∧ ReflTransGen (SevenUniform.Step π A) q p

/-- Every plaquette of `K` is joined to `X` by a chain inside `K`. -/
def LinkedX (X : Finset ι) (K : Finset I) : Prop := ∀ p ∈ K, ReachX π X K p

/-- The plaquettes of `Q` clear of `K` and of `X`. -/
def QX (Q : Finset I) (X : Finset ι) (K : Finset I) : Finset I :=
  Q.filter fun q => q ∉ K ∧ ¬ TouchX π X q ∧ ∀ k ∈ K, ¬ Adj π q k

variable {π}

lemma touchX_union_iff {X : Finset ι} {p q : I} : TouchX π (X ∪ lnk π p) q ↔ TouchX π X q ∨ Adj π q p := by
  unfold TouchX Adj
  rw [Finset.inter_union_distrib_left, Finset.union_nonempty]

/-- **Taking out a plaquette of a linked set**: the rest is linked to `X` and the plaquette's links. -/
lemma linkedX_erase {X : Finset ι} {K : Finset I} (hK : LinkedX π X K) (p : I) :
    LinkedX π (X ∪ lnk π p) (K.erase p) := by
  intro x hx
  obtain ⟨hxp, hxK⟩ := Finset.mem_erase.mp hx
  obtain ⟨q, hqK, hqT, hqx⟩ := hK x hxK
  have key : ∀ y, ReflTransGen (SevenUniform.Step π K) q y → y ≠ p → ReachX π (X ∪ lnk π p) (K.erase p) y := by
    intro y hy
    induction hy with
    | refl =>
      intro hqp
      exact ⟨q, Finset.mem_erase.mpr ⟨hqp, hqK⟩, touchX_union_iff.mpr (Or.inl hqT), ReflTransGen.refl⟩
    | tail hr hs ih =>
      rename_i b c
      intro hcp
      have hc : c ∈ K.erase p := Finset.mem_erase.mpr ⟨hcp, hs.2.1⟩
      by_cases hbp : b = p
      · subst hbp
        exact ⟨c, hc, touchX_union_iff.mpr (Or.inr (adj_comm.mp hs.2.2)), ReflTransGen.refl⟩
      · obtain ⟨r, hr', hrT, hrb⟩ := ih hbp
        have hb : b ∈ K.erase p := Finset.mem_erase.mpr ⟨hbp, hs.1⟩
        exact ⟨r, hr', hrT, hrb.tail ⟨hb, hc, hs.2.2⟩⟩
  exact key x hqx hxp

/-- **Putting back a plaquette that touches `X`**. -/
lemma linkedX_insert {X : Finset ι} {K : Finset I} {p : I} (hK : LinkedX π (X ∪ lnk π p) K)
    (hpT : TouchX π X p) : LinkedX π X (insert p K) := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hxK
  · exact ⟨x, Finset.mem_insert_self _ _, hpT, ReflTransGen.refl⟩
  · obtain ⟨r, hrK, hrT, hrx⟩ := hK x hxK
    have hmono : ReflTransGen (SevenUniform.Step π (insert p K)) r x :=
      ReflTransGen.mono (fun a b h => step_mono (Finset.subset_insert p K) h) _ _ hrx
    rcases touchX_union_iff.mp hrT with h | h
    · exact ⟨r, Finset.mem_insert_of_mem hrK, h, hmono⟩
    · refine ⟨p, Finset.mem_insert_self _ _, hpT, ?_⟩
      exact (ReflTransGen.single ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hrK, adj_comm.mp h⟩).trans
        hmono

/-- The clear plaquettes after taking out a plaquette of `K`. -/
lemma QX_erase {Q : Finset I} {X : Finset ι} {K : Finset I} {p : I} (hp : p ∈ K) :
    QX π Q X K = QX π (Q.erase p) (X ∪ lnk π p) (K.erase p) := by
  ext q
  simp only [QX, Finset.mem_filter, Finset.mem_erase, touchX_union_iff, not_or]
  constructor
  · rintro ⟨hqQ, hqK, hqT, hadj⟩
    have hqp : q ≠ p := fun h => hqK (h ▸ hp)
    exact ⟨⟨hqp, hqQ⟩, fun h => hqK h.2, ⟨hqT, hadj p hp⟩, fun k hk => hadj k hk.2⟩
  · rintro ⟨⟨hqp, hqQ⟩, hqK, ⟨hqT, hqa⟩, hadj⟩
    refine ⟨hqQ, fun h => hqK ⟨hqp, h⟩, hqT, fun k hk => ?_⟩
    by_cases hkp : k = p
    · exact hkp ▸ hqa
    · exact hadj k ⟨hkp, hk⟩

/-- The clear plaquettes do not see a plaquette that touches `X` and is not in `K`. -/
lemma QX_of_touch {Q : Finset I} {X : Finset ι} {K : Finset I} {p : I} (hpT : TouchX π X p) :
    QX π Q X K = QX π (Q.erase p) X K := by
  ext q
  simp only [QX, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hqQ, h⟩
    exact ⟨⟨fun hqp => h.2.1 (hqp ▸ hpT), hqQ⟩, h⟩
  · rintro ⟨⟨-, hqQ⟩, h⟩
    exact ⟨hqQ, h⟩

lemma linkedX_eq_empty {Q : Finset I} {X : Finset ι} (hno : ∀ p ∈ Q, ¬ TouchX π X p) {K : Finset I}
    (hKQ : K ⊆ Q) (hK : LinkedX π X K) : K = ∅ := by
  by_contra hne
  obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨q, hqK, hqT, -⟩ := hK p hp
  exact hno q (hKQ hqK) hqT

lemma QX_empty (Q : Finset I) {X : Finset ι} (hno : ∀ p ∈ Q, ¬ TouchX π X p) : QX π Q X ∅ = Q := by
  ext q
  simp only [QX, Finset.mem_filter]
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h, Finset.notMem_empty q, hno q h, fun k hk => absurd hk (Finset.notMem_empty k)⟩

/-- **The tree inequality.** For a set function `Z` that grows with the set, every set `Q` of plaquettes and every
set `X` of links: `Σ_{K ⊆ Q linked to X} μ^{|K|} Z(Q_K) ≤ θ^{t} Z(Q)`, `t` the number of plaquettes of `Q` touching
`X`, when `1 + μ θ^κ ≤ θ` and every plaquette meets at most `κ` others. -/
theorem tree_bound [Fintype I] (Zf : Finset I → ℝ) (hmono : ∀ P P' : Finset I, P ⊆ P' → Zf P ≤ Zf P')
    (hnn : ∀ P, 0 ≤ Zf P) {κ : ℕ} (hκ : ∀ p, (Finset.univ.filter fun q => q ≠ p ∧ Adj π p q).card ≤ κ)
    {μ θ : ℝ} (hμ : 0 ≤ μ) (hθ : 1 ≤ θ) (hstep : 1 + μ * θ ^ κ ≤ θ) :
    ∀ (Q : Finset I) (X : Finset ι),
      ∑ K ∈ Q.powerset.filter (LinkedX π X), μ ^ K.card * Zf (QX π Q X K)
        ≤ θ ^ (Q.filter (TouchX π X)).card * Zf Q := by
  intro Q
  induction Q using Finset.strongInduction with
  | H Q ih =>
  intro X
  by_cases hex : ∃ p ∈ Q, TouchX π X p
  · obtain ⟨p, hpQ, hpT⟩ := hex
    set X' := X ∪ lnk π p with hX'
    -- the sets that hold `p`
    have h1 : ∑ K ∈ (Q.powerset.filter (LinkedX π X)).filter (fun K => p ∈ K), μ ^ K.card * Zf (QX π Q X K)
        = μ * ∑ K ∈ (Q.erase p).powerset.filter (LinkedX π X'), μ ^ K.card * Zf (QX π (Q.erase p) X' K) := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun K => K.erase p) (fun K => insert p K) ?_ ?_ ?_ ?_ ?_
      · intro K hK
        simp only [Finset.mem_filter, Finset.mem_powerset] at hK ⊢
        exact ⟨Finset.erase_subset_erase p hK.1.1, linkedX_erase hK.1.2 p⟩
      · intro K hK
        simp only [Finset.mem_filter, Finset.mem_powerset] at hK ⊢
        refine ⟨⟨Finset.insert_subset hpQ (hK.1.trans (Finset.erase_subset p Q)), linkedX_insert hK.2 hpT⟩,
          Finset.mem_insert_self _ _⟩
      · intro K hK
        exact Finset.insert_erase (Finset.mem_filter.mp hK).2
      · intro K hK
        have hpK : p ∉ K := fun h => by
          have := (Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1) h
          simp at this
        exact Finset.erase_insert hpK
      · intro K hK
        have hpK := (Finset.mem_filter.mp hK).2
        show μ ^ K.card * Zf (QX π Q X K) = μ * (μ ^ (K.erase p).card * Zf (QX π (Q.erase p) X' (K.erase p)))
        rw [← QX_erase hpK, ← mul_assoc, ← pow_succ', Finset.card_erase_add_one hpK]
    -- the sets that do not
    have h2 : ∑ K ∈ (Q.powerset.filter (LinkedX π X)).filter (fun K => p ∉ K), μ ^ K.card * Zf (QX π Q X K)
        = ∑ K ∈ (Q.erase p).powerset.filter (LinkedX π X), μ ^ K.card * Zf (QX π (Q.erase p) X K) := by
      refine Finset.sum_congr ?_ fun K _ => by rw [QX_of_touch hpT]
      ext K
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨hKQ, hKl⟩, hpK⟩
        exact ⟨fun x hx => Finset.mem_erase.mpr ⟨fun h => hpK (h ▸ hx), hKQ hx⟩, hKl⟩
      · rintro ⟨hKQ, hKl⟩
        exact ⟨⟨hKQ.trans (Finset.erase_subset p Q), hKl⟩, fun h => by simpa using hKQ h⟩
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun K => p ∈ K), h1, h2]
    have hQp : Q.erase p ⊂ Q := Finset.erase_ssubset hpQ
    have i1 := ih (Q.erase p) hQp X
    have i2 := ih (Q.erase p) hQp X'
    -- the touching plaquettes
    have ht1 : ((Q.erase p).filter (TouchX π X)).card + 1 = (Q.filter (TouchX π X)).card := by
      rw [Finset.filter_erase, Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hpQ, hpT⟩)]
    have ht2 : ((Q.erase p).filter (TouchX π X')).card ≤ ((Q.erase p).filter (TouchX π X)).card + κ := by
      refine (Finset.card_le_card (t := (Q.erase p).filter (TouchX π X)
        ∪ Finset.univ.filter fun q => q ≠ p ∧ Adj π p q) ?_).trans ((Finset.card_union_le _ _).trans
        (add_le_add le_rfl (hκ p)))
      intro q hq
      obtain ⟨hqQ, hqT⟩ := Finset.mem_filter.mp hq
      rcases touchX_union_iff.mp hqT with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqQ, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_erase.mp hqQ).1, adj_comm.mp h⟩)
    obtain ⟨t1, ht1def⟩ : ∃ t1, t1 = ((Q.erase p).filter (TouchX π X)).card := ⟨_, rfl⟩
    rw [← ht1def] at ht1 ht2 i1
    rw [← ht1]
    have hZ := hnn (Q.erase p)
    have hZQ := hmono _ _ (Finset.erase_subset p Q)
    have hθ0 : 0 ≤ θ := le_trans zero_le_one hθ
    have hpow : θ ^ ((Q.erase p).filter (TouchX π X')).card ≤ θ ^ (t1 + κ) := pow_le_pow_right₀ hθ ht2
    calc μ * ∑ K ∈ (Q.erase p).powerset.filter (LinkedX π X'), μ ^ K.card * Zf (QX π (Q.erase p) X' K)
          + ∑ K ∈ (Q.erase p).powerset.filter (LinkedX π X), μ ^ K.card * Zf (QX π (Q.erase p) X K)
        ≤ μ * (θ ^ (t1 + κ) * Zf (Q.erase p)) + θ ^ t1 * Zf (Q.erase p) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (i2.trans ?_) hμ) i1
          exact mul_le_mul_of_nonneg_right hpow hZ
      _ = θ ^ t1 * Zf (Q.erase p) * (1 + μ * θ ^ κ) := by rw [pow_add]; ring
      _ ≤ θ ^ t1 * Zf (Q.erase p) * θ :=
          mul_le_mul_of_nonneg_left hstep (mul_nonneg (pow_nonneg hθ0 _) hZ)
      _ = θ ^ (t1 + 1) * Zf (Q.erase p) := by rw [pow_succ]; ring
      _ ≤ θ ^ (t1 + 1) * Zf Q := mul_le_mul_of_nonneg_left hZQ (pow_nonneg hθ0 _)
  · have hno : ∀ p ∈ Q, ¬ TouchX π X p := fun p hp hT => hex ⟨p, hp, hT⟩
    have hset : Q.powerset.filter (LinkedX π X) = {∅} := by
      ext K
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      constructor
      · exact fun h => linkedX_eq_empty hno h.1 h.2
      · rintro rfl
        exact ⟨Finset.empty_subset _, fun p hp => absurd hp (Finset.notMem_empty p)⟩
    have hcard : (Q.filter (TouchX π X)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact hno
    rw [hset, Finset.sum_singleton, hcard, Finset.card_empty, pow_zero, pow_zero, one_mul, one_mul, QX_empty Q hno]

end relative

/-! ### The word as the set of its links -/

section word

open Classical

variable {ι I : Type*} [DecidableEq ι] [Fintype I] (π : I → List (ι × Bool)) (γ : List (ι × Bool))

lemma linked_eq : linked (π := π) (γ := γ)
    = (Finset.univ : Finset I).powerset.filter (LinkedX π (γ.map Prod.fst).toFinset) := by
  ext K
  simp only [linked, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hK, hcl⟩
    refine ⟨hK, fun p hp => ?_⟩
    have hp' : p ∈ cl π γ K := by rw [hcl]; exact hp
    exact (Finset.mem_filter.mp hp').2
  · rintro ⟨hK, hl⟩
    exact ⟨hK, Finset.filter_true_of_mem fun p hp => hl p hp⟩

lemma Qset_eq (K : Finset I) : Qset π γ K = QX π Finset.univ (γ.map Prod.fst).toFinset K := by
  ext q
  simp only [Qset, QX, Finset.mem_filter, Touch, TouchX]

lemma touch_eq : (Finset.univ.filter fun q => Touch π γ q)
    = (Finset.univ : Finset I).filter (TouchX π (γ.map Prod.fst).toFinset) := by
  ext q
  simp only [Finset.mem_filter, Touch, TouchX]

end word

/-! ### The decomposition, the term of order `k`, and the shift of the potential -/

section measure

open Classical

variable (G : Gauge) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The tilted mean over the linked sets**: `⟨φ⟩_s − ∫ φ = Σ_K w(K) · Z(Q_K)/Z`, for any bounded continuous
potential. -/
theorem tilt_sub_eq_sum {I : Type*} [Fintype I] (v : I → G.El → ℝ) (hv : ∀ p, Continuous (v p)) {M : ℝ}
    (hM : ∀ p y, |v p y| ≤ M) (π : I → List (ι × Bool)) {φ : G.El → ℝ} (hφ : Continuous φ)
    (γ : List (ι × Bool)) (s : ℝ) (X : ι → G.El) :
    tilt G 0 s (fun Y => ∑ p, v p (hol G (π p) Y)) (fun Y => φ (hol G γ Y)) X - ∫ y, φ y ∂G.probHaar
      = ∑ K ∈ linked (π := π) (γ := γ),
          (∫ Y, (∏ p ∈ K, (Real.exp (-s * v p (hol G (π p) Y) / 2) - 1))
              * (φ (hol G γ Y) - ∫ y, φ y ∂G.probHaar) ∂(law G ι))
            * (Zp G v π s (Qset π γ K) / Zp G v π s Finset.univ) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ∫ y, φ y ∂G.probHaar := ⟨_, rfl⟩
  rw [← hc]
  have hwc : Continuous fun Y : ι → G.El => φ (hol G γ Y) := hφ.comp (continuous_hol G γ)
  have hfc : ∀ A : Finset I, Continuous fun Y : ι → G.El =>
      ∏ p ∈ A, (Real.exp (-s * v p (hol G (π p) Y) / 2) - 1) := fun A =>
    continuous_finsetProd _ fun p _ => (Real.continuous_exp.comp ((continuous_const.mul
      ((hv p).comp (continuous_hol G (π p)))).div_const 2)).sub continuous_const
  have hintw : ∀ A : Finset I, Integrable (fun Y : ι → G.El =>
      (∏ p ∈ A, (Real.exp (-s * v p (hol G (π p) Y) / 2) - 1)) * (φ (hol G γ Y) - c)) (law G ι) :=
    fun A => integrable_compact _ ((hfc A).mul (hwc.sub continuous_const))
  have hintp : ∀ A : Finset I, Integrable (fun Y : ι → G.El =>
      ∏ p ∈ A, (Real.exp (-s * v p (hol G (π p) Y) / 2) - 1)) (law G ι) :=
    fun A => integrable_compact _ (hfc A)
  have hone : ∀ (Y : ι → G.El) (P : Finset I), ∏ p ∈ P, Real.exp (-s * v p (hol G (π p) Y) / 2)
      = ∑ A ∈ P.powerset, ∏ p ∈ A, (Real.exp (-s * v p (hol G (π p) Y) / 2) - 1) := by
    intro Y P
    rw [← Finset.prod_one_add]
    simp only [add_sub_cancel]
  have hEc := continuous_prod_exp G v hv π s (Finset.univ : Finset I)
  have htilt : tilt G 0 s (fun Y => ∑ p, v p (hol G (π p) Y)) (fun Y => φ (hol G γ Y)) X - c
      = (∫ Y, (∏ p, Real.exp (-s * v p (hol G (π p) Y) / 2)) * (φ (hol G γ Y) - c) ∂(law G ι))
        / Zp G v π s Finset.univ := by
    have hZ := Zp_pos G v hv hM π s (Finset.univ : Finset I)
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
  rw [htilt]
  have hN : ∫ Y, (∏ p, Real.exp (-s * v p (hol G (π p) Y) / 2)) * (φ (hol G γ Y) - c) ∂(law G ι)
      = ∑ K ∈ linked (π := π) (γ := γ),
          (∫ Y, (∏ p ∈ K, (Real.exp (-s * v p (hol G (π p) Y) / 2) - 1)) * (φ (hol G γ Y) - c) ∂(law G ι))
            * Zp G v π s (Qset π γ K) := by
    simp_rw [hone _ Finset.univ, Finset.sum_mul]
    rw [integral_finsetSum _ fun A _ => hintw A, sum_regroup π γ]
    refine Finset.sum_congr rfl fun K _ => ?_
    have hA : ∀ A₁ ∈ (Qset π γ K).powerset,
        ∫ Y, (∏ p ∈ K ∪ A₁, (Real.exp (-s * v p (hol G (π p) Y) / 2) - 1)) * (φ (hol G γ Y) - c) ∂(law G ι)
          = (∫ Y, (∏ p ∈ K, (Real.exp (-s * v p (hol G (π p) Y) / 2) - 1)) * (φ (hol G γ Y) - c) ∂(law G ι))
            * ∫ Y, ∏ p ∈ A₁, (Real.exp (-s * v p (hol G (π p) Y) / 2) - 1) ∂(law G ι) := fun A₁ hA₁ =>
      integral_split G π (fun p z => Real.exp (-s * v p z / 2) - 1)
        (fun p => (Real.continuous_exp.comp ((continuous_const.mul (hv p)).div_const 2)).sub continuous_const)
        (ψ := fun z => φ z - c) (hφ.sub continuous_const) γ K A₁ (Finset.mem_powerset.mp hA₁)
    rw [Finset.sum_congr rfl hA, ← Finset.mul_sum]
    congr 1
    unfold Zp
    simp_rw [hone _ (Qset π γ K)]
    rw [integral_finsetSum _ fun A _ => hintp A]
  rw [hN, Finset.sum_div]
  exact Finset.sum_congr rfl fun K _ => by rw [mul_div_assoc]

/-- **The term of order `k` is the sum over the linked sets of `k` plaquettes.** -/
theorem term_eq_linked {I : Type*} [Fintype I] (v : I → G.El → ℝ) (hv : ∀ p, Continuous (v p))
    (π : I → List (ι × Bool)) (hπ : ∀ p, ((π p).map Prod.fst).Nodup) {φ : G.El → ℝ} (hφ : Continuous φ)
    (γ : List (ι × Bool)) (hγ : (γ.map Prod.fst).Nodup) (k : ℕ)
    (hk : ∀ C : Finset I, ClosedOn π γ C → k ≤ C.card) (s : ℝ) :
    (-s / 2) ^ k * termA G v π φ γ k
      = ∑ K ∈ (linked (π := π) (γ := γ)).filter (fun K => K.card = k),
          ∫ Y, (∏ p ∈ K, (-s * v p (hol G (π p) Y) / 2)) * (φ (hol G γ Y) - ∫ y, φ y ∂G.probHaar) ∂(law G ι) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ∫ y, φ y ∂G.probHaar := ⟨_, rfl⟩
  rw [← hc]
  have hyc : ∀ p, Continuous fun z => -s * v p z / 2 := fun p => (continuous_const.mul (hv p)).div_const 2
  unfold termA
  rw [← hc, Finset.mul_sum]
  have e1 : ∀ S ∈ (Finset.univ : Finset I).powersetCard k,
      (-s / 2) ^ k * ∫ Y, (∏ p ∈ S, v p (hol G (π p) Y)) * (φ (hol G γ Y) - c) ∂(law G ι)
        = ∫ Y, (∏ p ∈ S, (-s * v p (hol G (π p) Y) / 2)) * (φ (hol G γ Y) - c) ∂(law G ι) := by
    intro S hS
    have hSk := (Finset.mem_powersetCard.mp hS).2
    rw [← integral_const_mul]
    congr 1
    funext Y
    rw [← mul_assoc]
    congr 1
    rw [← hSk, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ => by ring
  rw [Finset.sum_congr rfl e1]
  have e2 : (linked (π := π) (γ := γ)).filter (fun K => K.card = k)
      = ((Finset.univ : Finset I).powersetCard k).filter fun S => cl π γ S = S := by
    ext S
    simp only [linked, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    tauto
  rw [e2, Finset.sum_filter_of_ne]
  intro S hS hne
  by_contra hcl
  apply hne
  have hSk := (Finset.mem_powersetCard.mp hS).2
  have hlt : (cl π γ S).card < k :=
    hSk ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨cl_subset S, hcl⟩)
  have h0 := integral_prod_mul_sub G π hπ (fun p z => -s * v p z / 2) hyc hφ γ hγ (cl π γ S) fun C hC hclC => by
    have := hk C hclC
    have := Finset.card_le_card hC
    omega
  rw [← hc] at h0
  have h := integral_split G π (fun p z => -s * v p z / 2) hyc (ψ := fun z => φ z - c) (hφ.sub continuous_const) γ
    (cl π γ S) (S \ cl π γ S) (sdiff_cl_subset_Q S)
  rw [Finset.union_sdiff_of_subset (cl_subset S)] at h
  rw [h, h0, zero_mul]

/-- **A constant added to every factor of a set of `k` plaquettes does not change its term**: the products over the
proper subsets have no closed subset. -/
theorem integral_prod_add_const {I : Type*} [Fintype I] (π : I → List (ι × Bool))
    (hπ : ∀ p, ((π p).map Prod.fst).Nodup) (g : I → G.El → ℝ) (hg : ∀ p, Continuous (g p)) {φ : G.El → ℝ}
    (hφ : Continuous φ) (γ : List (ι × Bool)) (hγ : (γ.map Prod.fst).Nodup) (k : ℕ)
    (hk : ∀ C : Finset I, ClosedOn π γ C → k ≤ C.card) (a : ℝ) (S : Finset I) (hS : S.card = k) :
    ∫ Y, (∏ p ∈ S, (g p (hol G (π p) Y) + a)) * (φ (hol G γ Y) - ∫ y, φ y ∂G.probHaar) ∂(law G ι)
      = ∫ Y, (∏ p ∈ S, g p (hol G (π p) Y)) * (φ (hol G γ Y) - ∫ y, φ y ∂G.probHaar) ∂(law G ι) := by
  have e : ∀ Y : ι → G.El, (∏ p ∈ S, (g p (hol G (π p) Y) + a)) * (φ (hol G γ Y) - ∫ y, φ y ∂G.probHaar)
      = ∑ T ∈ S.powerset, a ^ (S \ T).card
          * ((∏ p ∈ T, g p (hol G (π p) Y)) * (φ (hol G γ Y) - ∫ y, φ y ∂G.probHaar)) := by
    intro Y
    rw [Finset.prod_add, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_const]
    ring
  simp_rw [e]
  have hint : ∀ T : Finset I, Integrable (fun Y : ι → G.El => a ^ (S \ T).card
      * ((∏ p ∈ T, g p (hol G (π p) Y)) * (φ (hol G γ Y) - ∫ y, φ y ∂G.probHaar))) (law G ι) := fun T =>
    (integrable_compact _ ((continuous_finsetProd _ fun p _ => (hg p).comp (continuous_hol G (π p))).mul
      ((hφ.comp (continuous_hol G γ)).sub continuous_const))).const_mul _
  rw [integral_finsetSum _ fun T _ => hint T, Finset.sum_eq_single S]
  · rw [Finset.sdiff_self, Finset.card_empty, pow_zero]
    simp only [one_mul]
  · intro T hT hTS
    have hlt : T.card < k :=
      hS ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hT, hTS⟩)
    rw [integral_const_mul, integral_prod_mul_sub G π hπ g hg hφ γ hγ T (fun C hC hcl => by
      have := hk C hcl
      have := Finset.card_le_card hC
      omega), mul_zero]
  · intro h
    exact absurd (Finset.mem_powerset_self S) h

omit [DecidableEq ι] in
/-- **A constant shift of every plaquette's potential does not change the tilted mean.** -/
theorem tilt_shift {I : Type*} [Fintype I] (v : I → G.El → ℝ) (π : I → List (ι × Bool)) (h : (ι → G.El) → ℝ)
    (a s : ℝ) (X : ι → G.El) :
    tilt G 0 s (fun Y => ∑ p, (v p (hol G (π p) Y) - a)) h X
      = tilt G 0 s (fun Y => ∑ p, v p (hol G (π p) Y)) h X := by
  unfold tilt
  rw [kinStep_zero, kinStep_zero, kinStep_zero, kinStep_zero]
  have e : ∀ Y : ι → G.El, Real.exp (-s * (∑ p, (v p (hol G (π p) Y) - a)) / 2)
      = Real.exp (-s * (∑ p, v p (hol G (π p) Y)) / 2) * Real.exp (s * (Fintype.card I * a) / 2) := by
    intro Y
    rw [← Real.exp_add, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    ring
  simp_rw [e]
  have e2 : ∀ Y : ι → G.El, Real.exp (-s * (∑ p, v p (hol G (π p) Y)) / 2)
      * Real.exp (s * (Fintype.card I * a) / 2) * h Y
      = (Real.exp (-s * (∑ p, v p (hol G (π p) Y)) / 2) * h Y) * Real.exp (s * (Fintype.card I * a) / 2) :=
    fun Y => by ring
  simp_rw [e2]
  rw [integral_mul_const, integral_mul_const, mul_div_mul_right _ _ (Real.exp_pos _).ne']

omit [DecidableEq ι] in
/-- **With nonnegative activities the partition function grows with the set.** -/
lemma Zp_mono {I : Type*} (v : I → G.El → ℝ) (hv : ∀ p, Continuous (v p)) (π : I → List (ι × Bool)) (s : ℝ)
    (hpos : ∀ p y, 0 ≤ -s * v p y / 2) {P P' : Finset I} (h : P ⊆ P') : Zp G v π s P ≤ Zp G v π s P' := by
  unfold Zp
  refine integral_mono (integrable_compact _ (continuous_prod_exp G v hv π s P))
    (integrable_compact _ (continuous_prod_exp G v hv π s P')) fun Y => ?_
  have hsd := Finset.prod_sdiff h (f := fun p => Real.exp (-s * v p (hol G (π p) Y) / 2))
  have h1 : 1 ≤ ∏ p ∈ P' \ P, Real.exp (-s * v p (hol G (π p) Y) / 2) := by
    have := Finset.prod_le_prod (s := P' \ P) (f := fun _ => (1 : ℝ))
      (g := fun p => Real.exp (-s * v p (hol G (π p) Y) / 2)) (fun _ _ => zero_le_one)
      (fun p _ => Real.one_le_exp (hpos p _))
    simpa using this
  have h2 : 0 < ∏ p ∈ P, Real.exp (-s * v p (hol G (π p) Y) / 2) := Finset.prod_pos fun p _ => Real.exp_pos _
  show ∏ p ∈ P, Real.exp (-s * v p (hol G (π p) Y) / 2) ≤ ∏ p ∈ P', Real.exp (-s * v p (hol G (π p) Y) / 2)
  rw [← hsd]
  nlinarith

end measure

/-! ### The term of order `k`, uniformly in the volume, by the cluster induction -/

section tree_term

open Classical

variable (G : Gauge) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The constant of the sets of `k` plaquettes. -/
def C7 (M : ℝ) (k T κ : ℕ) : ℝ := (M + M ^ 2) ^ k + (M / 2) ^ k * (M * (k + T + k * (κ + 1))) * Real.exp 1

/-- **The constant of the cluster induction**: `2 Mφ e^{T/κ} (C7 (eκ)^k + (e² κ M)^{k+1})`. -/
def Ktree (M Mφ : ℝ) (k T κ : ℕ) : ℝ :=
  2 * Mφ * Real.exp (T / κ) * (C7 M k T κ * (Real.exp 1 * κ) ^ k + (Real.exp 2 * κ * M) ^ (k + 1))

omit G in
lemma theta_pow_le {κ : ℕ} (hκ : 1 ≤ κ) (n : ℕ) : (1 + 1 / (κ : ℝ)) ^ n ≤ Real.exp (n / κ) := by
  have h := Real.add_one_le_exp (1 / (κ : ℝ))
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast hκ
  calc (1 + 1 / (κ : ℝ)) ^ n ≤ Real.exp (1 / κ) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
    _ = Real.exp (n / κ) := by rw [← Real.exp_nat_mul]; congr 1; ring

set_option maxHeartbeats 2000000 in
/-- **The term of order `k`, uniformly in the volume, by the cluster induction.** If every closed set on the word
has at least `k` plaquettes, at most `T` plaquettes touch the word and every plaquette meets at most `κ` others,
then for `|s| ≤ 1`, `|s| M ≤ 1`, `|s| M (k + T + k(κ+1)) ≤ 1` and `e² κ M |s| ≤ 1`:

  `|⟨φ(hol γ)⟩_s − ∫ φ − (−s/2)^k · termA| ≤ Ktree M Mφ k T κ · |s|^{k+1}`,

with no dependence on the number of plaquettes or links, and no counting of connected sets. -/
theorem abs_tilt_sub_term_le_tree {I : Type*} [Fintype I] (v : I → G.El → ℝ)
    (hv : ∀ p, Continuous (v p)) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ p y, |v p y| ≤ M)
    (π : I → List (ι × Bool)) (hπ : ∀ p, ((π p).map Prod.fst).Nodup) {φ : G.El → ℝ} (hφ : Continuous φ)
    {Mφ : ℝ} (hMφ : ∀ y, |φ y| ≤ Mφ) (γ : List (ι × Bool)) (hγ : (γ.map Prod.fst).Nodup) (k : ℕ)
    (hk : ∀ C : Finset I, ClosedOn π γ C → k ≤ C.card) {T κ : ℕ} (hκ1 : 1 ≤ κ)
    (hT : (Finset.univ.filter fun q => Touch π γ q).card ≤ T)
    (hκ : ∀ p, (Finset.univ.filter fun q => q ≠ p ∧ Adj π p q).card ≤ κ)
    {s : ℝ} (hs : |s| ≤ 1) (hsM : |s| * M ≤ 1) (hs1 : |s| * M * (k + T + k * (κ + 1)) ≤ 1)
    (hs2 : Real.exp 2 * κ * M * |s| ≤ 1) (X : ι → G.El) :
    |tilt G 0 s (fun Y => ∑ p, v p (hol G (π p) Y)) (fun Y => φ (hol G γ Y)) X - ∫ y, φ y ∂G.probHaar
        - (-s / 2) ^ k * termA G v π φ γ k| ≤ Ktree M Mφ k T κ * |s| ^ (k + 1) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ∫ y, φ y ∂G.probHaar := ⟨_, rfl⟩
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
  have hwc : Continuous fun Y : ι → G.El => φ (hol G γ Y) := hφ.comp (continuous_hol G γ)
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast hκ1
  have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hee : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
  -- the shift of the potential
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = if 0 ≤ s then M else -M := ⟨_, rfl⟩
  have hsa : s * a = |s| * M := by
    rw [ha]
    split_ifs with h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]
      ring
  have hab : |a| = M := by
    rw [ha]
    split_ifs <;> simp [abs_of_nonneg hM0]
  obtain ⟨v', hv'⟩ : ∃ v' : I → G.El → ℝ, v' = fun p y => v p y - a := ⟨_, rfl⟩
  have hv'c : ∀ p, Continuous (v' p) := fun p => by rw [hv']; exact (hv p).sub continuous_const
  have hM' : ∀ p y, |v' p y| ≤ 2 * M := fun p y => by
    rw [hv']
    calc |v p y - a| ≤ |v p y| + |a| := abs_sub _ _
      _ ≤ 2 * M := by rw [hab]; linarith [hM p y]
  have hyb : ∀ p y, |-s * v p y / 2| ≤ |s| * M / 2 := fun p y => by
    rw [abs_div, abs_mul, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have := mul_le_mul_of_nonneg_left (hM p y) hs0
    linarith
  have hxe : ∀ p y, -s * v' p y / 2 = -s * v p y / 2 + |s| * M / 2 := fun p y => by
    rw [hv', ← hsa]
    ring
  have hx0 : ∀ p y, 0 ≤ -s * v' p y / 2 := fun p y => by
    rw [hxe]
    linarith [neg_abs_le (-s * v p y / 2), hyb p y]
  have hx1 : ∀ p y, -s * v' p y / 2 ≤ |s| * M := fun p y => by
    rw [hxe]
    linarith [le_abs_self (-s * v p y / 2), hyb p y]
  -- the decomposition and the term
  have hts : tilt G 0 s (fun Y => ∑ p, v' p (hol G (π p) Y)) (fun Y => φ (hol G γ Y)) X
      = tilt G 0 s (fun Y => ∑ p, v p (hol G (π p) Y)) (fun Y => φ (hol G γ Y)) X := by
    rw [hv']
    exact tilt_shift G v π _ a s X
  have hdec := tilt_sub_eq_sum G v' hv'c hM' π hφ γ s X
  rw [hts, ← hc] at hdec
  have hterm := term_eq_linked G v hv π hπ hφ γ hγ k hk s
  rw [← hc] at hterm
  rw [← hc, hdec, hterm, Finset.sum_filter, ← Finset.sum_sub_distrib]
  -- the activities
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = Real.exp (|s| * M) - 1 := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by rw [hδdef]; linarith [Real.one_le_exp (mul_nonneg hs0 hM0)]
  have hδ : δ ≤ |s| * M * Real.exp 1 := by
    have h := abs_exp_sub_one_le (|s| * M)
    rw [abs_of_nonneg (mul_nonneg hs0 hM0)] at h
    rw [hδdef]
    calc Real.exp (|s| * M) - 1 ≤ |Real.exp (|s| * M) - 1| := le_abs_self _
      _ ≤ |s| * M * Real.exp (|s| * M) := h
      _ ≤ |s| * M * Real.exp 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsM) (mul_nonneg hs0 hM0)
  have hgb : ∀ p y, |Real.exp (-s * v' p y / 2) - 1| ≤ δ := fun p y => by
    rw [abs_of_nonneg (by linarith [Real.one_le_exp (hx0 p y)]), hδdef]
    linarith [Real.exp_le_exp.mpr (hx1 p y)]
  have hprodc : ∀ (g : I → G.El → ℝ), (∀ p, Continuous (g p)) → ∀ A : Finset I,
      Continuous fun Y : ι → G.El => ∏ p ∈ A, g p (hol G (π p) Y) := fun g hg A =>
    continuous_finsetProd _ fun p _ => (hg p).comp (continuous_hol G (π p))
  have hgc : ∀ p, Continuous fun z => Real.exp (-s * v' p z / 2) - 1 := fun p =>
    (Real.continuous_exp.comp ((continuous_const.mul (hv'c p)).div_const 2)).sub continuous_const
  have hxc : ∀ p, Continuous fun z => -s * v' p z / 2 := fun p => (continuous_const.mul (hv'c p)).div_const 2
  have hyc : ∀ p, Continuous fun z => -s * v p z / 2 := fun p => (continuous_const.mul (hv p)).div_const 2
  -- the terms of the sets
  have hw0 : ∀ K : Finset I, K.card < k →
      ∫ Y, (∏ p ∈ K, (Real.exp (-s * v' p (hol G (π p) Y) / 2) - 1)) * (φ (hol G γ Y) - c) ∂(law G ι) = 0 := by
    intro K hK
    have h0 := integral_prod_mul_sub G π hπ (fun p z => Real.exp (-s * v' p z / 2) - 1) hgc hφ γ hγ K
      fun C hC hclC => by
        have := hk C hclC
        have := Finset.card_le_card hC
        omega
    rw [← hc] at h0
    exact h0
  have hwb : ∀ K : Finset I,
      |∫ Y, (∏ p ∈ K, (Real.exp (-s * v' p (hol G (π p) Y) / 2) - 1)) * (φ (hol G γ Y) - c) ∂(law G ι)|
        ≤ 2 * Mφ * δ ^ K.card := fun K => by
    apply abs_integral_law_le G
    intro Y
    rw [abs_mul, Finset.abs_prod]
    calc (∏ p ∈ K, |Real.exp (-s * v' p (hol G (π p) Y) / 2) - 1|) * |φ (hol G γ Y) - c|
        ≤ δ ^ K.card * (2 * Mφ) := by
          refine mul_le_mul ?_ (hphic Y) (abs_nonneg _) (pow_nonneg hδ0 _)
          rw [← Finset.prod_const]
          exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p _ => hgb p _
      _ = 2 * Mφ * δ ^ K.card := by ring
  have hYb : ∀ K : Finset I,
      |∫ Y, (∏ p ∈ K, (-s * v p (hol G (π p) Y) / 2)) * (φ (hol G γ Y) - c) ∂(law G ι)|
        ≤ 2 * Mφ * (|s| * M / 2) ^ K.card := fun K => by
    apply abs_integral_law_le G
    intro Y
    rw [abs_mul, Finset.abs_prod]
    calc (∏ p ∈ K, |-s * v p (hol G (π p) Y) / 2|) * |φ (hol G γ Y) - c|
        ≤ (|s| * M / 2) ^ K.card * (2 * Mφ) := by
          refine mul_le_mul ?_ (hphic Y) (abs_nonneg _) (pow_nonneg (by positivity) _)
          rw [← Finset.prod_const]
          exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p _ => hyb p _
      _ = 2 * Mφ * (|s| * M / 2) ^ K.card := by ring
  have hwY : ∀ K : Finset I, K.card = k →
      |(∫ Y, (∏ p ∈ K, (Real.exp (-s * v' p (hol G (π p) Y) / 2) - 1)) * (φ (hol G γ Y) - c) ∂(law G ι))
        - ∫ Y, (∏ p ∈ K, (-s * v p (hol G (π p) Y) / 2)) * (φ (hol G γ Y) - c) ∂(law G ι)|
        ≤ 2 * Mφ * |s| ^ (k + 1) * (M + M ^ 2) ^ k := by
    intro K hK
    have hadd := integral_prod_add_const G π hπ (fun p z => -s * v p z / 2) hyc hφ γ hγ k hk (|s| * M / 2) K hK
    rw [← hc] at hadd
    rw [← hadd]
    simp_rw [← hxe]
    have i1 : Integrable (fun Y : ι → G.El =>
        (∏ p ∈ K, (Real.exp (-s * v' p (hol G (π p) Y) / 2) - 1)) * (φ (hol G γ Y) - c)) (law G ι) :=
      integrable_compact _ ((hprodc _ hgc K).mul (hwc.sub continuous_const))
    have i2 : Integrable (fun Y : ι → G.El =>
        (∏ p ∈ K, (-s * v' p (hol G (π p) Y) / 2)) * (φ (hol G γ Y) - c)) (law G ι) :=
      integrable_compact _ ((hprodc _ hxc K).mul (hwc.sub continuous_const))
    rw [← integral_sub i1 i2]
    apply abs_integral_law_le G
    intro Y
    rw [← sub_mul, abs_mul]
    have h1 := abs_prod_sub_prod_le K (fun p => Real.exp (-s * v' p (hol G (π p) Y) / 2) - 1)
      (fun p => -s * v' p (hol G (π p) Y) / 2) hM0 (sq_nonneg M) hs0 hs
      (fun p _ => by rw [abs_of_nonneg (hx0 p _)]; linarith [hx1 p (hol G (π p) Y)])
      (fun p _ => by
        have hxp1 : |-s * v' p (hol G (π p) Y) / 2| ≤ 1 := by
          rw [abs_of_nonneg (hx0 p _)]; linarith [hx1 p (hol G (π p) Y)]
        refine (abs_exp_sub_one_sub_le' hxp1).trans ?_
        have h0 := hx0 p (hol G (π p) Y)
        have h1 := hx1 p (hol G (π p) Y)
        calc (-s * v' p (hol G (π p) Y) / 2) ^ 2 ≤ (|s| * M) ^ 2 := pow_le_pow_left₀ h0 h1 2
          _ = |s| ^ 2 * M ^ 2 := by ring)
    rw [hK] at h1
    calc |∏ p ∈ K, (Real.exp (-s * v' p (hol G (π p) Y) / 2) - 1) - ∏ p ∈ K, (-s * v' p (hol G (π p) Y) / 2)|
          * |φ (hol G γ Y) - c|
        ≤ (|s| ^ (k + 1) * (M + M ^ 2) ^ k) * (2 * Mφ) :=
          mul_le_mul h1 (hphic Y) (abs_nonneg _) (mul_nonneg (pow_nonneg hs0 _)
            (pow_nonneg (add_nonneg hM0 (sq_nonneg M)) _))
      _ = 2 * Mφ * |s| ^ (k + 1) * (M + M ^ 2) ^ k := by ring
  -- the ratios
  have hD : ∀ p, (Finset.univ.filter fun q => Adj π p q).card ≤ κ + 1 := fun p => by
    refine (Finset.card_le_card (t := insert p (Finset.univ.filter fun q => q ≠ p ∧ Adj π p q)) ?_).trans
      ((Finset.card_insert_le _ _).trans (by have := hκ p; omega))
    intro q hq
    by_cases hqp : q = p
    · exact hqp ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqp, (Finset.mem_filter.mp hq).2⟩)
  have hZ := Zp_pos G v' hv'c hM' π s (Finset.univ : Finset I)
  have hρ : ∀ K : Finset I,
      0 ≤ Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ ∧
        1 - Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ
          ≤ (Real.exp (|s| * M * (K.card + T + K.card * (κ + 1))) - 1)
            * (Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ) := by
    intro K
    have hZP := Zp_pos G v' hv'c hM' π s (Qset π γ K)
    refine ⟨(div_pos hZP hZ).le, ?_⟩
    obtain ⟨-, h2⟩ := Zp_ratio G v' hv'c hM' π s (Qset π γ K)
    have hc' : ((Finset.univ \ Qset π γ K).card : ℝ) ≤ K.card + T + K.card * (κ + 1) := by
      exact_mod_cast card_sdiff_Q_le π γ hT hD K
    have he : Real.exp (|s| * (2 * M) * ((Finset.univ \ Qset π γ K).card : ℝ) / 2)
        ≤ Real.exp (|s| * M * (K.card + T + K.card * (κ + 1))) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hc' (mul_nonneg hs0 hM0)
      linarith
    have h3 : 1 ≤ Real.exp (|s| * M * (K.card + T + K.card * (κ + 1)))
        * (Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ) := by
      rw [← mul_div_assoc, le_div_iff₀ hZ, one_mul]
      exact h2.trans (mul_le_mul_of_nonneg_right he hZP.le)
    linarith
  -- the tree inequality
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = 1 / (Real.exp 1 * κ) := ⟨_, rfl⟩
  have hμ0 : 0 ≤ μ := by rw [hμdef]; positivity
  have hμe : Real.exp 1 * κ * μ = 1 := by rw [hμdef]; field_simp
  have hS : ∑ K ∈ linked (π := π) (γ := γ),
      μ ^ K.card * (Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ) ≤ Real.exp (T / κ) := by
    have hθ1 : (1 : ℝ) ≤ 1 + 1 / (κ : ℝ) := by
      have : (0 : ℝ) ≤ 1 / (κ : ℝ) := by positivity
      linarith
    have hstep : 1 + μ * (1 + 1 / (κ : ℝ)) ^ κ ≤ 1 + 1 / (κ : ℝ) := by
      have h := theta_pow_le hκ1 κ
      rw [div_self hκ0.ne'] at h
      have : μ * (1 + 1 / (κ : ℝ)) ^ κ ≤ μ * Real.exp 1 := mul_le_mul_of_nonneg_left h hμ0
      have : μ * Real.exp 1 = 1 / κ := by rw [hμdef]; field_simp
      linarith
    have htb := tree_bound (π := π) (Zp G v' π s) (fun P P' h => Zp_mono G v' hv'c π s hx0 h)
      (fun P => (Zp_pos G v' hv'c hM' π s P).le) hκ hμ0 hθ1 hstep Finset.univ (γ.map Prod.fst).toFinset
    rw [← linked_eq π γ, ← touch_eq π γ] at htb
    simp_rw [← Qset_eq π γ] at htb
    have hθT : (1 + 1 / (κ : ℝ)) ^ (Finset.univ.filter fun q => Touch π γ q).card ≤ Real.exp (T / κ) :=
      (pow_le_pow_right₀ hθ1 hT).trans (theta_pow_le hκ1 T)
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, div_le_iff₀ hZ]
    exact htb.trans (mul_le_mul_of_nonneg_right hθT hZ.le)
  -- the bound on each linked set
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 * Mφ * |s| ^ (k + 1) * C7 M k T κ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * Mφ * (Real.exp 2 * κ * M * |s|) ^ (k + 1) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA, C7]
    refine mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hs0 _)) (add_nonneg
      (pow_nonneg (add_nonneg hM0 (sq_nonneg M)) _) (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _)
      (mul_nonneg hM0 (by positivity))) (Real.exp_pos _).le))
  have hB0 : 0 ≤ B := by rw [hB]; exact mul_nonneg (by positivity) (pow_nonneg (by positivity) _)
  have hr : Real.exp 1 * κ * δ ≤ Real.exp 2 * κ * M * |s| := by
    rw [← hee]
    have := mul_le_mul_of_nonneg_left hδ (mul_nonneg (Real.exp_pos 1).le hκ0.le)
    nlinarith [Real.exp_pos 1]
  have hr0 : 0 ≤ Real.exp 1 * κ * δ := mul_nonneg (mul_nonneg (Real.exp_pos 1).le hκ0.le) hδ0
  have hK : ∀ K ∈ linked (π := π) (γ := γ),
      |(∫ Y, (∏ p ∈ K, (Real.exp (-s * v' p (hol G (π p) Y) / 2) - 1)) * (φ (hol G γ Y) - c) ∂(law G ι))
          * (Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ)
        - (if K.card = k then
            ∫ Y, (∏ p ∈ K, (-s * v p (hol G (π p) Y) / 2)) * (φ (hol G γ Y) - c) ∂(law G ι) else 0)|
        ≤ (A * (Real.exp 1 * κ) ^ k + B) * (μ ^ K.card * (Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ)) := by
    intro K _
    obtain ⟨hρ0, hρ1⟩ := hρ K
    have hρle : Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ ≤ 1 :=
      (div_le_one hZ).mpr (Zp_mono G v' hv'c π s hx0 (Finset.subset_univ _))
    have hw := hwb K
    have hYK := hYb K
    have h0 := hw0 K
    have hwYK := hwY K
    generalize Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ = ρ at hρ0 hρ1 hρle ⊢
    generalize (∫ Y, (∏ p ∈ K, (Real.exp (-s * v' p (hol G (π p) Y) / 2) - 1)) * (φ (hol G γ Y) - c)
      ∂(law G ι)) = w at hw h0 hwYK ⊢
    generalize (∫ Y, (∏ p ∈ K, (-s * v p (hol G (π p) Y) / 2)) * (φ (hol G γ Y) - c) ∂(law G ι)) = Yv
      at hYK hwYK ⊢
    have hR0 : 0 ≤ (A * (Real.exp 1 * κ) ^ k + B) * (μ ^ K.card * ρ) :=
      mul_nonneg (add_nonneg (mul_nonneg hA0 (by positivity)) hB0) (mul_nonneg (pow_nonneg hμ0 _) hρ0)
    rcases lt_trichotomy K.card k with hlt | heq | hgt
    · rw [h0 hlt, zero_mul, if_neg (by omega), sub_zero, abs_zero]
      exact hR0
    · rw [if_pos heq]
      rw [heq] at hρ1 hYK hR0
      rw [heq]
      have hm0 : 0 ≤ |s| * M * (k + T + k * (κ + 1)) := mul_nonneg (mul_nonneg hs0 hM0) (by positivity)
      have hm : Real.exp (|s| * M * (k + T + k * (κ + 1))) - 1 ≤ |s| * M * (k + T + k * (κ + 1)) * Real.exp 1 := by
        have h := abs_exp_sub_one_le (|s| * M * (k + T + k * (κ + 1)))
        rw [abs_of_nonneg hm0] at h
        calc Real.exp (|s| * M * (k + T + k * (κ + 1))) - 1
            ≤ |Real.exp (|s| * M * (k + T + k * (κ + 1))) - 1| := le_abs_self _
          _ ≤ |s| * M * (k + T + k * (κ + 1)) * Real.exp (|s| * M * (k + T + k * (κ + 1))) := h
          _ ≤ |s| * M * (k + T + k * (κ + 1)) * Real.exp 1 :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs1) hm0
      have h1ρ : |1 - ρ| ≤ |s| * M * (k + T + k * (κ + 1)) * Real.exp 1 * ρ := by
        rw [abs_of_nonneg (by linarith)]
        exact hρ1.trans (mul_le_mul_of_nonneg_right hm hρ0)
      have hpowμ : (Real.exp 1 * κ) ^ k * μ ^ k = 1 := by rw [← mul_pow, hμe, one_pow]
      calc |w * ρ - Yv| = |(w - Yv) * ρ - Yv * (1 - ρ)| := by ring_nf
        _ ≤ |(w - Yv) * ρ| + |Yv * (1 - ρ)| := abs_sub _ _
        _ = |w - Yv| * ρ + |Yv| * |1 - ρ| := by rw [abs_mul, abs_mul, abs_of_nonneg hρ0]
        _ ≤ 2 * Mφ * |s| ^ (k + 1) * (M + M ^ 2) ^ k * ρ
              + 2 * Mφ * (|s| * M / 2) ^ k * (|s| * M * (k + T + k * (κ + 1)) * Real.exp 1 * ρ) :=
            add_le_add (mul_le_mul_of_nonneg_right (hwYK heq) hρ0)
              (mul_le_mul hYK h1ρ (abs_nonneg _) (mul_nonneg (by positivity) (pow_nonneg (by positivity) _)))
        _ = A * ρ := by rw [hA, C7, div_pow, div_pow, mul_pow]; ring
        _ = A * (Real.exp 1 * κ) ^ k * (μ ^ k * ρ) := by
            rw [show A * (Real.exp 1 * κ) ^ k * (μ ^ k * ρ) = A * ((Real.exp 1 * κ) ^ k * μ ^ k) * ρ by ring,
              hpowμ, mul_one]
        _ ≤ (A * (Real.exp 1 * κ) ^ k + B) * (μ ^ k * ρ) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB0) (mul_nonneg (pow_nonneg hμ0 _) hρ0)
    · rw [if_neg (by omega), sub_zero, abs_mul, abs_of_nonneg hρ0]
      have hδμ : Real.exp 1 * κ * δ * μ = δ := by rw [hμdef]; field_simp
      have hpow : δ ^ K.card = (Real.exp 1 * κ * δ) ^ K.card * μ ^ K.card := by
        conv_lhs => rw [← hδμ]
        rw [mul_pow]
      have hr1 : Real.exp 1 * κ * δ ≤ 1 := hr.trans hs2
      have hle : (Real.exp 1 * κ * δ) ^ K.card ≤ (Real.exp 2 * κ * M * |s|) ^ (k + 1) :=
        (pow_le_pow_of_le_one hr0 hr1 (by omega)).trans (pow_le_pow_left₀ hr0 hr _)
      calc |w| * ρ ≤ 2 * Mφ * δ ^ K.card * ρ := mul_le_mul_of_nonneg_right hw hρ0
        _ = 2 * Mφ * (Real.exp 1 * κ * δ) ^ K.card * (μ ^ K.card * ρ) := by rw [hpow]; ring
        _ ≤ 2 * Mφ * (Real.exp 2 * κ * M * |s|) ^ (k + 1) * (μ ^ K.card * ρ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity))
              (mul_nonneg (pow_nonneg hμ0 _) hρ0)
        _ = B * (μ ^ K.card * ρ) := by rw [hB]
        _ ≤ (A * (Real.exp 1 * κ) ^ k + B) * (μ ^ K.card * ρ) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg hA0 (by positivity)))
              (mul_nonneg (pow_nonneg hμ0 _) hρ0)
  -- the sum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hK).trans ?_)
  rw [← Finset.mul_sum]
  calc (A * (Real.exp 1 * κ) ^ k + B) * ∑ K ∈ linked (π := π) (γ := γ),
        μ ^ K.card * (Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ)
      ≤ (A * (Real.exp 1 * κ) ^ k + B) * Real.exp (T / κ) :=
        mul_le_mul_of_nonneg_left hS (add_nonneg (mul_nonneg hA0 (by positivity)) hB0)
    _ = Ktree M Mφ k T κ * |s| ^ (k + 1) := by rw [hA, hB, Ktree]; ring

end tree_term

/-! ### The coarse plaquette of `1 + i + j` in a finite region of `ℤ⁴` -/

section region

open Classical

variable (G : Gauge) (L : Finset Link) (F : Finset Face) (hF : ∀ f ∈ F, ∀ r ∈ faceWord f, r.1 ∈ L)

/-- **A plaquette of the region meets at most 20 others**: five more on each of its four links. -/
lemma card_adj_ne_le (p : {f : Face // f ∈ F}) :
    (Finset.univ.filter fun q => q ≠ p ∧ Adj (regionWord L F hF) p q).card ≤ 20 := by
  refine (Finset.card_le_card (t := (lnk (regionWord L F hF) p).biUnion
    fun u => (Finset.univ.filter fun q => u ∈ lnk (regionWord L F hF) q).erase p) ?_).trans ?_
  · intro q hq
    obtain ⟨hqp, u, hu⟩ := (Finset.mem_filter.mp hq).2
    obtain ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu
    exact Finset.mem_biUnion.mpr
      ⟨u, hu1, Finset.mem_erase.mpr ⟨hqp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2⟩⟩⟩
  · refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (g := fun _ => 5) fun u hu => ?_).trans ?_)
    · have hp : p ∈ Finset.univ.filter fun q => u ∈ lnk (regionWord L F hF) q :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
      rw [Finset.card_erase_of_mem hp]
      have := card_on_link_le L F hF u
      omega
    · rw [Finset.sum_const, smul_eq_mul]
      have := card_lnk_region_le L F hF p
      omega

omit G in
lemma exp_two_lt : Real.exp 2 < 7.4 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]
  nlinarith [Real.exp_pos 1]

/-- **The term of order seven of the coarse plaquette, uniformly in the volume, by the cluster induction.** On any
finite set `L` of links of `ℤ⁴` holding the coarse loop of `1 + i + j`, with one coupling `s` on every plaquette of
any finite set `F` of plaquettes of `L`, `|v_p| ≤ M`, `|φ| ≤ Mφ`, `|s| ≤ 1` and `226 |s| M ≤ 1`: the tilted mean is
`∫ φ + (−s/2)⁷ · termA` up to `Ktree M Mφ 7 72 20 · |s|⁸`. -/
theorem coarse_seven_term_tree (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L)
    (v : {f : Face // f ∈ F} → G.El → ℝ) (hv : ∀ p, Continuous (v p)) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ p y, |v p y| ≤ M) {φ : G.El → ℝ} (hφ : Continuous φ) {Mφ : ℝ} (hMφ : ∀ y, |φ y| ≤ Mφ)
    {s : ℝ} (hs : |s| ≤ 1) (hsM : |s| * M * 226 ≤ 1) (X : {u : Link // u ∈ L} → G.El) :
    |tilt G 0 s (fun Y => ∑ p, v p (hol G (regionWord L F hF p) Y))
        (fun Y => φ (hol G (restrictWord L (coarseLoop k) hk) Y)) X - ∫ y, φ y ∂G.probHaar
        - (-s / 2) ^ 7 * termA G v (regionWord L F hF) φ (restrictWord L (coarseLoop k) hk) 7|
      ≤ Ktree M Mφ 7 72 20 * |s| ^ 8 := by
  have hsM0 : 0 ≤ |s| * M := mul_nonneg (abs_nonneg s) hM0
  have he := exp_two_lt
  refine abs_tilt_sub_term_le_tree G v hv hM0 hM (regionWord L F hF) (regionWord_nodup L F hF) hφ hMφ _
    (restrictWord_nodup L hk (coarseLoop_nodup k)) 7 (seven_le_card_region L F hF k hk) (by norm_num)
    (card_touch_le L F hF k hk) (fun p => by convert card_adj_ne_le L F hF p using 3) hs (by linarith) ?_ ?_ X
  · norm_num
    linarith
  · have h20 : ((20 : ℕ) : ℝ) = 20 := by norm_num
    rw [h20]
    have := mul_le_mul_of_nonneg_right he.le hsM0
    nlinarith

/-- **The coarse loop first moves at order seven, uniformly in the volume, by the cluster induction**, for any group,
given the value `c` of every Fano sphere and the mean zero of `ret`: with the Wilson action on the plaquettes of `F`
and `|s| ≤ 1/452`, the tilted mean of `ret` on the coarse loop is `(s/2)⁷ · #(closed sets of seven) · c` up to
`Ktree 2 1 7 72 20 · |s|⁸`. -/
theorem coarse_loop_seven_tree_of (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) (c : ℝ)
    (hsph : SevenNonzero.SphereValueIs G L k c) (hret : ∫ g, ret G g ∂G.probHaar = 0) {s : ℝ}
    (hs : |s| * 452 ≤ 1) (X : {u : Link // u ∈ L} → G.El) :
    |SpatialFirstOrder.tilt G 0 s (fun Y => ∑ p, G.price (hol G (regionWord L F hF p) Y))
        (fun Y => ret G (hol G (restrictWord L (coarseLoop k) hk) Y)) X
        - (s / 2) ^ 7 * (((Finset.univ : Finset {f : Face // f ∈ F}).powersetCard 7 |>.filter fun S =>
          ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S).card : ℝ) * c|
      ≤ Ktree 2 1 7 72 20 * |s| ^ 8 := by
  have hprice : ∀ y : G.El, |G.price y| ≤ 2 := fun y => by
    have h := ret_mem G y
    simp only [ret] at h
    exact abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩
  have hs0 := abs_nonneg s
  have h := coarse_seven_term_tree G L F hF k hk (fun _ => G.price) (fun _ => G.continuous_price)
    (M := 2) (by norm_num) (fun _ y => hprice y) (continuous_ret _) (Mφ := 1)
    (fun y => abs_le.mpr (ret_mem _ y)) (by linarith) (by linarith) X
  rw [SevenNonzero.coefficient_eq_of G L F hF k hk c hsph hret, hret, sub_zero] at h
  convert h using 3
  ring

/-- **For `SU(N)`, `N ≥ 3`, by the cluster induction.** -/
theorem coarse_loop_seven_tree_su (n : ℕ) (hn : 2 ≤ n) (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) {s : ℝ}
    (hs : |s| * 452 ≤ 1) (X : {u : Link // u ∈ L} → (SpecialUnitary.suGauge n).El) :
    |SpatialFirstOrder.tilt (SpecialUnitary.suGauge n) 0 s
        (fun Y => ∑ p, (SpecialUnitary.suGauge n).price (hol (SpecialUnitary.suGauge n) (regionWord L F hF p) Y))
        (fun Y => ret (SpecialUnitary.suGauge n)
          (hol (SpecialUnitary.suGauge n) (restrictWord L (coarseLoop k) hk) Y)) X
        - (s / 2) ^ 7 * (((Finset.univ : Finset {f : Face // f ∈ F}).powersetCard 7 |>.filter fun S =>
          ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S).card : ℝ)
          * SevenNonzero.surfaceValue (SpecialUnitary.suGauge n)|
      ≤ Ktree 2 1 7 72 20 * |s| ^ 8 := by
  obtain ⟨z, ω, hz, hω, hω2⟩ := SevenNonzero.exists_central_su_sq n hn
  exact coarse_loop_seven_tree_of _ L F hF k hk _
    (SevenNonzero.sphereValueIs_center _ L (SpecialUnitary.scalarCommutant_suGauge n) hz hω hω2 k)
    (SevenNonzero.integral_ret_eq_zero _ hz (SevenNonzero.ne_one_of_sq_ne_one hω2)) hs X

/-- **For `SU(2)`, by the cluster induction**: the value of a sphere is `(1/2)¹⁴`. -/
theorem coarse_loop_seven_tree_su2 (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) {s : ℝ} (hs : |s| * 452 ≤ 1)
    (X : {u : Link // u ∈ L} → (SpecialUnitary.suGauge 1).El) :
    |SpatialFirstOrder.tilt (SpecialUnitary.suGauge 1) 0 s
        (fun Y => ∑ p, (SpecialUnitary.suGauge 1).price (hol (SpecialUnitary.suGauge 1) (regionWord L F hF p) Y))
        (fun Y => ret (SpecialUnitary.suGauge 1)
          (hol (SpecialUnitary.suGauge 1) (restrictWord L (coarseLoop k) hk) Y)) X
        - (s / 2) ^ 7 * (((Finset.univ : Finset {f : Face // f ∈ F}).powersetCard 7 |>.filter fun S =>
          ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S).card : ℝ) * (1 / 2) ^ 14|
      ≤ Ktree 2 1 7 72 20 * |s| ^ 8 :=
  coarse_loop_seven_tree_of _ L F hF k hk _ (SevenNonzero.sphereValueIs_su2 L k) SevenNonzero.integral_ret_su2 hs X

/-- **For `U(N)`, `N ≥ 1`, by the cluster induction.** -/
theorem coarse_loop_seven_tree_u (n : ℕ) (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) {s : ℝ}
    (hs : |s| * 452 ≤ 1) (X : {u : Link // u ∈ L} → (UnitaryCommutant.unitaryGauge n).El) :
    |SpatialFirstOrder.tilt (UnitaryCommutant.unitaryGauge n) 0 s
        (fun Y => ∑ p, (UnitaryCommutant.unitaryGauge n).price
          (hol (UnitaryCommutant.unitaryGauge n) (regionWord L F hF p) Y))
        (fun Y => ret (UnitaryCommutant.unitaryGauge n)
          (hol (UnitaryCommutant.unitaryGauge n) (restrictWord L (coarseLoop k) hk) Y)) X
        - (s / 2) ^ 7 * (((Finset.univ : Finset {f : Face // f ∈ F}).powersetCard 7 |>.filter fun S =>
          ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S).card : ℝ)
          * SevenNonzero.surfaceValue (UnitaryCommutant.unitaryGauge n)|
      ≤ Ktree 2 1 7 72 20 * |s| ^ 8 := by
  obtain ⟨z, ω, hz, hω, hω2⟩ := SevenNonzero.exists_central_unitary_sq n
  exact coarse_loop_seven_tree_of _ L F hF k hk _
    (SevenNonzero.sphereValueIs_center _ L (UnitaryCommutant.scalarCommutant_unitaryGauge n) hz hω hω2 k)
    (SevenNonzero.integral_ret_eq_zero _ hz (SevenNonzero.ne_one_of_sq_ne_one hω2)) hs X

end region

end YangMills.SevenTree
