import YMGap.SignedGasReady
import YMGap.SectorCyclesQ

/-!
# The closed `ℤ_q` fields as a polymer gas, ready for their cluster expansion (2026-11-24)

## Where this comes from

Tom, 2026-11-24: "The ℤ_q gas (#1)", step (C) of `scratch_zqsectors/PLAN.md`. `SectorCyclesQ` wrote each `ℤ_q`
sector of `G₀ × ℤ_q` as `Re(q^{−|F|} Σ_{τ ∈ sector} G(τ))` with `G(τ) = Σ_{ω closed} Π_p w_β(ω_p) χ(−τ·ω)`,
`w_β(a) = e^{−β(1 − cos 2πa/q)}`. For `ℤ/2` the record wrote `G(τ)` as a gas of connected closed polymers
(`SignedGas`) and made it ready for their cluster expansion (`SignedGasReady`). Here the same for every `q ≥ 2`.

## What changes from `ℤ/2`

A closed `ℤ/2` field is its support; a closed `ℤ_q` field is a support with a labelling. So the polymer is the
**support**, a nonempty set of faces connected through cubes (`Poly`), and its activity is the sum over the closed
labellings with exactly that support (`act`). Two supports that neither meet nor touch carry independent labellings:
the restrictions of a closed field to them are closed, since a cube meets at most one of them (`res_closed`,
`Zs_union`). The activity is real because `ω ↦ −ω` conjugates the summand for an even weight (`star_Zs`).

## What is here

* For any `D : Matrix C F (ZMod q)`: the pattern `pat D`, the adjacency of faces through a common cube, `Poly`,
  `Clash`, **`clash_hard`**; the components `comps`, `faces`, **`comps_faces`**, **`faces_comps`**; `lab`, `summand`,
  `Zs`, **`Zs_union`**, **`Zs_faces`**, `sum_Zs`; **`star_Zs`**, `act`, `act_coe`.
* **`closed_eq_gas`**: `Σ_{Dω = 0} Π_p w(ω_p) χ(−τ·ω) = Σ_s Gas.value (Clash D) (act τ) s` for an even weight with
  `w 0 = 1`.
* `sum_supp_eq` (the fields with support `γ` weigh `(Σ_{a≠0} w a)^{|γ|}` exactly), **`abs_act_le`**:
  `|A_τ(γ)| ≤ (Σ_{a≠0} w a)^{|γ|}`; **`act_eq_of_orth`**, **`act_eq_of_exact`**: a polymer whose closed fields are
  coboundaries has `A_τ = A_0` for every cycle `τ`.
* On the torus with four periods: `wq_zero`, `wq_neg`, **`xGq_eq_gas`**, `abs_xact_le`, **`xact_eq_of_exact`**.
* Readiness, for `q ≥ 2`: **`pat_xd2q`** (the `ℤ_q` cube coboundary has the nonzero pattern of the `ℤ/2` one, so the
  record's geometry applies: `adj_eq`), `bases`, `polySupp`, **`tests`**, `linked`, **`coverNumber_le`**,
  `rooted_le`, `yq` (the single-face weight `y_q(β) = Σ_{a≠0} w_β(a)`), **`hit_of_le`**, **`ready_of_le`** (any activity
  bounded by `y^{|γ|}`), `hit`, `ready`, `total_eq`;
  **`log_xGq`**: on a torus whose periods are multiples of `N`, under `486² K y_q e^{81(a+1)} ≤ 1/2`, `G(τ)` is real
  and `log G(τ) = Gas.logSum (Clash) (A_τ)` for every `ℤ_q` field `τ`; **`xGq_pos`**: `G(τ) > 0`.

## Not here, and the route

That a polymer with few faces carries only coboundaries (the `ℤ_q` `SmallExact`), the tail, the time covering, the
count of the `ℤ_q` cycles of a sector, and the door (steps (D)–(E)). This file is on no route yet: it is the gas
layer of the `ℤ_q` half of `SectorProductQ.BlockHalvesQ`, which reaches the route through
`SectorProductQ.jointExistenceWithGap_of_blockZq` once those steps land.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.QGas

open Finset Matrix YM.Push.AbsoluteSums YangMills.Animals YangMills.FluxSectors
open scoped Classical

variable {F C : Type*} [Fintype F] [DecidableEq F] [Fintype C] [DecidableEq C] {q : ℕ} [NeZero q]
  (D : Matrix C F (ZMod q))

/-! ## 1. The face graph: the pattern of `D` -/

/-- The `ℤ/2` pattern of `D`: `1` where `D` is not zero. Its face graph is `D`'s. -/
def pat : Matrix C F (ZMod 2) := fun c p => if D c p = 0 then 0 else 1

lemma pat_ne_zero (c : C) (p : F) : pat D c p ≠ 0 ↔ D c p ≠ 0 := by
  unfold pat; split_ifs with h <;> simp [h]

/-- Two distinct faces of a common cube. -/
abbrev Adj (p p' : F) : Prop := SignedGas.Adj (pat D) p p'

lemma adj_iff (p p' : F) : Adj D p p' ↔ p ≠ p' ∧ ∃ c, D c p ≠ 0 ∧ D c p' ≠ 0 := by
  simp only [Adj, SignedGas.Adj, pat_ne_zero]

/-- The support of a `ℤ_q` field. -/
def supp (ω : F → ZMod q) : Finset F := univ.filter fun p => ω p ≠ 0

lemma mem_supp (ω : F → ZMod q) (p : F) : p ∈ supp ω ↔ ω p ≠ 0 := by simp [supp]

/-! ## 2. Polymers: connected supports -/

/-- **A polymer**: a nonempty connected set of faces. -/
def Poly : Type _ := {γ : Finset F // γ.Nonempty ∧ Conn (Adj D) γ}

instance : Fintype (Poly D) := by unfold Poly; infer_instance
instance : DecidableEq (Poly D) := by unfold Poly; infer_instance

/-- **The conflict**: a common face or adjacent faces. -/
def Clash (γ γ' : Poly D) : Prop := ∃ p ∈ γ.1, ∃ p' ∈ γ'.1, p = p' ∨ Adj D p p'

lemma clash_hard : Gas.Hard (Clash D) where
  diag γ := by obtain ⟨p, hp⟩ := γ.2.1; exact ⟨p, hp, p, hp, Or.inl rfl⟩
  symm γ γ' := by
    rintro ⟨p, hp, p', hp', h | h⟩
    · exact ⟨p', hp', p, hp, Or.inl h.symm⟩
    · exact ⟨p', hp', p, hp, Or.inr (SignedGas.adj_symm _ p p' h)⟩

/-- The union of the faces of a set of polymers. -/
def faces (s : Finset (Poly D)) : Finset F := s.biUnion fun γ => γ.1

/-- The components of a set of faces, as polymers. -/
def piece (S : Finset F) (p : S) : Poly D :=
  ⟨SignedGas.comp (pat D) S p.1, ⟨p.1, SignedGas.mem_comp_self (pat D) p.2⟩, SignedGas.comp_conn (pat D)⟩

def comps (S : Finset F) : Finset (Poly D) := S.attach.image (piece D S)

lemma comps_separated (S : Finset F) : Gas.separated (Clash D) (comps D S) := by
  intro γ hγ γ' hγ' hne hcl
  obtain ⟨p, -, rfl⟩ := mem_image.mp hγ
  obtain ⟨p', -, rfl⟩ := mem_image.mp hγ'
  obtain ⟨a, ha, b, hb, h⟩ := hcl
  apply hne
  apply Subtype.ext
  show SignedGas.comp (pat D) S p.1 = SignedGas.comp (pat D) S p'.1
  rw [SignedGas.comp_eq_of (pat D) ha (SignedGas.comp_sub (pat D) _ _ hb) h,
    ← SignedGas.comp_eq_of (pat D) hb (SignedGas.comp_sub (pat D) _ _ hb) (Or.inl rfl)]

lemma faces_comps (S : Finset F) : faces D (comps D S) = S := by
  ext a
  simp only [faces, comps, mem_biUnion, mem_image, mem_attach, true_and]
  constructor
  · rintro ⟨γ, ⟨p, rfl⟩, ha⟩; exact SignedGas.comp_sub (pat D) _ _ ha
  · intro ha; exact ⟨piece D S ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩, SignedGas.mem_comp_self (pat D) ha⟩

lemma comp_faces {s : Finset (Poly D)} (hs : Gas.separated (Clash D) s) {γ : Poly D} (hγ : γ ∈ s)
    {p : F} (hp : p ∈ γ.1) : SignedGas.comp (pat D) (faces D s) p = γ.1 := by
  have hsub : γ.1 ⊆ faces D s := fun a ha => mem_biUnion.mpr ⟨γ, hγ, ha⟩
  have stay : ∀ x, Relation.ReflTransGen (SignedGas.Step (pat D) (faces D s)) p x → x ∈ γ.1 := by
    intro x hx
    induction hx with
    | refl => exact hp
    | @tail a b _ hab ih =>
      obtain ⟨hadj, -, hb⟩ := hab
      obtain ⟨γ', hγ', hb'⟩ := mem_biUnion.mp hb
      by_cases he : γ' = γ
      · exact he ▸ hb'
      · exact absurd ⟨a, ih, b, hb', Or.inr hadj⟩ (hs γ hγ γ' hγ' (Ne.symm he))
  ext x
  constructor
  · intro hx; exact stay x (mem_filter.mp hx).2
  · intro hx
    refine mem_filter.mpr ⟨hsub hx, ?_⟩
    have hc := γ.2.2 p hp x hx
    clear stay
    induction hc with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ h ih => exact (ih h.2.1).tail ⟨h.1, hsub h.2.1, hsub h.2.2⟩

lemma comps_faces {s : Finset (Poly D)} (hs : Gas.separated (Clash D) s) : comps D (faces D s) = s := by
  ext γ
  simp only [comps, mem_image, mem_attach, true_and]
  constructor
  · rintro ⟨⟨p, hp⟩, rfl⟩
    obtain ⟨γ', hγ', hpγ'⟩ := mem_biUnion.mp hp
    have : piece D (faces D s) ⟨p, hp⟩ = γ' := Subtype.ext (comp_faces D hs hγ' hpγ')
    exact this ▸ hγ'
  · intro hγ
    obtain ⟨p, hp⟩ := γ.2.1
    exact ⟨⟨p, mem_biUnion.mpr ⟨γ, hγ, hp⟩⟩, Subtype.ext (comp_faces D hs hγ hp)⟩

/-! ## 3. The labelled sums -/

variable (w : ZMod q → ℝ)

/-- The closed `ℤ_q` fields with support exactly `S`. -/
def lab (S : Finset F) : Finset (F → ZMod q) := univ.filter fun ω => supp ω = S ∧ D *ᵥ ω = 0

/-- The summand: `Π_p w(ω_p) · χ(−τ·ω)`. -/
def summand (τ ω : F → ZMod q) : ℂ := (∏ p, (w (ω p) : ℂ)) * chi q (-(τ ⬝ᵥ ω))

/-- The labelled sum over a support. -/
def Zs (τ : F → ZMod q) (S : Finset F) : ℂ := ∑ ω ∈ lab D S, summand w τ ω

/-- The restriction of a field to a set of faces. -/
def res (S : Finset F) (ω : F → ZMod q) : F → ZMod q := fun p => if p ∈ S then ω p else 0

/-- Two sets of faces that neither meet nor touch. -/
def Apart (S T : Finset F) : Prop := ∀ p ∈ S, ∀ p' ∈ T, p ≠ p' ∧ ¬ Adj D p p'

lemma res_closed {S T : Finset F} (hST : Apart D S T) {ω : F → ZMod q} (hsupp : supp ω = S ∪ T)
    (hω : D *ᵥ ω = 0) : D *ᵥ res S ω = 0 := by
  funext c
  simp only [mulVec, dotProduct, Pi.zero_apply, res]
  by_cases hex : ∃ p ∈ S, D c p ≠ 0
  · obtain ⟨p, hpS, hp⟩ := hex
    have hall : ∀ p', D c p' * (if p' ∈ S then ω p' else 0) = D c p' * ω p' := by
      intro p'
      by_cases hS : p' ∈ S
      · rw [if_pos hS]
      · rw [if_neg hS]
        by_cases hc' : D c p' = 0
        · simp [hc']
        · by_cases h0 : ω p' = 0
          · simp [h0]
          · exfalso
            have hm : p' ∈ supp ω := (mem_supp ω p').2 h0
            rw [hsupp, mem_union] at hm
            rcases hm with hm | hm
            · exact hS hm
            · have hne := (hST p hpS p' hm).1
              exact (hST p hpS p' hm).2 ((adj_iff D p p').2 ⟨hne, c, hp, hc'⟩)
    rw [sum_congr rfl fun p' _ => hall p']
    have := congrFun hω c
    simpa [mulVec, dotProduct] using this
  · push Not at hex
    refine sum_eq_zero fun p' _ => ?_
    by_cases hS : p' ∈ S
    · rw [if_pos hS, hex p' hS, zero_mul]
    · rw [if_neg hS, mul_zero]

lemma apart_symm {S T : Finset F} (h : Apart D S T) : Apart D T S := fun p hp p' hp' =>
  ⟨(h p' hp' p hp).1.symm, fun ha => (h p' hp' p hp).2 (SignedGas.adj_symm _ p p' ha)⟩

lemma summand_add (hw0 : w 0 = 1) (τ : F → ZMod q) {ω ω' : F → ZMod q}
    (hd : ∀ p, ω p = 0 ∨ ω' p = 0) : summand w τ (ω + ω') = summand w τ ω * summand w τ ω' := by
  unfold summand
  have hprod : ∏ p, (w ((ω + ω') p) : ℂ) = (∏ p, (w (ω p) : ℂ)) * ∏ p, (w (ω' p) : ℂ) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    rcases hd p with h | h <;> simp [h, hw0]
  rw [hprod, dotProduct_add, neg_add, AddChar.map_add_eq_mul]
  ring

/-- **The labelled sum is multiplicative over two sets apart.** -/
theorem Zs_union (hw0 : w 0 = 1) (τ : F → ZMod q) {S T : Finset F} (hST : Apart D S T) :
    Zs D w τ (S ∪ T) = Zs D w τ S * Zs D w τ T := by
  unfold Zs
  rw [sum_mul_sum, ← sum_product']
  symm
  refine sum_nbij' (fun x => x.1 + x.2) (fun ω => (res S ω, res T ω)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨ℓ, ℓ'⟩ hx
    simp only [mem_product, lab, mem_filter, mem_univ, true_and] at hx ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
    refine ⟨?_, by rw [mulVec_add, h2, h4, add_zero]⟩
    ext p
    simp only [mem_supp, Pi.add_apply, mem_union]
    have e1 := mem_supp ℓ p; have e2 := mem_supp ℓ' p
    rw [h1] at e1; rw [h3] at e2
    constructor
    · intro h
      by_contra hc; push Not at hc
      exact h (by rw [not_not.mp (mt e1.2 hc.1), not_not.mp (mt e2.2 hc.2), add_zero])
    · rintro (h | h)
      · have h' : ℓ' p = 0 := by
          by_contra hne; exact (hST p h p (e2.2 hne)).1 rfl
        rw [h', add_zero]; exact e1.1 h
      · have h' : ℓ p = 0 := by
          by_contra hne; exact (hST p (e1.2 hne) p h).1 rfl
        rw [h', zero_add]; exact e2.1 h
  · intro ω hω
    simp only [lab, mem_filter, mem_univ, true_and] at hω
    obtain ⟨hs, hc⟩ := hω
    simp only [mem_product, lab, mem_filter, mem_univ, true_and]
    refine ⟨⟨?_, res_closed D hST hs hc⟩, ?_, res_closed D (apart_symm D hST) (by rw [hs, union_comm]) hc⟩
    · ext p
      simp only [mem_supp, res]
      split_ifs with h
      · constructor
        · intro _; exact h
        · intro _; have : p ∈ supp ω := by rw [hs]; exact mem_union_left _ h
          exact (mem_supp ω p).1 this
      · simp [h]
    · ext p
      simp only [mem_supp, res]
      split_ifs with h
      · constructor
        · intro _; exact h
        · intro _; have : p ∈ supp ω := by rw [hs]; exact mem_union_right _ h
          exact (mem_supp ω p).1 this
      · simp [h]
  · rintro ⟨ℓ, ℓ'⟩ hx
    simp only [mem_product, lab, mem_filter, mem_univ, true_and] at hx
    obtain ⟨⟨h1, -⟩, h3, -⟩ := hx
    ext p <;> simp only [res, Pi.add_apply]
    · split_ifs with h
      · have h' : ℓ' p = 0 := by
          by_contra hne; exact (hST p h p (by rw [← h3]; exact (mem_supp ℓ' p).2 hne)).1 rfl
        rw [h', add_zero]
      · have : ℓ p = 0 := by
          by_contra hne; exact h (by rw [← h1]; exact (mem_supp ℓ p).2 hne)
        rw [this]
    · split_ifs with h
      · have h' : ℓ p = 0 := by
          by_contra hne; exact (hST p (by rw [← h1]; exact (mem_supp ℓ p).2 hne) p h).1 rfl
        rw [h', zero_add]
      · have : ℓ' p = 0 := by
          by_contra hne; exact h (by rw [← h3]; exact (mem_supp ℓ' p).2 hne)
        rw [this]
  · intro ω hω
    simp only [lab, mem_filter, mem_univ, true_and] at hω
    funext p
    simp only [res, Pi.add_apply]
    split_ifs with h1 h2 h2
    · exact absurd rfl (hST p h1 p h2).1
    · ring
    · ring
    · have : p ∉ supp ω := by rw [hω.1, mem_union]; tauto
      rw [mem_supp, not_not] at this; rw [this, add_zero]
  · rintro ⟨ℓ, ℓ'⟩ hx
    simp only [mem_product, lab, mem_filter, mem_univ, true_and] at hx
    obtain ⟨⟨h1, -⟩, h3, -⟩ := hx
    refine (summand_add w hw0 τ fun p => ?_).symm
    by_contra hc; push Not at hc
    have a1 : p ∈ S := by rw [← h1]; exact (mem_supp ℓ p).2 hc.1
    have a2 : p ∈ T := by rw [← h3]; exact (mem_supp ℓ' p).2 hc.2
    exact (hST p a1 p a2).1 rfl

lemma supp_eq_empty {ω : F → ZMod q} : supp ω = ∅ ↔ ω = 0 := by
  constructor
  · intro h; funext p; by_contra hp; have := (mem_supp ω p).2 hp; rw [h] at this; simp at this
  · rintro rfl; ext p; simp [mem_supp]

lemma Zs_empty (hw0 : w 0 = 1) (τ : F → ZMod q) : Zs D w τ ∅ = 1 := by
  have : lab D ∅ = {0} := by
    ext ω; simp [lab, supp_eq_empty]
    intro h; subst h; simp
  rw [Zs, this, sum_singleton, summand]
  simp [hw0]

lemma separated_mono {s t : Finset (Poly D)} (h : s ⊆ t) (ht : Gas.separated (Clash D) t) :
    Gas.separated (Clash D) s := fun i hi j hj hij => ht i (h hi) j (h hj) hij

lemma faces_insert (γ : Poly D) (s : Finset (Poly D)) : faces D (insert γ s) = γ.1 ∪ faces D s := by
  simp [faces, biUnion_insert]

lemma apart_insert {γ : Poly D} {s : Finset (Poly D)} (hγ : γ ∉ s)
    (hs : Gas.separated (Clash D) (insert γ s)) : Apart D γ.1 (faces D s) := by
  intro p hp p' hp'
  obtain ⟨γ', hγ', hp''⟩ := mem_biUnion.mp hp'
  have hne : γ ≠ γ' := fun h => hγ (h ▸ hγ')
  have hcl := hs γ (mem_insert_self _ _) γ' (mem_insert_of_mem hγ') hne
  exact ⟨fun h => hcl ⟨p, hp, p', hp'', Or.inl h⟩, fun h => hcl ⟨p, hp, p', hp'', Or.inr h⟩⟩

/-- **A separated set of polymers**: the labelled sum over their faces is the product of their labelled sums. -/
theorem Zs_faces (hw0 : w 0 = 1) (τ : F → ZMod q) {s : Finset (Poly D)} (hs : Gas.separated (Clash D) s) :
    Zs D w τ (faces D s) = ∏ γ ∈ s, Zs D w τ γ.1 := by
  induction s using Finset.induction_on with
  | empty => simp [faces, Zs_empty D w hw0]
  | insert γ s hγ ih =>
    rw [faces_insert, Zs_union D w hw0 τ (apart_insert D hγ hs), prod_insert hγ,
      ih (separated_mono D (subset_insert _ _) hs)]

/-- The labelled sums over every support add up to the closed-field sum. -/
lemma sum_Zs (τ : F → ZMod q) :
    ∑ S : Finset F, Zs D w τ S = ∑ ω ∈ univ.filter (fun ω : F → ZMod q => D *ᵥ ω = 0), summand w τ ω := by
  simp only [Zs, lab, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hc : D *ᵥ ω = 0 <;> simp [hc]

/-! ## 4. The activities are real -/

lemma conj_summand (hw : ∀ a, w (-a) = w a) (τ ω : F → ZMod q) :
    star (summand w τ ω) = summand w τ (-ω) := by
  unfold summand
  rw [star_mul', chi_star, star_prod]
  congr 1
  · refine prod_congr rfl fun p _ => ?_
    simp [hw]
  · rw [dotProduct_neg, neg_neg]

lemma neg_mem_lab {S : Finset F} {ω : F → ZMod q} (h : ω ∈ lab D S) : -ω ∈ lab D S := by
  simp only [lab, mem_filter, mem_univ, true_and] at h ⊢
  refine ⟨?_, by rw [mulVec_neg, h.2, neg_zero]⟩
  rw [← h.1]; ext p; simp [mem_supp]

lemma star_Zs (hw : ∀ a, w (-a) = w a) (τ : F → ZMod q) (S : Finset F) : star (Zs D w τ S) = Zs D w τ S := by
  unfold Zs
  rw [star_sum]
  refine sum_nbij' (fun ω => -ω) (fun ω => -ω) (fun ω h => neg_mem_lab D h) (fun ω h => neg_mem_lab D h)
    (fun ω _ => neg_neg ω) (fun ω _ => neg_neg ω) fun ω _ => conj_summand w hw τ ω

/-- **The activity of a polymer**: the labelled sum over the closed fields with exactly its support, a real number
when the weight is even. -/
def act (τ : F → ZMod q) (γ : Poly D) : ℝ := (Zs D w τ γ.1).re

lemma act_coe (hw : ∀ a, w (-a) = w a) (τ : F → ZMod q) (γ : Poly D) : (act D w τ γ : ℂ) = Zs D w τ γ.1 := by
  have h := star_Zs D w hw τ γ.1
  exact Complex.conj_eq_iff_re.mp h

/-! ## 5. The gas -/

/-- **The closed `ℤ_q` fields are a hard-core polymer gas**: for an even weight with `w 0 = 1`,
`Σ_{Dω = 0} Π_p w(ω_p) χ(−τ·ω) = Σ_s Gas.value (Clash D) (act τ) s`, the polymers the connected supports and the
activity of a polymer the sum over the closed fields with exactly that support. -/
theorem closed_eq_gas (hw0 : w 0 = 1) (hw : ∀ a, w (-a) = w a) (τ : F → ZMod q) :
    ∑ ω ∈ univ.filter (fun ω : F → ZMod q => D *ᵥ ω = 0), summand w τ ω
      = ((∑ s : Finset (Poly D), Gas.value (Clash D) (act D w τ) s : ℝ) : ℂ) := by
  rw [← sum_Zs]
  push_cast
  rw [← sum_filter_add_sum_filter_not univ (Gas.separated (Clash D))]
  have hz : ∑ s ∈ univ.filter (fun s => ¬ Gas.separated (Clash D) s), ((Gas.value (Clash D) (act D w τ) s : ℝ) : ℂ)
      = 0 := sum_eq_zero fun s hs => by rw [Gas.value, if_neg (mem_filter.mp hs).2]; simp
  rw [hz, add_zero]
  symm
  refine sum_nbij' (faces D) (comps D) (fun _ _ => mem_univ _)
    (fun S _ => mem_filter.mpr ⟨mem_univ _, comps_separated D S⟩)
    (fun s hs => comps_faces D (mem_filter.mp hs).2) (fun S _ => faces_comps D S) ?_
  intro s hs
  have hsep := (mem_filter.mp hs).2
  rw [Gas.value, if_pos hsep, Zs_faces D w hw0 τ hsep]
  push_cast
  exact prod_congr rfl fun γ _ => act_coe D w hw τ γ

/-! ## 6. The bound and the exact polymers -/

lemma sum_supp_eq (γ : Finset F) :
    ∑ ω ∈ univ.filter (fun ω : F → ZMod q => supp ω = γ), ∏ p, w (ω p)
      = (∑ a ∈ univ.filter (fun a : ZMod q => a ≠ 0), w a) ^ γ.card * w 0 ^ (Fintype.card F - γ.card) := by
  set t : F → Finset (ZMod q) := fun p => if p ∈ γ then univ.filter (· ≠ 0) else {0}
  have hpi : univ.filter (fun ω : F → ZMod q => supp ω = γ) = Fintype.piFinset t := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, t]
    constructor
    · rintro rfl p
      by_cases hp : ω p = 0
      · rw [if_neg (by simp [mem_supp, hp])]; simp [hp]
      · rw [if_pos ((mem_supp ω p).2 hp)]; simp [hp]
    · intro h
      ext p
      rw [mem_supp]
      have := h p
      by_cases hp : p ∈ γ
      · rw [if_pos hp] at this; simpa [hp] using this
      · rw [if_neg hp] at this; simp at this; simp [this, hp]
  rw [hpi, ← Finset.prod_univ_sum]
  rw [← prod_filter_mul_prod_filter_not univ (· ∈ γ)]
  have h1 : ∏ p ∈ univ.filter (· ∈ γ), ∑ a ∈ t p, w a = (∑ a ∈ univ.filter (fun a : ZMod q => a ≠ 0), w a) ^ γ.card := by
    rw [prod_congr rfl fun p hp => by rw [show t p = _ from if_pos (mem_filter.mp hp).2], prod_const]
    congr 1; congr 1; ext p; simp
  have h2 : ∏ p ∈ univ.filter (· ∉ γ), ∑ a ∈ t p, w a = w 0 ^ (Fintype.card F - γ.card) := by
    rw [prod_congr rfl fun p hp => by rw [show t p = _ from if_neg (mem_filter.mp hp).2, sum_singleton], prod_const]
    congr 1
    rw [filter_not, card_sdiff, card_univ]
    · congr 1; congr 1; ext p; simp
  rw [h1, h2]

/-- **The activity bound**: `|A_τ(γ)| ≤ (Σ_{a ≠ 0} w a)^{|γ|}` for a nonnegative weight with `w 0 = 1`. -/
theorem abs_act_le (hw0 : w 0 = 1) (hpos : ∀ a, 0 ≤ w a) (τ : F → ZMod q) (γ : Poly D) :
    |act D w τ γ| ≤ (∑ a ∈ univ.filter (fun a : ZMod q => a ≠ 0), w a) ^ γ.1.card := by
  have hsub : lab D γ.1 ⊆ univ.filter (fun ω : F → ZMod q => supp ω = γ.1) :=
    fun ω h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.1⟩
  calc |act D w τ γ| ≤ ‖Zs D w τ γ.1‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ ω ∈ lab D γ.1, ‖summand w τ ω‖ := norm_sum_le _ _
    _ = ∑ ω ∈ lab D γ.1, ∏ p, w (ω p) := by
        refine sum_congr rfl fun ω _ => ?_
        rw [summand, norm_mul, AddChar.norm_apply, mul_one, norm_prod]
        refine prod_congr rfl fun p _ => ?_
        rw [Complex.norm_real, Real.norm_of_nonneg (hpos _)]
    _ ≤ ∑ ω ∈ univ.filter (fun ω : F → ZMod q => supp ω = γ.1), ∏ p, w (ω p) :=
        sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => prod_nonneg fun p _ => hpos _
    _ = _ := by rw [sum_supp_eq, hw0, one_pow, mul_one]

/-- **The polymers the character does not see**: when `τ` is orthogonal to every closed field on `γ`, the activity is
the one at `τ = 0`. -/
theorem act_eq_of_orth {τ : F → ZMod q} {γ : Poly D} (h : ∀ ω ∈ lab D γ.1, τ ⬝ᵥ ω = 0) :
    act D w τ γ = act D w 0 γ := by
  unfold act Zs
  congr 1
  refine sum_congr rfl fun ω hω => ?_
  rw [summand, summand, h ω hω, zero_dotProduct]

/-- **Exact polymers**: if every closed field on `γ` is a coboundary `d₁s` and `τ` is a cycle, `τᵀd₁ = 0`, then
`A_τ(γ) = A_0(γ)`. -/
theorem act_eq_of_exact {E : Type*} [Fintype E] (d1 : Matrix F E (ZMod q)) {τ : F → ZMod q} (hτ : τ ᵥ* d1 = 0)
    {γ : Poly D} (hγ : ∀ ω ∈ lab D γ.1, ∃ s, ω = d1 *ᵥ s) : act D w τ γ = act D w 0 γ := by
  refine act_eq_of_orth D w fun ω hω => ?_
  obtain ⟨s, rfl⟩ := hγ ω hω
  rw [dotProduct_mulVec, hτ, zero_dotProduct]

/-! ## 7. On the torus: `G(τ)` is the gas of the Wilson weight -/

section Torus

open YM YM.Lattice YangMills.TorusLattice YangMills.TorusTwist YangMills.SectorTorus YangMills.Z2Torus YangMills.SectorCycles
open YangMills.SectorCyclesQ

variable (x : Axis → Side)

lemma wq_zero (β : ℝ) : wq q β 0 = 1 := by simp [wq]

lemma wq_neg (β : ℝ) (a : ZMod q) : wq q β (-a) = wq q β a := by
  unfold wq; rw [← chi_star]; simp

lemma wq_pos (β : ℝ) (a : ZMod q) : 0 < wq q β a := Real.exp_pos _

/-- **On the torus with four periods**: the closed-field sum with the character of `τ` is the polymer gas of the
connected supports, with the Wilson weight `w_β(a) = e^{−β(1 − Re χ(a))}`. -/
theorem xGq_eq_gas (β : ℝ) (τ : XFace x → ZMod q) :
    xGq q x β τ = ((∑ s : Finset (Poly (xd2q q x)), Gas.value (Clash (xd2q q x)) (act (xd2q q x) (wq q β) τ) s : ℝ) : ℂ) := by
  rw [← closed_eq_gas _ _ (wq_zero β) (wq_neg β), sum_filter]
  unfold xGq hatq closedWq
  refine sum_congr rfl fun ω _ => ?_
  split_ifs with h
  · simp [summand]
  · simp

/-- **The activity bound on the torus**: `|A_τ(γ)| ≤ (Σ_{a ≠ 0} e^{−β(1 − cos(2πa/q))})^{|γ|}`. -/
theorem abs_xact_le (β : ℝ) (τ : XFace x → ZMod q) (γ : Poly (xd2q q x)) :
    |act (xd2q q x) (wq q β) τ γ| ≤ (∑ a ∈ univ.filter (fun a : ZMod q => a ≠ 0), wq q β a) ^ γ.1.card :=
  abs_act_le _ _ (wq_zero β) (fun a => (wq_pos β a).le) τ γ

/-- **A cycle does not see an exact polymer**: for a `ℤ_q` 2-cycle `τ` and a polymer all of whose closed fields are
coboundaries, `A_τ(γ) = A_0(γ)`. -/
theorem xact_eq_of_exact (β : ℝ) {τ : XFace x → ZMod q} (hτ : τ ∈ cyclesQ q x) {γ : Poly (xd2q q x)}
    (hγ : ∀ ω ∈ lab (xd2q q x) γ.1, ∃ s, ω = xd1q q x *ᵥ s) :
    act (xd2q q x) (wq q β) τ γ = act (xd2q q x) (wq q β) 0 γ := by
  refine act_eq_of_exact _ _ (xd1q q x) ?_ hγ
  have h := (mem_filter.mp hτ).2
  rw [← mulVec_transpose]; exact h

/-! ## 8. Ready for their cluster expansion -/

/-- For `q ≥ 2` the `ℤ_q` cube coboundary has the nonzero pattern of the `ℤ/2` one. -/
lemma pat_xd2q [Fact (1 < q)] : pat (xd2q q x) = xd2 x := by
  have h1 : (1 : ZMod q) ≠ 0 := one_ne_zero
  have hs : ∀ m pq, cubeSign q m pq ≠ 0 := by
    intro m pq; unfold cubeSign; split_ifs <;> first | exact h1 | exact neg_ne_zero.mpr h1
  funext c p
  unfold pat xd2q xd2
  by_cases h0 : InQ c.2 p.2
  · simp [h0]
  · simp only [h0, if_false]
    by_cases ha : p.1 = c.1 + xstep x (thirdAx c.2 p.2) <;> by_cases hb : p.1 = c.1
    · simp only [if_pos ha, if_pos hb, sub_self, mul_zero, if_true]; decide
    · simp only [if_pos ha, if_neg hb, sub_zero, mul_one, if_neg (hs _ _)]; decide
    · simp only [if_neg ha, if_pos hb, zero_sub, mul_neg, mul_one, neg_eq_zero, if_neg (hs _ _)]; decide
    · simp only [if_neg ha, if_neg hb, sub_self, mul_zero, if_true]; decide

lemma adj_eq [Fact (1 < q)] : (Adj (xd2q q x) : XFace x → XFace x → Prop) = SignedGas.Adj (xd2 x) := by
  funext p p'; simp only [Adj, pat_xd2q]

variable {x} {N : Side} (hN : ∀ c, (N : ℕ) ∣ (x c : ℕ))

open YM.Lattice.Corona YangMills.SignedGasReady

/-- The base sites of a polymer, reduced mod `N`. -/
def bases (γ : Poly (xd2q q x)) : Support N := γ.1.image fun p => red hN p.1

/-- **The support of a polymer**: the radius-one halo of its reduced base sites. -/
def polySupp (γ : Poly (xd2q q x)) : Support N := halo 1 (bases hN γ)

lemma base_mem {γ : Poly (xd2q q x)} {p : XFace x} (hp : p ∈ γ.1) : red hN p.1 ∈ polySupp hN γ :=
  halo_subset 1 _ (mem_image_of_mem _ hp)

variable [Fact (1 < q)]

lemma sep_adjq {p p' : XFace x} (h : Adj (xd2q q x) p p') : separation (red hN p.1) (red hN p'.1) ≤ 1 :=
  sep_adj hN (by rw [← adj_eq (q := q) x]; exact h)

/-- **Conflicting polymers have meeting supports.** -/
theorem tests : Ursell.Tests (Clash (xd2q q x)) (polySupp hN) := by
  rintro γ γ' ⟨p, hp, p', hp', h | h⟩
  · subst h; exact ⟨red hN p.1, base_mem hN hp, base_mem hN hp'⟩
  · refine ⟨red hN p.1, base_mem hN hp, halo_spec.mpr ⟨red hN p'.1, mem_image_of_mem _ hp', ?_⟩⟩
    rw [separation_comm]; exact sep_adjq hN h

lemma supp_nonempty (γ : Poly (xd2q q x)) : (polySupp hN γ).Nonempty := by
  obtain ⟨p, hp⟩ := γ.2.1; exact ⟨red hN p.1, base_mem hN hp⟩

lemma linked (γ : Poly (xd2q q x)) : ∀ z ∈ polySupp hN γ, ∀ z' ∈ polySupp hN γ, Relation.ReflTransGen
    (fun u v : Site N => u ∈ polySupp hN γ ∧ v ∈ polySupp hN γ ∧ separation u v ≤ 1) z z' := by
  have hb : ∀ p ∈ γ.1, ∀ p' ∈ γ.1, Relation.ReflTransGen
      (fun u v : Site N => u ∈ polySupp hN γ ∧ v ∈ polySupp hN γ ∧ separation u v ≤ 1) (red hN p.1) (red hN p'.1) := by
    intro p hp p' hp'
    have hc := γ.2.2 p hp p' hp'
    induction hc with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      exact (ih hab.2.1).tail ⟨base_mem hN hab.2.1, base_mem hN hab.2.2, sep_adjq hN hab.1⟩
  have hz : ∀ z ∈ polySupp hN γ, ∃ p ∈ γ.1, separation (red hN p.1) z ≤ 1 := by
    intro z hz
    obtain ⟨b, hb', hs⟩ := halo_spec.mp hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hb'
    exact ⟨p, hp, hs⟩
  intro z hzm z' hz'm
  obtain ⟨p, hp, hs⟩ := hz z hzm
  obtain ⟨p', hp', hs'⟩ := hz z' hz'm
  have h1 : Relation.ReflTransGen (fun u v : Site N => u ∈ polySupp hN γ ∧ v ∈ polySupp hN γ ∧ separation u v ≤ 1)
      z (red hN p.1) := Relation.ReflTransGen.single ⟨hzm, base_mem hN hp, by rw [separation_comm]; exact hs⟩
  have h2 : Relation.ReflTransGen (fun u v : Site N => u ∈ polySupp hN γ ∧ v ∈ polySupp hN γ ∧ separation u v ≤ 1)
      (red hN p'.1) z' := Relation.ReflTransGen.single ⟨base_mem hN hp', hz'm, hs'⟩
  exact (h1.trans (hb p hp p' hp')).trans h2

/-- **The cover number of a support is at most `81 |γ|`.** -/
theorem coverNumber_le (γ : Poly (xd2q q x)) : coverNumber 0 (polySupp hN γ) ≤ 81 * γ.1.card := by
  have hcov : covers 0 (polySupp hN γ) (polySupp hN γ) := by
    refine ⟨by rw [ClosedGas.halo_zero], ?_⟩
    rw [ClosedGas.halo_zero]
    exact linked hN γ
  have h1 : coverNumber 0 (polySupp hN γ) ≤ (polySupp hN γ).card := Nat.find_min' _ ⟨_, hcov, rfl⟩
  have h2 : (polySupp hN γ).card ≤ (bases hN γ).card * 81 := by
    have := halo_size (bases hN γ) 1; simpa [polySupp] using this
  have h3 : (bases hN γ).card ≤ γ.1.card := card_image_le
  nlinarith

omit hN in
/-- The polymers through a face weigh at most `2t` when `486² t ≤ 1/2`. -/
lemma rooted_le (p₀ : XFace x) {t : ℝ} (ht : 0 ≤ t) (hCt : (486 : ℝ) ^ 2 * t ≤ 1 / 2) :
    ∑ γ ∈ univ.filter (fun γ : Poly (xd2q q x) => p₀ ∈ γ.1), t ^ γ.1.card ≤ 2 * t := by
  set u : ℝ := 486 ^ 2 * t with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u < 1 := by linarith
  set F : Finset (Finset (XFace x)) := (univ.filter (fun γ : Poly (xd2q q x) => p₀ ∈ γ.1)).image (·.1) with hF
  have hinj : ∀ a ∈ univ.filter (fun γ : Poly (xd2q q x) => p₀ ∈ γ.1),
      ∀ b ∈ univ.filter (fun γ : Poly (xd2q q x) => p₀ ∈ γ.1), a.1 = b.1 → a = b := fun a _ b _ h => Subtype.ext h
  rw [← sum_image (f := fun γ : Finset (XFace x) => t ^ γ.card) hinj]
  set L := Fintype.card (XFace x) with hL
  have hmaps : ∀ γ ∈ F, γ.card ∈ Ico 1 (L + 1) := by
    intro γ hγ
    obtain ⟨γ', hγ', rfl⟩ := mem_image.mp hγ
    exact mem_Ico.mpr ⟨card_pos.mpr ⟨p₀, (mem_filter.mp hγ').2⟩, Nat.lt_succ_of_le (card_le_univ _)⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hk : ∀ k ∈ Ico 1 (L + 1), ∑ γ ∈ F.filter (fun γ => γ.card = k), t ^ γ.card ≤ t * u ^ (k - 1) := by
    intro k hk1
    rw [sum_congr rfl fun γ hγ => by rw [(mem_filter.mp hγ).2], sum_const, nsmul_eq_mul]
    have hcnt := YangMills.Animals.card_conn_le (SignedGas.Adj (xd2 x)) nb (SignedGas.adj_symm (xd2 x)) adj_nb p₀ F
      (fun γ hγ => by
        obtain ⟨γ', hγ', rfl⟩ := mem_image.mp hγ
        have key : ∀ S : Finset (XFace x), Conn (Adj (xd2q q x)) S → Conn (SignedGas.Adj (xd2 x)) S :=
          fun S h => by rwa [adj_eq x] at h
        exact ⟨key _ γ'.2.2, (mem_filter.mp hγ').2⟩) k
    rw [card_cand] at hcnt
    have hk1' : 1 ≤ k := (mem_Ico.mp hk1).1
    have hc' : ((F.filter fun γ => γ.card = k).card : ℝ) ≤ 486 ^ (2 * (k - 1)) := by exact_mod_cast hcnt
    calc ((F.filter fun γ => γ.card = k).card : ℝ) * t ^ k ≤ 486 ^ (2 * (k - 1)) * t ^ k :=
          mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = t * u ^ (k - 1) := by
          rw [hu, mul_pow, ← pow_mul, show k = (k - 1) + 1 by omega, pow_succ]
          simp only [Nat.add_sub_cancel]; ring
  calc ∑ k ∈ Ico 1 (L + 1), ∑ γ ∈ F.filter (fun γ => γ.card = k), t ^ γ.card
      ≤ ∑ k ∈ Ico 1 (L + 1), t * u ^ (k - 1) := sum_le_sum hk
    _ = t * ∑ k ∈ range L, u ^ k := by
        rw [mul_sum, sum_Ico_eq_sum_range]; simp
    _ ≤ t * (1 / (1 - u)) := by
        refine mul_le_mul_of_nonneg_left ?_ ht
        have := geom_sum_Ico_le_of_lt_one (m := 0) (n := L) hu0 hu1
        rw [← range_eq_Ico, pow_zero] at this
        exact this
    _ ≤ 2 * t := by
        rw [mul_comm]; apply mul_le_mul_of_nonneg_right _ ht
        rw [div_le_iff₀ (by linarith)]; linarith

/-- **The single-face weight** `y_q(β) = Σ_{a ≠ 0} e^{−β(1 − cos 2πa/q)}`. -/
def yq (q : ℕ) [NeZero q] (β : ℝ) : ℝ := ∑ a ∈ univ.filter (fun a : ZMod q => a ≠ 0), wq q β a

omit [Fact (1 < q)] in
lemma yq_nonneg (β : ℝ) : 0 ≤ yq q β := sum_nonneg fun a _ => (wq_pos β a).le

/-- **The hit condition** for any activity bounded by `y^{|γ|}`: per site, the polymers whose support holds it,
weighed with the cover penalty. -/
theorem hit_of_le {y c : ℝ} (hy : 0 ≤ y) (hc : 0 ≤ c) (hCt : (486 : ℝ) ^ 2 * (y * Real.exp (81 * c)) ≤ 1 / 2)
    (v : Poly (xd2q q x) → ℝ) (hv : ∀ γ, ‖v γ‖ ≤ y ^ γ.1.card) :
    Ac.Hit (polySupp hN) 0 (fun γ => ‖v γ‖) c (972 * fib hN * (y * Real.exp (81 * c))) := by
  intro z
  set t := y * Real.exp (81 * c) with htdef
  have ht : 0 ≤ t := by positivity
  set f : Poly (xd2q q x) → ℝ := fun γ => if z ∈ polySupp hN γ then
    ‖v γ‖ * Real.exp (c * coverNumber 0 (polySupp hN γ)) else 0 with hf
  have hf0 : ∀ γ, 0 ≤ f γ := fun γ => by simp only [hf]; split_ifs <;> positivity
  refine ⟨hf0, Summable.of_finite, ?_⟩
  rw [tsum_fintype]
  have hpt : ∀ γ : Poly (xd2q q x), f γ ≤ ∑ p ∈ nearFaces hN z, if p ∈ γ.1 then t ^ γ.1.card else 0 := by
    intro γ
    simp only [hf]
    split_ifs with hz
    · obtain ⟨b, hb, hs⟩ := halo_spec.mp hz
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hb
      have hpn : p ∈ nearFaces hN z := mem_filter.mpr ⟨mem_univ _, hs⟩
      have hle : ‖v γ‖ * Real.exp (c * coverNumber 0 (polySupp hN γ)) ≤ t ^ γ.1.card := by
        rw [htdef, mul_pow, ← Real.exp_nat_mul]
        refine mul_le_mul (hv γ) (Real.exp_le_exp.mpr ?_) (by positivity) (pow_nonneg hy _)
        have := coverNumber_le hN γ
        have h' : (coverNumber 0 (polySupp hN γ) : ℝ) ≤ 81 * γ.1.card := by exact_mod_cast this
        nlinarith
      calc _ ≤ t ^ γ.1.card := hle
        _ = if p ∈ γ.1 then t ^ γ.1.card else 0 := by rw [if_pos hp]
        _ ≤ _ := single_le_sum (f := fun p => if p ∈ γ.1 then t ^ γ.1.card else 0)
            (fun _ _ => by split_ifs <;> positivity) hpn
    · exact sum_nonneg fun _ _ => by split_ifs <;> positivity
  calc ∑ γ, f γ ≤ ∑ γ : Poly (xd2q q x), ∑ p ∈ nearFaces hN z, if p ∈ γ.1 then t ^ γ.1.card else 0 :=
        sum_le_sum fun γ _ => hpt γ
    _ = ∑ p ∈ nearFaces hN z, ∑ γ ∈ univ.filter (fun γ : Poly (xd2q q x) => p ∈ γ.1), t ^ γ.1.card := by
        rw [sum_comm]; exact sum_congr rfl fun p _ => (sum_filter _ _).symm
    _ ≤ ∑ _p ∈ nearFaces hN z, 2 * t := sum_le_sum fun p _ => rooted_le p ht hCt
    _ = (nearFaces hN z).card * (2 * t) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (486 * fib hN : ℕ) * (2 * t) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_nearFaces hN z) (by positivity)
    _ = 972 * fib hN * t := by push_cast; ring

/-- **Their hit condition holds** for any activity bounded by `y^{|γ|}`, with cover radius `0`, `δ = 1`, when
`486² K y e^{81(a+1)} ≤ 1/2`. -/
theorem ready_of_le {y a : ℝ} (hy : 0 < y) (ha : 0 ≤ a)
    (hsmall : (486 : ℝ) ^ 2 * fib hN * (y * Real.exp (81 * (a + 1))) ≤ 1 / 2) (v : Poly (xd2q q x) → ℝ)
    (hv : ∀ γ, ‖v γ‖ ≤ y ^ γ.1.card) :
    Trees.Ready (polySupp hN) 0 (fun γ => ‖v γ‖) a (972 * fib hN * (y * Real.exp (81 * (a + 1)))) 1
      (4 * (972 * fib hN * (y * Real.exp (81 * (a + 1))))) := by
  have hK : (1 : ℝ) ≤ fib hN := by exact_mod_cast one_le_fib hN
  have hpos : 0 < y * Real.exp (81 * (a + 1)) := by positivity
  have hsmall' : (486 : ℝ) ^ 2 * (y * Real.exp (81 * (a + 1))) ≤ 1 / 2 := by nlinarith
  refine ⟨by positivity, one_pos, ?_, by nlinarith, fun _ => norm_nonneg _, ?_⟩
  · simp only [Trees.degreePrice, Trees.stretch, Animals.ballCost]; norm_num
  · exact hit_of_le hN hy.le (by linarith) hsmall' v hv

lemma norm_xact_le (β : ℝ) (τ : XFace x → ZMod q) (γ : Poly (xd2q q x)) :
    ‖act (xd2q q x) (wq q β) τ γ‖ ≤ yq q β ^ γ.1.card := by
  rw [Real.norm_eq_abs]; exact abs_xact_le x β τ γ

/-- **The hit condition for `G(τ)`.** -/
theorem hit {β c : ℝ} (hc : 0 ≤ c) (hCt : (486 : ℝ) ^ 2 * (yq q β * Real.exp (81 * c)) ≤ 1 / 2)
    (τ : XFace x → ZMod q) :
    Ac.Hit (polySupp hN) 0 (fun γ => ‖act (xd2q q x) (wq q β) τ γ‖) c
      (972 * fib hN * (yq q β * Real.exp (81 * c))) :=
  hit_of_le hN (yq_nonneg β) hc hCt _ (norm_xact_le β τ)

/-- **Their hit condition holds for `G(τ)`** when `486² K y_q e^{81(a+1)} ≤ 1/2`. -/
theorem ready {β a : ℝ} (hy : 0 < yq q β) (ha : 0 ≤ a)
    (hsmall : (486 : ℝ) ^ 2 * fib hN * (yq q β * Real.exp (81 * (a + 1))) ≤ 1 / 2) (τ : XFace x → ZMod q) :
    Trees.Ready (polySupp hN) 0 (fun γ => ‖act (xd2q q x) (wq q β) τ γ‖) a
      (972 * fib hN * (yq q β * Real.exp (81 * (a + 1)))) 1
      (4 * (972 * fib hN * (yq q β * Real.exp (81 * (a + 1))))) :=
  ready_of_le hN hy ha hsmall _ (norm_xact_le β τ)

lemma total_eq (β : ℝ) (τ : XFace x → ZMod q) :
    ((Gas.total (Clash (xd2q q x)) (act (xd2q q x) (wq q β) τ) : ℝ) : ℂ) = xGq q x β τ := by
  rw [Gas.total, tsum_fintype, xGq_eq_gas]

/-- **The cluster expansion of `G(τ)`** on a torus whose periods are multiples of `N`: `G(τ)` is real and
`log G(τ) = Gas.logSum (Clash) (A_τ)`, for every `ℤ_q` field `τ`. -/
theorem log_xGq {β a : ℝ} (hy : 0 < yq q β) (ha : 0 ≤ a)
    (hsmall : (486 : ℝ) ^ 2 * fib hN * (yq q β * Real.exp (81 * (a + 1))) ≤ 1 / 2) (τ : XFace x → ZMod q) :
    xGq q x β τ = ((xGq q x β τ).re : ℂ) ∧
      Real.log (xGq q x β τ).re = Gas.logSum (Clash (xd2q q x)) (act (xd2q q x) (wq q β) τ) := by
  have he := Gas.finite_log (Clash (xd2q q x)) (act (xd2q q x) (wq q β) τ) (clash_hard (xd2q q x)) (polySupp hN) 0
    (tests hN) (supp_nonempty hN) ha (ready hN hy ha hsmall τ)
  have ht := total_eq β τ
  refine ⟨by rw [← ht, Complex.ofReal_re], ?_⟩
  rw [← ht, Complex.ofReal_re, ← he, Real.log_exp]

/-- **`G(τ)` is positive** for every `ℤ_q` field `τ`, at small `y_q`. -/
theorem xGq_pos {β a : ℝ} (hy : 0 < yq q β) (ha : 0 ≤ a)
    (hsmall : (486 : ℝ) ^ 2 * fib hN * (yq q β * Real.exp (81 * (a + 1))) ≤ 1 / 2) (τ : XFace x → ZMod q) :
    0 < (xGq q x β τ).re := by
  have he := Gas.finite_log (Clash (xd2q q x)) (act (xd2q q x) (wq q β) τ) (clash_hard (xd2q q x)) (polySupp hN) 0
    (tests hN) (supp_nonempty hN) ha (ready hN hy ha hsmall τ)
  rw [← total_eq β τ, Complex.ofReal_re, ← he]
  exact Real.exp_pos _

end Torus

end YangMills.QGas
