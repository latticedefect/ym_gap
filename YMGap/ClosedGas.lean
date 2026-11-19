import YMGap.Z2Peierls
import YM.Push.ABSOLUTE_SUMS.Gas

/-!
# The closed plaquette fields of the `ℤ/2` torus as a hard-core polymer gas (2026-11-19)

## Where this comes from

Tom, 2026-11-19: "prove both" (the door from a twist-kept start, and the dual `ℤ/2` start at strong coupling); for the
dual start, "Do it here". Plan: `scratch_dualstart/PLAN.md`. The dual defect of `TwistKept` is the doubling defect of
`closedSum n y = ∑_{d2 ω = 0} y^{|ω|}`; its decay needs a cluster expansion, and their library has one for a hard-core
gas (`YM.Push.AbsoluteSums.Gas`, `Log.price_log`). This file is step 1: `closedSum` is that gas.

## What is here

* `Poly n`: the polymers, nonempty sets of faces, connected for `Adj` (two faces bound a common cube), with closed
  indicator. `Clash`: two polymers share a face or have adjacent faces; `clash_hard` (`Gas.Hard`).
* `decomp ω`: the components of the support of a closed field (`Z2Peierls.comp`, `comp_conn`, `comp_closed`), a
  separated set of polymers (`decomp_separated`); `glue s`: the indicator of the union of a set of polymers.
  `glue_decomp`, `decomp_glue`: inverse bijections between closed fields and separated sets of polymers.
* **`closedSum_eq_gas`**: `closedSum n y = ∑_s Gas.value Clash (y^{|·|}) s`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.ClosedGas

open YM YM.Lattice Finset Matrix YangMills.Z2Poisson YangMills.Z2Torus YangMills.Animals YM.Push.AbsoluteSums Classical

variable (n : Side)

/-- **A polymer**: a nonempty set of faces, connected for `Adj`, with closed indicator. -/
def Poly : Type := {γ : Finset (Face (Per n)) // γ.Nonempty ∧ Conn (Adj n) γ ∧ d2 n *ᵥ ind n γ = 0}

instance : Fintype (Poly n) := by unfold Poly; infer_instance
instance : DecidableEq (Poly n) := by unfold Poly; infer_instance

/-- **The conflict**: two polymers share a face or have adjacent faces. -/
def Clash (γ γ' : Poly n) : Prop := ∃ p ∈ γ.1, ∃ p' ∈ γ'.1, p = p' ∨ Adj n p p'

lemma clash_hard : Gas.Hard (Clash n) where
  diag γ := by obtain ⟨p, hp⟩ := γ.2.1; exact ⟨p, hp, p, hp, Or.inl rfl⟩
  symm γ γ' := by
    rintro ⟨p, hp, p', hp', h | h⟩
    · exact ⟨p', hp', p, hp, Or.inl h.symm⟩
    · exact ⟨p', hp', p, hp, Or.inr (adj_symm n p p' h)⟩

/-- The weight of a polymer. -/
def wPoly (y : ℝ) (γ : Poly n) : ℝ := y ^ γ.1.card

/-! ## Gluing a separated set -/

/-- The union of the faces of a set of polymers. -/
def faces (s : Finset (Poly n)) : Finset (Face (Per n)) := s.biUnion fun γ => γ.1

/-- The indicator of the union. -/
def glue (s : Finset (Poly n)) : Face (Per n) → ZMod 2 := ind n (faces n s)

lemma disjoint_of_separated {s : Finset (Poly n)} (hs : Gas.separated (Clash n) s) :
    ∀ γ ∈ s, ∀ γ' ∈ s, γ ≠ γ' → Disjoint γ.1 γ'.1 := by
  intro γ hγ γ' hγ' hne
  rw [Finset.disjoint_left]
  intro p hp hp'
  exact hs γ hγ γ' hγ' hne ⟨p, hp, p, hp', Or.inl rfl⟩

lemma card_faces {s : Finset (Poly n)} (hs : Gas.separated (Clash n) s) :
    (faces n s).card = ∑ γ ∈ s, γ.1.card :=
  card_biUnion fun γ hγ γ' hγ' hne => disjoint_of_separated n hs γ hγ γ' hγ' hne

lemma ind_faces (s : Finset (Poly n)) (hs : Gas.separated (Clash n) s) :
    ind n (faces n s) = ∑ γ ∈ s, ind n γ.1 := by
  funext p
  simp only [ind, Finset.sum_apply]
  by_cases hp : p ∈ faces n s
  · obtain ⟨γ, hγ, hpγ⟩ := mem_biUnion.mp hp
    rw [if_pos hp, sum_eq_single γ]
    · rw [if_pos hpγ]
    · intro γ' hγ' hne
      rw [if_neg]
      intro hp'
      exact Finset.disjoint_left.mp (disjoint_of_separated n hs γ' hγ' γ hγ hne) hp' hpγ
    · intro h; exact absurd hγ h
  · rw [if_neg hp]
    refine (sum_eq_zero fun γ hγ => ?_).symm
    rw [if_neg]
    intro hpγ
    exact hp (mem_biUnion.mpr ⟨γ, hγ, hpγ⟩)

lemma glue_closed (s : Finset (Poly n)) (hs : Gas.separated (Clash n) s) : d2 n *ᵥ glue n s = 0 := by
  rw [glue, ind_faces n s hs, Matrix.mulVec_sum]
  exact sum_eq_zero fun γ _ => γ.2.2.2

/-! ## The components of a closed field -/

lemma supp_ind (γ : Finset (Face (Per n))) : supp n (ind n γ) = γ := by
  ext p; simp [mem_supp, ind]

/-- The component through `p` of the support of a closed field, as a polymer. -/
def piece {ω : Face (Per n) → ZMod 2} (hω : d2 n *ᵥ ω = 0) (p : supp n ω) : Poly n :=
  ⟨comp n (supp n ω) p.1, ⟨p.1, mem_comp_self n p.2⟩, comp_conn n, comp_closed n hω p.1⟩

/-- **The components of the support**, a set of polymers. -/
def decomp {ω : Face (Per n) → ZMod 2} (hω : d2 n *ᵥ ω = 0) : Finset (Poly n) :=
  (supp n ω).attach.image (piece n hω)

lemma step_symm (S : Finset (Face (Per n))) (a b : Face (Per n)) : Step n S a b → Step n S b a :=
  fun ⟨h, ha, hb⟩ => ⟨adj_symm n a b h, hb, ha⟩

/-- Two faces of the support that are equal or adjacent lie in the same component. -/
lemma comp_eq_of {S : Finset (Face (Per n))} {p q r : Face (Per n)} (hq : q ∈ comp n S p) (hr : r ∈ S)
    (h : q = r ∨ Adj n q r) : comp n S p = comp n S r := by
  have hqr : Relation.ReflTransGen (Step n S) p r := by
    rcases h with rfl | h
    · exact (mem_filter.mp hq).2
    · exact (mem_filter.mp hq).2.tail ⟨h, (mem_filter.mp hq).1, hr⟩
  ext x
  simp only [Z2Torus.comp, mem_filter]
  constructor
  · rintro ⟨hx, hpx⟩; exact ⟨hx, (rtg_symm (step_symm n S) hqr).trans hpx⟩
  · rintro ⟨hx, hrx⟩; exact ⟨hx, hqr.trans hrx⟩

lemma decomp_separated {ω : Face (Per n) → ZMod 2} (hω : d2 n *ᵥ ω = 0) :
    Gas.separated (Clash n) (decomp n hω) := by
  intro γ hγ γ' hγ' hne hcl
  obtain ⟨p, -, rfl⟩ := mem_image.mp hγ
  obtain ⟨p', -, rfl⟩ := mem_image.mp hγ'
  obtain ⟨q, hq, r, hr, h⟩ := hcl
  apply hne
  apply Subtype.ext
  show comp n (supp n ω) p.1 = comp n (supp n ω) p'.1
  rw [comp_eq_of n hq (comp_sub n _ _ hr) h, ← comp_eq_of n hr (comp_sub n _ _ hr) (Or.inl rfl)]

lemma faces_decomp {ω : Face (Per n) → ZMod 2} (hω : d2 n *ᵥ ω = 0) : faces n (decomp n hω) = supp n ω := by
  ext q
  simp only [faces, decomp, mem_biUnion, mem_image, mem_attach, true_and]
  constructor
  · rintro ⟨γ, ⟨p, rfl⟩, hq⟩; exact comp_sub n _ _ hq
  · intro hq; exact ⟨piece n hω ⟨q, hq⟩, ⟨⟨q, hq⟩, rfl⟩, mem_comp_self n hq⟩

theorem glue_decomp {ω : Face (Per n) → ZMod 2} (hω : d2 n *ᵥ ω = 0) : glue n (decomp n hω) = ω := by
  rw [glue, faces_decomp, ind_supp]

/-- In a separated set, the component through a face of a polymer is that polymer. -/
lemma comp_faces {s : Finset (Poly n)} (hs : Gas.separated (Clash n) s) {γ : Poly n} (hγ : γ ∈ s)
    {p : Face (Per n)} (hp : p ∈ γ.1) : comp n (faces n s) p = γ.1 := by
  have hsub : γ.1 ⊆ faces n s := fun q hq => mem_biUnion.mpr ⟨γ, hγ, hq⟩
  -- a step inside the union never leaves `γ`
  have stay : ∀ x, Relation.ReflTransGen (Step n (faces n s)) p x → x ∈ γ.1 := by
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
    have hc := γ.2.2.1 p hp x hx
    clear stay
    induction hc with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ h ih => exact (ih h.2.1).tail ⟨h.1, hsub h.2.1, hsub h.2.2⟩

theorem decomp_glue {s : Finset (Poly n)} (hs : Gas.separated (Clash n) s) :
    decomp n (glue_closed n s hs) = s := by
  ext γ
  simp only [decomp, mem_image, mem_attach, true_and]
  have hsupp : supp n (glue n s) = faces n s := supp_ind n _
  constructor
  · rintro ⟨⟨p, hp⟩, rfl⟩
    rw [hsupp] at hp
    obtain ⟨γ', hγ', hpγ'⟩ := mem_biUnion.mp hp
    have : piece n (glue_closed n s hs) ⟨p, by rw [hsupp]; exact hp⟩ = γ' := by
      apply Subtype.ext
      show comp n (supp n (glue n s)) p = γ'.1
      rw [hsupp]; exact comp_faces n hs hγ' hpγ'
    exact this ▸ hγ'
  · intro hγ
    obtain ⟨p, hp⟩ := γ.2.1
    have hp' : p ∈ supp n (glue n s) := by rw [hsupp]; exact mem_biUnion.mpr ⟨γ, hγ, hp⟩
    refine ⟨⟨p, hp'⟩, Subtype.ext ?_⟩
    show comp n (supp n (glue n s)) p = γ.1
    rw [hsupp]; exact comp_faces n hs hγ hp

/-! ## The closed sum is the gas -/

/-- **The closed plaquette fields are the hard-core gas of connected closed polymers**:
`closedSum n y = ∑_s Gas.value Clash (y^{|·|}) s`. -/
theorem closedSum_eq_gas (y : ℝ) : closedSum n y = ∑ s : Finset (Poly n), Gas.value (Clash n) (wPoly n y) s := by
  rw [← sum_filter_add_sum_filter_not univ (Gas.separated (Clash n))]
  have hz : ∑ s ∈ univ.filter (fun s => ¬ Gas.separated (Clash n) s), Gas.value (Clash n) (wPoly n y) s = 0 :=
    sum_eq_zero fun s hs => by rw [Gas.value, if_neg (mem_filter.mp hs).2]
  rw [hz, add_zero, closedSum]
  refine sum_nbij' (fun ω => if hω : d2 n *ᵥ ω = 0 then decomp n hω else ∅) (glue n) ?_ ?_ ?_ ?_ ?_
  · intro ω hω
    have hc : d2 n *ᵥ ω = 0 := (mem_filter.mp hω).2
    simp only [dif_pos hc, mem_filter, mem_univ, true_and]
    exact decomp_separated n hc
  · intro s hs
    have hs' : Gas.separated (Clash n) s := (mem_filter.mp hs).2
    simp only [closedSet, mem_filter, mem_univ, true_and]
    exact glue_closed n s hs'
  · intro ω hω
    have hc : d2 n *ᵥ ω = 0 := (mem_filter.mp hω).2
    simp only [dif_pos hc]
    exact glue_decomp n hc
  · intro s hs
    have hs' : Gas.separated (Clash n) s := (mem_filter.mp hs).2
    simp only [dif_pos (glue_closed n s hs')]
    exact decomp_glue n hs'
  · intro ω hω
    have hc : d2 n *ᵥ ω = 0 := (mem_filter.mp hω).2
    simp only [dif_pos hc]
    rw [Gas.value, if_pos (decomp_separated n hc)]
    conv_lhs => rw [← glue_decomp n hc]
    rw [glue, wt_ind, card_faces n (decomp_separated n hc), ← prod_pow_eq_pow_sum]
    rfl

end YangMills.ClosedGas
