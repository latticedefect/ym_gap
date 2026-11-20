import YMGap.SectorCycles
import YMGap.ClosedGas

/-!
# The closed-field sum with the character of a 2-cycle is a hard-core polymer gas with signed activities
(2026-11-19)

## Where this comes from

Tom, 2026-11-19: "Yes, start (C)" (step (C) of `scratch_z2sectors/PLAN.md`, in the cycle form left by
`SectorCycles`). There, each `ℤ/2` sector is `2^{−|F|} Σ_{τ} G(τ)` over the 2-cycles `τ` meeting the three sheets as
`e`, with `G(τ) = Σ_{ω closed} y^{|ω|} (−1)^{τ·ω}`. This file makes `G(τ)` a hard-core gas of connected closed
polymers with the activities `y^{|γ|} (−1)^{τ·γ}`, the form their cluster expansion (`YM.Push.AbsoluteSums.Gas`)
takes.

## How

`ClosedGas` did it for the cubic torus with the weight `y^{|γ|}`. Nothing in that argument uses the lattice beyond
the cube coboundary: two faces are adjacent when they lie on a common cube, a component of the support of a closed
field is closed (the faces of a cube in the support are pairwise adjacent), and a closed field is the disjoint union
of its components. So it is written here once for any `ℤ/2` matrix `D` (rows: cubes, columns: faces), and the
character `(−1)^{τ·ω}` is multiplicative over the components (`τ·ω` is additive over a disjoint union).

## What is here

* For any `D : Matrix C F (ZMod 2)`: `Adj D`, `supp`, `ind`, `comp`; **`comp_conn`**, **`comp_closed`**.
* `Poly D` (nonempty, connected, closed sets of faces), `Clash D` (a common face or adjacent faces), `clash_hard`;
  `glue`, `decomp`, **`glue_decomp`**, **`decomp_glue`**.
* **`closed_eq_gas`**: `Σ_{Dω = 0} y^{|ω|} (−1)^{τ·ω} = Σ_s Gas.value (Clash D) (γ ↦ y^{|γ|} (−1)^{τ·γ}) s`.
* **`xG_eq_gas`**: on the torus with four periods, `G(τ)` is the gas of connected closed polymers with the activities
  `y^{|γ|} (−1)^{τ·γ}`; **`xG_zero_eq_gas`**: at `τ = 0` the unsigned gas.
* **`activity_eq_of_exact`**: a polymer that is a coboundary has the activity `y^{|γ|}` for every 2-cycle `τ`
  (`τ·d1 s = (d1ᵀτ)·s = 0`): the gases of `G(τ)` and `G(0)` differ only at the polymers that are not coboundaries.

## Not here

The readiness of this gas for their cluster expansion on the torus with periods `(M; n, n, n)` (their supports are
sets of sites of the cubic torus; reduction mod `n` maps the two tori onto it, at most two to one, without breaking
connectedness), and that a polymer which does not wrap round the torus is a coboundary.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.SignedGas

open Finset Matrix
open YangMills.Z2Poisson YangMills.Animals YM.Push.AbsoluteSums
open scoped Classical

/-! ## The face graph of a cube coboundary -/

section Graph

variable {F C : Type*} [Fintype F] [DecidableEq F] [Fintype C] [DecidableEq C] (D : Matrix C F (ZMod 2))

/-- Two distinct faces of a common cube. -/
def Adj (p p' : F) : Prop := p ≠ p' ∧ ∃ c, D c p ≠ 0 ∧ D c p' ≠ 0

lemma adj_symm (p p' : F) : Adj D p p' → Adj D p' p := by
  rintro ⟨h, c, h1, h2⟩; exact ⟨Ne.symm h, c, h2, h1⟩

/-- The support of a field. -/
def supp (ω : F → ZMod 2) : Finset F := univ.filter fun p => ω p ≠ 0

/-- The indicator of a set of faces. -/
def ind (γ : Finset F) : F → ZMod 2 := fun p => if p ∈ γ then 1 else 0

lemma mem_supp (ω : F → ZMod 2) (p : F) : p ∈ supp ω ↔ ω p ≠ 0 := by simp [supp]

lemma ind_supp (ω : F → ZMod 2) : ind (supp ω) = ω := by
  funext p
  simp only [ind, supp, mem_filter, mem_univ, true_and]
  rcases zmod2_cases (ω p) with h | h <;> simp [h]

lemma wt_ind (γ : Finset F) : wt (ind γ) = γ.card := by
  unfold wt ind
  congr 1
  ext p; simp

lemma supp_ind (γ : Finset F) : supp (ind γ) = γ := by
  ext p; simp [mem_supp, ind]

/-- The step relation inside a set. -/
def Step (S : Finset F) (a b : F) : Prop := Adj D a b ∧ a ∈ S ∧ b ∈ S

/-- The faces of `S` joined to `p₀` inside `S`. -/
def comp (S : Finset F) (p₀ : F) : Finset F := S.filter fun p => Relation.ReflTransGen (Step D S) p₀ p

lemma comp_sub (S : Finset F) (p₀ : F) : comp D S p₀ ⊆ S := filter_subset _ _

lemma mem_comp_self {S : Finset F} {p₀ : F} (h : p₀ ∈ S) : p₀ ∈ comp D S p₀ :=
  mem_filter.mpr ⟨h, Relation.ReflTransGen.refl⟩

lemma rtg_symm {α : Type*} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail y z _ hyz ih => exact (Relation.ReflTransGen.single (hr y z hyz)).trans ih

/-- **A component is connected.** -/
lemma comp_conn {S : Finset F} {p₀ : F} : Conn (Adj D) (comp D S p₀) := by
  have lift : ∀ x, Relation.ReflTransGen (Step D S) p₀ x →
      Relation.ReflTransGen (fun a b => Adj D a b ∧ a ∈ comp D S p₀ ∧ b ∈ comp D S p₀) p₀ x := by
    intro x hx
    induction hx with
    | refl => exact Relation.ReflTransGen.refl
    | @tail y z hy hyz ih =>
      refine ih.tail ⟨hyz.1, mem_filter.mpr ⟨hyz.2.1, hy⟩, mem_filter.mpr ⟨hyz.2.2, hy.tail hyz⟩⟩
  intro p hp p' hp'
  have h1 := lift p (mem_filter.mp hp).2
  have h2 := lift p' (mem_filter.mp hp').2
  have hsym : ∀ a b, (fun a b => Adj D a b ∧ a ∈ comp D S p₀ ∧ b ∈ comp D S p₀) a b →
      (fun a b => Adj D a b ∧ a ∈ comp D S p₀ ∧ b ∈ comp D S p₀) b a := by
    rintro a b ⟨h, ha, hb⟩; exact ⟨adj_symm D a b h, hb, ha⟩
  exact (rtg_symm hsym h1).trans h2

lemma dot_row (c : C) (ω : F → ZMod 2) : (D *ᵥ ω) c = ∑ p, D c p * ω p := rfl

/-- **A component of the support of a closed field is closed.** -/
theorem comp_closed {ω : F → ZMod 2} (hω : D *ᵥ ω = 0) (p₀ : F) : D *ᵥ ind (comp D (supp ω) p₀) = 0 := by
  funext c
  rw [dot_row, Pi.zero_apply]
  by_cases hex : ∃ p, D c p ≠ 0 ∧ p ∈ comp D (supp ω) p₀
  · obtain ⟨p, hp, hpc⟩ := hex
    have hall : ∀ p', D c p' * ind (comp D (supp ω) p₀) p' = D c p' * ω p' := by
      intro p'
      by_cases hc' : D c p' = 0
      · simp [hc']
      · by_cases hs : ω p' = 0
        · have : p' ∉ comp D (supp ω) p₀ := fun h => (mem_filter.mp (comp_sub D _ _ h)).2 hs
          simp [ind, this, hs]
        · have hp'S : p' ∈ supp ω := mem_filter.mpr ⟨mem_univ _, hs⟩
          have hpS : p ∈ supp ω := comp_sub D _ _ hpc
          have hin : p' ∈ comp D (supp ω) p₀ := by
            by_cases heq : p = p'
            · exact heq ▸ hpc
            · exact mem_filter.mpr ⟨hp'S, (mem_filter.mp hpc).2.tail ⟨⟨heq, c, hp, hc'⟩, hpS, hp'S⟩⟩
          rcases zmod2_cases (ω p') with h | h
          · exact absurd h hs
          · simp [ind, hin, h]
    rw [sum_congr rfl fun p' _ => hall p', ← dot_row, hω, Pi.zero_apply]
  · push Not at hex
    refine sum_eq_zero fun p' _ => ?_
    by_cases hc' : D c p' = 0
    · simp [hc']
    · simp [ind, hex p' hc']

end Graph

/-! ## Polymers and the gas -/

section Gas

variable {F C : Type*} [Fintype F] [DecidableEq F] [Fintype C] [DecidableEq C] (D : Matrix C F (ZMod 2))

/-- **The polymers**: nonempty, connected, closed sets of faces. -/
def Poly : Type _ := {γ : Finset F // γ.Nonempty ∧ Conn (Adj D) γ ∧ D *ᵥ ind γ = 0}

instance : Fintype (Poly D) := by unfold Poly; infer_instance
instance : DecidableEq (Poly D) := by unfold Poly; infer_instance

/-- **The conflict**: two polymers share a face or have adjacent faces. -/
def Clash (γ γ' : Poly D) : Prop := ∃ p ∈ γ.1, ∃ p' ∈ γ'.1, p = p' ∨ Adj D p p'

lemma clash_hard : Gas.Hard (Clash D) where
  diag γ := by obtain ⟨p, hp⟩ := γ.2.1; exact ⟨p, hp, p, hp, Or.inl rfl⟩
  symm γ γ' := by
    rintro ⟨p, hp, p', hp', h | h⟩
    · exact ⟨p', hp', p, hp, Or.inl h.symm⟩
    · exact ⟨p', hp', p, hp, Or.inr (adj_symm D p p' h)⟩

/-- The union of the faces of a set of polymers. -/
def faces (s : Finset (Poly D)) : Finset F := s.biUnion fun γ => γ.1

/-- The indicator of the union. -/
def glue (s : Finset (Poly D)) : F → ZMod 2 := ind (faces D s)

lemma disjoint_of_separated {s : Finset (Poly D)} (hs : Gas.separated (Clash D) s) :
    ∀ γ ∈ s, ∀ γ' ∈ s, γ ≠ γ' → Disjoint γ.1 γ'.1 := by
  intro γ hγ γ' hγ' hne
  rw [Finset.disjoint_left]
  intro p hp hp'
  exact hs γ hγ γ' hγ' hne ⟨p, hp, p, hp', Or.inl rfl⟩

lemma card_faces {s : Finset (Poly D)} (hs : Gas.separated (Clash D) s) :
    (faces D s).card = ∑ γ ∈ s, γ.1.card :=
  card_biUnion fun γ hγ γ' hγ' hne => disjoint_of_separated D hs γ hγ γ' hγ' hne

lemma ind_faces (s : Finset (Poly D)) (hs : Gas.separated (Clash D) s) :
    ind (faces D s) = ∑ γ ∈ s, ind γ.1 := by
  funext p
  simp only [ind, Finset.sum_apply]
  by_cases hp : p ∈ faces D s
  · obtain ⟨γ, hγ, hpγ⟩ := mem_biUnion.mp hp
    rw [if_pos hp, sum_eq_single γ]
    · rw [if_pos hpγ]
    · intro γ' hγ' hne
      rw [if_neg]
      intro hp'
      exact Finset.disjoint_left.mp (disjoint_of_separated D hs γ' hγ' γ hγ hne) hp' hpγ
    · intro h; exact absurd hγ h
  · rw [if_neg hp]
    refine (sum_eq_zero fun γ hγ => ?_).symm
    rw [if_neg]
    intro hpγ
    exact hp (mem_biUnion.mpr ⟨γ, hγ, hpγ⟩)

lemma glue_closed (s : Finset (Poly D)) (hs : Gas.separated (Clash D) s) : D *ᵥ glue D s = 0 := by
  rw [glue, ind_faces D s hs, Matrix.mulVec_sum]
  exact sum_eq_zero fun γ _ => γ.2.2.2

/-- The component through `p` of the support of a closed field, as a polymer. -/
def piece {ω : F → ZMod 2} (hω : D *ᵥ ω = 0) (p : supp ω) : Poly D :=
  ⟨comp D (supp ω) p.1, ⟨p.1, mem_comp_self D p.2⟩, comp_conn D, comp_closed D hω p.1⟩

/-- **The components of the support**, a set of polymers. -/
def decomp {ω : F → ZMod 2} (hω : D *ᵥ ω = 0) : Finset (Poly D) := (supp ω).attach.image (piece D hω)

lemma step_symm (S : Finset F) (a b : F) : Step D S a b → Step D S b a :=
  fun ⟨h, ha, hb⟩ => ⟨adj_symm D a b h, hb, ha⟩

lemma comp_eq_of {S : Finset F} {p q r : F} (hq : q ∈ comp D S p) (hr : r ∈ S) (h : q = r ∨ Adj D q r) :
    comp D S p = comp D S r := by
  have hqr : Relation.ReflTransGen (Step D S) p r := by
    rcases h with rfl | h
    · exact (mem_filter.mp hq).2
    · exact (mem_filter.mp hq).2.tail ⟨h, (mem_filter.mp hq).1, hr⟩
  ext x
  simp only [comp, mem_filter]
  constructor
  · rintro ⟨hx, hpx⟩; exact ⟨hx, (rtg_symm (step_symm D S) hqr).trans hpx⟩
  · rintro ⟨hx, hrx⟩; exact ⟨hx, hqr.trans hrx⟩

lemma decomp_separated {ω : F → ZMod 2} (hω : D *ᵥ ω = 0) : Gas.separated (Clash D) (decomp D hω) := by
  intro γ hγ γ' hγ' hne hcl
  obtain ⟨p, -, rfl⟩ := mem_image.mp hγ
  obtain ⟨p', -, rfl⟩ := mem_image.mp hγ'
  obtain ⟨q, hq, r, hr, h⟩ := hcl
  apply hne
  apply Subtype.ext
  show comp D (supp ω) p.1 = comp D (supp ω) p'.1
  rw [comp_eq_of D hq (comp_sub D _ _ hr) h, ← comp_eq_of D hr (comp_sub D _ _ hr) (Or.inl rfl)]

lemma faces_decomp {ω : F → ZMod 2} (hω : D *ᵥ ω = 0) : faces D (decomp D hω) = supp ω := by
  ext q
  simp only [faces, decomp, mem_biUnion, mem_image, mem_attach, true_and]
  constructor
  · rintro ⟨γ, ⟨p, rfl⟩, hq⟩; exact comp_sub D _ _ hq
  · intro hq; exact ⟨piece D hω ⟨q, hq⟩, ⟨⟨q, hq⟩, rfl⟩, mem_comp_self D hq⟩

theorem glue_decomp {ω : F → ZMod 2} (hω : D *ᵥ ω = 0) : glue D (decomp D hω) = ω := by
  rw [glue, faces_decomp, ind_supp]

lemma comp_faces {s : Finset (Poly D)} (hs : Gas.separated (Clash D) s) {γ : Poly D} (hγ : γ ∈ s)
    {p : F} (hp : p ∈ γ.1) : comp D (faces D s) p = γ.1 := by
  have hsub : γ.1 ⊆ faces D s := fun q hq => mem_biUnion.mpr ⟨γ, hγ, hq⟩
  have stay : ∀ x, Relation.ReflTransGen (Step D (faces D s)) p x → x ∈ γ.1 := by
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

theorem decomp_glue {s : Finset (Poly D)} (hs : Gas.separated (Clash D) s) :
    decomp D (glue_closed D s hs) = s := by
  ext γ
  simp only [decomp, mem_image, mem_attach, true_and]
  have hsupp : supp (glue D s) = faces D s := supp_ind _
  constructor
  · rintro ⟨⟨p, hp⟩, rfl⟩
    rw [hsupp] at hp
    obtain ⟨γ', hγ', hpγ'⟩ := mem_biUnion.mp hp
    have : piece D (glue_closed D s hs) ⟨p, by rw [hsupp]; exact hp⟩ = γ' := by
      apply Subtype.ext
      show comp D (supp (glue D s)) p = γ'.1
      rw [hsupp]; exact comp_faces D hs hγ' hpγ'
    exact this ▸ hγ'
  · intro hγ
    obtain ⟨p, hp⟩ := γ.2.1
    have hp' : p ∈ supp (glue D s) := by rw [hsupp]; exact mem_biUnion.mpr ⟨γ, hγ, hp⟩
    refine ⟨⟨p, hp'⟩, Subtype.ext ?_⟩
    show comp D (supp (glue D s)) p = γ.1
    rw [hsupp]; exact comp_faces D hs hγ hp

/-- **The signed activity** of a polymer for a field `τ`: `y^{|γ|} (−1)^{τ·γ}`. -/
def activity (y : ℝ) (τ : F → ZMod 2) (γ : Poly D) : ℝ := y ^ γ.1.card * sgn (τ ⬝ᵥ ind γ.1)

/-- **The closed fields with the character of `τ` are the hard-core gas of connected closed polymers with the signed
activities**: `Σ_{Dω = 0} y^{|ω|} (−1)^{τ·ω} = Σ_s Gas.value (Clash D) (activity y τ) s`. -/
theorem closed_eq_gas (y : ℝ) (τ : F → ZMod 2) :
    ∑ ω ∈ univ.filter (fun ω : F → ZMod 2 => D *ᵥ ω = 0), y ^ wt ω * sgn (τ ⬝ᵥ ω)
      = ∑ s : Finset (Poly D), Gas.value (Clash D) (activity D y τ) s := by
  rw [← sum_filter_add_sum_filter_not univ (Gas.separated (Clash D))]
  have hz : ∑ s ∈ univ.filter (fun s => ¬ Gas.separated (Clash D) s), Gas.value (Clash D) (activity D y τ) s = 0 :=
    sum_eq_zero fun s hs => by rw [Gas.value, if_neg (mem_filter.mp hs).2]
  rw [hz, add_zero]
  refine sum_nbij' (fun ω => if hω : D *ᵥ ω = 0 then decomp D hω else ∅) (glue D) ?_ ?_ ?_ ?_ ?_
  · intro ω hω
    have hc : D *ᵥ ω = 0 := (mem_filter.mp hω).2
    simp only [dif_pos hc, mem_filter, mem_univ, true_and]
    exact decomp_separated D hc
  · intro s hs
    have hs' : Gas.separated (Clash D) s := (mem_filter.mp hs).2
    simp only [mem_filter, mem_univ, true_and]
    exact glue_closed D s hs'
  · intro ω hω
    have hc : D *ᵥ ω = 0 := (mem_filter.mp hω).2
    simp only [dif_pos hc]
    exact glue_decomp D hc
  · intro s hs
    have hs' : Gas.separated (Clash D) s := (mem_filter.mp hs).2
    simp only [dif_pos (glue_closed D s hs')]
    exact decomp_glue D hs'
  · intro ω hω
    have hc : D *ᵥ ω = 0 := (mem_filter.mp hω).2
    simp only [dif_pos hc]
    have hsep := decomp_separated D hc
    rw [Gas.value, if_pos hsep]
    conv_lhs => rw [← glue_decomp D hc]
    rw [glue, wt_ind, card_faces D hsep, ← prod_pow_eq_pow_sum, ind_faces D _ hsep, dotProduct_sum, sgn_sum,
      ← prod_mul_distrib]
    rfl

end Gas

/-! ## On the torus with four periods -/

section Torus

open YM YM.Lattice YangMills.TorusLattice YangMills.SectorCycles

variable (x : Axis → Side)

/-- **`G(τ)` is the gas of connected closed polymers with the activities `y^{|γ|} (−1)^{τ·γ}`.** -/
theorem xG_eq_gas (y : ℝ) (τ : XFace x → ZMod 2) :
    xG x y τ = ∑ s : Finset (Poly (xd2 x)), Gas.value (Clash (xd2 x)) (activity (xd2 x) y τ) s := by
  rw [xG_eq, closed_eq_gas]

/-- At `τ = 0` every activity is `y^{|γ|}`. -/
lemma activity_zero (y : ℝ) (γ : Poly (xd2 x)) : activity (xd2 x) y 0 γ = y ^ γ.1.card := by
  simp [activity]

theorem xG_zero_eq_gas (y : ℝ) :
    xG x y 0 = ∑ s : Finset (Poly (xd2 x)), Gas.value (Clash (xd2 x)) (fun γ => y ^ γ.1.card) s := by
  rw [xG_eq_gas, show activity (xd2 x) y 0 = fun γ => y ^ γ.1.card from funext (activity_zero x y)]

/-- **A polymer that is a coboundary has the unsigned activity for every 2-cycle**: `τ·d1 s = (d1ᵀτ)·s = 0`. -/
theorem activity_eq_of_exact (y : ℝ) {τ : XFace x → ZMod 2} (hτ : τ ∈ kerT (xd1 x)) {γ : Poly (xd2 x)}
    {s : XEdge x → ZMod 2} (hs : ind γ.1 = xd1 x *ᵥ s) : activity (xd2 x) y τ γ = y ^ γ.1.card := by
  have hT : (xd1 x)ᵀ *ᵥ τ = 0 := (mem_filter.mp hτ).2
  unfold activity
  rw [hs, dotProduct_mulVec, ← mulVec_transpose, hT, zero_dotProduct, sgn_zero, mul_one]

end Torus

end YangMills.SignedGas
