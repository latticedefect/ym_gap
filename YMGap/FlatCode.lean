import YMGap.Z2Count

/-!
# The flat `ℤ/2` fields of their torus are a code: `2^{n⁴+3}` words, sixteen classes (2026-11-19)

## Where this comes from

Tom, 2026-11-19: "the words is the code right"; "the code is letter the calender is time, and the words is that
ordering"; "CAN YOU try and make that connections"; "doubling the torus gives the more matrixes and stack and
increases dimensions up". Their letters (`Register.Token`) are vectors in a space of local field polynomials, not
bits. Bits appear exactly in the `ℤ/2` sector of `TwoComponent`: a link variable is a bit, a plaquette is a parity
check (`Z2Torus.d1` is the parity-check matrix), the Wilson action is twice the weight of the syndrome
(`Z2Gauge.energy_sig`), the partition function is its weight enumerator (`Z2Gauge.partition_eq`), and the duality of
`Z2Vacua` is the MacWilliams identity (`Z2Vacua.Zs_cycles`, `Z2Poisson.poisson`). This file counts the code.

## What is here

* `d0`, the site coboundary (a gauge transformation), with **`d1_d0`**: gauge fields are flat.
* `theta μ`: the link field `1` on the links along `μ` leaving the hyperplane `x_μ = 0`; **`theta_flat`**.
* `hol μ s`: the holonomy of `s` round the circle along `μ` through `0`; **`hol_d0`** (`0` on gauge fields),
  **`hol_theta`** (`hol μ (theta ν) = [μ = ν]`).
* **`card_flat`**: the flat fields number exactly `2^{n⁴+3}` (with `Z2Count.card_kerM_d1_le`): a code of length
  `4n⁴` and dimension `n⁴ + 3`.
* **`flat_decomp`**: every flat field is a gauge field plus `∑ h_ν theta ν`, the holonomies `h` read off by `hol`.
  **`exact_of_hol`**: a flat field with trivial holonomy round the four circles is a gauge field (the Poincaré lemma
  on the torus). So the flat fields up to gauge are the sixteen holonomy classes, `(ℤ/2)⁴`; on a slice, the three
  spatial classes are the eight vacua of `TwoComponent`.

## What it does not do

It does not make their letters bits: for a general group their tokens are local fields. The code here is the
`ℤ/2` sector's. Doubling the side `n` keeps the sixteen classes and lengthens every circle, so every holonomy needs
more links (the `n²` of `Z2Peierls.piece_card_ge` for the flux through a 2-torus).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.Z2Torus

open YM YM.Lattice Finset Matrix YangMills.Z2Poisson

variable (n : Side)

/-- **The site coboundary**: `(d0 t)(x, a) = t(x + e_a) + t(x)`. -/
def d0 : Matrix (Edge (Site n)) (Site n) (ZMod 2) := fun l x =>
  (if x = l.1 + e n l.2 then 1 else 0) + (if x = l.1 then 1 else 0)

lemma d0_mulVec (t : Site n → ZMod 2) (l : Edge (Site n)) : (d0 n *ᵥ t) l = t (l.1 + e n l.2) + t l.1 := by
  simp [mulVec, dotProduct, d0, add_mul, sum_add_distrib]

/-- **Gauge fields are flat.** -/
theorem d1_d0 (t : Site n → ZMod 2) : d1 n *ᵥ (d0 n *ᵥ t) = 0 := by
  funext p
  obtain ⟨x, ⟨⟨a, b⟩, hab⟩⟩ := p
  rw [d1_mulVec]
  simp only [d0_mulVec, Pi.zero_apply]
  rw [show x + e n a + e n b = x + e n b + e n a by abel]
  ring_nf
  simp [two_eq_zero']

/-- The field along `μ` leaving the hyperplane `x_μ = 0`. -/
def theta (μ : Axis) : Edge (Site n) → ZMod 2 := fun l => if l.2 = μ ∧ l.1 μ = 0 then 1 else 0

theorem theta_flat (μ : Axis) : d1 n *ᵥ theta n μ = 0 := by
  funext p
  obtain ⟨x, ⟨⟨a, b⟩, hab⟩⟩ := p
  rw [d1_mulVec, Pi.zero_apply]
  simp only [theta]
  have hne : a ≠ b := ne_of_lt hab
  have ea : (x + e n a) b = x b := by simp [e_apply_ne n (Ne.symm hne)]
  have eb : (x + e n b) a = x a := by simp [e_apply_ne n hne]
  by_cases h1 : a = μ
  · subst h1
    simp only [true_and, eb, Ne.symm hne, false_and, if_false, add_zero]
    split_ifs <;> decide
  · by_cases h2 : b = μ
    · subst h2
      simp only [true_and, ea, h1, false_and, if_false, zero_add, add_zero]
      split_ifs <;> decide
    · simp [h1, h2]

/-- The holonomy round the circle along `μ` through `0`. -/
def hol (μ : Axis) (s : Edge (Site n) → ZMod 2) : ZMod 2 := ∑ k : ZMod n.val, s (Pi.single μ k, μ)

lemma hol_add (μ : Axis) (s s' : Edge (Site n) → ZMod 2) : hol n μ (s + s') = hol n μ s + hol n μ s' := by
  simp [hol, sum_add_distrib]

lemma hol_smul (μ : Axis) (c : ZMod 2) (s : Edge (Site n) → ZMod 2) : hol n μ (c • s) = c * hol n μ s := by
  simp [hol, mul_sum]

lemma hol_sum (μ : Axis) (f : Axis → Edge (Site n) → ZMod 2) : hol n μ (∑ ν, f ν) = ∑ ν, hol n μ (f ν) := by
  simp only [hol, Finset.sum_apply]
  exact sum_comm

/-- **Gauge fields have trivial holonomy.** -/
theorem hol_d0 (μ : Axis) (t : Site n → ZMod 2) : hol n μ (d0 n *ᵥ t) = 0 := by
  simp only [hol, d0_mulVec]
  have hshift : (∑ k : ZMod n.val, t (Pi.single μ k + e n μ)) = ∑ k : ZMod n.val, t (Pi.single μ k) := by
    refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod n.val)) _ _ fun k => ?_
    simp only [Equiv.coe_addRight, e, ← Pi.single_add]
  rw [sum_add_distrib, hshift, ← two_mul, two_eq_zero', zero_mul]

/-- **The holonomies of the `theta`s**: `hol μ (theta ν) = [μ = ν]`. -/
theorem hol_theta (μ ν : Axis) : hol n μ (theta n ν) = if μ = ν then 1 else 0 := by
  simp only [hol, theta]
  by_cases h : μ = ν
  · subst h
    rw [if_pos rfl, sum_eq_single (0 : ZMod n.val)]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  · rw [if_neg h]
    refine sum_eq_zero fun k _ => ?_
    simp [h]

/-! ## The count -/

/-- A field with zero coboundary is constant. -/
lemma const_of_d0 (u : Site n → ZMod 2) (hu : d0 n *ᵥ u = 0) (x : Site n) : u x = u 0 := by
  have hstep : ∀ y a, u (y + e n a) = u y := by
    intro y a
    have := congrFun hu (y, a)
    rw [d0_mulVec, Pi.zero_apply] at this
    have h2 : u (y + e n a) = -u y := eq_neg_of_add_eq_zero_left this
    rw [h2, ZMod.neg_eq_self_mod_two]
  have hk : ∀ y a (k : ℕ), u (y + k • e n a) = u y := by
    intro y a k
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul, ← add_assoc, hstep, ih]
  have hx : x = (((0 + (x 0).val • e n 0) + (x 1).val • e n 1) + (x 2).val • e n 2) + (x 3).val • e n 3 := by
    funext i
    simp only [Pi.add_apply, Pi.zero_apply, nsmul_e_apply]
    fin_cases i <;> simp [ZMod.natCast_zmod_val]
  rw [hx, hk, hk, hk, hk]

/-- The data of a flat field: a gauge function vanishing at `0`, and four holonomies. -/
def build (t : Site n → ZMod 2) (h : Axis → ZMod 2) : Edge (Site n) → ZMod 2 :=
  d0 n *ᵥ t + ∑ ν, h ν • theta n ν

lemma build_flat (t : Site n → ZMod 2) (h : Axis → ZMod 2) : d1 n *ᵥ build n t h = 0 := by
  rw [build, mulVec_add, d1_d0, zero_add, mulVec_sum]
  refine sum_eq_zero fun ν _ => ?_
  rw [mulVec_smul, theta_flat, smul_zero]

lemma hol_build (μ : Axis) (t : Site n → ZMod 2) (h : Axis → ZMod 2) : hol n μ (build n t h) = h μ := by
  rw [build, hol_add, hol_d0, zero_add, hol_sum]
  simp only [hol_smul, hol_theta, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq]; simp

lemma build_injective {t t' : Site n → ZMod 2} (ht : t 0 = 0) (ht' : t' 0 = 0) {h h' : Axis → ZMod 2}
    (he : build n t h = build n t' h') : t = t' ∧ h = h' := by
  have hh : h = h' := funext fun μ => by rw [← hol_build n μ t h, he, hol_build]
  subst hh
  refine ⟨?_, rfl⟩
  have hd : d0 n *ᵥ (t - t') = 0 := by
    have h3 : d0 n *ᵥ t = d0 n *ᵥ t' := add_right_cancel (by simpa only [build] using he)
    rw [mulVec_sub, h3, sub_self]
  funext x
  have := const_of_d0 n (t - t') hd x
  simp only [Pi.sub_apply, ht, ht', sub_self] at this
  exact sub_eq_zero.mp this

/-- **The flat fields number exactly `2^{n⁴+3}`.** -/
theorem card_flat : (kerM (d1 n)).card = 2 ^ (n.val ^ 4 + 3) := by
  classical
  refine le_antisymm (card_kerM_d1_le n) ?_
  let D := {t : Site n → ZMod 2 // t 0 = 0}
  have hinj : Set.InjOn (fun x : D × (Axis → ZMod 2) => build n x.1.1 x.2)
      ↑(univ : Finset (D × (Axis → ZMod 2))) := by
    rintro ⟨⟨t, ht⟩, h⟩ - ⟨⟨t', ht'⟩, h'⟩ - he
    obtain ⟨h1, h2⟩ := build_injective n ht ht' he
    subst h1; subst h2; rfl
  have hle := card_le_card_of_injOn (fun x : D × (Axis → ZMod 2) => build n x.1.1 x.2) (t := kerM (d1 n))
    (fun x _ => mem_filter.mpr ⟨mem_univ _, build_flat n _ _⟩) hinj
  have hD : Fintype.card D = 2 ^ (n.val ^ 4 - 1) := by
    have e : D ≃ ({x : Site n // x ≠ 0} → ZMod 2) :=
      { toFun := fun t x => t.1 x.1
        invFun := fun g => ⟨fun x => if h : x = 0 then 0 else g ⟨x, h⟩, by simp⟩
        left_inv := fun t => by
          apply Subtype.ext; funext x
          by_cases h : x = 0
          · subst h; simp [t.2]
          · simp [h]
        right_inv := fun g => by funext x; simp [x.2] }
    rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      site_card]
  rw [card_univ, Fintype.card_prod, hD, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hle
  have hpos : 1 ≤ n.val ^ 4 := Nat.one_le_pow _ _ n.pos
  calc 2 ^ (n.val ^ 4 + 3) = 2 ^ (n.val ^ 4 - 1) * 2 ^ 4 := by rw [← pow_add]; congr 1; omega
    _ ≤ (kerM (d1 n)).card := hle

/-- **Every flat field is a gauge field plus its holonomy class.** -/
theorem flat_decomp (s : Edge (Site n) → ZMod 2) (hs : d1 n *ᵥ s = 0) :
    ∃ t : Site n → ZMod 2, t 0 = 0 ∧ s = build n t (fun μ => hol n μ s) := by
  classical
  let D := {t : Site n → ZMod 2 // t 0 = 0}
  let F : D × (Axis → ZMod 2) → Edge (Site n) → ZMod 2 := fun x => build n x.1.1 x.2
  have hinj : Function.Injective F := by
    rintro ⟨⟨t, ht⟩, h⟩ ⟨⟨t', ht'⟩, h'⟩ he
    obtain ⟨h1, h2⟩ := build_injective n ht ht' he
    subst h1; subst h2; rfl
  -- the image of `F` is all of `kerM d1`, by counting
  have himg : (univ.image F) = kerM (d1 n) := by
    apply eq_of_subset_of_card_le
    · intro s hs'
      obtain ⟨x, -, rfl⟩ := mem_image.mp hs'
      exact mem_filter.mpr ⟨mem_univ _, build_flat n _ _⟩
    · rw [card_image_of_injective _ hinj, card_univ, card_flat]
      have hD : Fintype.card D = 2 ^ (n.val ^ 4 - 1) := by
        have e : D ≃ ({x : Site n // x ≠ 0} → ZMod 2) :=
          { toFun := fun t x => t.1 x.1
            invFun := fun g => ⟨fun x => if h : x = 0 then 0 else g ⟨x, h⟩, by simp⟩
            left_inv := fun t => by
              apply Subtype.ext; funext x
              by_cases h : x = 0
              · subst h; simp [t.2]
              · simp [h]
            right_inv := fun g => by funext x; simp [x.2] }
        rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
          site_card]
      rw [Fintype.card_prod, hD, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      have hpos : 1 ≤ n.val ^ 4 := Nat.one_le_pow _ _ n.pos
      rw [← pow_add]; exact le_of_eq (by congr 1; omega)
  have hmem : s ∈ univ.image F := by rw [himg]; exact mem_filter.mpr ⟨mem_univ _, hs⟩
  obtain ⟨⟨⟨t, ht⟩, h⟩, -, hst⟩ := mem_image.mp hmem
  refine ⟨t, ht, ?_⟩
  have hs' : s = build n t h := hst.symm
  rw [hs']
  congr 1
  funext μ
  rw [hol_build]

/-- **The Poincaré lemma on the torus**: a flat field with trivial holonomy round the four circles is a gauge
field. -/
theorem exact_of_hol (s : Edge (Site n) → ZMod 2) (hs : d1 n *ᵥ s = 0) (hh : ∀ μ, hol n μ s = 0) :
    ∃ t : Site n → ZMod 2, s = d0 n *ᵥ t := by
  obtain ⟨t, -, he⟩ := flat_decomp n s hs
  refine ⟨t, ?_⟩
  rw [he, build]
  simp [hh]

end YangMills.Z2Torus
