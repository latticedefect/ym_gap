import YMGap.Z2Torus

/-!
# The `ℤ/2` 1-cocycles of their torus, and the duality of cubes and links (2026-11-19)

## Where this comes from

Tom, 2026-11-19, "Yes, prove it" (the two-component counterexample to line A's start). The constant of the doubling
defect of a deconfined `ℤ/2` field is `(15/16) log |H¹|`-type: it comes from counting closed `ℤ/2` link fields on
the torus. This file gives the count, and the lattice duality that turns sums over boundaries of cubes into a `ℤ/2`
gauge field on the same torus.

## What is here

* **`card_kerM_d1_le`**: the closed `ℤ/2` link fields (`d1 s = 0`) number at most `2^(n⁴ + 3)`. A closed field is
  determined by its values on the comb tree (`n⁴ − 1` links, one per site `y ≠ 0`, ending at `y` along its first
  nonzero axis) and on the four links `(−e_k, k)` (`closed_eq_zero`, by propagation along the axes).
* `cubeLink`, `faceDual`: the bijections cube `(w, m)` ↦ link `(w − e_m, m)` and face `(y, q)` ↦ face
  `(y − e_a − e_b, q*)`, `q* = {a, b}` the axes off `q`.
* **`d2T_eq_d1`**: `(d2ᵀ σ)(y, q) = (d1 u)(faceDual (y, q))` with `u = σ ∘ cubeLink⁻¹`. So
  **`sum_d2T_eq_sum_d1`**: `∑_σ F(|d2ᵀσ|) = ∑_u F(|d1 u|)`, and **`card_kerT_d2_eq`**: the 3-cycles number as many
  as the closed link fields.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.Z2Torus

open YM YM.Lattice Finset Matrix YangMills.Z2Poisson

variable (n : Side)

/-! ## Propagation along one axis -/

/-- Zero the coordinates in `J`. -/
def zeroOn (J : Finset Axis) (z : Site n) : Site n := fun i => if i ∈ J then 0 else z i

lemma zeroOn_empty (z : Site n) : zeroOn n ∅ z = z := by
  funext i; simp [zeroOn]

lemma zeroOn_insert (J : Finset Axis) (j : Axis) (z : Site n) :
    zeroOn n (insert j J) z = Function.update (zeroOn n J z) j 0 := by
  funext i
  simp only [zeroOn, mem_insert, Function.update_apply]
  by_cases h : i = j <;> simp [h]

lemma update_add_nsmul (z : Site n) (j : Axis) :
    z = Function.update z j 0 + (z j).val • e n j := by
  funext i
  simp only [Pi.add_apply, nsmul_e_apply, Function.update_apply]
  by_cases h : i = j
  · subst h; simp [ZMod.natCast_zmod_val]
  · simp [h]

/-- A function invariant under the steps along `j` on a set closed under those steps and under zeroing `j` is
determined by its values with `z_j = 0`. -/
lemma shift_const {M : Type*} (A : Site n → Prop) (j : Axis) (g : Site n → M)
    (hA : ∀ z, A z → A (z + e n j)) (hg : ∀ z, A z → g (z + e n j) = g z) :
    ∀ z, A (Function.update z j 0) → g z = g (Function.update z j 0) := by
  intro z hz
  have key : ∀ m : ℕ, A (Function.update z j 0 + m • e n j) ∧
      g (Function.update z j 0 + m • e n j) = g (Function.update z j 0) := by
    intro m
    induction m with
    | zero => simpa using hz
    | succ m ih =>
      rw [succ_nsmul, ← add_assoc]
      exact ⟨hA _ ih.1, (hg _ ih.1).trans ih.2⟩
  conv_lhs => rw [update_add_nsmul n z j]
  exact (key _).2

/-- The same with the steps allowed only below `n − 1` (`a + 1 ≠ 0`). -/
lemma shift_const_lt {M : Type*} (j : Axis) (g : Site n → M) (z₀ : Site n) (hz₀ : z₀ j = 0)
    (hg : ∀ m : ℕ, m + 1 < n.val → g (z₀ + (m + 1) • e n j) = g (z₀ + m • e n j)) :
    ∀ m : ℕ, m < n.val → g (z₀ + m • e n j) = g z₀ := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih => rw [hg m hm, ih (by omega)]

/-! ## The comb tree -/

/-- The first nonzero axis of a site `y ≠ 0`. -/
def firstAx (y : Site n) (hy : y ≠ 0) : Axis :=
  (univ.filter fun k => y k ≠ 0).min' (by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hy
    exact ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩)

lemma firstAx_ne (y : Site n) (hy : y ≠ 0) : y (firstAx n y hy) ≠ 0 := by
  unfold firstAx
  exact (mem_filter.mp (min'_mem (univ.filter fun k : Axis => y k ≠ 0) _)).2

lemma firstAx_lt (y : Site n) (hy : y ≠ 0) (j : Axis) (hj : j < firstAx n y hy) : y j = 0 := by
  by_contra h
  exact absurd (min'_le _ j (mem_filter.mpr ⟨mem_univ _, h⟩)) (not_le.mpr hj)

lemma firstAx_eq (y : Site n) (hy : y ≠ 0) (k : Axis) (hk : y k ≠ 0) (hlt : ∀ j < k, y j = 0) :
    firstAx n y hy = k := by
  apply le_antisymm (min'_le _ k (mem_filter.mpr ⟨mem_univ _, hk⟩))
  by_contra h
  exact firstAx_ne n y hy (hlt _ (not_le.mp h))

/-- The tree link ending at `y ≠ 0`. -/
def treeLink (y : {y : Site n // y ≠ 0}) : Edge (Site n) :=
  (y.1 - e n (firstAx n y.1 y.2), firstAx n y.1 y.2)

/-- The extra link along `k`, at the site `−e_k`. -/
def extraLink (k : Axis) : Edge (Site n) := (-e n k, k)

lemma ne_neg_one_iff (a : ZMod n.val) : a + 1 ≠ 0 ↔ a ≠ -1 := by
  constructor
  · intro h h'; apply h; rw [h']; ring
  · intro h h'; apply h; linear_combination h'

/-- **Propagation**: a closed link field vanishing on the comb tree and on the four extra links vanishes. -/
theorem closed_eq_zero (s : Edge (Site n) → ZMod 2) (hs : d1 n *ᵥ s = 0)
    (hT : ∀ x : Site n, ∀ k : Axis, (∀ j < k, x j = 0) → x k + 1 ≠ 0 → s (x, k) = 0)
    (hE : ∀ k, s (extraLink n k) = 0) : s = 0 := by
  have rel : ∀ (z : Site n) (a b : Axis) (hab : a < b),
      s (z, a) + s (z + e n a, b) + s (z + e n b, a) + s (z, b) = 0 := by
    intro z a b hab
    have := congrFun hs (z, ⟨(a, b), hab⟩)
    rwa [d1_mulVec] at this
  let P : ℕ → Prop := fun k => ∀ x : Site n, (∀ i : Axis, i.val < k → x i = 0) →
    ∀ μ : Axis, k ≤ μ.val → s (x, μ) = 0
  have step : ∀ k : ℕ, (hk : k < 4) → P (k + 1) → P k := by
    intro k hk IH
    set K : Axis := ⟨k, hk⟩ with hK
    have hlt : ∀ i : Axis, i < K ↔ i.val < k := fun i => Iff.rfl
    -- (i) the links along `μ > k`
    have hi : ∀ x : Site n, (∀ i : Axis, i.val < k → x i = 0) → ∀ μ : Axis, k < μ.val → s (x, μ) = 0 := by
      intro x hx μ hμ
      have hKμ : K < μ := hμ
      set x' := Function.update x K 0 with hx'
      have hx'0 : ∀ i : Axis, i.val < k + 1 → x' i = 0 := by
        intro i hi'
        simp only [hx', Function.update_apply]
        split_ifs with h
        · rfl
        · exact hx i (by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h1 | h1
            · exact h1
            · exact absurd (Fin.ext h1) h)
      have h0 : s (x', μ) = 0 := IH x' hx'0 μ hμ
      have hz0 : x' K = 0 := by simp [hx']
      have hstep : ∀ m : ℕ, m + 1 < n.val →
          s (x' + (m + 1) • e n K, μ) = s (x' + m • e n K, μ) := by
        intro m hm
        set z := x' + m • e n K with hz
        have hzk : z K + 1 ≠ 0 := by
          simp only [hz, Pi.add_apply, nsmul_e_apply, if_pos rfl, hz0, zero_add]
          intro h
          have h' : ((m + 1 : ℕ) : ZMod n.val) = 0 := by push_cast; exact h
          have := congrArg ZMod.val h'
          rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hm] at this
          omega
        have hzS : ∀ i < K, z i = 0 := by
          intro i hi'
          simp only [hz, Pi.add_apply, nsmul_e_apply, if_neg (ne_of_lt hi'), add_zero]
          exact hx'0 i (by have := (hlt i).mp hi'; omega)
        have h1 : s (z, K) = 0 := hT z K hzS hzk
        have h2 : s (z + e n μ, K) = 0 := by
          refine hT _ K (fun i hi' => ?_) ?_
          · simp [Pi.add_apply, hzS i hi', e_apply_ne n (ne_of_lt (hi'.trans hKμ))]
          · simpa [Pi.add_apply, e_apply_ne n (ne_of_lt hKμ)] using hzk
        have h3 := rel z K μ hKμ
        rw [h1, h2, zero_add, add_zero] at h3
        rw [succ_nsmul, ← add_assoc, ← hz]
        have : s (z + e n K, μ) = -s (z, μ) := eq_neg_of_add_eq_zero_left h3
        rw [this, ZMod.neg_eq_self_mod_two]
      have hall := shift_const_lt n K (fun z => s (z, μ)) x' hz0 hstep
      have hxv : x = x' + (x K).val • e n K := by
        rw [hx']; exact update_add_nsmul n x K
      rw [hxv, hall _ (ZMod.val_lt _), h0]
    intro x hx μ hμ
    rcases Nat.lt_or_eq_of_le hμ with hlt' | heq
    · exact hi x hx μ hlt'
    have hμK : μ = K := Fin.ext heq.symm
    subst hμK
    -- (ii) the links along `k`
    have hxS : ∀ i < K, x i = 0 := fun i hi' => hx i hi'
    by_cases hxk : x K + 1 ≠ 0
    · exact hT x K hxS hxk
    push Not at hxk
    let A : Site n → Prop := fun z => (∀ i < K, z i = 0) ∧ z K + 1 = 0
    have hgen : ∀ J : Finset Axis, (∀ j ∈ J, K < j) → ∀ z, A z → s (z, K) = s (zeroOn n J z, K) := by
      intro J
      induction J using Finset.induction_on with
      | empty => intro _ z _; rw [zeroOn_empty]
      | insert j J hjJ ih =>
        intro hJ z hz
        have hkj : K < j := hJ j (mem_insert_self _ _)
        have hAJ : A (zeroOn n J z) := by
          refine ⟨fun i hi' => ?_, ?_⟩
          · simp only [zeroOn]; split_ifs
            · rfl
            · exact hz.1 i hi'
          · have : K ∉ J := fun h => absurd (hJ K (mem_insert_of_mem h)) (lt_irrefl _)
            simp only [zeroOn, if_neg this]; exact hz.2
        rw [ih (fun j' hj' => hJ j' (mem_insert_of_mem hj')) z hz, zeroOn_insert]
        refine shift_const n A j (fun w => s (w, K)) ?_ ?_ _ ?_
        · intro w hw
          refine ⟨fun i hi' => ?_, ?_⟩
          · simp [Pi.add_apply, hw.1 i hi', e_apply_ne n (ne_of_lt (hi'.trans hkj))]
          · simpa [Pi.add_apply, e_apply_ne n (ne_of_lt hkj)] using hw.2
        · intro w hw
          have h1 := rel w K j hkj
          have hw0 : s (w + e n K, j) = 0 := hi _ (fun i hi' => by
            have hiK : i < K := hi'
            simp [Pi.add_apply, hw.1 i hiK, e_apply_ne n (ne_of_lt hiK)]) j hkj
          have hw1 : s (w, j) = 0 := hi w (fun i hi' => hw.1 i hi') j hkj
          rw [hw0, hw1, add_zero, add_zero] at h1
          have : s (w + e n j, K) = -s (w, K) := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h1)
          show s (w + e n j, K) = s (w, K)
          rw [this, ZMod.neg_eq_self_mod_two]
        · refine ⟨fun i hi' => ?_, ?_⟩
          · simp only [Function.update_apply]; split_ifs
            · rfl
            · exact hAJ.1 i hi'
          · simp only [Function.update_apply, if_neg (ne_of_lt hkj)]; exact hAJ.2
    have hfin := hgen (univ.filter fun j => K < j) (fun j hj => (mem_filter.mp hj).2) x ⟨hxS, hxk⟩
    have hzero : zeroOn n (univ.filter fun j => K < j) x = -e n K := by
      funext i
      simp only [zeroOn, mem_filter, mem_univ, true_and, Pi.neg_apply, e, Pi.single_apply]
      rcases lt_trichotomy i K with h | rfl | h
      · simp [not_lt.mpr h.le, ne_of_lt h, hxS i h]
      · simp only [lt_irrefl, if_false, if_true]; linear_combination hxk
      · simp [h, ne_of_gt h]
    rw [hfin, hzero]
    exact hE K
  have P4 : P 4 := fun x _ μ hμ => absurd μ.isLt (by omega)
  have P0 : P 0 := step 0 (by norm_num) (step 1 (by norm_num) (step 2 (by norm_num) (step 3 (by norm_num) P4)))
  funext ⟨x, μ⟩
  exact P0 x (fun i hi => absurd hi (Nat.not_lt_zero _)) μ (Nat.zero_le _)

/-! ## The count -/

/-- The values of a link field on the comb tree and on the four extra links. -/
def treeData (s : Edge (Site n) → ZMod 2) : ({y : Site n // y ≠ 0} → ZMod 2) × (Axis → ZMod 2) :=
  (fun y => s (treeLink n y), fun k => s (extraLink n k))

lemma treeLink_of (x : Site n) (k : Axis) (hx : ∀ j < k, x j = 0) (hxk : x k + 1 ≠ 0) :
    ∃ y : {y : Site n // y ≠ 0}, treeLink n y = (x, k) := by
  have hyk : (x + e n k) k ≠ 0 := by simpa [Pi.add_apply, e_apply_self] using hxk
  have hy : x + e n k ≠ 0 := fun h => hyk (by rw [h]; rfl)
  refine ⟨⟨x + e n k, hy⟩, ?_⟩
  have hf : firstAx n (x + e n k) hy = k := by
    refine firstAx_eq n _ hy k hyk fun j hj => ?_
    simp [Pi.add_apply, hx j hj, e_apply_ne n (ne_of_lt hj)]
  simp only [treeLink, hf, add_sub_cancel_right]

/-- **The closed link fields number at most `2^(n⁴ + 3)`.** -/
theorem card_kerM_d1_le : (kerM (d1 n)).card ≤ 2 ^ (n.val ^ 4 + 3) := by
  classical
  have hinj : Set.InjOn (treeData n) (kerM (d1 n) : Set (Edge (Site n) → ZMod 2)) := by
    intro s hs s' hs' hst
    simp only [kerM, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hs hs'
    have ht : d1 n *ᵥ (s - s') = 0 := by rw [mulVec_sub, hs, hs', sub_zero]
    have hT : ∀ x : Site n, ∀ k : Axis, (∀ j < k, x j = 0) → x k + 1 ≠ 0 → (s - s') (x, k) = 0 := by
      intro x k hx hxk
      obtain ⟨y, hy⟩ := treeLink_of n x k hx hxk
      have := congrFun (congrArg Prod.fst hst) y
      simp only [treeData, hy] at this
      simp [Pi.sub_apply, this]
    have hE : ∀ k, (s - s') (extraLink n k) = 0 := by
      intro k
      have := congrFun (congrArg Prod.snd hst) k
      simp only [treeData] at this
      simp [Pi.sub_apply, this]
    have := closed_eq_zero n (s - s') ht hT hE
    exact sub_eq_zero.mp this
  have hle := Finset.card_le_card_of_injOn (treeData n) (t := univ) (fun _ _ => mem_univ _) hinj
  rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hle
  have hc : Fintype.card {y : Site n // y ≠ 0} = n.val ^ 4 - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, site_card]
  rw [hc] at hle
  have hpos : 1 ≤ n.val ^ 4 := Nat.one_le_pow _ _ n.pos
  calc (kerM (d1 n)).card ≤ 2 ^ (n.val ^ 4 - 1) * 2 ^ 4 := hle
    _ = 2 ^ (n.val ^ 4 + 3) := by rw [← pow_add]; congr 1; omega

/-! ## The duality of cubes and links -/

/-- Cube `(w, m)` ↦ link `(w − e_m, m)`. -/
def cubeLink : Cube n ≃ Edge (Site n) where
  toFun c := (c.1 - e n c.2, c.2)
  invFun l := (l.1 + e n l.2, l.2)
  left_inv c := by simp
  right_inv l := by simp

lemma comp_lt : ∀ q : PlaqAxes, compA q < compB q := by decide

/-- The face type of the two axes off `q`. -/
def compQ (q : PlaqAxes) : PlaqAxes := ⟨(compA q, compB q), comp_lt q⟩

lemma compQ_facts : ∀ q : PlaqAxes, compQ (compQ q) = q ∧ compA (compQ q) = q.val.1 ∧
    compB (compQ q) = q.val.2 ∧ thirdAx (compB q) q = compA q := by decide

/-- Face `(y, q)` ↦ face `(y − e_a − e_b, q*)`. -/
def faceDual : Face (Per n) ≃ Face (Per n) where
  toFun p := (p.1 - e n (compA p.2) - e n (compB p.2), compQ p.2)
  invFun p := (p.1 + e n p.2.val.1 + e n p.2.val.2, compQ p.2)
  left_inv p := by
    obtain ⟨y, q⟩ := p
    obtain ⟨h1, -, -, -⟩ := compQ_facts q
    simp only [Prod.mk.injEq, h1, and_true]
    show y - e n (compA q) - e n (compB q) + e n (compQ q).val.1 + e n (compQ q).val.2 = y
    simp only [compQ]
    abel
  right_inv p := by
    obtain ⟨y, q⟩ := p
    obtain ⟨h1, h2, h3, -⟩ := compQ_facts q
    simp only [Prod.mk.injEq, h1, and_true, h2, h3]
    abel

lemma sum_off_q {M : Type*} [AddCommMonoid M] (q : PlaqAxes) (g : Axis → M) (hg : ∀ m, InQ m q → g m = 0) :
    ∑ m, g m = g (compA q) + g (compB q) := by
  obtain ⟨hA, hB, hAB, hall⟩ := comp_spec q
  rw [← sum_pair hAB]
  refine (sum_subset (subset_univ _) fun m _ hm => hg m ?_).symm
  by_contra h
  rcases hall m h with rfl | rfl <;> simp at hm

/-- **The boundary of cubes is the plaquette field of the dual links.** -/
theorem d2T_eq_d1 (σ : Cube n → ZMod 2) (p : Face (Per n)) :
    ((d2 n)ᵀ *ᵥ σ) p = (d1 n *ᵥ (σ ∘ (cubeLink n).symm)) (faceDual n p) := by
  obtain ⟨y, q⟩ := p
  obtain ⟨-, -, -, h4⟩ := compQ_facts q
  have hl : ((d2 n)ᵀ *ᵥ σ) (y, q) = ∑ m : Axis, (if InQ m q then 0 else σ (y, m) + σ (y - e n (thirdAx m q), m)) := by
    rw [mulVec_transpose]
    simp only [vecMul, dotProduct, d2]
    rw [Fintype.sum_prod_type_right]
    refine sum_congr rfl fun m _ => ?_
    split_ifs with h
    · simp
    · simp only [mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib]
      rw [sum_ite_eq, if_pos (mem_univ _)]
      congr 1
      rw [sum_eq_single (y - e n (thirdAx m q))]
      · simp
      · intro b _ hb
        rw [if_neg]
        intro h'; apply hb; rw [h', add_sub_cancel_right]
      · simp
  rw [hl, sum_off_q q _ (fun m hm => if_pos hm)]
  obtain ⟨hA, hB, -, -⟩ := comp_spec q
  rw [if_neg hA, if_neg hB, h4]
  show _ = (d1 n *ᵥ (σ ∘ (cubeLink n).symm)) (y - e n (compA q) - e n (compB q), compQ q)
  rw [d1_mulVec]
  simp only [Function.comp, cubeLink, Equiv.coe_fn_symm_mk, compQ]
  simp only [sub_add_cancel]
  rw [show thirdAx (compA q) q = compB q from rfl]
  ring

lemma wt_comp_equiv {α : Type*} [Fintype α] [DecidableEq α] (w : α → ZMod 2) (φ : α ≃ α) :
    wt (w ∘ φ) = wt w := by
  unfold wt
  refine card_nbij' φ φ.symm ?_ ?_ ?_ ?_
  · intro a ha; simpa using ha
  · intro a ha; simpa using ha
  · intro a _; simp
  · intro a _; simp

lemma wt_d2T (σ : Cube n → ZMod 2) : wt ((d2 n)ᵀ *ᵥ σ) = wt (d1 n *ᵥ (σ ∘ (cubeLink n).symm)) := by
  have : (d2 n)ᵀ *ᵥ σ = (d1 n *ᵥ (σ ∘ (cubeLink n).symm)) ∘ faceDual n := funext (d2T_eq_d1 n σ)
  rw [this, wt_comp_equiv]

/-- **Sums over boundaries of cubes are sums over plaquette fields of links.** -/
theorem sum_d2T_eq_sum_d1 (F : ℕ → ℝ) :
    ∑ σ : Cube n → ZMod 2, F (wt ((d2 n)ᵀ *ᵥ σ)) = ∑ u : Edge (Site n) → ZMod 2, F (wt (d1 n *ᵥ u)) := by
  refine Fintype.sum_equiv ((cubeLink n).arrowCongr (Equiv.refl _)) _ _ fun σ => ?_
  rw [wt_d2T]
  rfl

/-- **The 3-cycles number as many as the closed link fields.** -/
theorem card_kerT_d2_eq : (kerT (d2 n)).card = (kerM (d1 n)).card := by
  refine card_nbij' (fun σ => σ ∘ (cubeLink n).symm) (fun u => u ∘ cubeLink n) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [kerT, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hσ
    simp only [kerM, coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
    funext l
    have := congrFun hσ ((faceDual n).symm l)
    rw [d2T_eq_d1, Equiv.apply_symm_apply] at this
    simpa using this
  · intro u hu
    simp only [kerM, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hu
    simp only [kerT, coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
    funext p
    rw [d2T_eq_d1]
    have : (u ∘ cubeLink n) ∘ (cubeLink n).symm = u := by funext l; simp
    rw [this, hu]; rfl
  · intro σ _; funext c; simp
  · intro u _; funext l; simp

end YangMills.Z2Torus
