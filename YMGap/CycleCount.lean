import YMGap.SmallExact
import YMGap.SignedGasReady

/-!
# The count of the 2-cycles of the torus with four periods, by sector (2026-11-20)

## Where this comes from

Step (E) of `scratch_z2sectors/PLAN.md`. `SectorCycles.cycleSum` is the sum of `G(τ)` over the 2-cycles
`τ ∈ kerT (xd1 x)` whose intersection numbers with the three sheets `A, B, C` are `e`. The time defect of the sector
compares the sum at the periods `(n; n, n, n)` and `(2n; n, n, n)`; each `G(τ)` is close to `G(0)` uniformly
(`SignedTail.log_xG_sub_le`), so what is left is the number of cycles in the sector at each period.

## What is proved

* **`card_kerM`**: on every torus with four periods `x`, with `V = |XSite x|`, the closed link fields
  (`xd1 x *ᵥ s = 0`) number exactly `2^{V + 3}`. Upper bound `card_kerM_le`: a closed field vanishing on the comb
  tree (`V − 1` links) and on the four links `(−e_k, k)` vanishes (`closed_eq_zero`, the propagation of
  `Z2Count.closed_eq_zero` written for four periods). Lower bound `le_card_kerM`: the fields
  `grad f + wind ε` (`f` a site field vanishing at `0`, `ε ∈ (ℤ/2)⁴`) are closed and distinct, told apart by the
  holonomies along the four axes through `0` (`hol_gauge`) and by the constancy of a site field with zero gradient
  (`const_of_grad`).
* **`card_kerT`**: the 2-cycles number `2^{3V + 3}` (`Z2Poisson.card_ker_mul`, `6V` faces, `4V` links).
* `xtorus q t`, **`xtorus_mem_kerT`**: the coordinate 2-tori are 2-cycles (the port of `Z2Torus.torus_mem_kerT`);
  **`xtorus_dot_sheet`**: the torus of the plane `(i, a)` through `0` meets the sheet `xsheetZ a j s` once if `i = j`
  and not at all otherwise.
* **`card_sectorCycles`**: for three sheets of the plane of `a` with pairwise distinct `i, j, l`, every sector has
  `2^{3V}` cycles; **`card_sector_slab`**: on `(M; n, n, n)` with the sheets of `cycleSum`, `2^{3 n³ M}`;
  **`card_sector_double`**: the number at `2M` is the square of the number at `M`.
* **`fib_slab`**: the kernel of the reduction of `(M; n, n, n)` to `Site n` has `M / n` points (`n ∣ M`);
  `fib_self` (`= 1`), `fib_double` (`= 2`).

## How

The propagation is `Z2Count`'s, with `xstep x` for `e n` and the period `x k` of each axis for `n`. The lower bound
does not need the propagation: the holonomy of a gradient telescopes (`SmallExact.sum_tele`), the holonomy of `wind ε`
along `k` is `ε k`, and a site field with zero gradient is constant along each axis (`SmallExact.const_of_step`).
The sectors are cosets of the sector `0`: adding `Σ e_k T_k` (`T_k` the coordinate torus of the plane `(k, a)`) moves
a cycle from the sector `0` to the sector `e`. `fib` is the size of every fibre of the surjective reduction.

## Not here

The cycle-sum defect (`CycleDefect`) and the family (`CycleDoor`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.CycleCount

open Function Finset Matrix
open YM YM.Lattice YM.Slice
open YangMills.TorusLattice YangMills.SectorTorus YangMills.Z2Poisson YangMills.Z2Torus
open YangMills.SectorCycles YangMills.SmallExact

variable {x : Axis → Side}

/-! ## Steps on the torus with four periods -/

lemma xstep_apply_self (i : Axis) : xstep x i i = 1 := by simp [xstep]

lemma xstep_apply_ne {i c : Axis} (h : c ≠ i) : xstep x i c = 0 := by
  simp [xstep, Pi.single_eq_of_ne h]

lemma nsmul_xstep_apply (m : ℕ) (c j : Axis) :
    (m • xstep x c) j = if j = c then (m : Per (x j)) else 0 := by
  by_cases h : j = c
  · subst h; simp [xstep, nsmul_eq_mul]
  · simp [xstep, Pi.single_eq_of_ne h, h]

lemma update_add_nsmul (z : XSite x) (j : Axis) :
    z = update z j 0 + (z j).val • xstep x j := by
  funext i
  simp only [Pi.add_apply, nsmul_xstep_apply]
  by_cases h : i = j
  · subst h; simp [ZMod.natCast_zmod_val]
  · simp [h, update_of_ne h]

/-- A function invariant under the steps along `j` on a set closed under those steps is determined by its values
with `z_j = 0`. -/
lemma shift_const {M : Type*} (A : XSite x → Prop) (j : Axis) (g : XSite x → M)
    (hA : ∀ z, A z → A (z + xstep x j)) (hg : ∀ z, A z → g (z + xstep x j) = g z) :
    ∀ z, A (update z j 0) → g z = g (update z j 0) := by
  intro z hz
  have key : ∀ m : ℕ, A (update z j 0 + m • xstep x j) ∧
      g (update z j 0 + m • xstep x j) = g (update z j 0) := by
    intro m
    induction m with
    | zero => simpa using hz
    | succ m ih =>
      rw [succ_nsmul, ← add_assoc]
      exact ⟨hA _ ih.1, (hg _ ih.1).trans ih.2⟩
  conv_lhs => rw [update_add_nsmul z j]
  exact (key _).2

/-- The same with the steps allowed only below the period (`a + 1 ≠ 0`). -/
lemma shift_const_lt {M : Type*} (j : Axis) (g : XSite x → M) (z₀ : XSite x)
    (hg : ∀ m : ℕ, m + 1 < (x j : ℕ) → g (z₀ + (m + 1) • xstep x j) = g (z₀ + m • xstep x j)) :
    ∀ m : ℕ, m < (x j : ℕ) → g (z₀ + m • xstep x j) = g z₀ := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih => rw [hg m hm, ih (by omega)]

/-! ## The comb tree -/

/-- The first nonzero axis of a site `y ≠ 0`. -/
def firstAx (y : XSite x) (hy : y ≠ 0) : Axis :=
  (univ.filter fun k => y k ≠ 0).min' (by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hy
    exact ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩)

lemma firstAx_ne (y : XSite x) (hy : y ≠ 0) : y (firstAx y hy) ≠ 0 := by
  unfold firstAx
  exact (mem_filter.mp (min'_mem (univ.filter fun k : Axis => y k ≠ 0) _)).2

lemma firstAx_eq (y : XSite x) (hy : y ≠ 0) (k : Axis) (hk : y k ≠ 0) (hlt : ∀ j < k, y j = 0) :
    firstAx y hy = k := by
  apply le_antisymm (min'_le _ k (mem_filter.mpr ⟨mem_univ _, hk⟩))
  by_contra h
  exact firstAx_ne y hy (hlt _ (not_le.mp h))

/-- The tree link ending at `y ≠ 0`. -/
def treeLink (y : {y : XSite x // y ≠ 0}) : XEdge x :=
  (y.1 - xstep x (firstAx y.1 y.2), firstAx y.1 y.2)

/-- The extra link along `k`, at the site `−e_k`. -/
def extraLink (k : Axis) : XEdge x := (-xstep x k, k)

/-- **Propagation**: a closed link field on the torus with four periods vanishing on the comb tree and on the four
extra links vanishes. -/
theorem closed_eq_zero (s : XEdge x → ZMod 2) (hs : xd1 x *ᵥ s = 0)
    (hT : ∀ w : XSite x, ∀ k : Axis, (∀ j < k, w j = 0) → w k + 1 ≠ 0 → s (w, k) = 0)
    (hE : ∀ k, s (extraLink k) = 0) : s = 0 := by
  have rel : ∀ (z : XSite x) (a b : Axis) (hab : a < b),
      s (z, a) + s (z + xstep x a, b) + s (z + xstep x b, a) + s (z, b) = 0 := by
    intro z a b hab
    have := congrFun hs (z, ⟨(a, b), hab⟩)
    rwa [xd1_mulVec] at this
  let P : ℕ → Prop := fun k => ∀ w : XSite x, (∀ i : Axis, i.val < k → w i = 0) →
    ∀ μ : Axis, k ≤ μ.val → s (w, μ) = 0
  have step : ∀ k : ℕ, (hk : k < 4) → P (k + 1) → P k := by
    intro k hk IH
    set K : Axis := ⟨k, hk⟩ with hK
    have hlt : ∀ i : Axis, i < K ↔ i.val < k := fun i => Iff.rfl
    -- (i) the links along `μ > k`
    have hi : ∀ w : XSite x, (∀ i : Axis, i.val < k → w i = 0) → ∀ μ : Axis, k < μ.val → s (w, μ) = 0 := by
      intro w hw μ hμ
      have hKμ : K < μ := hμ
      set w' := update w K 0 with hw'
      have hw'0 : ∀ i : Axis, i.val < k + 1 → w' i = 0 := by
        intro i hi'
        by_cases h : i = K
        · subst h; simp [hw']
        · simp only [hw', update_of_ne h]
          exact hw i (by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h1 | h1
            · exact h1
            · exact absurd (Fin.ext h1) h)
      have h0 : s (w', μ) = 0 := IH w' hw'0 μ hμ
      have hz0 : w' K = 0 := by simp [hw']
      have hstep : ∀ m : ℕ, m + 1 < (x K : ℕ) →
          s (w' + (m + 1) • xstep x K, μ) = s (w' + m • xstep x K, μ) := by
        intro m hm
        set z := w' + m • xstep x K with hz
        have hzk : z K + 1 ≠ 0 := by
          simp only [hz, Pi.add_apply, nsmul_xstep_apply, if_pos rfl, hz0, zero_add]
          intro h
          have h' : ((m + 1 : ℕ) : Per (x K)) = 0 := by push_cast; exact h
          have := congrArg ZMod.val h'
          rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hm] at this
          omega
        have hzS : ∀ i < K, z i = 0 := by
          intro i hi'
          simp only [hz, Pi.add_apply, nsmul_xstep_apply, if_neg (ne_of_lt hi'), add_zero]
          exact hw'0 i (by have := (hlt i).mp hi'; omega)
        have h1 : s (z, K) = 0 := hT z K hzS hzk
        have h2 : s (z + xstep x μ, K) = 0 := by
          refine hT _ K (fun i hi' => ?_) ?_
          · simp [Pi.add_apply, hzS i hi', xstep_apply_ne (ne_of_lt (hi'.trans hKμ))]
          · simpa [Pi.add_apply, xstep_apply_ne (ne_of_lt hKμ)] using hzk
        have h3 := rel z K μ hKμ
        rw [h1, h2, zero_add, add_zero] at h3
        rw [succ_nsmul, ← add_assoc, ← hz]
        have : s (z + xstep x K, μ) = -s (z, μ) := eq_neg_of_add_eq_zero_left h3
        rw [this, ZMod.neg_eq_self_mod_two]
      have hall := shift_const_lt K (fun z => s (z, μ)) w' hstep
      have hwv : w = w' + (w K).val • xstep x K := by
        rw [hw']; exact update_add_nsmul w K
      rw [hwv, hall _ (ZMod.val_lt _), h0]
    intro w hw μ hμ
    rcases Nat.lt_or_eq_of_le hμ with hlt' | heq
    · exact hi w hw μ hlt'
    have hμK : μ = K := Fin.ext heq.symm
    subst hμK
    -- (ii) the links along `k`
    have hwS : ∀ i < K, w i = 0 := fun i hi' => hw i hi'
    by_cases hwk : w K + 1 ≠ 0
    · exact hT w K hwS hwk
    push Not at hwk
    let A : XSite x → Prop := fun z => (∀ i < K, z i = 0) ∧ z K + 1 = 0
    have hgen : ∀ J : Finset Axis, (∀ j ∈ J, K < j) → ∀ z, A z →
        s (z, K) = s ((fun i => if i ∈ J then (0 : Per (x i)) else z i), K) := by
      intro J
      induction J using Finset.induction_on with
      | empty => intro _ z _; simp
      | insert j J hjJ ih =>
        intro hJ z hz
        have hkj : K < j := hJ j (mem_insert_self _ _)
        set zJ : XSite x := fun i => if i ∈ J then (0 : Per (x i)) else z i with hzJ
        have hAJ : A zJ := by
          refine ⟨fun i hi' => ?_, ?_⟩
          · simp only [hzJ]; split_ifs
            · rfl
            · exact hz.1 i hi'
          · have : K ∉ J := fun h => absurd (hJ K (mem_insert_of_mem h)) (lt_irrefl _)
            simp only [hzJ, if_neg this]; exact hz.2
        have hins : (fun i => if i ∈ insert j J then (0 : Per (x i)) else z i) = update zJ j 0 := by
          funext i
          by_cases h : i = j
          · subst h; simp
          · simp [hzJ, h, update_of_ne h]
        rw [ih (fun j' hj' => hJ j' (mem_insert_of_mem hj')) z hz, hins]
        refine shift_const A j (fun w => s (w, K)) ?_ ?_ _ ?_
        · intro w hw
          refine ⟨fun i hi' => ?_, ?_⟩
          · simp [Pi.add_apply, hw.1 i hi', xstep_apply_ne (ne_of_lt (hi'.trans hkj))]
          · simpa [Pi.add_apply, xstep_apply_ne (ne_of_lt hkj)] using hw.2
        · intro w hw
          have h1 := rel w K j hkj
          have hw0 : s (w + xstep x K, j) = 0 := hi _ (fun i hi' => by
            have hiK : i < K := hi'
            simp [Pi.add_apply, hw.1 i hiK, xstep_apply_ne (ne_of_lt hiK)]) j hkj
          have hw1 : s (w, j) = 0 := hi w (fun i hi' => hw.1 i hi') j hkj
          rw [hw0, hw1, add_zero, add_zero] at h1
          have : s (w + xstep x j, K) = -s (w, K) := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h1)
          show s (w + xstep x j, K) = s (w, K)
          rw [this, ZMod.neg_eq_self_mod_two]
        · refine ⟨fun i hi' => ?_, ?_⟩
          · by_cases h : i = j
            · subst h; simp
            · rw [update_of_ne h]; exact hAJ.1 i hi'
          · rw [update_of_ne (ne_of_lt hkj)]; exact hAJ.2
    have hfin := hgen (univ.filter fun j => K < j) (fun j hj => (mem_filter.mp hj).2) w ⟨hwS, hwk⟩
    have hzero : (fun i => if i ∈ univ.filter (fun j => K < j) then (0 : Per (x i)) else w i) = -xstep x K := by
      funext i
      simp only [mem_filter, mem_univ, true_and, Pi.neg_apply]
      rcases lt_trichotomy i K with h | rfl | h
      · simp [not_lt.mpr h.le, xstep_apply_ne (ne_of_lt h), hwS i h]
      · simp only [lt_irrefl, if_false, xstep_apply_self]; linear_combination hwk
      · simp [h, xstep_apply_ne (ne_of_gt h)]
    rw [hfin, hzero]
    exact hE K
  have P4 : P 4 := fun w _ μ hμ => absurd μ.isLt (by omega)
  have P0 : P 0 := step 0 (by norm_num) (step 1 (by norm_num) (step 2 (by norm_num) (step 3 (by norm_num) P4)))
  funext ⟨w, μ⟩
  exact P0 w (fun i hi => absurd hi (Nat.not_lt_zero _)) μ (Nat.zero_le _)

/-! ## The upper bound -/

/-- The values of a link field on the comb tree and on the four extra links. -/
def treeData (s : XEdge x → ZMod 2) : ({y : XSite x // y ≠ 0} → ZMod 2) × (Axis → ZMod 2) :=
  (fun y => s (treeLink y), fun k => s (extraLink k))

lemma treeLink_of (w : XSite x) (k : Axis) (hw : ∀ j < k, w j = 0) (hwk : w k + 1 ≠ 0) :
    ∃ y : {y : XSite x // y ≠ 0}, treeLink y = (w, k) := by
  have hyk : (w + xstep x k) k ≠ 0 := by simpa [Pi.add_apply, xstep_apply_self] using hwk
  have hy : w + xstep x k ≠ 0 := fun h => hyk (by rw [h]; rfl)
  refine ⟨⟨w + xstep x k, hy⟩, ?_⟩
  have hf : firstAx (w + xstep x k) hy = k := by
    refine firstAx_eq _ hy k hyk fun j hj => ?_
    simp [Pi.add_apply, hw j hj, xstep_apply_ne (ne_of_lt hj)]
  simp only [treeLink, hf, add_sub_cancel_right]

lemma card_ne_zero_site : Fintype.card {y : XSite x // y ≠ 0} = Fintype.card (XSite x) - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

lemma one_le_card_site : 1 ≤ Fintype.card (XSite x) := Fintype.card_pos

/-- **The closed link fields number at most `2^{V + 3}`.** -/
theorem card_kerM_le : (kerM (xd1 x)).card ≤ 2 ^ (Fintype.card (XSite x) + 3) := by
  classical
  have hinj : Set.InjOn treeData (kerM (xd1 x) : Set (XEdge x → ZMod 2)) := by
    intro s hs s' hs' hst
    simp only [kerM, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hs hs'
    have ht : xd1 x *ᵥ (s - s') = 0 := by rw [mulVec_sub, hs, hs', sub_zero]
    have hT : ∀ w : XSite x, ∀ k : Axis, (∀ j < k, w j = 0) → w k + 1 ≠ 0 → (s - s') (w, k) = 0 := by
      intro w k hw hwk
      obtain ⟨y, hy⟩ := treeLink_of w k hw hwk
      have := congrFun (congrArg Prod.fst hst) y
      simp only [treeData, hy] at this
      simp [Pi.sub_apply, this]
    have hE : ∀ k, (s - s') (extraLink k) = 0 := by
      intro k
      have := congrFun (congrArg Prod.snd hst) k
      simp only [treeData] at this
      simp [Pi.sub_apply, this]
    exact sub_eq_zero.mp (closed_eq_zero (s - s') ht hT hE)
  have hle := Finset.card_le_card_of_injOn treeData (t := univ) (fun _ _ => mem_univ _) hinj
  rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    card_ne_zero_site] at hle
  have hpos := one_le_card_site (x := x)
  calc (kerM (xd1 x)).card ≤ 2 ^ (Fintype.card (XSite x) - 1) * 2 ^ 4 := hle
    _ = 2 ^ (Fintype.card (XSite x) + 3) := by rw [← pow_add]; congr 1; omega

/-! ## The lower bound: gradients and windings -/

/-- The gradient of a site field. -/
def grad (f : XSite x → ZMod 2) : XEdge x → ZMod 2 := fun l => f l.1 + f (l.1 + xstep x l.2)

/-- The winding field of `ε`: `ε b` on the links along `b` that leave the level `−1` of `b`. -/
def wind (ε : Axis → ZMod 2) : XEdge x → ZMod 2 := fun l => if l.1 l.2 = -1 then ε l.2 else 0

lemma z2_grad : ∀ a b c d : ZMod 2, a + b + (b + c) + (d + c) + (a + d) = 0 := by decide

lemma z2_xy : ∀ a b : ZMod 2, a + b + a + b = 0 := by decide

/-- A gradient is closed. -/
lemma grad_closed (f : XSite x → ZMod 2) : xd1 x *ᵥ grad f = 0 := by
  funext p
  rw [xd1_mulVec, Pi.zero_apply]
  simp only [grad]
  rw [add_right_comm p.1 (xstep x p.2.val.2) (xstep x p.2.val.1)]
  exact z2_grad _ _ _ _

/-- A winding field is closed. -/
lemma wind_closed (ε : Axis → ZMod 2) : xd1 x *ᵥ wind ε = 0 := by
  funext p
  obtain ⟨w, ⟨⟨a, b⟩, hab⟩⟩ := p
  rw [xd1_mulVec, Pi.zero_apply]
  simp only [wind]
  have hab' : a ≠ b := ne_of_lt hab
  rw [step_apply_ne w (Ne.symm hab'), step_apply_ne w hab']
  exact z2_xy _ _

lemma grad_add (f f' : XSite x → ZMod 2) : grad (f + f') = grad f + grad f' := by
  funext l; simp only [grad, Pi.add_apply]; ring

/-- The holonomy along the axis `c` through `0`. -/
def hol (c : Axis) (s : XEdge x → ZMod 2) : ZMod 2 := ∑ z : Per (x c), s (update 0 c z, c)

lemma hol_add (c : Axis) (s s' : XEdge x → ZMod 2) : hol c (s + s') = hol c s + hol c s' := by
  simp [hol, sum_add_distrib]

lemma hol_grad (c : Axis) (f : XSite x → ZMod 2) : hol c (grad f) = 0 := by
  unfold hol grad
  simp only [upd_add_step]
  exact sum_tele (fun z => f (update 0 c z))

lemma hol_wind (c : Axis) (ε : Axis → ZMod 2) : hol c (wind (x := x) ε) = ε c := by
  unfold hol wind
  simp only [Function.update_self]
  rw [Finset.sum_eq_single (-1 : Per (x c))]
  · exact if_pos rfl
  · intro z _ hz; exact if_neg hz
  · intro h; exact absurd (mem_univ _) h

/-- A site field with zero gradient is constant. -/
lemma const_of_grad (g : XSite x → ZMod 2) (h : grad g = 0) (p : XSite x) : g p = g 0 := by
  have hs : ∀ (q : XSite x) (c : Axis), g (q + xstep x c) = g q := fun q c =>
    z2_eq _ _ (congrFun h (q, c))
  have hc : ∀ (q : XSite x) (c : Axis), g q = g (update q c 0) := by
    intro q c
    have := const_of_step (fun z : Per (x c) => g (update q c z))
      (fun v => by rw [← upd_add_step]; exact hs _ _) (q c) 0
    simpa using this
  rw [hc p 0, hc _ 1, hc _ 2, hc _ 3]
  congr 1
  funext i
  fin_cases i <;> simp <;> rfl

/-- Extension by `0` at the site `0`. -/
def ext0 (g : {y : XSite x // y ≠ 0} → ZMod 2) : XSite x → ZMod 2 := fun p => if h : p = 0 then 0 else g ⟨p, h⟩

/-- **The gauge-and-winding field** of the data `(g, ε)`. -/
def gauge (d : ({y : XSite x // y ≠ 0} → ZMod 2) × (Axis → ZMod 2)) : XEdge x → ZMod 2 :=
  grad (ext0 d.1) + wind d.2

lemma hol_gauge (c : Axis) (d : ({y : XSite x // y ≠ 0} → ZMod 2) × (Axis → ZMod 2)) :
    hol c (gauge d) = d.2 c := by
  rw [gauge, hol_add, hol_grad, hol_wind, zero_add]

lemma gauge_injective : Function.Injective (gauge (x := x)) := by
  intro d d' h
  have h2 : d.2 = d'.2 := funext fun c => by rw [← hol_gauge c d, ← hol_gauge c d', h]
  have hg : grad (ext0 d.1) = grad (ext0 d'.1) := by
    unfold gauge at h; rw [h2] at h; exact add_right_cancel h
  have h0 : grad (ext0 d.1 + ext0 d'.1) = 0 := by rw [grad_add, hg]; exact CharTwo.add_self_eq_zero _
  have h1 : d.1 = d'.1 := by
    funext y
    have := const_of_grad _ h0 y.1
    simp only [Pi.add_apply, ext0, dif_neg y.2] at this
    exact (z2_eq _ _ this).symm
  exact Prod.ext h1 h2

/-- **The closed link fields number at least `2^{V + 3}`.** -/
theorem le_card_kerM : 2 ^ (Fintype.card (XSite x) + 3) ≤ (kerM (xd1 x)).card := by
  classical
  have hmap : ∀ d ∈ (univ : Finset (({y : XSite x // y ≠ 0} → ZMod 2) × (Axis → ZMod 2))),
      gauge d ∈ kerM (xd1 x) := by
    intro d _
    simp only [kerM, mem_filter, mem_univ, true_and, gauge]
    rw [mulVec_add, grad_closed, wind_closed, add_zero]
  have hle := Finset.card_le_card_of_injOn gauge hmap gauge_injective.injOn
  rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    card_ne_zero_site] at hle
  have hpos := one_le_card_site (x := x)
  calc 2 ^ (Fintype.card (XSite x) + 3) = 2 ^ (Fintype.card (XSite x) - 1) * 2 ^ 4 := by
        rw [← pow_add]; congr 1; omega
    _ ≤ _ := hle

/-- **The closed link fields of the torus with four periods number `2^{V + 3}`.** -/
theorem card_kerM : (kerM (xd1 x)).card = 2 ^ (Fintype.card (XSite x) + 3) :=
  le_antisymm card_kerM_le le_card_kerM

/-! ## The 2-cycles -/

lemma card_xedge : Fintype.card (XEdge x) = Fintype.card (XSite x) * 4 := by
  simp [XEdge, Fintype.card_prod]

lemma card_axPair' : Fintype.card AxPair = 6 := by decide

lemma card_xface : Fintype.card (XFace x) = Fintype.card (XSite x) * 6 := by
  rw [Fintype.card_prod, card_axPair']

/-- **The 2-cycles of the torus with four periods number `2^{3V + 3}`.** -/
theorem card_kerT : (kerT (xd1 x)).card = 2 ^ (3 * Fintype.card (XSite x) + 3) := by
  have h := card_ker_mul (xd1 x)
  rw [card_kerM, card_xface, card_xedge, ← pow_add] at h
  have h' : (kerT (xd1 x)).card * 2 ^ (Fintype.card (XSite x) * 4)
      = 2 ^ (3 * Fintype.card (XSite x) + 3) * 2 ^ (Fintype.card (XSite x) * 4) := by
    rw [← h, ← pow_add]; congr 1; ring
  exact Nat.eq_of_mul_eq_mul_right (by positivity) h'

/-! ## The coordinate 2-tori -/

/-- The coordinate 2-torus of type `q` through `t`. -/
def xtorus (q : AxPair) (t : XSite x) : XFace x → ZMod 2 := fun p =>
  if p.2 = q ∧ ∀ c, ¬ InQ c q → p.1 c = t c then 1 else 0

/-- The plane of the torus through `t`. -/
def XPlane (q : AxPair) (t w : XSite x) : Prop := ∀ c, ¬ InQ c q → w c = t c

instance (q : AxPair) (t w : XSite x) : Decidable (XPlane q t w) := by unfold XPlane; infer_instance

lemma dot_xtorus (q : AxPair) (t : XSite x) (ω : XFace x → ZMod 2) :
    xtorus q t ⬝ᵥ ω = ∑ w : XSite x, if XPlane q t w then ω (w, q) else 0 := by
  simp only [dotProduct, xtorus]
  rw [Fintype.sum_prod_type_right, sum_eq_single q]
  · refine sum_congr rfl fun w _ => ?_
    simp only [true_and, XPlane]
    split_ifs <;> simp
  · intro r _ hr
    refine sum_eq_zero fun w _ => ?_
    simp [hr]
  · simp

lemma xplane_add {q : AxPair} {i : Axis} (hi : InQ i q) (t w : XSite x) :
    XPlane q t (w + xstep x i) ↔ XPlane q t w := by
  unfold XPlane
  refine forall_congr' fun c => imp_congr_right fun hc => ?_
  have hci : c ≠ i := by rintro rfl; exact hc hi
  rw [step_apply_ne w hci]

lemma sum_xplane_shift {q : AxPair} {i : Axis} (hi : InQ i q) (t : XSite x) (f : XSite x → ZMod 2) :
    (∑ w : XSite x, if XPlane q t w then f (w + xstep x i) else 0)
      = ∑ w : XSite x, if XPlane q t w then f w else 0 := by
  refine Fintype.sum_equiv (Equiv.addRight (xstep x i)) _ _ fun w => ?_
  simp only [Equiv.coe_addRight, xplane_add hi]

/-- **The coordinate 2-tori are 2-cycles**: `d1ᵀ torus = 0`. -/
theorem xtorus_mem_kerT (q : AxPair) (t : XSite x) : (xd1 x)ᵀ *ᵥ xtorus q t = 0 := by
  rw [kerT_iff]
  intro s
  rw [dot_xtorus]
  simp only [xd1_mulVec]
  have h1 := sum_xplane_shift (inQ_snd q) t (fun w => s (w, q.val.1))
  have h2 := sum_xplane_shift (inQ_fst q) t (fun w => s (w, q.val.2))
  have e : ∀ w : XSite x, (if XPlane q t w then s (w, q.val.1) + s (w + xstep x q.val.1, q.val.2)
      + s (w + xstep x q.val.2, q.val.1) + s (w, q.val.2) else 0)
      = ((if XPlane q t w then s (w, q.val.1) else 0)
          + (if XPlane q t w then s (w + xstep x q.val.2, q.val.1) else 0))
        + ((if XPlane q t w then s (w, q.val.2) else 0)
          + (if XPlane q t w then s (w + xstep x q.val.1, q.val.2) else 0)) := by
    intro w; split_ifs <;> ring
  rw [sum_congr rfl fun w _ => e w, sum_add_distrib, sum_add_distrib, sum_add_distrib, h1, h2]
  rw [← two_mul, ← two_mul, two_eq_zero', zero_mul, zero_mul, add_zero]

lemma inQ_xord_iff (a : Axis) (i : Flat a) (c : Axis) : InQ c (xord a i) ↔ c = a ∨ c = i.val := by
  unfold InQ xord
  split_ifs <;> simp <;> tauto

lemma xord_inj (a : Axis) {i j : Flat a} (h : xord a i = xord a j) : i = j := by
  have hi := (inQ_xord a i).2
  rw [h, inQ_xord_iff] at hi
  rcases hi with h1 | h1
  · exact absurd h1 i.property
  · exact Subtype.ext h1

/-- **The torus of the plane `(i, a)` through `0` meets the sheet of `j` once if `i = j`, else not at all.** -/
theorem xtorus_dot_sheet (a : Axis) (i j : Flat a) (s : Per (x j.val)) :
    xtorus (xord a i) 0 ⬝ᵥ xsheetZ a j s = if i = j then 1 else 0 := by
  rw [dot_xtorus]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    have hai : a ≠ i.val := Ne.symm i.property
    set w₀ : XSite x := update (update 0 a (-1)) i.val s with hw₀
    have hP₀ : XPlane (xord a i) 0 w₀ := by
      intro c hc
      rw [inQ_xord_iff, not_or] at hc
      rw [hw₀, update_of_ne hc.2, update_of_ne hc.1]
    have ha₀ : w₀ a = -1 := by rw [hw₀, update_of_ne hai, update_self]
    have hi₀ : w₀ i.val = s := by rw [hw₀, update_self]
    rw [sum_eq_single w₀]
    · simp only [xsheetZ]; simp [hP₀, ha₀, hi₀]
    · intro w _ hw
      simp only [xsheetZ]
      split_ifs with hP h2
      · exfalso; apply hw
        funext c
        by_cases hc : c = i.val
        · subst hc; rw [hi₀]; exact h2.2.1
        · by_cases hca : c = a
          · subst hca; rw [ha₀]; exact h2.1
          · have hn : ¬ InQ c (xord a i) := by rw [inQ_xord_iff, not_or]; exact ⟨hca, hc⟩
            rw [hP c hn, hP₀ c hn]
      · rfl
      · rfl
    · intro h; exact absurd (mem_univ _) h
  · rw [if_neg hij]
    refine sum_eq_zero fun w _ => ?_
    simp only [xsheetZ]
    split_ifs with hP h2
    · exact absurd (xord_inj a h2.2.2) hij
    · rfl
    · rfl

/-! ## Every sector has the same number of cycles -/

/-- The cycle `e₀ T_i + e₁ T_j + e₂ T_l` of the sector `e`. -/
def shiftCycle (a : Axis) (i j l : Flat a) (e : ZMod 2 × ZMod 2 × ZMod 2) : XFace x → ZMod 2 :=
  e.1 • xtorus (xord a i) 0 + e.2.1 • xtorus (xord a j) 0 + e.2.2 • xtorus (xord a l) 0

lemma shiftCycle_mem (a : Axis) (i j l : Flat a) (e : ZMod 2 × ZMod 2 × ZMod 2) :
    (xd1 x)ᵀ *ᵥ shiftCycle a i j l e = 0 := by
  simp only [shiftCycle, mulVec_add, mulVec_smul, xtorus_mem_kerT, smul_zero, add_zero]

lemma shiftCycle_dot (a : Axis) (i j l : Flat a)
    (e : ZMod 2 × ZMod 2 × ZMod 2) (k : Flat a) (s : Per (x k.val)) :
    shiftCycle a i j l e ⬝ᵥ xsheetZ a k s
      = (if i = k then e.1 else 0) + (if j = k then e.2.1 else 0) + (if l = k then e.2.2 else 0) := by
  simp only [shiftCycle, add_dotProduct, smul_dotProduct, xtorus_dot_sheet, smul_eq_mul, mul_ite, mul_one,
    mul_zero]

/-- **Every sector has `2^{3V}` cycles**, for three sheets of the plane of `a` with distinct `i, j, l`. -/
theorem card_sectorCycles (a : Axis) {i j l : Flat a} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (s₀ : Per (x i.val)) (s₁ : Per (x j.val)) (s₂ : Per (x l.val)) (e : ZMod 2 × ZMod 2 × ZMod 2) :
    (sectorCycles (xsheetZ a i s₀) (xsheetZ a j s₁) (xsheetZ a l s₂) e).card
      = 2 ^ (3 * Fintype.card (XSite x)) := by
  classical
  set A := xsheetZ a i s₀
  set B := xsheetZ a j s₁
  set C := xsheetZ a l s₂
  have hA : ∀ e', shiftCycle a i j l e' ⬝ᵥ A = e'.1 := fun e' => by
    rw [shiftCycle_dot]; simp [hij, hil, hjl, Ne.symm hij, Ne.symm hil, Ne.symm hjl]
  have hB : ∀ e', shiftCycle a i j l e' ⬝ᵥ B = e'.2.1 := fun e' => by
    rw [shiftCycle_dot]; simp [hij, hil, hjl, Ne.symm hij, Ne.symm hil, Ne.symm hjl]
  have hC : ∀ e', shiftCycle a i j l e' ⬝ᵥ C = e'.2.2 := fun e' => by
    rw [shiftCycle_dot]; simp [hij, hil, hjl, Ne.symm hij, Ne.symm hil, Ne.symm hjl]
  have hmem : ∀ τ τ' : XFace x → ZMod 2, τ ∈ kerT (xd1 x) → (xd1 x)ᵀ *ᵥ τ' = 0 → τ + τ' ∈ kerT (xd1 x) := by
    intro τ τ' hτ hτ'
    simp only [kerT, mem_filter, mem_univ, true_and] at hτ ⊢
    rw [mulVec_add, hτ, hτ', add_zero]
  have hsame : ∀ e', (sectorCycles A B C e').card = (sectorCycles A B C 0).card := by
    intro e'
    refine card_nbij' (fun τ => τ + shiftCycle a i j l e') (fun τ => τ + shiftCycle a i j l e')
      ?_ ?_ ?_ ?_
    · intro τ hτ
      simp only [sectorCycles, coe_filter, Set.mem_setOf_eq] at hτ ⊢
      refine ⟨hmem _ _ hτ.1 (shiftCycle_mem a i j l e'), ?_⟩
      rw [add_dotProduct, add_dotProduct, add_dotProduct, hA, hB, hC, hτ.2.1, hτ.2.2.1, hτ.2.2.2]
      simp only [Prod.fst_zero, Prod.snd_zero]
      exact ⟨CharTwo.add_self_eq_zero _, CharTwo.add_self_eq_zero _, CharTwo.add_self_eq_zero _⟩
    · intro τ hτ
      simp only [sectorCycles, coe_filter, Set.mem_setOf_eq] at hτ ⊢
      refine ⟨hmem _ _ hτ.1 (shiftCycle_mem a i j l e'), ?_⟩
      rw [add_dotProduct, add_dotProduct, add_dotProduct, hA, hB, hC, hτ.2.1, hτ.2.2.1, hτ.2.2.2]
      simp
    · intro τ _; simp only; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · intro τ _; simp only; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hsum := Finset.card_eq_sum_card_fiberwise (s := kerT (xd1 x)) (t := univ)
    (f := fun τ : XFace x → ZMod 2 => (τ ⬝ᵥ A, τ ⬝ᵥ B, τ ⬝ᵥ C)) (fun _ _ => mem_univ _)
  have hfib : ∀ e', (kerT (xd1 x)).filter (fun τ => (τ ⬝ᵥ A, τ ⬝ᵥ B, τ ⬝ᵥ C) = e') = sectorCycles A B C e' := by
    intro e'
    unfold sectorCycles
    refine filter_congr fun τ _ => ?_
    obtain ⟨e1, e2, e3⟩ := e'
    simp [Prod.ext_iff]
  simp only [hfib, hsame, sum_const, card_univ] at hsum
  have h8 : Fintype.card (ZMod 2 × ZMod 2 × ZMod 2) = 8 := by simp [Fintype.card_prod, ZMod.card]
  rw [card_kerT, h8, smul_eq_mul] at hsum
  rw [hsame e]
  have : 8 * (sectorCycles A B C 0).card = 8 * 2 ^ (3 * Fintype.card (XSite x)) := by
    rw [← hsum, pow_add]; ring
  omega

/-! ## On the torus `(M; n, n, n)` -/

/-- `|XSite (M; n, n, n)| = n³ M`. -/
lemma card_xsite_slab (n M : Side) : Fintype.card (XSite (slabX n M)) = (n : ℕ) ^ 3 * M := by
  rw [Fintype.card_pi]
  simp only [ZMod.card]
  rw [Fin.prod_univ_castSucc]
  have h1 : ∀ i : Fin 3, ((slabX n M (Fin.castSucc i) : Side) : ℕ) = n := fun i => by
    unfold slabX; rw [if_neg (Fin.castSucc_ne_last i)]
  have h2 : ((slabX n M (Fin.last 3) : Side) : ℕ) = M := by unfold slabX; rw [if_pos rfl]
  rw [Finset.prod_congr rfl (fun i _ => h1 i), h2, prod_const, card_univ, Fintype.card_fin]

lemma ax_ne : SectorProduct.ax0 ≠ SectorProduct.ax1 ∧ SectorProduct.ax0 ≠ SectorProduct.ax2
    ∧ SectorProduct.ax1 ≠ SectorProduct.ax2 := by decide

/-- **The sectors of `cycleSum`**: on `(M; n, n, n)` with the three sheets of `cycleSum`, every sector has
`2^{3 n³ M}` cycles. -/
theorem card_sector_slab (n M : Side) (s : Per n) (e : ZMod 2 × ZMod 2 × ZMod 2) :
    (sectorCycles (xsheetZ YM.timeAxis SectorProduct.ax0 (perCast YM.timeAxis (rest_slabX n M) SectorProduct.ax0 s))
      (xsheetZ YM.timeAxis SectorProduct.ax1 (perCast YM.timeAxis (rest_slabX n M) SectorProduct.ax1 s))
      (xsheetZ YM.timeAxis SectorProduct.ax2 (perCast YM.timeAxis (rest_slabX n M) SectorProduct.ax2 s)) e).card
      = 2 ^ (3 * ((n : ℕ) ^ 3 * M)) := by
  rw [card_sectorCycles YM.timeAxis ax_ne.1 ax_ne.2.1 ax_ne.2.2, card_xsite_slab]

/-- **Doubling the time period squares the number of cycles of a sector.** -/
theorem card_sector_double (n M : Side) (s : Per n) (e : ZMod 2 × ZMod 2 × ZMod 2) :
    (sectorCycles (xsheetZ YM.timeAxis SectorProduct.ax0
        (perCast YM.timeAxis (rest_slabX n (2 * M)) SectorProduct.ax0 s))
      (xsheetZ YM.timeAxis SectorProduct.ax1 (perCast YM.timeAxis (rest_slabX n (2 * M)) SectorProduct.ax1 s))
      (xsheetZ YM.timeAxis SectorProduct.ax2 (perCast YM.timeAxis (rest_slabX n (2 * M)) SectorProduct.ax2 s))
        e).card
      = ((sectorCycles (xsheetZ YM.timeAxis SectorProduct.ax0
          (perCast YM.timeAxis (rest_slabX n M) SectorProduct.ax0 s))
        (xsheetZ YM.timeAxis SectorProduct.ax1 (perCast YM.timeAxis (rest_slabX n M) SectorProduct.ax1 s))
        (xsheetZ YM.timeAxis SectorProduct.ax2 (perCast YM.timeAxis (rest_slabX n M) SectorProduct.ax2 s))
          e).card) ^ 2 := by
  rw [card_sector_slab, card_sector_slab, ← pow_mul, PNat.mul_coe]
  congr 1
  push_cast
  ring

/-! ## The kernel of the reduction -/

section Fib

open YangMills.SignedGasReady

variable {N : Side} (hN : ∀ c, (N : ℕ) ∣ (x c : ℕ))

lemma card_site (N : Side) : Fintype.card (Site N) = (N : ℕ) ^ 4 := by
  simp [Fintype.card_pi, ZMod.card]

/-- Every fibre of the reduction has `fib` points. -/
lemma card_fibre_eq (w : Site N) : (univ.filter fun s : XSite x => red hN s = w).card = fib hN := by
  refine le_antisymm (card_fibre_le hN w) ?_
  set s₀ : XSite x := fun c => ((w c).val : Per (x c))
  have hs₀ : red hN s₀ = w := by
    funext c
    simp [red, s₀]
  unfold fib
  refine card_le_card_of_injOn (fun s => s + s₀) (fun s hs => ?_) (fun a _ b _ h => add_right_cancel h)
  have hs' : red hN s = 0 := (mem_filter.mp hs).2
  exact mem_filter.mpr ⟨mem_univ _, by rw [red_add, hs', hs₀, zero_add]⟩

/-- **`fib · N⁴ = |XSite x|`.** -/
theorem fib_mul : fib hN * (N : ℕ) ^ 4 = Fintype.card (XSite x) := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (XSite x))) (t := (univ : Finset (Site N)))
    (f := red hN) (fun _ _ => mem_univ _)
  simp only [card_fibre_eq hN, sum_const, card_univ, card_site, smul_eq_mul] at h
  rw [h, mul_comm]

/-- **On `(M; n, n, n)` the kernel of the reduction has `M / n` points.** -/
theorem fib_slab {n M : Side} (h : (n : ℕ) ∣ (M : ℕ)) : fib (dvd_slabX h) = (M : ℕ) / n := by
  have e := fib_mul (dvd_slabX h)
  rw [card_xsite_slab] at e
  have hn : 0 < (n : ℕ) := n.pos
  have e' : fib (dvd_slabX h) * (n : ℕ) * (n : ℕ) ^ 3 = (M : ℕ) * (n : ℕ) ^ 3 := by
    rw [show fib (dvd_slabX h) * (n : ℕ) * (n : ℕ) ^ 3 = fib (dvd_slabX h) * (n : ℕ) ^ 4 by ring, e]; ring
  have e'' := Nat.eq_of_mul_eq_mul_right (by positivity) e'
  rw [← e'', Nat.mul_div_cancel _ hn]

/-- `fib = 1` on `(n; n, n, n)`. -/
theorem fib_self {n : Side} (h : (n : ℕ) ∣ (n : ℕ)) : fib (dvd_slabX h) = 1 := by
  rw [fib_slab h, Nat.div_self n.pos]

/-- `fib = 2` on `(2n; n, n, n)`. -/
theorem fib_double {n : Side} (h : (n : ℕ) ∣ ((2 * n : Side) : ℕ)) : fib (dvd_slabX h) = 2 := by
  rw [fib_slab h, PNat.mul_coe, PNat.val_ofNat, Nat.mul_div_cancel _ n.pos]

end Fib

end YangMills.CycleCount
