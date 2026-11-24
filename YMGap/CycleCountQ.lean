import YMGap.CycleCount
import YMGap.SmallExactQ

/-!
# The count of the `ℤ_q` 2-cycles of the torus with four periods, by sector (2026-11-24)

## Where this comes from

Tom, 2026-11-24: "The ℤ_q gas (#1)", step (E) of `scratch_zqsectors/PLAN.md`, first part. `SectorCyclesQ.cycleSumQ`
sums `G(τ)` over the `ℤ_q` 2-cycles whose intersection numbers with the three sheets are `e`. Each `G(τ)` is close to
`G(0)` (`SmallExactQ.log_xGq_sub_le`), so the time defect of a sector needs the number of its cycles at the periods
`n` and `2n`. The record counted for `ℤ/2` (`CycleCount`); here for every `q`.

## What changes from `ℤ/2`

The rank of a matrix over the field `ℤ/2` is replaced by orthogonality of the characters of `ℤ_q`:
`|ker A| · q^{|κ|} = |ker Aᵀ| · q^{|ι|}` (`card_ker_mul_q`, from `SectorCyclesQ.sum_chi_dot`). The propagation that
bounds the closed link fields is the record's, with the signs of `d₁` (`closed_eq_zeroQ`: two steps solve a signed
equation instead of an equation mod 2). Gradients are `f(p + e_k) − f(p)`. The coordinate torus of the plane `(i, a)`
meets the sheet of `i` with the orientation `±1` of the plane (`orient`, `xtorusQ_dot_sheet`), a unit, so the shift of
a sector is `Σ_k e_k σ_k T_k` (`shiftCycleQ`).

## What is here

* **`card_ker_mul_q`**, `kerT_of`.
* **`closed_eq_zeroQ`**, `kerMq`, `treeDataQ`, **`card_kerM_leQ`**; `gradQ`, `windQ`, `gradQ_closed`, `windQ_closed`,
  `holQ`, `holQ_grad`, `holQ_wind`, `const_of_gradQ`, `ext0Q`, `gaugeQ`, **`gaugeQ_injective`**, **`le_card_kerMQ`**;
  **`card_kerMQ`**: the closed `ℤ_q` link fields number `q^{V + 3}`; **`card_cyclesQ`**: the `ℤ_q` 2-cycles number
  `q^{3V + 3}`.
* `xtorusQ`, `dot_xtorusQ`, `sum_xplane_shiftQ`, **`xtorusQ_mem`**; `orient`, `orient_sq`, `xord_val_eq`,
  `sheet_at_xord`, **`xtorusQ_dot_sheet`**; `shiftCycleQ`, `shiftCycleQ_mem`, `shiftCycleQ_dot`;
  **`card_sectorCyclesQ`**: every `ℤ_q` sector has `q^{3V}` cycles.
* **`card_sector_slabQ`**: on `(M; n, n, n)` with the sheets of `cycleSumQ`, `q^{3 n³ M}`; **`card_sector_doubleQ`**:
  the number at `2M` is the square of the number at `M`.

## Not here, and the route

The defect and the family (`CycleDoorQ`), which puts this file on a route.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.CycleCountQ

open Function Finset Matrix
open YM YM.Lattice YM.Slice
open YangMills.TorusLattice YangMills.SectorTorus YangMills.Z2Torus
open YangMills.SectorCycles YangMills.SectorCyclesQ YangMills.SmallExact YangMills.CycleCount YangMills.FluxSectors

variable {q : ℕ} [NeZero q]

/-! ## 1. Kernels of a matrix and of its transpose over `ℤ_q` -/

/-- **`|ker A| · q^{|κ|} = |ker Aᵀ| · q^{|ι|}`** over `ZMod q`, by orthogonality of the characters. -/
theorem card_ker_mul_q {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix κ ι (ZMod q)) :
    (univ.filter fun s : ι → ZMod q => A *ᵥ s = 0).card * q ^ Fintype.card κ
      = (univ.filter fun τ : κ → ZMod q => Aᵀ *ᵥ τ = 0).card * q ^ Fintype.card ι := by
  have key : ∑ s : ι → ZMod q, ∑ τ : κ → ZMod q, chi q (τ ⬝ᵥ (A *ᵥ s))
      = ∑ τ : κ → ZMod q, ∑ s : ι → ZMod q, chi q (s ⬝ᵥ (Aᵀ *ᵥ τ)) := by
    rw [sum_comm]
    refine sum_congr rfl fun τ _ => sum_congr rfl fun s _ => ?_
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  simp only [sum_chi_dot] at key
  rw [sum_ite, sum_ite, sum_const_zero, sum_const_zero, add_zero, add_zero, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at key
  exact_mod_cast key

lemma kerT_of {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (A : Matrix κ ι (ZMod q)) (τ : κ → ZMod q)
    (h : ∀ s : ι → ZMod q, τ ⬝ᵥ (A *ᵥ s) = 0) : Aᵀ *ᵥ τ = 0 := by
  funext e
  have := h (Pi.single e 1)
  rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_single, mul_one] at this
  exact this

/-! ## 2. Propagation: a closed link field is fixed by the comb tree and four links -/

variable {x : Axis → Side}

/-- **Propagation**: a closed `ℤ_q` link field on the torus with four periods vanishing on the comb tree and on the
four extra links vanishes. -/
theorem closed_eq_zeroQ (s : XEdge x → ZMod q) (hs : xd1q q x *ᵥ s = 0)
    (hT : ∀ w : XSite x, ∀ k : Axis, (∀ j < k, w j = 0) → w k + 1 ≠ 0 → s (w, k) = 0)
    (hE : ∀ k, s (extraLink k) = 0) : s = 0 := by
  have rel : ∀ (z : XSite x) (a b : Axis) (hab : a < b),
      s (z, a) + s (z + xstep x a, b) - s (z + xstep x b, a) - s (z, b) = 0 := by
    intro z a b hab
    have := congrFun hs (z, ⟨(a, b), hab⟩)
    rwa [xd1q_mulVec] at this
  let P : ℕ → Prop := fun k => ∀ w : XSite x, (∀ i : Axis, i.val < k → w i = 0) →
    ∀ μ : Axis, k ≤ μ.val → s (w, μ) = 0
  have step : ∀ k : ℕ, (hk : k < 4) → P (k + 1) → P k := by
    intro k hk IH
    set K : Axis := ⟨k, hk⟩ with hK
    have hlt : ∀ i : Axis, i < K ↔ i.val < k := fun i => Iff.rfl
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
        rw [h1, h2] at h3
        rw [succ_nsmul, ← add_assoc, ← hz]
        linear_combination h3
      have hall := shift_const_lt K (fun z => s (z, μ)) w' hstep
      have hwv : w = w' + (w K).val • xstep x K := by
        rw [hw']; exact update_add_nsmul w K
      rw [hwv, hall _ (ZMod.val_lt _), h0]
    intro w hw μ hμ
    rcases Nat.lt_or_eq_of_le hμ with hlt' | heq
    · exact hi w hw μ hlt'
    have hμK : μ = K := Fin.ext heq.symm
    subst hμK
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
          rw [hw0, hw1] at h1
          show s (w + xstep x j, K) = s (w, K)
          linear_combination -h1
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

/-- The closed `ℤ_q` link fields. -/
def kerMq (q : ℕ) [NeZero q] (x : Axis → Side) : Finset (XEdge x → ZMod q) :=
  univ.filter fun s => xd1q q x *ᵥ s = 0

/-- The values of a link field on the comb tree and on the four extra links. -/
def treeDataQ (s : XEdge x → ZMod q) : ({y : XSite x // y ≠ 0} → ZMod q) × (Axis → ZMod q) :=
  (fun y => s (treeLink y), fun k => s (extraLink k))

/-- **The closed `ℤ_q` link fields number at most `q^{V + 3}`.** -/
theorem card_kerM_leQ : (kerMq q x).card ≤ q ^ (Fintype.card (XSite x) + 3) := by
  classical
  have hinj : Set.InjOn treeDataQ (kerMq q x : Set (XEdge x → ZMod q)) := by
    intro s hs s' hs' hst
    simp only [kerMq, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hs hs'
    have ht : xd1q q x *ᵥ (s - s') = 0 := by rw [mulVec_sub, hs, hs', sub_zero]
    have hT : ∀ w : XSite x, ∀ k : Axis, (∀ j < k, w j = 0) → w k + 1 ≠ 0 → (s - s') (w, k) = 0 := by
      intro w k hw hwk
      obtain ⟨y, hy⟩ := treeLink_of w k hw hwk
      have := congrFun (congrArg Prod.fst hst) y
      simp only [treeDataQ, hy] at this
      simp [Pi.sub_apply, this]
    have hE : ∀ k, (s - s') (extraLink k) = 0 := by
      intro k
      have := congrFun (congrArg Prod.snd hst) k
      simp only [treeDataQ] at this
      simp [Pi.sub_apply, this]
    exact sub_eq_zero.mp (closed_eq_zeroQ (s - s') ht hT hE)
  have hle := Finset.card_le_card_of_injOn treeDataQ (t := univ) (fun _ _ => mem_univ _) hinj
  rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    card_ne_zero_site] at hle
  have hpos := one_le_card_site (x := x)
  calc (kerMq q x).card ≤ q ^ (Fintype.card (XSite x) - 1) * q ^ 4 := hle
    _ = q ^ (Fintype.card (XSite x) + 3) := by rw [← pow_add]; congr 1; omega

/-! ## 3. The lower bound: gradients and windings -/

/-- The gradient of a site field: `f(p + e_k) − f(p)` on the link `(p, k)`. -/
def gradQ (f : XSite x → ZMod q) : XEdge x → ZMod q := fun l => f (l.1 + xstep x l.2) - f l.1

/-- The winding field of `ε`: `ε b` on the links along `b` that leave the level `−1` of `b`. -/
def windQ (ε : Axis → ZMod q) : XEdge x → ZMod q := fun l => if l.1 l.2 = -1 then ε l.2 else 0

lemma gradQ_closed (f : XSite x → ZMod q) : xd1q q x *ᵥ gradQ f = 0 := by
  funext p
  rw [xd1q_mulVec, Pi.zero_apply]
  simp only [gradQ]
  rw [add_right_comm p.1 (xstep x p.2.val.2) (xstep x p.2.val.1)]
  ring

lemma windQ_closed (ε : Axis → ZMod q) : xd1q q x *ᵥ windQ ε = 0 := by
  funext p
  obtain ⟨w, ⟨⟨a, b⟩, hab⟩⟩ := p
  rw [xd1q_mulVec, Pi.zero_apply]
  simp only [windQ]
  have hab' : a ≠ b := ne_of_lt hab
  rw [step_apply_ne w (Ne.symm hab'), step_apply_ne w hab']
  ring

lemma gradQ_sub (f f' : XSite x → ZMod q) : gradQ (f - f') = gradQ f - gradQ f' := by
  funext l; simp only [gradQ, Pi.sub_apply]; ring

/-- The holonomy along the axis `c` through `0`. -/
def holQ (c : Axis) (s : XEdge x → ZMod q) : ZMod q := ∑ z : Per (x c), s (update 0 c z, c)

lemma holQ_add (c : Axis) (s s' : XEdge x → ZMod q) : holQ c (s + s') = holQ c s + holQ c s' := by
  simp [holQ, sum_add_distrib]

lemma holQ_grad (c : Axis) (f : XSite x → ZMod q) : holQ c (gradQ f) = 0 := by
  unfold holQ gradQ
  simp only [upd_add_step]
  exact SmallExactQ.sum_diff (fun z => f (update 0 c z))

lemma holQ_wind (c : Axis) (ε : Axis → ZMod q) : holQ c (windQ (x := x) ε) = ε c := by
  unfold holQ windQ
  simp only [Function.update_self]
  rw [Finset.sum_eq_single (-1 : Per (x c))]
  · exact if_pos rfl
  · intro z _ hz; exact if_neg hz
  · intro h; exact absurd (mem_univ _) h

/-- A site field with zero gradient is constant. -/
lemma const_of_gradQ (g : XSite x → ZMod q) (h : gradQ g = 0) (p : XSite x) : g p = g 0 := by
  have hs : ∀ (r : XSite x) (c : Axis), g (r + xstep x c) = g r := fun r c =>
    sub_eq_zero.mp (congrFun h (r, c))
  have hc : ∀ (r : XSite x) (c : Axis), g r = g (update r c 0) := by
    intro r c
    have := const_of_step (fun z : Per (x c) => g (update r c z))
      (fun v => by rw [← upd_add_step]; exact hs _ _) (r c) 0
    simpa using this
  rw [hc p 0, hc _ 1, hc _ 2, hc _ 3]
  congr 1
  funext i
  fin_cases i <;> simp <;> rfl

/-- Extension by `0` at the site `0`. -/
def ext0Q (g : {y : XSite x // y ≠ 0} → ZMod q) : XSite x → ZMod q := fun p => if h : p = 0 then 0 else g ⟨p, h⟩

/-- **The gauge-and-winding field** of the data `(g, ε)`. -/
def gaugeQ (d : ({y : XSite x // y ≠ 0} → ZMod q) × (Axis → ZMod q)) : XEdge x → ZMod q :=
  gradQ (ext0Q d.1) + windQ d.2

lemma holQ_gauge (c : Axis) (d : ({y : XSite x // y ≠ 0} → ZMod q) × (Axis → ZMod q)) :
    holQ c (gaugeQ d) = d.2 c := by
  rw [gaugeQ, holQ_add, holQ_grad, holQ_wind, zero_add]

lemma gaugeQ_injective : Function.Injective (gaugeQ (q := q) (x := x)) := by
  intro d d' h
  have h2 : d.2 = d'.2 := funext fun c => by rw [← holQ_gauge c d, ← holQ_gauge c d', h]
  have hg : gradQ (ext0Q d.1) = gradQ (ext0Q d'.1) := by
    unfold gaugeQ at h; rw [h2] at h; exact add_right_cancel h
  have h0 : gradQ (ext0Q d.1 - ext0Q d'.1) = 0 := by rw [gradQ_sub, hg, sub_self]
  have h1 : d.1 = d'.1 := by
    funext y
    have := const_of_gradQ _ h0 y.1
    have e0 : (ext0Q d.1 - ext0Q d'.1) 0 = 0 := by simp [ext0Q]
    rw [e0] at this
    simp only [Pi.sub_apply, ext0Q, dif_neg y.2] at this
    exact sub_eq_zero.mp this
  exact Prod.ext h1 h2

/-- **The closed `ℤ_q` link fields number at least `q^{V + 3}`.** -/
theorem le_card_kerMQ : q ^ (Fintype.card (XSite x) + 3) ≤ (kerMq q x).card := by
  classical
  have hmap : ∀ d ∈ (univ : Finset (({y : XSite x // y ≠ 0} → ZMod q) × (Axis → ZMod q))),
      gaugeQ d ∈ kerMq q x := by
    intro d _
    simp only [kerMq, mem_filter, mem_univ, true_and, gaugeQ]
    rw [mulVec_add, gradQ_closed, windQ_closed, add_zero]
  have hle := Finset.card_le_card_of_injOn gaugeQ hmap gaugeQ_injective.injOn
  rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    card_ne_zero_site] at hle
  have hpos := one_le_card_site (x := x)
  calc q ^ (Fintype.card (XSite x) + 3) = q ^ (Fintype.card (XSite x) - 1) * q ^ 4 := by
        rw [← pow_add]; congr 1; omega
    _ ≤ _ := hle

/-- **The closed `ℤ_q` link fields of the torus with four periods number `q^{V + 3}`.** -/
theorem card_kerMQ : (kerMq q x).card = q ^ (Fintype.card (XSite x) + 3) :=
  le_antisymm card_kerM_leQ le_card_kerMQ

/-- **The `ℤ_q` 2-cycles of the torus with four periods number `q^{3V + 3}`.** -/
theorem card_cyclesQ : (cyclesQ q x).card = q ^ (3 * Fintype.card (XSite x) + 3) := by
  have h := card_ker_mul_q (xd1q q x)
  have hk : (univ.filter fun s : XEdge x → ZMod q => xd1q q x *ᵥ s = 0) = kerMq q x := rfl
  have hc : (univ.filter fun τ : XFace x → ZMod q => (xd1q q x)ᵀ *ᵥ τ = 0) = cyclesQ q x := rfl
  rw [hk, hc, card_kerMQ, card_xface, card_xedge, ← pow_add] at h
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have h' : (cyclesQ q x).card * q ^ (Fintype.card (XSite x) * 4)
      = q ^ (3 * Fintype.card (XSite x) + 3) * q ^ (Fintype.card (XSite x) * 4) := by
    rw [← h, ← pow_add]; congr 1; ring
  exact Nat.eq_of_mul_eq_mul_right (by positivity) h'

/-! ## 4. The coordinate 2-tori and the sectors -/

/-- The coordinate 2-torus of type `pr` through `t`, with coefficient `1`. -/
def xtorusQ (pr : AxPair) (t : XSite x) : XFace x → ZMod q := fun p => if p.2 = pr ∧ XPlane pr t p.1 then 1 else 0

lemma dot_xtorusQ (pr : AxPair) (t : XSite x) (ω : XFace x → ZMod q) :
    xtorusQ pr t ⬝ᵥ ω = ∑ w : XSite x, if XPlane pr t w then ω (w, pr) else 0 := by
  simp only [dotProduct, xtorusQ]
  rw [Fintype.sum_prod_type_right, sum_eq_single pr]
  · refine sum_congr rfl fun w _ => ?_
    simp only [true_and]
    split_ifs <;> simp
  · intro r _ hr
    refine sum_eq_zero fun w _ => ?_
    simp [hr]
  · simp

lemma sum_xplane_shiftQ {pr : AxPair} {i : Axis} (hi : InQ i pr) (t : XSite x) (f : XSite x → ZMod q) :
    (∑ w : XSite x, if XPlane pr t w then f (w + xstep x i) else 0)
      = ∑ w : XSite x, if XPlane pr t w then f w else 0 := by
  refine Fintype.sum_equiv (Equiv.addRight (xstep x i)) _ _ fun w => ?_
  simp only [Equiv.coe_addRight, xplane_add hi]

/-- **The coordinate 2-tori are `ℤ_q` 2-cycles.** -/
theorem xtorusQ_mem (pr : AxPair) (t : XSite x) : xtorusQ (q := q) pr t ∈ cyclesQ q x := by
  refine mem_filter.mpr ⟨mem_univ _, kerT_of _ _ fun s => ?_⟩
  rw [dot_xtorusQ]
  simp only [xd1q_mulVec]
  have h1 := sum_xplane_shiftQ (inQ_snd pr) t (fun w => s (w, pr.val.1))
  have h2 := sum_xplane_shiftQ (inQ_fst pr) t (fun w => s (w, pr.val.2))
  have e : ∀ w : XSite x, (if XPlane pr t w then s (w, pr.val.1) + s (w + xstep x pr.val.1, pr.val.2)
      - s (w + xstep x pr.val.2, pr.val.1) - s (w, pr.val.2) else 0)
      = (if XPlane pr t w then s (w, pr.val.1) else 0)
          + (if XPlane pr t w then s (w + xstep x pr.val.1, pr.val.2) else 0)
          - (if XPlane pr t w then s (w + xstep x pr.val.2, pr.val.1) else 0)
          - (if XPlane pr t w then s (w, pr.val.2) else 0) := by
    intro w; split_ifs <;> ring
  rw [sum_congr rfl fun w _ => e w, sum_sub_distrib, sum_sub_distrib, sum_add_distrib, h1, h2]
  ring

/-- The orientation of the plane `(i, a)` against the sheet: `−1` when `i < a`, else `1`. -/
def orient (a : Axis) (i : Flat a) : ZMod q := if i.val < a then -1 else 1

lemma orient_sq (a : Axis) (i : Flat a) : orient (q := q) a i * orient a i = 1 := by
  unfold orient; split_ifs <;> ring

lemma xord_val_eq {a : Axis} {i j : Flat a} (h : (xord a i).val = (j.val, a) ∨ (xord a i).val = (a, j.val)) :
    i = j := by
  unfold xord at h
  have hai : a ≠ i.val := Ne.symm i.property
  have haj : a ≠ j.val := Ne.symm j.property
  split_ifs at h with hlt
  · rcases h with h | h
    · exact Subtype.ext (Prod.ext_iff.mp h).1
    · exact absurd (Prod.ext_iff.mp h).1 (Ne.symm hai)
  · rcases h with h | h
    · exact absurd (Prod.ext_iff.mp h).1 haj
    · exact Subtype.ext (Prod.ext_iff.mp h).2

lemma sheet_at_xord (a : Axis) (i : Flat a) :
    (if (xord a i).val = (i.val, a) then (-1 : ZMod q) else if (xord a i).val = (a, i.val) then 1 else 0)
      = orient a i := by
  have hai : a ≠ i.val := Ne.symm i.property
  unfold xord orient
  by_cases h : i.val < a
  · simp [h]
  · simp only [dif_neg h, if_neg h]
    rw [if_neg (fun he => hai (Prod.ext_iff.mp he).1)]
    simp

/-- **The torus of the plane `(i, a)` through `0` meets the `ℤ_q` sheet of `j` with the orientation of the plane if
`i = j`, else not at all.** -/
theorem xtorusQ_dot_sheet (a : Axis) (i j : Flat a) (s : Per (x j.val)) :
    xtorusQ (xord a i) 0 ⬝ᵥ xsheetQ q a j s = if i = j then orient a i else 0 := by
  rw [dot_xtorusQ]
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
    · simp only [xsheetQ, if_pos hP₀, if_pos (And.intro ha₀ hi₀)]
      exact sheet_at_xord a i
    · intro w _ hw
      have hw' : ¬ (XPlane (xord a i) 0 w ∧ (w a = -1 ∧ w i.val = s)) := by
        rintro ⟨hP, h2⟩
        apply hw
        funext c
        by_cases hc : c = i.val
        · subst hc; rw [hi₀]; exact h2.2
        · by_cases hca : c = a
          · subst hca; rw [ha₀]; exact h2.1
          · have hn : ¬ InQ c (xord a i) := by rw [inQ_xord_iff, not_or]; exact ⟨hca, hc⟩
            rw [hP c hn, hP₀ c hn]
      by_cases hP : XPlane (xord a i) 0 w
      · have h2 : ¬ (w a = -1 ∧ w i.val = s) := fun h2 => hw' ⟨hP, h2⟩
        simp [xsheetQ, hP, h2]
      · simp [hP]
    · intro h; exact absurd (mem_univ _) h
  · rw [if_neg hij]
    have n1 : (xord a i).val ≠ (j.val, a) := fun h => hij (xord_val_eq (Or.inl h))
    have n2 : (xord a i).val ≠ (a, j.val) := fun h => hij (xord_val_eq (Or.inr h))
    refine sum_eq_zero fun w _ => ?_
    simp [xsheetQ, n1, n2]

/-- The cycle `Σ_k e_k σ_k T_k` of the sector `e`. -/
def shiftCycleQ (a : Axis) (i j l : Flat a) (e : ZMod q × ZMod q × ZMod q) : XFace x → ZMod q :=
  (e.1 * orient a i) • xtorusQ (xord a i) 0 + (e.2.1 * orient a j) • xtorusQ (xord a j) 0
    + (e.2.2 * orient a l) • xtorusQ (xord a l) 0

lemma shiftCycleQ_mem (a : Axis) (i j l : Flat a) (e : ZMod q × ZMod q × ZMod q) :
    (xd1q q x)ᵀ *ᵥ shiftCycleQ (x := x) a i j l e = 0 := by
  have h := fun pr : AxPair => (mem_filter.mp (xtorusQ_mem (q := q) (x := x) pr 0)).2
  simp only [shiftCycleQ, mulVec_add, mulVec_smul, h, smul_zero, add_zero]

lemma shiftCycleQ_dot (a : Axis) (i j l : Flat a) (e : ZMod q × ZMod q × ZMod q) (k : Flat a)
    (s : Per (x k.val)) :
    shiftCycleQ a i j l e ⬝ᵥ xsheetQ q a k s
      = (if i = k then e.1 else 0) + (if j = k then e.2.1 else 0) + (if l = k then e.2.2 else 0) := by
  simp only [shiftCycleQ, add_dotProduct, smul_dotProduct, xtorusQ_dot_sheet, smul_eq_mul, mul_ite, mul_zero]
  congr 1; congr 1
  · split_ifs <;> simp [mul_assoc, orient_sq]
  · split_ifs <;> simp [mul_assoc, orient_sq]
  · split_ifs <;> simp [mul_assoc, orient_sq]

/-- **Every `ℤ_q` sector has `q^{3V}` cycles**, for three sheets of the plane of `a` with distinct `i, j, l`. -/
theorem card_sectorCyclesQ (a : Axis) {i j l : Flat a} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (s₀ : Per (x i.val)) (s₁ : Per (x j.val)) (s₂ : Per (x l.val)) (e : ZMod q × ZMod q × ZMod q) :
    (sectorCyclesQ (xsheetQ q a i s₀) (xsheetQ q a j s₁) (xsheetQ q a l s₂) e).card
      = q ^ (3 * Fintype.card (XSite x)) := by
  classical
  set A := xsheetQ q a i s₀
  set B := xsheetQ q a j s₁
  set C := xsheetQ q a l s₂
  have hA : ∀ e', shiftCycleQ a i j l e' ⬝ᵥ A = e'.1 := fun e' => by
    rw [shiftCycleQ_dot]; simp [hij, hil, hjl, Ne.symm hij, Ne.symm hil, Ne.symm hjl]
  have hB : ∀ e', shiftCycleQ a i j l e' ⬝ᵥ B = e'.2.1 := fun e' => by
    rw [shiftCycleQ_dot]; simp [hij, hil, hjl, Ne.symm hij, Ne.symm hil, Ne.symm hjl]
  have hC : ∀ e', shiftCycleQ a i j l e' ⬝ᵥ C = e'.2.2 := fun e' => by
    rw [shiftCycleQ_dot]; simp [hij, hil, hjl, Ne.symm hij, Ne.symm hil, Ne.symm hjl]
  have hmem : ∀ (τ τ' : XFace x → ZMod q) (c : ZMod q), τ ∈ cyclesQ q x → (xd1q q x)ᵀ *ᵥ τ' = 0 →
      τ + c • τ' ∈ cyclesQ q x := by
    intro τ τ' c hτ hτ'
    simp only [cyclesQ, mem_filter, mem_univ, true_and] at hτ ⊢
    rw [mulVec_add, mulVec_smul, hτ, hτ', smul_zero, add_zero]
  have hsame : ∀ e', (sectorCyclesQ A B C e').card = (sectorCyclesQ A B C 0).card := by
    intro e'
    refine card_nbij' (fun τ => τ + (-1 : ZMod q) • shiftCycleQ (x := x) a i j l e')
      (fun τ => τ + (1 : ZMod q) • shiftCycleQ (x := x) a i j l e') ?_ ?_ ?_ ?_
    · intro τ hτ
      simp only [sectorCyclesQ, coe_filter, Set.mem_setOf_eq] at hτ ⊢
      refine ⟨hmem _ _ _ hτ.1 (shiftCycleQ_mem a i j l e'), ?_⟩
      simp only [add_dotProduct, smul_dotProduct, hA, hB, hC, hτ.2.1, hτ.2.2.1, hτ.2.2.2, smul_eq_mul,
        Prod.fst_zero, Prod.snd_zero]
      exact ⟨by ring, by ring, by ring⟩
    · intro τ hτ
      simp only [sectorCyclesQ, coe_filter, Set.mem_setOf_eq] at hτ ⊢
      refine ⟨hmem _ _ _ hτ.1 (shiftCycleQ_mem a i j l e'), ?_⟩
      simp only [add_dotProduct, smul_dotProduct, hA, hB, hC, hτ.2.1, hτ.2.2.1, hτ.2.2.2, smul_eq_mul,
        Prod.fst_zero, Prod.snd_zero]
      exact ⟨by ring, by ring, by ring⟩
    · intro τ _; simp only; rw [add_assoc, ← add_smul]; norm_num
    · intro τ _; simp only; rw [add_assoc, ← add_smul]; norm_num
  have hsum := Finset.card_eq_sum_card_fiberwise (s := cyclesQ q x) (t := univ)
    (f := fun τ : XFace x → ZMod q => (τ ⬝ᵥ A, τ ⬝ᵥ B, τ ⬝ᵥ C)) (fun _ _ => mem_univ _)
  have hfib : ∀ e', (cyclesQ q x).filter (fun τ => (τ ⬝ᵥ A, τ ⬝ᵥ B, τ ⬝ᵥ C) = e') = sectorCyclesQ A B C e' := by
    intro e'
    unfold sectorCyclesQ
    refine filter_congr fun τ _ => ?_
    obtain ⟨e1, e2, e3⟩ := e'
    simp [Prod.ext_iff]
  simp only [hfib, hsame, sum_const, card_univ] at hsum
  have h8 : Fintype.card (ZMod q × ZMod q × ZMod q) = q ^ 3 := by
    simp [Fintype.card_prod, ZMod.card]; ring
  rw [card_cyclesQ, h8, smul_eq_mul] at hsum
  rw [hsame e]
  have hq : 0 < q ^ 3 := by have := Nat.pos_of_ne_zero (NeZero.ne q); positivity
  have : q ^ 3 * (sectorCyclesQ A B C 0).card = q ^ 3 * q ^ (3 * Fintype.card (XSite x)) := by
    rw [← hsum, pow_add]; ring
  exact Nat.eq_of_mul_eq_mul_left hq this

/-! ## 5. On the torus `(M; n, n, n)` -/

/-- **The sectors of `cycleSumQ`**: on `(M; n, n, n)` with the three sheets of `cycleSumQ`, every sector has
`q^{3 n³ M}` cycles. -/
theorem card_sector_slabQ (n M : Side) (s : Per n) (e : ZMod q × ZMod q × ZMod q) :
    (sectorCyclesQ (xsheetQ q YM.timeAxis SectorProduct.ax0 (perCast YM.timeAxis (rest_slabX n M) SectorProduct.ax0 s))
      (xsheetQ q YM.timeAxis SectorProduct.ax1 (perCast YM.timeAxis (rest_slabX n M) SectorProduct.ax1 s))
      (xsheetQ q YM.timeAxis SectorProduct.ax2 (perCast YM.timeAxis (rest_slabX n M) SectorProduct.ax2 s)) e).card
      = q ^ (3 * ((n : ℕ) ^ 3 * M)) := by
  rw [card_sectorCyclesQ YM.timeAxis ax_ne.1 ax_ne.2.1 ax_ne.2.2, card_xsite_slab]

/-- **Doubling the time period squares the number of cycles of a `ℤ_q` sector.** -/
theorem card_sector_doubleQ (n M : Side) (s : Per n) (e : ZMod q × ZMod q × ZMod q) :
    (sectorCyclesQ (xsheetQ q YM.timeAxis SectorProduct.ax0
        (perCast YM.timeAxis (rest_slabX n (2 * M)) SectorProduct.ax0 s))
      (xsheetQ q YM.timeAxis SectorProduct.ax1 (perCast YM.timeAxis (rest_slabX n (2 * M)) SectorProduct.ax1 s))
      (xsheetQ q YM.timeAxis SectorProduct.ax2 (perCast YM.timeAxis (rest_slabX n (2 * M)) SectorProduct.ax2 s))
        e).card
      = ((sectorCyclesQ (xsheetQ q YM.timeAxis SectorProduct.ax0
          (perCast YM.timeAxis (rest_slabX n M) SectorProduct.ax0 s))
        (xsheetQ q YM.timeAxis SectorProduct.ax1 (perCast YM.timeAxis (rest_slabX n M) SectorProduct.ax1 s))
        (xsheetQ q YM.timeAxis SectorProduct.ax2 (perCast YM.timeAxis (rest_slabX n M) SectorProduct.ax2 s))
          e).card) ^ 2 := by
  rw [card_sector_slabQ, card_sector_slabQ, ← pow_mul, PNat.mul_coe]
  congr 1
  push_cast
  ring

end YangMills.CycleCountQ
