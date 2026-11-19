import YMGap.SphereCerts

/-!
# The value of an oriented sphere on any finite set of links, and the orientations the centre kills (2026-11-18)

## Where this comes from

Tom, 2026-11-18: "Finish the coefficient".

`YMGap/SphereCerts.lean` checks a run (`SphereRun.Chain`) for each of the nineteen Fano spheres, on the links of `ℤ⁴`.
The term of order seven (`SevenTerm`) is an integral over the links of a finite region. This file carries a run along
a map of the links that is injective on the links it uses, and shows that an orientation in which some link is used
twice the same way integrates to zero when the image of the gauge group contains a scalar `ω` with `ω² ≠ 1`.

## What is here

* `mapWord`, `Step.map`, `linkSet`; **`chain_map`**: a run carried along a map injective on its links is a run.
  **`value_map`**: the carried sphere integrates to `(1/d)^{links} dᵏ`.
* `net`, `netS`: the net number of forward uses of a link; `mat_hol_shift`, `prodTr_shift`: multiplying one link by
  `z` with `ρ(z) = ω · 1`, `|ω| = 1`, multiplies a product of traces by `ω` to the net use; `integral_shift`: it does
  not change the product law. **`integral_prodTr_eq_zero`**: when `ω^{net} ≠ 1` the product of traces integrates to
  zero. For `SU(N)`, `N ≥ 3`, with `ω = e^{2πi/N}`, this kills every orientation in which a link is used twice the
  same way (net `±2`).

## What is not here

* The real parts of the action and the loop expanded over the `2⁸` orientations, and the sum (next) (since:
  `SevenNonzero.prod_ret_eq`, `SevenNonzero.sphere_integral`, `SevenNonzero.coefficient_eq`).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.SphereValue

open MeasureTheory YM Function
open YangMills.LatticeLetter YangMills.SliceTensor YangMills.WordHolonomy YangMills.SphereFusion
  YangMills.SphereRun

/-! ### Carrying a run along a map of the links -/

section map

variable {κ ι : Type*} [DecidableEq κ] [DecidableEq ι]

/-- A word carried along a map of the links. -/
def mapWord (m : κ → ι) (w : Word κ) : Word ι := w.map fun p => (m p.1, p.2)

/-- A step carried along a map of the links. -/
def Step.map (m : κ → ι) : SphereRun.Step κ → SphereRun.Step ι
  | .fuse R A B C D e => .fuse (R.map (mapWord m)) (mapWord m A) (mapWord m B) (mapWord m C) (mapWord m D) (m e)
  | .split R A B C e => .split (R.map (mapWord m)) (mapWord m A) (mapWord m B) (mapWord m C) (m e)
  | .rot R A B => .rot (R.map (mapWord m)) (mapWord m A) (mapWord m B)

omit [DecidableEq κ] [DecidableEq ι] in
lemma map_src (m : κ → ι) (st : SphereRun.Step κ) : (Step.map m st).src = st.src.map (mapWord m) := by
  cases st <;> simp [Step.map, SphereRun.Step.src, mapWord]

omit [DecidableEq κ] [DecidableEq ι] in
lemma map_tgt (m : κ → ι) (st : SphereRun.Step κ) : (Step.map m st).tgt = st.tgt.map (mapWord m) := by
  cases st <;> simp [Step.map, SphereRun.Step.tgt, mapWord]

omit [DecidableEq κ] [DecidableEq ι] in
lemma map_isRot (m : κ → ι) (st : SphereRun.Step κ) : (Step.map m st).isRot = st.isRot := by
  cases st <;> rfl

omit [DecidableEq κ] [DecidableEq ι] in
lemma links_map (m : κ → ι) (sts : List (SphereRun.Step κ)) : links (sts.map (Step.map m)) = links sts := by
  unfold links
  rw [List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro st _
  simp [map_isRot]

/-- The links of a system. -/
def linkSet (S : List (Word κ)) : Set κ := {u | ∃ w ∈ S, ∃ p ∈ w, p.1 = u}

omit [DecidableEq κ] in
lemma linkSet_perm {S T : List (Word κ)} (h : S.Perm T) : linkSet S = linkSet T := by
  ext u
  simp only [linkSet, Set.mem_setOf_eq, h.mem_iff]

omit [DecidableEq κ] in
lemma mem_linkSet {S : List (Word κ)} {w : Word κ} (hw : w ∈ S) {p : κ × Bool} (hp : p ∈ w) : p.1 ∈ linkSet S :=
  ⟨w, hw, p, hp, rfl⟩

omit [DecidableEq κ] in
lemma linkSet_tgt_subset (st : SphereRun.Step κ) : linkSet st.tgt ⊆ linkSet st.src := by
  rintro u ⟨w, hw, p, hp, rfl⟩
  cases st with
  | fuse R A B C D e =>
    have hsA : A ++ (e, true) :: B ∈ SphereRun.Step.src (.fuse R A B C D e) := by simp [SphereRun.Step.src]
    have hsC : C ++ (e, false) :: D ∈ SphereRun.Step.src (.fuse R A B C D e) := by simp [SphereRun.Step.src]
    simp only [SphereRun.Step.tgt, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · exact mem_linkSet (w := w) (by simp [SphereRun.Step.src, hw]) hp
    · simp only [List.mem_append] at hp
      rcases hp with ((hp | hp) | hp) | hp
      · exact mem_linkSet (w := A ++ (e, true) :: B) hsA (List.mem_append_right _ (List.mem_cons_of_mem _ hp))
      · exact mem_linkSet (w := A ++ (e, true) :: B) hsA (List.mem_append_left _ hp)
      · exact mem_linkSet (w := C ++ (e, false) :: D) hsC (List.mem_append_right _ (List.mem_cons_of_mem _ hp))
      · exact mem_linkSet (w := C ++ (e, false) :: D) hsC (List.mem_append_left _ hp)
  | split R A B C e =>
    have hs : A ++ (e, true) :: B ++ (e, false) :: C ∈ SphereRun.Step.src (.split R A B C e) := by
      simp [SphereRun.Step.src]
    simp only [SphereRun.Step.tgt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw | rfl | rfl
    · exact mem_linkSet (w := w) (by simp [SphereRun.Step.src, hw]) hp
    · simp only [List.mem_append] at hp
      rcases hp with hp | hp
      · exact mem_linkSet (w := A ++ (e, true) :: B ++ (e, false) :: C) hs (by simp [hp])
      · exact mem_linkSet (w := A ++ (e, true) :: B ++ (e, false) :: C) hs (by simp [hp])
    · exact mem_linkSet (w := A ++ (e, true) :: w ++ (e, false) :: C) hs (by simp [hp])
  | rot R A B =>
    have hs : A ++ B ∈ SphereRun.Step.src (.rot R A B) := by simp [SphereRun.Step.src]
    simp only [SphereRun.Step.tgt, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · exact mem_linkSet (w := w) (by simp [SphereRun.Step.src, hw]) hp
    · simp only [List.mem_append] at hp
      exact mem_linkSet (w := A ++ B) hs (by simp; tauto)

lemma map_ok (m : κ → ι) (st : SphereRun.Step κ) (hinj : Set.InjOn m (linkSet st.src)) (hok : st.Ok) :
    (Step.map m st).Ok := by
  have key : ∀ (V : Word κ), (∀ q ∈ V, q.1 ∈ linkSet st.src) → ∀ e, e ∈ linkSet st.src →
      (∀ q ∈ V, q.1 ≠ e) → ∀ p ∈ mapWord m V, p.1 ≠ m e := by
    intro V hV e he hne p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact fun h => hne q hq (hinj (hV q hq) he h)
  cases st with
  | fuse R A B C D e =>
    obtain ⟨hR, hA, hB, hC, hD⟩ := hok
    have hsA : A ++ (e, true) :: B ∈ SphereRun.Step.src (.fuse R A B C D e) := by simp [SphereRun.Step.src]
    have hsC : C ++ (e, false) :: D ∈ SphereRun.Step.src (.fuse R A B C D e) := by simp [SphereRun.Step.src]
    have he := mem_linkSet (w := A ++ (e, true) :: B) hsA (p := (e, true)) (by simp)
    refine ⟨fun w hw => ?_,
      key A (fun q hq => mem_linkSet hsA (List.mem_append_left _ hq)) e he hA,
      key B (fun q hq => mem_linkSet hsA (List.mem_append_right _ (List.mem_cons_of_mem _ hq))) e he hB,
      key C (fun q hq => mem_linkSet hsC (List.mem_append_left _ hq)) e he hC,
      key D (fun q hq => mem_linkSet hsC (List.mem_append_right _ (List.mem_cons_of_mem _ hq))) e he hD⟩
    obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
    exact key w0 (fun q hq => mem_linkSet (w := w0) (by simp [SphereRun.Step.src, hw0]) hq) e he (hR w0 hw0)
  | split R A B C e =>
    obtain ⟨hR, hA, hB, hC⟩ := hok
    have hs : A ++ (e, true) :: B ++ (e, false) :: C ∈ SphereRun.Step.src (.split R A B C e) := by
      simp [SphereRun.Step.src]
    have he := mem_linkSet (w := A ++ (e, true) :: B ++ (e, false) :: C) hs (p := (e, true)) (by simp)
    refine ⟨fun w hw => ?_,
      key A (fun q hq => mem_linkSet hs (by simp [hq])) e he hA,
      key B (fun q hq => mem_linkSet hs (by simp [hq])) e he hB,
      key C (fun q hq => mem_linkSet hs (by simp [hq])) e he hC⟩
    obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
    exact key w0 (fun q hq => mem_linkSet (w := w0) (by simp [SphereRun.Step.src, hw0]) hq) e he (hR w0 hw0)
  | rot R A B => trivial

/-- **A run carried along a map injective on its links is a run.** -/
theorem chain_map (m : κ → ι) : ∀ (sts : List (SphereRun.Step κ)) (S T : List (Word κ)),
    Set.InjOn m (linkSet S) → Chain S sts T →
      Chain (S.map (mapWord m)) (sts.map (Step.map m)) (T.map (mapWord m))
  | [], S, T, _, h => by
    simp only [Chain] at h
    subst h
    simp [Chain]
  | st :: rest, S, T, hinj, h => by
    obtain ⟨hp, hok, hrest⟩ := h
    refine ⟨?_, map_ok m st (by rwa [← linkSet_perm hp]) hok, ?_⟩
    · rw [map_src]
      exact hp.map _
    · rw [map_tgt]
      exact chain_map m rest st.tgt T
        (hinj.mono ((linkSet_tgt_subset st).trans (linkSet_perm hp).symm.subset)) hrest

end map

/-- **The carried sphere integrates to `(1/d)^{links} dᵏ`.** -/
theorem value_map (G : Gauge) {κ ι : Type*} [DecidableEq κ] [Fintype ι] [DecidableEq ι] (hirr : ScalarCommutant G)
    (m : κ → ι) (S : List (Word κ)) (sts : List (SphereRun.Step κ)) (k : ℕ) (hinj : Set.InjOn m (linkSet S))
    (h : Chain S sts (List.replicate k [])) :
    ∫ X, prodTr G (S.map (mapWord m)) X ∂(law G ι) = (1 / (G.repDim : ℂ)) ^ links sts * (G.repDim : ℂ) ^ k := by
  have h2 := chain_map m sts S _ hinj h
  rw [List.map_replicate] at h2
  have e0 : mapWord m ([] : Word κ) = [] := rfl
  rw [e0] at h2
  rw [Chain.value G hirr _ _ k h2, links_map]

/-! ### The orientations the centre kills -/

section centre

variable (G : Gauge) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The net number of times the link `e` is used forward in a word. -/
def net (e : ι) (w : Word ι) : ℤ := (w.map fun p => if p.1 = e then (if p.2 then (1 : ℤ) else -1) else 0).sum

/-- The same over a system. -/
def netS (e : ι) (S : List (Word ι)) : ℤ := (S.map (net e)).sum

variable {G} {z : G.El} {ω : ℂ}

omit [Fintype ι] in
/-- **Multiplying one link by a scalar element multiplies a holonomy by `ω` to its net use.** -/
lemma mat_hol_shift (hz : G.mat z = ω • (1 : G.Mat)) (hω : ‖ω‖ = 1) (e : ι) (X : ι → G.El) :
    ∀ w : Word ι, G.mat (hol G w (update X e (z * X e))) = ω ^ net e w • G.mat (hol G w X)
  | [] => by simp [net, WordHalfStep.hol_nil]
  | p :: w => by
    have hω0 : ω ≠ 0 := by intro h; rw [h, norm_zero] at hω; exact zero_ne_one hω
    have ih := mat_hol_shift hz hω e X w
    have hnet : net e (p :: w) = (if p.1 = e then (if p.2 then (1 : ℤ) else -1) else 0) + net e w := by
      simp [net]
    rw [hol_cons, hol_cons, Gauge.mat_mul, Gauge.mat_mul, ih, hnet]
    by_cases hp : p.1 = e
    · obtain ⟨u, s⟩ := p
      simp only at hp
      subst hp
      cases s
      · have hv : G.mat (val G (update X u (z * X u)) (u, false)) = ω⁻¹ • G.mat (val G X (u, false)) := by
          simp only [val, update_self, Bool.false_eq_true, if_false, Gauge.mat_inv, Gauge.mat_mul, hz,
            Matrix.smul_mul, Matrix.one_mul, star_smul, Complex.star_def]
          rw [Complex.inv_eq_conj hω]
        rw [hv, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        simp only [if_true, Bool.false_eq_true, if_false]
        congr 1
        rw [zpow_add₀ hω0, zpow_neg_one]
      · have hv : G.mat (val G (update X u (z * X u)) (u, true)) = ω • G.mat (val G X (u, true)) := by
          simp only [val, update_self, if_true, Gauge.mat_mul, hz, Matrix.smul_mul, Matrix.one_mul]
        rw [hv, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        simp only [if_true]
        congr 1
        rw [zpow_add₀ hω0, zpow_one]
    · rw [val_update_of_ne G X (z * X e) hp, if_neg hp, zero_add, Matrix.mul_smul]

omit [Fintype ι] in
lemma prodTr_shift (hz : G.mat z = ω • (1 : G.Mat)) (hω : ‖ω‖ = 1) (e : ι) (X : ι → G.El) :
    ∀ S : List (Word ι), prodTr G S (update X e (z * X e)) = ω ^ netS e S * prodTr G S X
  | [] => by simp [prodTr, netS]
  | w :: S => by
    have hω0 : ω ≠ 0 := by intro h; rw [h, norm_zero] at hω; exact zero_ne_one hω
    have ih := prodTr_shift hz hω e X S
    have h1 : trW G w (update X e (z * X e)) = ω ^ net e w * trW G w X := by
      unfold trW
      rw [mat_hol_shift hz hω e X w, Matrix.trace_smul, smul_eq_mul]
    simp only [prodTr, List.map_cons, List.prod_cons] at ih ⊢
    rw [h1, ih]
    simp only [netS, List.map_cons, List.sum_cons]
    rw [zpow_add₀ hω0]
    ring

/-- Multiplying one link by a fixed element does not change the product law. -/
lemma integral_shift (e : ι) {F : (ι → G.El) → ℂ} (hF : Continuous F) :
    ∫ X, F (update X e (z * X e)) ∂(law G ι) = ∫ X, F X ∂(law G ι) := by
  have hc : Continuous fun X : ι → G.El => F (update X e (z * X e)) :=
    hF.comp (continuous_id.update e (continuous_const.mul (continuous_apply e)))
  rw [integral_update G e hc, integral_update G e hF]
  congr 1
  funext X
  simp only [update_idem, update_self]
  exact integral_mul_left_eq_self (fun g => F (update X e g)) z

/-- **An orientation the centre kills**: if `ρ(z) = ω · 1` with `|ω| = 1` and `ω^{n} ≠ 1` for the net use `n` of a link,
the product of traces integrates to zero. -/
theorem integral_prodTr_eq_zero (hz : G.mat z = ω • (1 : G.Mat)) (hω : ‖ω‖ = 1) (e : ι) (S : List (Word ι))
    (hnet : ω ^ netS e S ≠ 1) : ∫ X, prodTr G S X ∂(law G ι) = 0 := by
  have h := integral_shift (G := G) (z := z) e (continuous_prodTr G S)
  simp_rw [prodTr_shift hz hω e] at h
  rw [integral_const_mul] at h
  have h2 : (ω ^ netS e S - 1) * ∫ X, prodTr G S X ∂(law G ι) = 0 := by rw [sub_mul, h, one_mul, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (sub_eq_zero.mp h3) hnet
  · exact h3

end centre

end YangMills.SphereValue
