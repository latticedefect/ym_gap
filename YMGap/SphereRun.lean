import YMGap.SphereFusion

/-!
# A run of fusions and splittings, and the value of a product of traces (2026-11-18)

## Where this comes from

Tom, 2026-11-18: "Yes, continue" (step three of the nonzero coefficient of order seven).

`YMGap/SphereFusion.lean` integrates one link out of a product of traces of words under the product law: a fusion
joins two words (`integral_fuse`), a splitting cuts one (`integral_split`), each with a factor `1/d`. A sphere of
eight loops on twenty links is reduced by twenty such steps. This file makes the run a certificate: each step is
given with its pieces, and the run is checked, step by step, against the system it acts on.

## What is here

* `Step`: a fusion `(R, A, B, C, D, e)` or a splitting `(R, A, B, C, e)`; `Step.src`, `Step.tgt`: the systems before
  and after; `Step.Ok`: the link `e` appears in the pieces only where the step says. **`Step.sound`**:
  `∫ ∏ tr(src) = (1/d) ∫ ∏ tr(tgt)`.
* `prodTr_perm`: the product of traces does not depend on the order of the words. `prodTr_empty`: `k` empty words
  give `dᵏ`.
* `Chain S sts T`: the steps `sts` take `S` to `T`, each acting on the current system up to order.
  **`Chain.sound`**: `∫ ∏ tr(S) = (1/d)^{|sts|} ∫ ∏ tr(T)`; **`Chain.value`**: when `T` is `k` empty words, it is
  `(1/d)^{|sts|} dᵏ`.

## What is not here

* The chains for the nineteen Fano spheres, and their transfer to a finite region of links (next) (since:
  `SphereCerts.sphere_certs`, `SphereValue.value_map`).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.SphereRun

open MeasureTheory YM Function
open YangMills.LatticeLetter YangMills.SliceTensor YangMills.WordHolonomy YangMills.SphereFusion
open scoped BigOperators

/-- A word: oriented links. -/
abbrev Word (ι : Type*) := List (ι × Bool)

/-- **A step**: a fusion of `A ++ (e, +) :: B` and `C ++ (e, −) :: D`, or a splitting of `A ++ (e, +) :: B ++ (e, −) :: C`,
the other words `R` untouched. -/
inductive Step (ι : Type*) where
  | fuse (R : List (Word ι)) (A B C D : Word ι) (e : ι)
  | split (R : List (Word ι)) (A B C : Word ι) (e : ι)
  | rot (R : List (Word ι)) (A B : Word ι)

namespace Step

variable {ι : Type*}

/-- The system before the step. -/
def src : Step ι → List (Word ι)
  | fuse R A B C D e => R ++ [A ++ (e, true) :: B, C ++ (e, false) :: D]
  | split R A B C e => R ++ [A ++ (e, true) :: B ++ (e, false) :: C]
  | rot R A B => R ++ [A ++ B]

/-- The system after the step. -/
def tgt : Step ι → List (Word ι)
  | fuse R A B C D _ => R ++ [B ++ A ++ D ++ C]
  | split R A B C _ => R ++ [C ++ A, B]
  | rot R A B => R ++ [B ++ A]

/-- Whether the step is a rotation (no link integrated). -/
def isRot : Step ι → Bool
  | rot .. => true
  | _ => false

/-- The link of the step appears in its pieces only where the step says. -/
def Ok [DecidableEq ι] : Step ι → Prop
  | fuse R A B C D e => (∀ w ∈ R, ∀ p ∈ w, p.1 ≠ e) ∧ (∀ p ∈ A, p.1 ≠ e) ∧ (∀ p ∈ B, p.1 ≠ e) ∧
      (∀ p ∈ C, p.1 ≠ e) ∧ (∀ p ∈ D, p.1 ≠ e)
  | split R A B C e => (∀ w ∈ R, ∀ p ∈ w, p.1 ≠ e) ∧ (∀ p ∈ A, p.1 ≠ e) ∧ (∀ p ∈ B, p.1 ≠ e) ∧
      (∀ p ∈ C, p.1 ≠ e)
  | rot .. => True

instance [DecidableEq ι] (st : Step ι) : Decidable st.Ok := by
  cases st <;> unfold Ok <;> infer_instance

end Step

variable (G : Gauge) {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma prodTr_append (V W : List (Word ι)) (X : ι → G.El) :
    prodTr G (V ++ W) X = prodTr G V X * prodTr G W X := by
  unfold prodTr
  rw [List.map_append, List.prod_append]

omit [Fintype ι] [DecidableEq ι] in
/-- The product of traces does not depend on the order of the words. -/
lemma prodTr_perm {V W : List (Word ι)} (h : V.Perm W) (X : ι → G.El) : prodTr G V X = prodTr G W X := by
  unfold prodTr
  exact (h.map _).prod_eq

omit [Fintype ι] [DecidableEq ι] in
/-- `k` empty words give `dᵏ`. -/
lemma prodTr_empty (k : ℕ) (X : ι → G.El) :
    prodTr G (List.replicate k ([] : Word ι)) X = (G.repDim : ℂ) ^ k := by
  unfold prodTr trW
  rw [List.map_replicate, List.prod_replicate]
  simp [WordHalfStep.hol_nil]

/-- **A step integrates its link out**: `∫ ∏ tr(src) = (1/d) ∫ ∏ tr(tgt)`, and a rotation changes nothing. -/
theorem Step.sound (hirr : ScalarCommutant G) (st : Step ι) (hok : st.Ok) :
    ∫ X, prodTr G st.src X ∂(law G ι)
      = (if st.isRot then 1 else 1 / (G.repDim : ℂ)) * ∫ X, prodTr G st.tgt X ∂(law G ι) := by
  cases st with
  | rot R A B =>
    simp only [Step.isRot, if_true, one_mul]
    congr 1
    funext X
    simp only [Step.src, Step.tgt, prodTr_append]
    simp [prodTr, trW_rotate G A B X]
  | fuse R A B C D e =>
    obtain ⟨hR, hA, hB, hC, hD⟩ := hok
    have e1 : ∀ X, prodTr G (Step.src (Step.fuse R A B C D e)) X
        = prodTr G R X * trW G (A ++ (e, true) :: B) X * trW G (C ++ (e, false) :: D) X := by
      intro X
      simp only [Step.src, prodTr_append]
      simp [prodTr, mul_assoc]
    have e2 : ∀ X, prodTr G (Step.tgt (Step.fuse R A B C D e)) X = prodTr G R X * trW G (B ++ A ++ D ++ C) X := by
      intro X
      simp only [Step.tgt, prodTr_append]
      simp [prodTr]
    simp_rw [e1, e2]
    simp only [Step.isRot, Bool.false_eq_true, if_false]
    exact integral_fuse G hirr R A B C D e hR hA hB hC hD
  | split R A B C e =>
    obtain ⟨hR, hA, hB, hC⟩ := hok
    have e1 : ∀ X, prodTr G (Step.src (Step.split R A B C e)) X
        = prodTr G R X * trW G (A ++ (e, true) :: B ++ (e, false) :: C) X := by
      intro X
      simp only [Step.src, prodTr_append]
      simp [prodTr]
    have e2 : ∀ X, prodTr G (Step.tgt (Step.split R A B C e)) X
        = prodTr G R X * trW G (C ++ A) X * trW G B X := by
      intro X
      simp only [Step.tgt, prodTr_append]
      simp [prodTr, mul_assoc]
    simp_rw [e1, e2]
    simp only [Step.isRot, Bool.false_eq_true, if_false]
    exact integral_split G hirr R A B C e hR hA hB hC

/-- **A run**: the steps take `S` to `T`, each acting on the current system up to the order of its words. -/
def Chain {κ : Type*} [DecidableEq κ] : List (Word κ) → List (Step κ) → List (Word κ) → Prop
  | S, [], T => S = T
  | S, st :: rest, T => S.Perm st.src ∧ st.Ok ∧ Chain st.tgt rest T

instance {κ : Type*} [DecidableEq κ] (S : List (Word κ)) (sts : List (Step κ)) (T : List (Word κ)) :
    Decidable (Chain S sts T) := by
  induction sts generalizing S with
  | nil => unfold Chain; infer_instance
  | cons st rest ih => unfold Chain; haveI := ih st.tgt; infer_instance

/-- The number of steps that integrate a link. -/
def links {κ : Type*} (sts : List (Step κ)) : ℕ := (sts.filter fun st => !st.isRot).length

/-- **A run integrates its links out**: `∫ ∏ tr(S) = (1/d)^{links} ∫ ∏ tr(T)`. -/
theorem Chain.sound (hirr : ScalarCommutant G) :
    ∀ (sts : List (Step ι)) (S T : List (Word ι)), Chain S sts T →
      ∫ X, prodTr G S X ∂(law G ι) = (1 / (G.repDim : ℂ)) ^ links sts * ∫ X, prodTr G T X ∂(law G ι)
  | [], S, T, h => by
    simp only [Chain] at h
    subst h
    simp [links]
  | st :: rest, S, T, h => by
    obtain ⟨hp, hok, hrest⟩ := h
    have e : ∫ X, prodTr G S X ∂(law G ι) = ∫ X, prodTr G st.src X ∂(law G ι) := by
      congr 1
      funext X
      exact prodTr_perm G hp X
    rw [e, Step.sound G hirr st hok, Chain.sound hirr rest st.tgt T hrest]
    unfold links
    cases hr : st.isRot
    · simp [hr, pow_succ]
      ring
    · simp [hr]

/-- **The value of a run ending in `k` empty words**: `(1/d)^{links} dᵏ`. -/
theorem Chain.value (hirr : ScalarCommutant G) (sts : List (Step ι)) (S : List (Word ι)) (k : ℕ)
    (h : Chain S sts (List.replicate k [])) :
    ∫ X, prodTr G S X ∂(law G ι) = (1 / (G.repDim : ℂ)) ^ links sts * (G.repDim : ℂ) ^ k := by
  rw [Chain.sound G hirr sts S _ h]
  simp_rw [prodTr_empty]
  simp

end YangMills.SphereRun
