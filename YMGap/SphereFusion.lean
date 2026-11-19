import YMGap.LinkFusion
import YMGap.WordHalfStep

/-!
# One link integrated out of a product of traces, under the product law (2026-11-18)

## Where this comes from

Tom, 2026-11-18: "Yes, build it" (step two of the nonzero coefficient of order seven).

`YMGap/LinkFusion.lean` integrates one Haar link out of two traces (fusion) or out of one trace in which it appears
twice (splitting). This file does it inside the product law over all the links, for a product of traces of the
holonomies of words (`WordHolonomy.hol`): a link that appears exactly twice, once each way, is integrated first
(`SliceTensor.measurePreserving_update`, Fubini), every other trace being constant in it.

## What is here

* **`integral_update`**: `∫ F = ∫ (∫ F(X with the link v set to g) dg) dX` for a continuous complex `F`.
* `trW w X = tr ρ(hol w X)`; `trW_rotate`: a trace is unchanged by rotating its word; `prodTr`.
* **`integral_fuse`**: a link once forward in `A ++ (e, +) :: B` and once backward in `C ++ (e, −) :: D` joins the two
  words into `B ++ A ++ D ++ C`, with a factor `1/d`.
* **`integral_split`**: a link once each way in `A ++ (e, +) :: B ++ (e, −) :: C` splits it into `C ++ A` and `B`, with
  a factor `1/d`.

## What is not here

* The run of these steps over all the links of a sphere, and its value `d^{V − E}`; the nineteen Fano spheres; the
  expansion of the real parts in the action and the loop into orientations (next) (since: `SphereRun.Chain.value`,
  `SphereCerts.sphere_certs`, `SevenNonzero.prod_ret_eq`, `SevenNonzero.sphere_integral`).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.SphereFusion

open MeasureTheory YM Function
open YangMills.LatticeLetter YangMills.SliceTensor YangMills.WordHolonomy YangMills.LinkFusion
open scoped BigOperators

variable (G : Gauge) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **One link integrated first**: `∫ F = ∫ (∫ F(X with the link `v` set to `g`) dg) dX`. -/
lemma integral_update (v : ι) {F : (ι → G.El) → ℂ} (hF : Continuous F) :
    ∫ X, F X ∂(law G ι) = ∫ X, (∫ g, F (update X v g) ∂G.probHaar) ∂(law G ι) := by
  have mp := measurePreserving_update G v
  have hcont : Continuous fun p : (ι → G.El) × G.El => F (update p.1 v p.2) :=
    hF.comp (continuous_update_pair G v)
  calc ∫ X, F X ∂(law G ι)
      = ∫ X, F X ∂(Measure.map (fun p : (ι → G.El) × G.El => update p.1 v p.2) ((law G ι).prod G.probHaar)) := by
        rw [mp.map_eq]
    _ = ∫ p, F (update p.1 v p.2) ∂((law G ι).prod G.probHaar) :=
        integral_map mp.measurable.aemeasurable hF.aestronglyMeasurable
    _ = ∫ X, (∫ g, F (update X v g) ∂G.probHaar) ∂(law G ι) :=
        integral_prod _ (hcont.integrable_of_hasCompactSupport (μ := (law G ι).prod G.probHaar)
          (HasCompactSupport.of_compactSpace _))

/-- The trace of the holonomy of a word. -/
def trW (w : List (ι × Bool)) (X : ι → G.El) : ℂ := (G.mat (hol G w X)).trace

omit [Fintype ι] [DecidableEq ι] in
lemma trW_rotate (A B : List (ι × Bool)) (X : ι → G.El) : trW G (A ++ B) X = trW G (B ++ A) X := by
  unfold trW
  rw [hol_append, hol_append, Gauge.mat_mul, Gauge.mat_mul, Matrix.trace_mul_comm]

omit [Fintype ι] [DecidableEq ι] in
lemma continuous_trW (w : List (ι × Bool)) : Continuous fun X : ι → G.El => trW G w X := by
  unfold trW
  have h := (G.continuous_mat.comp (continuous_hol G w))
  simp only [Matrix.trace, Matrix.diag]
  exact continuous_finsetSum _ fun i _ => h.matrix_elem i i

/-- The product of the traces of a list of words. -/
def prodTr (W : List (List (ι × Bool))) (X : ι → G.El) : ℂ := (W.map fun w => trW G w X).prod

omit [Fintype ι] [DecidableEq ι] in
lemma continuous_prodTr (W : List (List (ι × Bool))) : Continuous fun X : ι → G.El => prodTr G W X := by
  unfold prodTr
  induction W with
  | nil => simpa using continuous_const
  | cons w W ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (continuous_trW G w).mul ih

omit [Fintype ι] in
lemma trW_update_of_ne (w : List (ι × Bool)) {e : ι} (h : ∀ p ∈ w, p.1 ≠ e) (X : ι → G.El) (g : G.El) :
    trW G w (update X e g) = trW G w X := by
  unfold trW
  rw [hol_update_of_ne G w h X g]

omit [Fintype ι] in
lemma prodTr_update_of_ne (W : List (List (ι × Bool))) {e : ι} (h : ∀ w ∈ W, ∀ p ∈ w, p.1 ≠ e)
    (X : ι → G.El) (g : G.El) : prodTr G W (update X e g) = prodTr G W X := by
  unfold prodTr
  congr 1
  exact List.map_congr_left fun w hw => trW_update_of_ne G w (h w hw) X g

omit [Fintype ι] in
lemma val_update_true (X : ι → G.El) (e : ι) (g : G.El) : val G (update X e g) (e, true) = g := by
  simp [val]

omit [Fintype ι] in
lemma val_update_false (X : ι → G.El) (e : ι) (g : G.El) : val G (update X e g) (e, false) = g⁻¹ := by
  simp [val]

/-- **Fusion under the product law**: a link once forward in `A ++ (e, +) :: B` and once backward in
`C ++ (e, −) :: D`, and nowhere else, joins the two words into `B ++ A ++ D ++ C`, with a factor `1/d`. -/
theorem integral_fuse (hirr : ScalarCommutant G) (W : List (List (ι × Bool))) (A B C D : List (ι × Bool)) (e : ι)
    (hW : ∀ w ∈ W, ∀ p ∈ w, p.1 ≠ e) (hA : ∀ p ∈ A, p.1 ≠ e) (hB : ∀ p ∈ B, p.1 ≠ e)
    (hC : ∀ p ∈ C, p.1 ≠ e) (hD : ∀ p ∈ D, p.1 ≠ e) :
    ∫ X, prodTr G W X * trW G (A ++ (e, true) :: B) X * trW G (C ++ (e, false) :: D) X ∂(law G ι)
      = (1 / (G.repDim : ℂ)) * ∫ X, prodTr G W X * trW G (B ++ A ++ D ++ C) X ∂(law G ι) := by
  rw [integral_update G e (F := fun X => prodTr G W X * trW G (A ++ (e, true) :: B) X
      * trW G (C ++ (e, false) :: D) X)
      (((continuous_prodTr G W).mul (continuous_trW G _)).mul (continuous_trW G _)),
    ← integral_const_mul]
  congr 1
  funext X
  have h1 : ∀ g, trW G (A ++ (e, true) :: B) (update X e g)
      = (G.mat (hol G B X) * G.mat (hol G A X) * G.mat g).trace := by
    intro g
    unfold trW
    rw [hol_append, hol_cons, val_update_true, hol_update_of_ne G A hA, hol_update_of_ne G B hB,
      Gauge.mat_mul, Gauge.mat_mul, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  have h2 : ∀ g, trW G (C ++ (e, false) :: D) (update X e g)
      = (star (G.mat g) * (G.mat (hol G D X) * G.mat (hol G C X))).trace := by
    intro g
    unfold trW
    rw [hol_append, hol_cons, val_update_false, hol_update_of_ne G C hC, hol_update_of_ne G D hD]
    simp only [Gauge.mat_mul, Gauge.mat_inv]
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  simp_rw [prodTr_update_of_ne G W hW X, h1, h2]
  simp_rw [mul_assoc (prodTr G W X)]
  rw [integral_const_mul, integral_trace_mul_trace G hirr]
  unfold trW
  rw [hol_append, hol_append, hol_append, Gauge.mat_mul, Gauge.mat_mul, Gauge.mat_mul]
  simp only [Matrix.mul_assoc]
  ring

/-- **Splitting under the product law**: a link once each way in `A ++ (e, +) :: B ++ (e, −) :: C`, and nowhere
else, splits it into `C ++ A` and `B`, with a factor `1/d`. -/
theorem integral_split (hirr : ScalarCommutant G) (W : List (List (ι × Bool))) (A B C : List (ι × Bool)) (e : ι)
    (hW : ∀ w ∈ W, ∀ p ∈ w, p.1 ≠ e) (hA : ∀ p ∈ A, p.1 ≠ e) (hB : ∀ p ∈ B, p.1 ≠ e)
    (hC : ∀ p ∈ C, p.1 ≠ e) :
    ∫ X, prodTr G W X * trW G (A ++ (e, true) :: B ++ (e, false) :: C) X ∂(law G ι)
      = (1 / (G.repDim : ℂ)) * ∫ X, prodTr G W X * trW G (C ++ A) X * trW G B X ∂(law G ι) := by
  rw [integral_update G e (F := fun X => prodTr G W X * trW G (A ++ (e, true) :: B ++ (e, false) :: C) X)
      ((continuous_prodTr G W).mul (continuous_trW G _)), ← integral_const_mul]
  congr 1
  funext X
  have h1 : ∀ g, trW G (A ++ (e, true) :: B ++ (e, false) :: C) (update X e g)
      = ((G.mat (hol G C X) * G.mat (hol G A X)) * (G.mat g * G.mat (hol G B X) * star (G.mat g))).trace := by
    intro g
    unfold trW
    rw [hol_append, hol_cons, hol_append, hol_cons, val_update_true, val_update_false,
      hol_update_of_ne G A hA, hol_update_of_ne G B hB, hol_update_of_ne G C hC]
    simp only [Gauge.mat_mul, Gauge.mat_inv, Matrix.mul_assoc]
    rw [show G.mat (hol G A X) * (G.mat g * (G.mat (hol G B X) * (star (G.mat g) * G.mat (hol G C X))))
        = (G.mat (hol G A X) * (G.mat g * (G.mat (hol G B X) * star (G.mat g)))) * G.mat (hol G C X) by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  simp_rw [prodTr_update_of_ne G W hW X, h1]
  rw [integral_const_mul, integral_trace_conj G hirr]
  unfold trW
  rw [hol_append, Gauge.mat_mul]
  ring

end YangMills.SphereFusion
