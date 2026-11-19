import YMGap.LatticeLetter

/-!
# One link integrated out of two traces: the second moment, fusion and splitting (2026-11-18)

## Where this comes from

Tom, 2026-11-18, on the coefficient of order seven through `D` being carried by nineteen Fano surfaces, each a sphere
with the coarse loop (`ClosedSeven.closedSeven_sphere`): "Yes, nonzero"; "Yes, build it".

Every link of such a sphere lies on exactly two of its eight loops, so its Haar integral needs the second moment of
the defining representation: what is left when one link variable, appearing in two traces, is integrated out. The
folder had the first moments only (loops that use each link once: `PlaquetteLetter.kinetic_loop`,
`PlaquetteDecay.kinStep_plaq`, from `LatticeLetter.linkMatrix_eq`). This file proves the second moment from the
hypothesis that only the scalars commute with the defining representation (`LatticeLetter.ScalarCommutant`,
Schur's lemma), in the manner of `linkMatrix_eq`.

## What is here

* `avg F`: the Haar average of a matrix-valued function, entry by entry; `mul_avg`, `avg_mul`, `avg_mul_left` (left
  invariance), `trace_avg`.
* `conjAvg X = ∫ ρ(g) X ρ(g)⁻¹ dg`; **`conjAvg_comm`**: it commutes with the representation.
* **`second_moment`**: `∫ ρ(g) X ρ(g)⁻¹ dg = (tr X / d) · 1`.
* **`integral_entry_mul_entry`**: `∫ ρ(g)_{ab} ρ(g⁻¹)_{ce} dg = [b = c ∧ a = e] / d`.
* **`integral_trace_conj`** (splitting): `∫ tr(A ρ(g) B ρ(g)⁻¹) dg = tr A · tr B / d`.
* **`integral_trace_mul_trace`** (fusion): `∫ tr(A ρ(g)) tr(ρ(g)⁻¹ B) dg = tr(A B) / d`.

## What is not here

* The integral of a link appearing twice with the same orientation (`∫ ρ(g) ⊗ ρ(g)`), which is not fixed by the
  hypothesis; for `SU(N)`, `N ≥ 3`, the centre makes it zero (since, for products of traces:
  `SphereValue.integral_prodTr_eq_zero`).
* The product law over many links, and the reduction of a sphere: the next step (since: `SphereFusion.integral_fuse`,
  `SphereFusion.integral_split`, `SphereRun.Chain.value`, `SphereCerts.sphere_certs`).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.LinkFusion

open MeasureTheory YM YangMills.LatticeLetter
open scoped BigOperators

variable (G : Gauge)

/-- The Haar average of a matrix-valued function, entry by entry. -/
def avg (F : G.El → G.Mat) : G.Mat := Matrix.of fun i j => ∫ g, F g i j ∂G.probHaar

lemma avg_apply (F : G.El → G.Mat) (i j : Fin G.repDim) : avg G F i j = ∫ g, F g i j ∂G.probHaar := rfl

lemma mul_avg (A : G.Mat) {F : G.El → G.Mat} (hF : ∀ i j, Continuous fun g => F g i j) :
    A * avg G F = avg G (fun g => A * F g) := by
  ext i j
  calc (A * avg G F) i j = ∑ k, A i k * ∫ g, F g k j ∂G.probHaar := by simp [Matrix.mul_apply, avg]
    _ = ∑ k, ∫ g, A i k * F g k j ∂G.probHaar := Finset.sum_congr rfl fun k _ => (integral_const_mul _ _).symm
    _ = ∫ g, ∑ k, A i k * F g k j ∂G.probHaar :=
        (integral_finsetSum _ fun k _ => (integrable_of_continuousC G (hF k j)).const_mul _).symm
    _ = avg G (fun g => A * F g) i j := by simp [avg, Matrix.mul_apply]

lemma avg_mul (A : G.Mat) {F : G.El → G.Mat} (hF : ∀ i j, Continuous fun g => F g i j) :
    avg G F * A = avg G (fun g => F g * A) := by
  ext i j
  calc (avg G F * A) i j = ∑ k, (∫ g, F g i k ∂G.probHaar) * A k j := by simp [Matrix.mul_apply, avg]
    _ = ∑ k, ∫ g, F g i k * A k j ∂G.probHaar := Finset.sum_congr rfl fun k _ => (integral_mul_const _ _).symm
    _ = ∫ g, ∑ k, F g i k * A k j ∂G.probHaar :=
        (integral_finsetSum _ fun k _ => (integrable_of_continuousC G (hF i k)).mul_const _).symm
    _ = avg G (fun g => F g * A) i j := by simp [avg, Matrix.mul_apply]

/-- Left invariance of the Haar measure, entry by entry. -/
lemma avg_mul_left (h : G.El) (F : G.El → G.Mat) : avg G (fun g => F (h * g)) = avg G F := by
  ext i j
  exact integral_mul_left_eq_self (fun g => F g i j) h

lemma trace_avg {F : G.El → G.Mat} (hF : ∀ i j, Continuous fun g => F g i j) :
    (avg G F).trace = ∫ g, (F g).trace ∂G.probHaar := by
  simp only [Matrix.trace, Matrix.diag, avg_apply]
  rw [integral_finsetSum _ fun i _ => integrable_of_continuousC G (hF i i)]

/-- `ρ(g)⁻¹ ρ(g) = 1`. -/
lemma star_mat_mul (h : G.El) : star (G.mat h) * G.mat h = 1 := by
  rw [← Gauge.mat_inv, ← Gauge.mat_mul, inv_mul_cancel, Gauge.mat_one]

lemma mat_mul_star (h : G.El) : G.mat h * star (G.mat h) = 1 := by
  rw [← Gauge.mat_inv, ← Gauge.mat_mul, mul_inv_cancel, Gauge.mat_one]

lemma continuous_conj (X : G.Mat) (i j : Fin G.repDim) :
    Continuous fun g => (G.mat g * X * star (G.mat g)) i j := by
  have hc := G.continuous_mat
  have h1 : Continuous fun g => G.mat g * X * star (G.mat g) :=
    (hc.matrix_mul continuous_const).matrix_mul hc.star
  exact h1.matrix_elem i j

/-- The conjugation average `∫ ρ(g) X ρ(g)⁻¹ dg`. -/
def conjAvg (X : G.Mat) : G.Mat := avg G fun g => G.mat g * X * star (G.mat g)

/-- **The conjugation average commutes with the representation.** -/
theorem conjAvg_comm (X : G.Mat) (h : G.El) : G.mat h * conjAvg G X = conjAvg G X * G.mat h := by
  unfold conjAvg
  rw [mul_avg G _ (continuous_conj G X), avg_mul G _ (continuous_conj G X),
    ← avg_mul_left G h (fun g => G.mat g * X * star (G.mat g) * G.mat h)]
  congr 1
  funext g
  rw [Gauge.mat_mul, star_mul]
  simp only [Matrix.mul_assoc, star_mat_mul, Matrix.mul_one]

/-- **The second moment**: `∫ ρ(g) X ρ(g)⁻¹ dg = (tr X / d) · 1`. -/
theorem second_moment (hirr : ScalarCommutant G) (X : G.Mat) :
    conjAvg G X = (X.trace / (G.repDim : ℂ)) • (1 : G.Mat) := by
  obtain ⟨c, hc⟩ := hirr (conjAvg G X) (conjAvg_comm G X)
  have ht : (conjAvg G X).trace = X.trace := by
    unfold conjAvg
    rw [trace_avg G (continuous_conj G X)]
    have e : ∀ g, (G.mat g * X * star (G.mat g)).trace = X.trace := fun g => by
      rw [Matrix.trace_mul_cycle, star_mat_mul, Matrix.one_mul]
    simp [e]
  rw [hc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at ht
  have hd : (G.repDim : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr G.dimPos.ne'
  rw [hc]
  congr 1
  field_simp
  exact ht

/-- The matrix with one entry one, at `(b, c)`. -/
def unitMat (b c : Fin G.repDim) : G.Mat := Matrix.of fun x y => if x = b ∧ y = c then 1 else 0

lemma trace_unitMat (b c : Fin G.repDim) : (unitMat G b c).trace = if b = c then 1 else 0 := by
  simp only [Matrix.trace, Matrix.diag, unitMat, Matrix.of_apply]
  by_cases h : b = c
  · subst h; simp
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun x _ => by
      rw [if_neg]; rintro ⟨rfl, rfl⟩; exact h rfl

lemma conj_unitMat_apply (M N : G.Mat) (a b c e : Fin G.repDim) :
    (M * unitMat G b c * N) a e = M a b * N c e := by
  simp only [Matrix.mul_apply, unitMat, Matrix.of_apply]
  have h1 : ∀ x, (∑ y, M a y * if y = b ∧ x = c then (1 : ℂ) else 0) = if x = c then M a b else 0 := by
    intro x
    by_cases hx : x = c
    · subst hx
      simp
    · simp [hx]
  simp only [h1, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **The entries of the second moment**: `∫ ρ(g)_{ab} ρ(g⁻¹)_{ce} dg = [b = c ∧ a = e] / d`. -/
theorem integral_entry_mul_entry (hirr : ScalarCommutant G) (a b c e : Fin G.repDim) :
    ∫ g, G.mat g a b * star (G.mat g) c e ∂G.probHaar = if b = c ∧ a = e then 1 / (G.repDim : ℂ) else 0 := by
  have h := congrFun (congrFun (congrArg (fun M : G.Mat => fun x y => M x y) (second_moment G hirr (unitMat G b c))) a) e
  simp only [conjAvg, avg_apply, conj_unitMat_apply, trace_unitMat] at h
  rw [h]
  by_cases hbc : b = c <;> by_cases hae : a = e <;> simp [hbc, hae]

/-- **Splitting**: a link appearing twice in one trace, once each way, gives the product of the two traces it
separates: `∫ tr(A ρ(g) B ρ(g)⁻¹) dg = tr A · tr B / d`. -/
theorem integral_trace_conj (hirr : ScalarCommutant G) (A B : G.Mat) :
    ∫ g, (A * (G.mat g * B * star (G.mat g))).trace ∂G.probHaar = A.trace * B.trace / (G.repDim : ℂ) := by
  have hc : ∀ i j, Continuous fun g => (A * (G.mat g * B * star (G.mat g))) i j := by
    intro i j
    have h1 : Continuous fun g => A * (G.mat g * B * star (G.mat g)) :=
      continuous_const.matrix_mul ((G.continuous_mat.matrix_mul continuous_const).matrix_mul G.continuous_mat.star)
    exact h1.matrix_elem i j
  rw [← trace_avg G hc, ← mul_avg G A (continuous_conj G B)]
  change (A * conjAvg G B).trace = _
  rw [second_moment G hirr B, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  ring

/-- **Fusion**: a link appearing in two traces, once each way, joins them: `∫ tr(A ρ(g)) tr(ρ(g)⁻¹ B) dg =
tr(A B) / d`. -/
theorem integral_trace_mul_trace (hirr : ScalarCommutant G) (A B : G.Mat) :
    ∫ g, (A * G.mat g).trace * (star (G.mat g) * B).trace ∂G.probHaar = (A * B).trace / (G.repDim : ℂ) := by
  have expand : ∀ g, (A * G.mat g).trace * (star (G.mat g) * B).trace
      = ∑ a, ∑ c, ∑ b, ∑ e, A a b * B e c * (G.mat g b a * star (G.mat g) c e) := by
    intro g
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => by ring
  have hcont : ∀ a b c e : Fin G.repDim, Continuous fun g => G.mat g b a * star (G.mat g) c e := by
    intro a b c e
    exact ((G.continuous_mat.matrix_elem b a)).mul ((G.continuous_mat.star).matrix_elem c e)
  simp_rw [expand]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun b _ =>
    integrable_finsetSum _ fun e _ => (integrable_of_continuousC G (hcont a b c e)).const_mul _]
  simp_rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun b _ =>
    integrable_finsetSum _ fun e _ => (integrable_of_continuousC G (hcont _ b c e)).const_mul _]
  simp_rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun e _ =>
    (integrable_of_continuousC G (hcont _ b _ e)).const_mul _]
  simp_rw [integral_finsetSum _ fun e _ => (integrable_of_continuousC G (hcont _ _ _ e)).const_mul _]
  simp_rw [integral_const_mul, integral_entry_mul_entry G hirr]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [ite_and, mul_ite, mul_zero]
  rw [Finset.sum_eq_single a (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  rw [Finset.sum_eq_single b (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp
  ring

end YangMills.LinkFusion
