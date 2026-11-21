import YMGap.LinkFusion
import YMGap.ConjCommutant
import YMGap.PlaquetteLevels

/-!
# One link shared by two traces, under the kinetic weight: the adjoint letter and the share that goes to the neighbour (2026-11-21)

## Where this comes from

Tom, 2026-11-21: "as energy enters the plaquete it grows in dimensions but it transfers that energy via coupling and
holomony flips to neighbooors.. in the perfect lattice fine.. deftect it compressions"; asked whether to bring in the
spatial coupling next, the plaquette's neighbours, counted in levels: "Yes, neighbours".

## What was already here (the check first)

`SpatialFirstOrder`: to first order in the spatial coupling only the plaquettes that share a link with a word act on
it (`kinCov_potential`, `hasDerivAt_tilt_slice`), and its header says what is missing: "The covariances of the
touching plaquettes are not computed; only their number and size are bounded." `SpatialCluster`: at all orders, the
cluster of a word. `LinkFusion`: a link in two traces, integrated against the Haar measure (`second_moment`,
`integral_trace_conj`, `integral_trace_mul_trace`): the kinetic weight is not in it. `RepLetter`: the letter of every
irreducible representation, one representation on each link; the defining representation is the only one built.
`PlaquetteLetter.kinetic_monomial`: the kinetic step of a product of one-link functions is the product of their
one-link steps. `PlaquetteLevels`: a plaquette alone, in levels of `E₈`.

Two plaquettes that share a link put two matrix entries on that link. That one-link step, with the kinetic weight, was
not in the record. It is the second moment of `LinkFusion` with the weight in.

## What is here

* `wConj β X = ∫ w_β(g) ρ(g) X ρ(g)⁻¹ dg`, the conjugation average with the one-link weight; `wConjL`: it is linear;
  **`wConj_conj`**: it commutes with conjugation by the group (the weight is a class function); `wConj_one`: it sends
  `1` to `linkZ · 1`.
* `AdjointCommutant G`: only the maps `X ↦ c X + b (tr X) 1` commute with conjugation by the group (Schur's lemma
  for the conjugation action: the scalars and the traceless matrices). A condition on the group, as
  `LatticeLetter.ScalarCommutant` is. **`adjointCommutant_of_projectively_full`**, `adjointCommutant_of_full`,
  **`adjointCommutant_unitaryGauge`**, **`adjointCommutant_suGauge`**: it holds for `U(d)` and `SU(d)`
  (`ConjCommutant.conj_commutant`, proved the same day for the full unitary group; conjugation does not see a
  scalar).
* `IsAdjNum β c`: `wConj β X = c X + ((linkZ − c)/d) (tr X) 1` for every `X`. **`exists_adjNum`**: under
  `AdjointCommutant` such a `c` exists: the traceless matrices are multiplied by one number, **the adjoint numerator**,
  and the trace part by `linkZ`.
* **`wtrace_conj`** (splitting with the weight): `∫ w tr(A ρ B ρ⁻¹) = c tr(AB) + ((linkZ − c)/d) tr A tr B`.
  **`wtrace_mul_trace`** (fusion with the weight):
  `∫ w tr(A ρ) tr(ρ⁻¹ B) = c tr A tr B + ((linkZ − c)/d) tr(AB)`. At `β = 0` these are `LinkFusion`'s (`c = 0`).
* **`kinetic_trace_pair`**: the one-link kinetic step, from the old value `h` of the link:
  `∫ w(h g⁻¹) tr(A ρ(g)) tr(ρ(g)⁻¹ B) dg = c · tr(A ρ(h)) tr(ρ(h)⁻¹ B) + ((linkZ − c)/d) · tr(AB)`.
  Two traces that pass through one link in opposite directions: the pair survives with the adjoint numerator, and
  the rest, `(linkZ − c)/d`, goes to the trace of the two joined, with the link gone.
* `adjLetter β = (∫ w |χ|² − linkZ)/((d² − 1) linkZ)`, a real number. **`isAdjNum_eq`**: for `d ≥ 2` the adjoint
  numerator is `adjLetter · linkZ` (the fusion formula at `A = B = 1`): it is real and it is determined.
* **`kinetic_trace_pair_letter`**: the step relative to the vacuum,
  `linkZ · (adjLetter · tr(Aρ(h)) tr(ρ(h)⁻¹B) + ((1 − adjLetter)/d) · tr(AB))`.
* **In levels.** `eq_rungFactor_levels`: a positive letter `ℓ` is `φ^{−κ}`, `κ = levelsPerStep ℓ`.
  **`kinetic_trace_pair_levels`**: when the adjoint letter is positive, with `κ_adj = levelsPerStep (adjLetter β)`,
  the pair keeps `φ^{−κ_adj}` and the joined trace receives `(1 − φ^{−κ_adj})/d`.
* **`kinetic_trace_pair_su`**, `kinetic_trace_pair_unitary`: for `SU(d)` and `U(d)`, `d ≥ 2`, the one-link step of
  the pair relative to the vacuum, with no hypothesis.

## What it gives

Where two plaquettes share a link, the link does not carry two letters of the defining representation. It carries
one letter of the conjugation action, of dimension `d² − 1`: the energy on the shared link has grown in dimension. The
part of the pair that this letter does not keep, `(1 − adjLetter)/d` of the vacuum, is handed to the loop made of the
two plaquettes with the shared link removed: the neighbour. Both numbers are exact, and the levels the shared link
reads, `κ_adj`, are set by the coupling as the plaquette's own are (`PlaquetteLevels.relPlaq_rate`).

## What is not here

* **`AdjointCommutant` for other groups.** It is proved for `U(d)` and `SU(d)`. For a gauge group that is not the
  whole unitary group up to scalars (`SO(3)`, `G₂`, a product) it is a hypothesis.
* **The two plaquettes on their slice.** This is one link, the other links of the two loops held in the matrices
  `A`, `B`. The step of all seven links of two plaquettes of their slice (six letters of the defining
  representation, and this formula on the shared link, by `PlaquetteLetter.kinetic_monomial`) is not assembled, nor
  is the covariance of `SpatialFirstOrder` written with it.
* **The same direction.** Two traces that pass through the link in the same direction need `∫ w ρ ⊗ ρ` (the symmetric
  and antisymmetric squares), which `AdjointCommutant` does not fix. A plaquette against the real part of a neighbour
  has one term of each kind; this file has the opposite-direction one.
* **The sign and size of the adjoint letter.** `0 < adjLetter` is a hypothesis of the statement in levels; that it
  holds for `β > 0`, and how `κ_adj` compares with twice the plaquette's `κ`, is not proved.
* The vacuum of the coupled theory, the gap, and anything on `CubeSkeleton.a1gRung_connected`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.LinkAdjoint

open MeasureTheory YM YangMills.LatticeLetter YangMills.LinkFusion
open YangMills.GoldenCubeGap YangMills.BraidTime YangMills.PlaquetteLevels
open scoped BigOperators goldenRatio

variable (G : Gauge)

/-! ## Averages of matrix-valued functions -/

/-- Right invariance of the Haar measure, entry by entry. -/
lemma avg_mul_right (h : G.El) (F : G.El → G.Mat) : avg G (fun g => F (g * h)) = avg G F := by
  ext i j
  exact integral_mul_right_eq_self (fun g => F g i j) h

lemma avg_add {F K : G.El → G.Mat} (hF : ∀ i j, Continuous fun g => F g i j)
    (hK : ∀ i j, Continuous fun g => K g i j) : avg G (fun g => F g + K g) = avg G F + avg G K := by
  ext i j
  simp only [avg_apply, Matrix.add_apply]
  exact integral_add (integrable_of_continuousC G (hF i j)) (integrable_of_continuousC G (hK i j))

lemma avg_smul (c : ℂ) (F : G.El → G.Mat) : avg G (fun g => c • F g) = c • avg G F := by
  ext i j
  simp only [avg_apply, Matrix.smul_apply, smul_eq_mul]
  exact integral_const_mul c _

/-! ## The conjugation average with the one-link weight -/

/-- **The conjugation average with the one-link weight**: `∫ w_β(g) ρ(g) X ρ(g)⁻¹ dg`. -/
def wConj (β : ℝ) (X : G.Mat) : G.Mat :=
  avg G fun g => (linkWeight G β g : ℂ) • (G.mat g * X * star (G.mat g))

lemma continuous_wconj (β : ℝ) (X : G.Mat) :
    Continuous fun g => (linkWeight G β g : ℂ) • (G.mat g * X * star (G.mat g)) :=
  (Complex.continuous_ofReal.comp (continuous_linkWeight G β)).smul
    ((G.continuous_mat.matrix_mul continuous_const).matrix_mul G.continuous_mat.star)

lemma continuous_wconj_entry (β : ℝ) (X : G.Mat) (i j : Fin G.repDim) :
    Continuous fun g => ((linkWeight G β g : ℂ) • (G.mat g * X * star (G.mat g))) i j :=
  (continuous_wconj G β X).matrix_elem i j

/-- The conjugation average with the weight, as a linear map. -/
def wConjL (β : ℝ) : G.Mat →ₗ[ℂ] G.Mat where
  toFun := wConj G β
  map_add' X Y := by
    unfold wConj
    rw [← avg_add G (continuous_wconj_entry G β X) (continuous_wconj_entry G β Y)]
    congr 1
    funext g
    rw [Matrix.mul_add, Matrix.add_mul, smul_add]
  map_smul' c X := by
    unfold wConj
    simp only [RingHom.id_apply]
    rw [← avg_smul]
    congr 1
    funext g
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]

/-- **The weighted conjugation average commutes with conjugation by the group**: the weight is a class function. -/
theorem wConj_conj (β : ℝ) (X : G.Mat) (h : G.El) :
    wConj G β (G.mat h * X * star (G.mat h)) = G.mat h * wConj G β X * star (G.mat h) := by
  have hF : ∀ i j, Continuous fun g =>
      (G.mat h * ((linkWeight G β g : ℂ) • (G.mat g * X * star (G.mat g)))) i j :=
    fun i j => (continuous_const.matrix_mul (continuous_wconj G β X)).matrix_elem i j
  unfold wConj
  rw [mul_avg G _ (continuous_wconj_entry G β X), avg_mul G _ hF,
    ← avg_mul_left G h⁻¹ (fun g =>
      G.mat h * ((linkWeight G β g : ℂ) • (G.mat g * X * star (G.mat g))) * star (G.mat h)),
    ← avg_mul_right G h (fun g =>
      G.mat h * ((linkWeight G β (h⁻¹ * g) : ℂ) • (G.mat (h⁻¹ * g) * X * star (G.mat (h⁻¹ * g))))
        * star (G.mat h))]
  congr 1
  funext g
  rw [linkWeight_conj', Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  have e : G.mat h * G.mat (h⁻¹ * (g * h)) = G.mat g * G.mat h := by
    rw [← Gauge.mat_mul, ← Gauge.mat_mul, mul_inv_cancel_left]
  have e' : star (G.mat (h⁻¹ * (g * h))) * star (G.mat h) = star (G.mat h) * star (G.mat g) := by
    rw [← star_mul, e, star_mul]
  calc G.mat g * (G.mat h * X * star (G.mat h)) * star (G.mat g)
      = (G.mat g * G.mat h) * X * (star (G.mat h) * star (G.mat g)) := by simp only [Matrix.mul_assoc]
    _ = (G.mat h * G.mat (h⁻¹ * (g * h))) * X * (star (G.mat (h⁻¹ * (g * h))) * star (G.mat h)) := by
        rw [← e, ← e']
    _ = G.mat h * (G.mat (h⁻¹ * (g * h)) * X * star (G.mat (h⁻¹ * (g * h)))) * star (G.mat h) := by
        simp only [Matrix.mul_assoc]

/-- The weighted conjugation average of the identity is the vacuum weight. -/
theorem wConj_one (β : ℝ) : wConj G β 1 = (linkZ G β : ℂ) • (1 : G.Mat) := by
  ext i j
  simp only [wConj, avg_apply, Matrix.mul_one, mat_mul_star G, Matrix.smul_apply, smul_eq_mul]
  rw [integral_mul_const]
  congr 1
  exact integral_ofReal

/-- Entries of `A · (weighted conjugation average) · B` as integrals. -/
lemma mul_wConj_mul_apply (β : ℝ) (A B X : G.Mat) (i j : Fin G.repDim) :
    (A * wConj G β X * B) i j =
      ∫ g, (linkWeight G β g : ℂ) * (A * (G.mat g * X * star (G.mat g)) * B) i j ∂G.probHaar := by
  have hF : ∀ i j, Continuous fun g =>
      (A * ((linkWeight G β g : ℂ) • (G.mat g * X * star (G.mat g)))) i j :=
    fun i j => (continuous_const.matrix_mul (continuous_wconj G β X)).matrix_elem i j
  unfold wConj
  rw [mul_avg G A (continuous_wconj_entry G β X), avg_mul G B hF, avg_apply]
  congr 1
  funext g
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]

/-! ## The adjoint numerator -/

/-- **Only `X ↦ c X + b (tr X) 1` commutes with conjugation by the gauge group**: Schur's lemma for the conjugation
action, whose two parts are the scalars and the traceless matrices. -/
def AdjointCommutant : Prop :=
  ∀ T : G.Mat →ₗ[ℂ] G.Mat,
    (∀ (h : G.El) (X : G.Mat), T (G.mat h * X * star (G.mat h)) = G.mat h * T X * star (G.mat h)) →
    ∃ c b : ℂ, ∀ X : G.Mat, T X = c • X + (b * X.trace) • (1 : G.Mat)

/-- **`c` is the adjoint numerator at `β`**: the weighted conjugation average multiplies the traceless matrices by
`c` and the trace part by `linkZ`. -/
def IsAdjNum (β : ℝ) (c : ℂ) : Prop :=
  ∀ X : G.Mat, wConj G β X =
    c • X + ((((linkZ G β : ℂ) - c) / (G.repDim : ℂ)) * X.trace) • (1 : G.Mat)

/-- **Under Schur's lemma for the conjugation action, the adjoint numerator exists.** -/
theorem exists_adjNum (hadj : AdjointCommutant G) (β : ℝ) : ∃ c : ℂ, IsAdjNum G β c := by
  obtain ⟨c, b, hcb⟩ := hadj (wConjL G β) (fun h X => wConj_conj G β X h)
  have hd : (G.repDim : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr G.dimPos.ne'
  have h1 : wConj G β 1 = c • (1 : G.Mat) + (b * (G.repDim : ℂ)) • (1 : G.Mat) := by
    have h := hcb 1
    simp only [Matrix.trace_one, Fintype.card_fin] at h
    exact h
  rw [wConj_one] at h1
  have e := congrFun (congrFun h1 (⟨0, G.dimPos⟩ : Fin G.repDim)) ⟨0, G.dimPos⟩
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at e
  have hb : b = ((linkZ G β : ℂ) - c) / (G.repDim : ℂ) := eq_div_of_mul_eq hd (by rw [e]; ring)
  refine ⟨c, fun X => ?_⟩
  have hX : wConj G β X = c • X + (b * X.trace) • (1 : G.Mat) := hcb X
  rw [hX, hb]

/-! ## Splitting and fusion with the weight -/

variable {G}

/-- **Splitting with the weight**: `∫ w tr(A ρ B ρ⁻¹) = c tr(AB) + ((linkZ − c)/d) tr A tr B`. -/
theorem wtrace_conj {β : ℝ} {c : ℂ} (hc : IsAdjNum G β c) (A B : G.Mat) :
    ∫ g, (linkWeight G β g : ℂ) * (A * (G.mat g * B * star (G.mat g))).trace ∂G.probHaar
      = c * (A * B).trace + ((linkZ G β : ℂ) - c) / (G.repDim : ℂ) * (A.trace * B.trace) := by
  have hcont : ∀ i j, Continuous fun g =>
      (A * ((linkWeight G β g : ℂ) • (G.mat g * B * star (G.mat g)))) i j :=
    fun i j => (continuous_const.matrix_mul (continuous_wconj G β B)).matrix_elem i j
  have key : (A * wConj G β B).trace =
      ∫ g, (linkWeight G β g : ℂ) * (A * (G.mat g * B * star (G.mat g))).trace ∂G.probHaar := by
    unfold wConj
    rw [mul_avg G A (continuous_wconj_entry G β B), trace_avg G hcont]
    congr 1
    funext g
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [← key, hc B]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  ring

/-- A product of two traces as a sum over matrix units of entries of a conjugate. -/
lemma trace_mul_trace_eq (A B M N : G.Mat) :
    (A * M).trace * (N * B).trace = ∑ a, ∑ c, (A * (M * unitMat G a c * N) * B) a c := by
  have hE : ∀ a c : Fin G.repDim,
      (A * (M * unitMat G a c * N) * B) a c = ∑ e, ∑ b, A a b * (M b a * N c e) * B e c := by
    intro a c
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [conj_unitMat_apply]
  simp_rw [hE]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ => by ring

/-- **Fusion with the weight**: `∫ w tr(A ρ) tr(ρ⁻¹ B) = c tr A tr B + ((linkZ − c)/d) tr(AB)`. Two traces that pass
through the link in opposite directions: the pair survives with the adjoint numerator, the rest is joined. -/
theorem wtrace_mul_trace {β : ℝ} {c : ℂ} (hc : IsAdjNum G β c) (A B : G.Mat) :
    ∫ g, (linkWeight G β g : ℂ) * ((A * G.mat g).trace * (star (G.mat g) * B).trace) ∂G.probHaar
      = c * (A.trace * B.trace) + ((linkZ G β : ℂ) - c) / (G.repDim : ℂ) * (A * B).trace := by
  have hcont : ∀ x y : Fin G.repDim, Continuous fun g =>
      (linkWeight G β g : ℂ) * (A * (G.mat g * unitMat G x y * star (G.mat g)) * B) x y := fun x y =>
    (Complex.continuous_ofReal.comp (continuous_linkWeight G β)).mul
      (((continuous_const.matrix_mul
        ((G.continuous_mat.matrix_mul continuous_const).matrix_mul G.continuous_mat.star)).matrix_mul
          continuous_const).matrix_elem x y)
  have e : ∀ x y : Fin G.repDim,
      (A * (c • unitMat G x y
          + ((((linkZ G β : ℂ) - c) / (G.repDim : ℂ)) * (unitMat G x y).trace) • (1 : G.Mat)) * B) x y
        = c * (A x x * B y y)
          + ((linkZ G β : ℂ) - c) / (G.repDim : ℂ) * (if x = y then (A * B) x y else 0) := by
    intro x y
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.add_apply, Matrix.smul_apply, conj_unitMat_apply, trace_unitMat, smul_eq_mul]
    split_ifs <;> ring
  have hint : ∀ x y : Fin G.repDim,
      ∫ g, (linkWeight G β g : ℂ) * (A * (G.mat g * unitMat G x y * star (G.mat g)) * B) x y ∂G.probHaar
        = c * (A x x * B y y)
          + ((linkZ G β : ℂ) - c) / (G.repDim : ℂ) * (if x = y then (A * B) x y else 0) := by
    intro x y
    rw [← mul_wConj_mul_apply, hc (unitMat G x y)]
    exact e x y
  simp_rw [trace_mul_trace_eq, Finset.mul_sum]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => integrable_of_continuousC G (hcont x y)]
  simp_rw [integral_finsetSum _ fun y _ => integrable_of_continuousC G (hcont _ y)]
  simp_rw [hint, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.trace, Matrix.diag]
  rw [Finset.sum_mul]

/-! ## The one-link kinetic step of two traces -/

/-- **The one-link kinetic step of two traces through the link, in opposite directions**, from the old value `h`:
the pair survives with the adjoint numerator, and `(linkZ − c)/d` goes to the trace of the two joined. -/
theorem kinetic_trace_pair {β : ℝ} {c : ℂ} (hc : IsAdjNum G β c) (h : G.El) (A B : G.Mat) :
    ∫ g, (linkWeight G β (h * g⁻¹) : ℂ) * ((A * G.mat g).trace * (star (G.mat g) * B).trace) ∂G.probHaar
      = c * ((A * G.mat h).trace * (star (G.mat h) * B).trace)
        + ((linkZ G β : ℂ) - c) / (G.repDim : ℂ) * (A * B).trace := by
  rw [← integral_mul_right_eq_self (μ := G.probHaar)
    (fun g => (linkWeight G β (h * g⁻¹) : ℂ) * ((A * G.mat g).trace * (star (G.mat g) * B).trace)) h]
  have e : ∀ g : G.El,
      (linkWeight G β (h * (g * h)⁻¹) : ℂ)
          * ((A * G.mat (g * h)).trace * (star (G.mat (g * h)) * B).trace)
        = (linkWeight G β g : ℂ)
          * ((G.mat h * A * G.mat g).trace * (star (G.mat g) * (B * star (G.mat h))).trace) := by
    intro g
    have hw : linkWeight G β (h * (g * h)⁻¹) = linkWeight G β g := by
      rw [mul_inv_rev, mul_inv_cancel_left, linkWeight_inv]
    have t1 : (A * (G.mat g * G.mat h)).trace = (G.mat h * A * G.mat g).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    have t2 : (star (G.mat h) * star (G.mat g) * B).trace
        = (star (G.mat g) * (B * star (G.mat h))).trace := by
      rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
    rw [hw, Gauge.mat_mul, star_mul, t1, t2]
  simp_rw [e]
  rw [wtrace_mul_trace hc]
  have t3 : (G.mat h * A).trace = (A * G.mat h).trace := Matrix.trace_mul_comm _ _
  have t4 : (B * star (G.mat h)).trace = (star (G.mat h) * B).trace := Matrix.trace_mul_comm _ _
  have t5 : (G.mat h * A * (B * star (G.mat h))).trace = (A * B).trace := by
    rw [show G.mat h * A * (B * star (G.mat h)) = G.mat h * (A * B) * star (G.mat h) by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_cycle, star_mat_mul, Matrix.one_mul]
  rw [t3, t4, t5]

/-! ## The adjoint letter -/

variable (G)

/-- **The adjoint letter**: `(∫ w |χ|² − linkZ)/((d² − 1) linkZ)`, the weighted character of the conjugation action
on the traceless matrices, relative to the vacuum. -/
def adjLetter (β : ℝ) : ℝ :=
  ((∫ g, linkWeight G β g * Complex.normSq (G.mat g).trace ∂G.probHaar) - linkZ G β)
    / (((G.repDim : ℝ) ^ 2 - 1) * linkZ G β)

variable {G}

/-- **For `d ≥ 2` the adjoint numerator is `adjLetter · linkZ`**: it is real and it is determined. -/
theorem isAdjNum_eq (hd : 1 < G.repDim) {β : ℝ} (hβ : 0 ≤ β) {c : ℂ} (hc : IsAdjNum G β c) :
    c = ((adjLetter G β * linkZ G β : ℝ) : ℂ) := by
  have hZ := linkZ_pos G hβ
  have hd' : (1 : ℝ) < (G.repDim : ℝ) := by exact_mod_cast hd
  have hd2 : (0 : ℝ) < (G.repDim : ℝ) ^ 2 - 1 := by nlinarith
  have hdc : (G.repDim : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr G.dimPos.ne'
  have hχ : ∀ g : G.El, (linkWeight G β g : ℂ) * (((1 : G.Mat) * G.mat g).trace
      * (star (G.mat g) * (1 : G.Mat)).trace)
        = ((linkWeight G β g * Complex.normSq (G.mat g).trace : ℝ) : ℂ) := by
    intro g
    rw [Matrix.one_mul, Matrix.mul_one, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose,
      Complex.ofReal_mul, ← Complex.mul_conj]
    rfl
  have h := wtrace_mul_trace hc (1 : G.Mat) (1 : G.Mat)
  simp_rw [hχ] at h
  have hI2 : ∫ g, ((linkWeight G β g * Complex.normSq (G.mat g).trace : ℝ) : ℂ) ∂G.probHaar
      = ((∫ g, linkWeight G β g * Complex.normSq (G.mat g).trace ∂G.probHaar : ℝ) : ℂ) := integral_ofReal
  rw [hI2, Matrix.trace_one, Fintype.card_fin, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin] at h
  have hc' : c * (((G.repDim : ℝ) ^ 2 - 1 : ℝ) : ℂ)
      = (((∫ g, linkWeight G β g * Complex.normSq (G.mat g).trace ∂G.probHaar) - linkZ G β : ℝ) : ℂ) := by
    have h2 : ((linkZ G β : ℂ) - c) / (G.repDim : ℂ) * (G.repDim : ℂ) = (linkZ G β : ℂ) - c :=
      div_mul_cancel₀ _ hdc
    rw [Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one,
      Complex.ofReal_natCast]
    linear_combination (-1 : ℂ) * h - h2
  have hne : (((G.repDim : ℝ) ^ 2 - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd2.ne'
  have hval : adjLetter G β * linkZ G β
      = ((∫ g, linkWeight G β g * Complex.normSq (G.mat g).trace ∂G.probHaar) - linkZ G β)
        / ((G.repDim : ℝ) ^ 2 - 1) := by
    unfold adjLetter
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hZ.ne']
  rw [hval, Complex.ofReal_div, eq_div_iff hne]
  exact hc'

/-- **The one-link step of the pair, relative to the vacuum**: the pair keeps the adjoint letter, and
`(1 − adjLetter)/d` goes to the trace of the two joined. -/
theorem kinetic_trace_pair_letter (hd : 1 < G.repDim) {β : ℝ} (hβ : 0 ≤ β) {c : ℂ} (hc : IsAdjNum G β c)
    (h : G.El) (A B : G.Mat) :
    ∫ g, (linkWeight G β (h * g⁻¹) : ℂ) * ((A * G.mat g).trace * (star (G.mat g) * B).trace) ∂G.probHaar
      = (linkZ G β : ℂ) * ((adjLetter G β : ℂ) * ((A * G.mat h).trace * (star (G.mat h) * B).trace)
        + (1 - (adjLetter G β : ℂ)) / (G.repDim : ℂ) * (A * B).trace) := by
  rw [kinetic_trace_pair hc, isAdjNum_eq hd hβ hc]
  push_cast
  ring

/-! ## In levels -/

/-- A positive letter is `φ^{−κ}`, `κ` its levels per step. -/
theorem eq_rungFactor_levels {ℓ : ℝ} (hℓ : 0 < ℓ) : ℓ = rungFactor (levelsPerStep ℓ) := by
  unfold rungFactor levelsPerStep
  rw [div_mul_cancel₀ _ log_φ_pos.ne', Real.log_inv, neg_neg, Real.exp_log hℓ]

/-- **The pair in levels.** When the adjoint letter is positive, with `κ_adj` its levels per step: the pair keeps
`φ^{−κ_adj}`, and the trace of the two joined receives `(1 − φ^{−κ_adj})/d`, relative to the vacuum. -/
theorem kinetic_trace_pair_levels (hd : 1 < G.repDim) {β : ℝ} (hβ : 0 ≤ β) {c : ℂ} (hc : IsAdjNum G β c)
    (hpos : 0 < adjLetter G β) (h : G.El) (A B : G.Mat) :
    ∫ g, (linkWeight G β (h * g⁻¹) : ℂ) * ((A * G.mat g).trace * (star (G.mat g) * B).trace) ∂G.probHaar
      = (linkZ G β : ℂ) * (((rungFactor (levelsPerStep (adjLetter G β)) : ℝ) : ℂ)
          * ((A * G.mat h).trace * (star (G.mat h) * B).trace)
        + (1 - ((rungFactor (levelsPerStep (adjLetter G β)) : ℝ) : ℂ)) / (G.repDim : ℂ) * (A * B).trace) := by
  rw [kinetic_trace_pair_letter hd hβ hc, ← eq_rungFactor_levels hpos]

/-! ## The groups: `U(d)` and `SU(d)`, with no hypothesis -/

open YangMills.UnitaryCommutant YangMills.SpecialUnitary

variable (G)

/-- **Schur's lemma for the conjugation action when the gauge group contains every unitary matrix up to a
scalar** (`ConjCommutant.conj_commutant`; conjugation does not see the scalar). -/
theorem adjointCommutant_of_projectively_full
    (hG : ∀ U ∈ Matrix.unitaryGroup (Fin G.repDim) ℂ, ∃ c : ℂ, c ≠ 0 ∧ ∃ g : G.El, G.mat g = c • U) :
    AdjointCommutant G := by
  intro T hT
  refine ConjCommutant.conj_commutant (T := T) fun U hU X => ?_
  obtain ⟨c, _, g, hg⟩ := hG U hU
  have hUU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hcc : c * star c = 1 := by
    have h1 := mat_mul_star G g
    rw [hg, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hUU] at h1
    have h2 := congrFun (congrFun h1 (⟨0, G.dimPos⟩ : Fin G.repDim)) ⟨0, G.dimPos⟩
    simpa [Matrix.smul_apply] using h2
  have e : ∀ Y : G.Mat, G.mat g * Y * star (G.mat g) = U * Y * star U := by
    intro Y
    rw [hg, star_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm (star c) c,
      hcc, one_smul]
  have h3 := hT g X
  rw [e X, e (T X)] at h3
  exact h3

/-- Schur's lemma for the conjugation action of the full unitary group. -/
theorem adjointCommutant_of_full (hG : G.imageGroup = ⊤) : AdjointCommutant G :=
  adjointCommutant_of_projectively_full G fun U hU =>
    ⟨1, one_ne_zero, ⟨⟨U, hU⟩, by rw [hG]; exact Subgroup.mem_top _⟩, (one_smul ℂ U).symm⟩

/-- **Only `X ↦ c X + b (tr X) 1` commutes with conjugation by `U(d)`.** -/
theorem adjointCommutant_unitaryGauge (n : ℕ) : AdjointCommutant (unitaryGauge n) :=
  adjointCommutant_of_full _ rfl

/-- **Only `X ↦ c X + b (tr X) 1` commutes with conjugation by `SU(d)`.** -/
theorem adjointCommutant_suGauge (n : ℕ) : AdjointCommutant (suGauge n) :=
  adjointCommutant_of_projectively_full _ (su_projectively_full n)

/-- **For `SU(d)`, `d ≥ 2`: the one-link kinetic step of two traces through the link, relative to the vacuum**,
with no hypothesis: the pair keeps the adjoint letter and `(1 − adjLetter)/d` goes to the trace of the two joined. -/
theorem kinetic_trace_pair_su (n : ℕ) (hn : 1 ≤ n) {β : ℝ} (hβ : 0 ≤ β) (h : (suGauge n).El)
    (A B : (suGauge n).Mat) :
    ∫ g, (linkWeight (suGauge n) β (h * g⁻¹) : ℂ)
        * ((A * (suGauge n).mat g).trace * (star ((suGauge n).mat g) * B).trace) ∂(suGauge n).probHaar
      = (linkZ (suGauge n) β : ℂ) * ((adjLetter (suGauge n) β : ℂ)
          * ((A * (suGauge n).mat h).trace * (star ((suGauge n).mat h) * B).trace)
        + (1 - (adjLetter (suGauge n) β : ℂ)) / ((suGauge n).repDim : ℂ) * (A * B).trace) := by
  obtain ⟨c, hc⟩ := exists_adjNum (suGauge n) (adjointCommutant_suGauge n) β
  have hd : 1 < (suGauge n).repDim := by
    change 1 < n + 1
    omega
  exact kinetic_trace_pair_letter hd hβ hc h A B

/-- The same for `U(d)`, `d ≥ 2`. -/
theorem kinetic_trace_pair_unitary (n : ℕ) (hn : 1 ≤ n) {β : ℝ} (hβ : 0 ≤ β) (h : (unitaryGauge n).El)
    (A B : (unitaryGauge n).Mat) :
    ∫ g, (linkWeight (unitaryGauge n) β (h * g⁻¹) : ℂ)
        * ((A * (unitaryGauge n).mat g).trace * (star ((unitaryGauge n).mat g) * B).trace)
          ∂(unitaryGauge n).probHaar
      = (linkZ (unitaryGauge n) β : ℂ) * ((adjLetter (unitaryGauge n) β : ℂ)
          * ((A * (unitaryGauge n).mat h).trace * (star ((unitaryGauge n).mat h) * B).trace)
        + (1 - (adjLetter (unitaryGauge n) β : ℂ)) / ((unitaryGauge n).repDim : ℂ) * (A * B).trace) := by
  obtain ⟨c, hc⟩ := exists_adjNum (unitaryGauge n) (adjointCommutant_unitaryGauge n) β
  have hd : 1 < (unitaryGauge n).repDim := by
    change 1 < n + 1
    omega
  exact kinetic_trace_pair_letter hd hβ hc h A B

end YangMills.LinkAdjoint
