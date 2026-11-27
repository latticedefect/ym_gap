import YMGap.GaussStiffness

/-!
# The one-loop stiffness of a Gaussian cell: the coupling times the classical part, less a fixed amount (2026-11-26)

Tom, 2026-11-26: "Yes, the one-loop drop".

## Where this comes from

`GaussStiffness` computed the stiffness of a Gaussian cell whose current is linear and whose contact is constant:
`β (κ − ⟪j, C₀ j⟫)`. That stiffness does not run. In a non-abelian theory the twist does not commute with the field: the
current picks up a part quadratic in the field and the contact a part quadratic in the field. Here they are general:

  current `⟪j, x⟫ + ⟪x, B x⟫`, contact `κ + ⟪x, Q x⟫`, `B`, `Q` symmetric,

under the Gaussian of precision `T` (covariance `C`, `T C = 1`), with the stiffness in the shape of
`StiffnessIteration.cellStiff`: `β` times the mean of the contact less `β²` times the variance of the current.
Wick's theorem on up to four legs (`GbsWick.gaussMoment_eq_sum`, vendored from `4D_Wilson_Loop_RG`) gives it exactly.

## What is here

* **Wick on one to four legs**: `moment_one` (`0`), `moment_two` (`⟪w, C u⟫ Z`), `moment_three` (`0`), `moment_four`
  (the three pairings).
* **A quadratic form through an orthonormal basis** `e`: `quad_eq`: `⟪x, B x⟫ = Σᵢ ⟪eᵢ, x⟫ ⟪B eᵢ, x⟫`.
  `trForm B C = Σᵢ ⟪B eᵢ, C eᵢ⟫` (the trace of `C B`) and
  `wickVar B C = Σᵢₖ (⟪eₖ, C eᵢ⟫ ⟪B eₖ, C B eᵢ⟫ + ⟪B eₖ, C eᵢ⟫ ⟪eₖ, C B eᵢ⟫)` (twice the trace of `(B C)²` for
  symmetric `C`).
* **The moments**: `int_quad` (mean `trForm`), `int_lin_quad` (the linear and quadratic parts of the current are
  uncorrelated), `int_quad_sq` (second moment `trForm² + wickVar`).
* **`oneLoopStiff_eq`**: the stiffness is `β (κ + trForm Q C) − β² (⟪j, C j⟫ + wickVar B C)`.
* **`oneLoopStiff_scaled`**: at precision `β T₀` (covariance `β⁻¹ C₀`) it is

    `β (κ − ⟪j, C₀ j⟫) + (trForm Q C₀ − wickVar B C₀)`:

  the coupling times the classical stiffness of `GaussStiffness`, plus a term **independent of the coupling**, the
  one-loop term `oneLoopTerm B Q C₀ = trForm Q C₀ − wickVar B C₀`. When it is negative the cell is softer than the bare
  coupling says by a fixed amount, which is the form of asymptotic freedom: `β_eff = β s₀ − δ`, `δ = −oneLoopTerm`.

## What it does not

* **Their `B` and `Q`.** For the Wilson action under a plaquette twist of a cell, `B` and `Q` come from the commutators
  of the twist with the field (the structure constants of the Lie algebra). Their values, the sign of the one-loop term
  and its sum over the modes of one scale (where the `log b` of a block step, and the coefficient of the running, should
  come from) are not computed here.
* **The expansion point** (added the same day). The model expands at `x = 0` with a linear current `j`. If the energy
  has cubic terms in the field, as the Wilson action does, then at covariance `β⁻¹ C₀` the covariance of the linear
  current with the cubic part of the current, and the cubic vertex of the weight, enter `β² Var` at order one, the order
  of the one-loop term (`β² · Cov(⟪j, x⟫, cubic) = O(1)`). This model leaves them out, so with `j ≠ 0` it is the
  one-loop stiffness only of an energy without cubic terms. Expanded instead at the relaxed classical background of
  the twist (the shift `x ↦ x_cl(θ) + y` is exact for Lebesgue and for Haar measure), the linear current vanishes, the
  stiffness is `β κ_cl + oneLoopTerm B̃ Q̃ C₀ + O(1/β)`, and `B̃`, `Q̃` are half the first and second twist derivatives
  of the Hessian `T̃(θ)` along that background. With `OneLoopShells.trForm_eq_trace` and
  `OneLoopShells.wickVar_eq_trace` the one-loop term is then `½ (tr(T̃⁻¹ T̃'') − tr((T̃⁻¹ T̃')²)) = ½ (log det T̃)''`,
  the curvature of the one-loop effective action in the twist (*a computation, not Lean here*).
* **Flat compact directions.** The model needs `T₀` positive. On a pinned cell the gauge rotations of the deep sites
  (all links free) are flat directions of the Wilson energy and range over the whole group, so they are not Gaussian;
  they average the colour of a base-corner twist (`DeepColour`).
* **The small-field link** to `cellStiff` itself, as in `GaussStiffness`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.OneLoopStiffness

open MeasureTheory Real GaussianBlockSpin YangMills.GaussStiffness
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## 1. Wick on one to four legs -/

lemma gaussMoment_singleton (T : E →ₗ[ℝ] E) {C : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    (hpos : ∀ x, x ≠ 0 → 0 < ⟪x, T x⟫) (hTC : ∀ w, T (C w) = w) {ι : Type*} [DecidableEq ι] (k : ι) (v : ι → E) :
    gaussMoment T ({k} : Finset ι) v = 0 := by
  rw [gaussMoment_eq_sum hT hpos hTC ({k} : Finset ι) v (Finset.mem_singleton_self k), Finset.erase_singleton,
    Finset.sum_empty]

lemma gaussMoment_pair (T : E →ₗ[ℝ] E) {C : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    (hpos : ∀ x, x ≠ 0 → 0 < ⟪x, T x⟫) (hTC : ∀ w, T (C w) = w) {ι : Type*} [DecidableEq ι] {k l : ι}
    (hkl : k ≠ l) (v : ι → E) :
    gaussMoment T ({k, l} : Finset ι) v = ⟪v l, C (v k)⟫ * gaussZ T := by
  rw [gaussMoment_eq_sum hT hpos hTC ({k, l} : Finset ι) v (Finset.mem_insert_self k {l}),
    Finset.erase_insert (by simp [hkl]), Finset.sum_singleton, Finset.erase_singleton,
    gaussMoment_empty]

variable {T C : E →ₗ[ℝ] E}

lemma integrable_one (hT : T.IsSymmetric) (hpos : ∀ x, x ≠ 0 → 0 < ⟪x, T x⟫) (u : E) :
    Integrable fun x => ⟪u, x⟫ * gaussWeight T x := by
  refine (integrable_linProd_mul_gaussWeight hT hpos (Finset.univ : Finset (Fin 1)) ![u]).congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp [linProd]

lemma integrable_two (hT : T.IsSymmetric) (hpos : ∀ x, x ≠ 0 → 0 < ⟪x, T x⟫) (u w : E) :
    Integrable fun x => ⟪u, x⟫ * ⟪w, x⟫ * gaussWeight T x := by
  refine (integrable_linProd_mul_gaussWeight hT hpos (Finset.univ : Finset (Fin 2)) ![u, w]).congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp [linProd, Fin.prod_univ_two]

lemma integrable_three (hT : T.IsSymmetric) (hpos : ∀ x, x ≠ 0 → 0 < ⟪x, T x⟫) (u v w : E) :
    Integrable fun x => ⟪u, x⟫ * ⟪v, x⟫ * ⟪w, x⟫ * gaussWeight T x := by
  refine (integrable_linProd_mul_gaussWeight hT hpos (Finset.univ : Finset (Fin 3)) ![u, v, w]).congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp [linProd, Fin.prod_univ_three]

lemma integrable_four (hT : T.IsSymmetric) (hpos : ∀ x, x ≠ 0 → 0 < ⟪x, T x⟫) (a b c d : E) :
    Integrable fun x => ⟪a, x⟫ * ⟪b, x⟫ * ⟪c, x⟫ * ⟪d, x⟫ * gaussWeight T x := by
  refine (integrable_linProd_mul_gaussWeight hT hpos (Finset.univ : Finset (Fin 4)) ![a, b, c, d]).congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp [linProd, Fin.prod_univ_four]

theorem moment_one (hT : T.IsSymmetric) (hpos : ∀ x, x ≠ 0 → 0 < ⟪x, T x⟫) (hTC : ∀ w, T (C w) = w) (u : E) :
    ∫ x, ⟪u, x⟫ * gaussWeight T x = 0 := by
  have h := gaussMoment_singleton T hT hpos hTC (0 : Fin 1) ![u]
  rw [← h]
  simp [gaussMoment, linProd]

theorem moment_two (hT : T.IsSymmetric) (hpos : ∀ x, x ≠ 0 → 0 < ⟪x, T x⟫) (hTC : ∀ w, T (C w) = w) (u w : E) :
    ∫ x, ⟪u, x⟫ * ⟪w, x⟫ * gaussWeight T x = ⟪w, C u⟫ * gaussZ T := by
  have h := gaussMoment_pair T hT hpos hTC (by decide : (0 : Fin 2) ≠ 1) ![u, w]
  have e : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
  rw [e] at h
  have hu : (∫ x, ⟪u, x⟫ * ⟪w, x⟫ * gaussWeight T x) = gaussMoment T (Finset.univ : Finset (Fin 2)) ![u, w] := by
    simp [gaussMoment, linProd, Fin.prod_univ_two]
  rw [hu, h]
  rfl

theorem moment_three (hT : T.IsSymmetric) (hpos : ∀ x, x ≠ 0 → 0 < ⟪x, T x⟫) (hTC : ∀ w, T (C w) = w)
    (u v w : E) : ∫ x, ⟪u, x⟫ * ⟪v, x⟫ * ⟪w, x⟫ * gaussWeight T x = 0 := by
  have h := gaussMoment_eq_sum hT hpos hTC (Finset.univ : Finset (Fin 3)) ![u, v, w] (Finset.mem_univ 0)
  have hs : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have h1 : ({1, 2} : Finset (Fin 3)).erase 1 = {2} := by decide
  have h2 : ({1, 2} : Finset (Fin 3)).erase 2 = {1} := by decide
  rw [hs, Finset.sum_pair (by decide), h1, h2, gaussMoment_singleton T hT hpos hTC,
    gaussMoment_singleton T hT hpos hTC] at h
  have hu : (∫ x, ⟪u, x⟫ * ⟪v, x⟫ * ⟪w, x⟫ * gaussWeight T x)
      = gaussMoment T (Finset.univ : Finset (Fin 3)) ![u, v, w] := by
    simp [gaussMoment, linProd, Fin.prod_univ_three]
  rw [hu, h]
  ring

theorem moment_four (hT : T.IsSymmetric) (hpos : ∀ x, x ≠ 0 → 0 < ⟪x, T x⟫) (hTC : ∀ w, T (C w) = w)
    (a b c d : E) :
    ∫ x, ⟪a, x⟫ * ⟪b, x⟫ * ⟪c, x⟫ * ⟪d, x⟫ * gaussWeight T x
      = (⟪b, C a⟫ * ⟪d, C c⟫ + ⟪c, C a⟫ * ⟪d, C b⟫ + ⟪d, C a⟫ * ⟪c, C b⟫) * gaussZ T := by
  have h := gaussMoment_eq_sum hT hpos hTC (Finset.univ : Finset (Fin 4)) ![a, b, c, d] (Finset.mem_univ 0)
  have hs : (Finset.univ : Finset (Fin 4)).erase 0 = insert 1 (insert 2 {3}) := by decide
  rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
  have e1 : (insert 1 (insert 2 {3}) : Finset (Fin 4)).erase 1 = {2, 3} := by decide
  have e2 : (insert 1 (insert 2 {3}) : Finset (Fin 4)).erase 2 = {1, 3} := by decide
  have e3 : (insert 1 (insert 2 {3}) : Finset (Fin 4)).erase 3 = {1, 2} := by decide
  rw [e1, e2, e3, gaussMoment_pair T hT hpos hTC (by decide : (2 : Fin 4) ≠ 3),
    gaussMoment_pair T hT hpos hTC (by decide : (1 : Fin 4) ≠ 3),
    gaussMoment_pair T hT hpos hTC (by decide : (1 : Fin 4) ≠ 2)] at h
  have hu : (∫ x, ⟪a, x⟫ * ⟪b, x⟫ * ⟪c, x⟫ * ⟪d, x⟫ * gaussWeight T x)
      = gaussMoment T (Finset.univ : Finset (Fin 4)) ![a, b, c, d] := by
    simp [gaussMoment, linProd, Fin.prod_univ_four]
  rw [hu, h]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-! ## 2. A quadratic form through an orthonormal basis -/

/-- The orthonormal basis used for traces. -/
abbrev e : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E

omit [MeasurableSpace E] [BorelSpace E] in
theorem quad_eq {B : E →ₗ[ℝ] E} (hB : B.IsSymmetric) (x : E) :
    ⟪x, B x⟫ = ∑ i, ⟪(e : OrthonormalBasis _ ℝ E) i, x⟫ * ⟪B ((e : OrthonormalBasis _ ℝ E) i), x⟫ := by
  rw [← (e : OrthonormalBasis _ ℝ E).sum_inner_mul_inner x (B x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm x, hB]

/-- `trForm B C = Σᵢ ⟪B eᵢ, C eᵢ⟫`, the trace of `C B`. -/
def trForm (B C : E →ₗ[ℝ] E) : ℝ := ∑ i, ⟪B ((e : OrthonormalBasis _ ℝ E) i), C ((e : OrthonormalBasis _ ℝ E) i)⟫

/-- `wickVar B C`, the two connected pairings of the second moment of `⟪x, B x⟫`. -/
def wickVar (B C : E →ₗ[ℝ] E) : ℝ :=
  ∑ i, ∑ k, (⟪(e : OrthonormalBasis _ ℝ E) k, C ((e : OrthonormalBasis _ ℝ E) i)⟫ *
      ⟪B ((e : OrthonormalBasis _ ℝ E) k), C (B ((e : OrthonormalBasis _ ℝ E) i))⟫ +
    ⟪B ((e : OrthonormalBasis _ ℝ E) k), C ((e : OrthonormalBasis _ ℝ E) i)⟫ *
      ⟪(e : OrthonormalBasis _ ℝ E) k, C (B ((e : OrthonormalBasis _ ℝ E) i))⟫)

omit [MeasurableSpace E] [BorelSpace E] in
lemma quad_mul_weight {B : E →ₗ[ℝ] E} (hB : B.IsSymmetric) (x : E) :
    ⟪x, B x⟫ * gaussWeight T x
      = ∑ i, ⟪(e : OrthonormalBasis _ ℝ E) i, x⟫ * ⟪B ((e : OrthonormalBasis _ ℝ E) i), x⟫ * gaussWeight T x := by
  rw [quad_eq hB, Finset.sum_mul]

lemma integrable_quad (hT : T.IsSymmetric) (hpos : ∀ x, x ≠ 0 → 0 < ⟪x, T x⟫) {B : E →ₗ[ℝ] E}
    (hB : B.IsSymmetric) : Integrable fun x => ⟪x, B x⟫ * gaussWeight T x := by
  simp_rw [quad_mul_weight hB]
  exact integrable_finsetSum _ fun i _ => integrable_two hT hpos _ _

theorem int_quad (hT : T.IsSymmetric) (hpos : ∀ x, x ≠ 0 → 0 < ⟪x, T x⟫) (hTC : ∀ w, T (C w) = w)
    {B : E →ₗ[ℝ] E} (hB : B.IsSymmetric) :
    ∫ x, ⟪x, B x⟫ * gaussWeight T x = trForm B C * gaussZ T := by
  simp_rw [quad_mul_weight hB]
  rw [integral_finsetSum _ fun i _ => integrable_two hT hpos _ _]
  simp_rw [moment_two hT hpos hTC]
  rw [trForm, Finset.sum_mul]

omit [MeasurableSpace E] [BorelSpace E] in
lemma lin_quad_mul_weight {B : E →ₗ[ℝ] E} (hB : B.IsSymmetric) (j x : E) :
    ⟪j, x⟫ * ⟪x, B x⟫ * gaussWeight T x
      = ∑ i, ⟪j, x⟫ * ⟪(e : OrthonormalBasis _ ℝ E) i, x⟫ * ⟪B ((e : OrthonormalBasis _ ℝ E) i), x⟫ *
          gaussWeight T x := by
  rw [quad_eq hB, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma integrable_lin_quad (hT : T.IsSymmetric) (hpos : ∀ x, x ≠ 0 → 0 < ⟪x, T x⟫) {B : E →ₗ[ℝ] E}
    (hB : B.IsSymmetric) (j : E) : Integrable fun x => ⟪j, x⟫ * ⟪x, B x⟫ * gaussWeight T x := by
  simp_rw [lin_quad_mul_weight hB j]
  exact integrable_finsetSum _ fun i _ => integrable_three hT hpos _ _ _

theorem int_lin_quad (hT : T.IsSymmetric) (hpos : ∀ x, x ≠ 0 → 0 < ⟪x, T x⟫) (hTC : ∀ w, T (C w) = w)
    {B : E →ₗ[ℝ] E} (hB : B.IsSymmetric) (j : E) : ∫ x, ⟪j, x⟫ * ⟪x, B x⟫ * gaussWeight T x = 0 := by
  simp_rw [lin_quad_mul_weight hB j]
  rw [integral_finsetSum _ fun i _ => integrable_three hT hpos _ _ _]
  simp_rw [moment_three hT hpos hTC]
  simp

omit [MeasurableSpace E] [BorelSpace E] in
lemma quad_sq_mul_weight {B : E →ₗ[ℝ] E} (hB : B.IsSymmetric) (x : E) :
    ⟪x, B x⟫ ^ 2 * gaussWeight T x
      = ∑ i, ∑ k, ⟪(e : OrthonormalBasis _ ℝ E) i, x⟫ * ⟪B ((e : OrthonormalBasis _ ℝ E) i), x⟫ *
          ⟪(e : OrthonormalBasis _ ℝ E) k, x⟫ * ⟪B ((e : OrthonormalBasis _ ℝ E) k), x⟫ * gaussWeight T x := by
  rw [sq, quad_eq hB, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma integrable_quad_sq (hT : T.IsSymmetric) (hpos : ∀ x, x ≠ 0 → 0 < ⟪x, T x⟫) {B : E →ₗ[ℝ] E}
    (hB : B.IsSymmetric) : Integrable fun x => ⟪x, B x⟫ ^ 2 * gaussWeight T x := by
  simp_rw [quad_sq_mul_weight hB]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => integrable_four hT hpos _ _ _ _

theorem int_quad_sq (hT : T.IsSymmetric) (hpos : ∀ x, x ≠ 0 → 0 < ⟪x, T x⟫) (hTC : ∀ w, T (C w) = w)
    {B : E →ₗ[ℝ] E} (hB : B.IsSymmetric) :
    ∫ x, ⟪x, B x⟫ ^ 2 * gaussWeight T x = (trForm B C ^ 2 + wickVar B C) * gaussZ T := by
  simp_rw [quad_sq_mul_weight hB]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => integrable_four hT hpos _ _ _ _]
  simp_rw [fun i => integral_finsetSum (μ := (volume : Measure E)) Finset.univ
    (fun k _ => integrable_four hT hpos ((e : OrthonormalBasis _ ℝ E) i) (B ((e : OrthonormalBasis _ ℝ E) i))
      ((e : OrthonormalBasis _ ℝ E) k) (B ((e : OrthonormalBasis _ ℝ E) k)))]
  simp_rw [moment_four hT hpos hTC]
  rw [trForm, wickVar, sq, Finset.sum_mul_sum, add_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-! ## 3. The one-loop stiffness -/

/-- **The stiffness of a Gaussian cell with a quadratic current and a quadratic contact**, in the shape of
`StiffnessIteration.cellStiff`: `β` times the mean contact less `β²` times the variance of the current. -/
def oneLoopStiff (β κ : ℝ) (T : E →ₗ[ℝ] E) (j : E) (B Q : E →ₗ[ℝ] E) : ℝ :=
  β * gaussMean T (fun x => κ + ⟪x, Q x⟫)
    - β ^ 2 * (gaussMean T (fun x => (⟪j, x⟫ + ⟪x, B x⟫) ^ 2) - gaussMean T (fun x => ⟪j, x⟫ + ⟪x, B x⟫) ^ 2)

theorem oneLoopStiff_eq (hT : T.IsSymmetric) (hpos : ∀ x, x ≠ 0 → 0 < ⟪x, T x⟫) (hTC : ∀ w, T (C w) = w)
    {B Q : E →ₗ[ℝ] E} (hB : B.IsSymmetric) (hQ : Q.IsSymmetric) (β κ : ℝ) (j : E) :
    oneLoopStiff β κ T j B Q = β * (κ + trForm Q C) - β ^ 2 * (⟪j, C j⟫ + wickVar B C) := by
  have hZ := (gaussZ_pos hT hpos).ne'
  have hG := integrable_gaussWeight hT hpos
  have hm1 : gaussMean T (fun x => κ + ⟪x, Q x⟫) = κ + trForm Q C := by
    unfold gaussMean
    have e1 : (fun x => (κ + ⟪x, Q x⟫) * gaussWeight T x)
        = fun x => κ * gaussWeight T x + ⟪x, Q x⟫ * gaussWeight T x := by
      funext x; ring
    rw [e1, integral_add (hG.const_mul κ) (integrable_quad hT hpos hQ), integral_const_mul,
      int_quad hT hpos hTC hQ]
    unfold gaussZ at hZ ⊢
    field_simp
  have hm2 : gaussMean T (fun x => ⟪j, x⟫ + ⟪x, B x⟫) = trForm B C := by
    unfold gaussMean
    have e2 : (fun x => (⟪j, x⟫ + ⟪x, B x⟫) * gaussWeight T x)
        = fun x => ⟪j, x⟫ * gaussWeight T x + ⟪x, B x⟫ * gaussWeight T x := by
      funext x; ring
    rw [e2, integral_add (integrable_one hT hpos j) (integrable_quad hT hpos hB), moment_one hT hpos hTC,
      int_quad hT hpos hTC hB, zero_add, mul_div_assoc, div_self hZ, mul_one]
  have hm3 : gaussMean T (fun x => (⟪j, x⟫ + ⟪x, B x⟫) ^ 2) = ⟪j, C j⟫ + trForm B C ^ 2 + wickVar B C := by
    unfold gaussMean
    have e3 : (fun x => (⟪j, x⟫ + ⟪x, B x⟫) ^ 2 * gaussWeight T x)
        = fun x => (⟪j, x⟫ * ⟪j, x⟫ * gaussWeight T x + 2 * (⟪j, x⟫ * ⟪x, B x⟫ * gaussWeight T x))
          + ⟪x, B x⟫ ^ 2 * gaussWeight T x := by
      funext x; ring
    have i1 : Integrable (fun x => ⟪j, x⟫ * ⟪j, x⟫ * gaussWeight T x + 2 * (⟪j, x⟫ * ⟪x, B x⟫ * gaussWeight T x)) :=
      (integrable_two hT hpos j j).add ((integrable_lin_quad hT hpos hB j).const_mul 2)
    rw [e3, integral_add i1 (integrable_quad_sq hT hpos hB),
      integral_add (integrable_two hT hpos j j) ((integrable_lin_quad hT hpos hB j).const_mul 2),
      integral_const_mul, moment_two hT hpos hTC, int_lin_quad hT hpos hTC hB, int_quad_sq hT hpos hTC hB]
    field_simp
    ring
  unfold oneLoopStiff
  rw [hm1, hm2, hm3]
  ring

/-! ## 4. At coupling `β`: the one-loop term does not depend on the coupling -/

omit [MeasurableSpace E] [BorelSpace E] in
lemma trForm_smul (B C₀ : E →ₗ[ℝ] E) (r : ℝ) : trForm B (r • C₀) = r * trForm B C₀ := by
  simp only [trForm, LinearMap.smul_apply, inner_smul_right, Finset.mul_sum]

omit [MeasurableSpace E] [BorelSpace E] in
lemma wickVar_smul (B C₀ : E →ₗ[ℝ] E) (r : ℝ) : wickVar B (r • C₀) = r ^ 2 * wickVar B C₀ := by
  simp only [wickVar, LinearMap.smul_apply, inner_smul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **The one-loop term**: `trForm Q C₀ − wickVar B C₀`, independent of the coupling. -/
def oneLoopTerm (B Q C₀ : E →ₗ[ℝ] E) : ℝ := trForm Q C₀ - wickVar B C₀

/-- **The one-loop stiffness at coupling `β`**: with precision `β T₀` and covariance `β⁻¹ C₀`, the stiffness is
`β (κ − ⟪j, C₀ j⟫) + oneLoopTerm B Q C₀`: the coupling times the classical stiffness, plus a term that does not
depend on the coupling. -/
theorem oneLoopStiff_scaled {T₀ C₀ : E →ₗ[ℝ] E} (hT : T₀.IsSymmetric) (hpos : ∀ x, x ≠ 0 → 0 < ⟪x, T₀ x⟫)
    (hTC : ∀ w, T₀ (C₀ w) = w) {B Q : E →ₗ[ℝ] E} (hB : B.IsSymmetric) (hQ : Q.IsSymmetric) {β : ℝ} (hβ : 0 < β)
    (κ : ℝ) (j : E) :
    oneLoopStiff β κ (β • T₀) j B Q = β * (κ - ⟪j, C₀ j⟫) + oneLoopTerm B Q C₀ := by
  have hT' : (β • T₀).IsSymmetric := isSymmetric_smul_of hT β
  have hpos' : ∀ x, x ≠ 0 → 0 < ⟪x, (β • T₀) x⟫ := by
    intro x hx
    rw [LinearMap.smul_apply, inner_smul_right]
    exact mul_pos hβ (hpos x hx)
  have hTC' : ∀ w, (β • T₀) ((β⁻¹ • C₀) w) = w := by
    intro w
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hTC, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul]
  rw [oneLoopStiff_eq hT' hpos' hTC' hB hQ, trForm_smul, wickVar_smul, LinearMap.smul_apply, inner_smul_right,
    oneLoopTerm]
  field_simp
  ring

end YangMills.OneLoopStiffness
