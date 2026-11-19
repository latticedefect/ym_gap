import YM.Gauge.Lie
import YMGap.PlaquetteAngle

/-!
# A simple group with no centre: what the doors may ask of every simple group (2026-11-19)

## Where this comes from

Tom, 2026-11-19: "can we take a fresh look in ymgap in the lean proof please"; to the proposal to write the
refutations: "Yes, write them"; "yeah we're trying to update and prove that"; "okay carry on".

The terminal `JointExistenceWithGap` quantifies over every `GaugeGroup` with `IsSimple` (`PublicTheory.lean`): every
closed subgroup of `U(n+1)` whose Lie algebra is simple, connected or not, in the representation it comes in. Their
construction gives every such group a family with `Makes` and a `Final` for every order (`YangMills.constructed`).
Some door inputs of this project ask every simple group for a nontrivial scalar centre, or for an area law of its
Wilson loops in the defining representation. A group with neither is in the class.

## What is here

* `gauge`: `O(3) ⊕ 1₄ ⊂ U(7)`, the real unitary `7 × 7` matrices fixing the last four basis vectors (`image`,
  `isClosed_image`). Its Lie algebra is their own `YM.Gauge.lie` of the gauge `G`, so `generates` is `Iff.rfl`.
  **`isSimple`**: the Lie algebra is `so(3)`. The generators `A`, `B`, `C` are in it by their rotation curves
  (`rot`, `rot_mul_star`, `rot_mem`, `hasDerivAt_rot`, with their `YM.Gauge.tangent_generates`); every element is
  real (`lie_real`, through `NormedSpace.map_exp` of the conjugation), skew (their `generates_skew`) and kills the last
  four coordinates (`lie_mul_E`), so a real combination of `A`, `B`, `C` (`lie_eq`); the bracket table (`br_AB` …)
  and two brackets with each generator (`double_A`, `double_B`, `double_C`) put all of `so(3)` in every nonzero
  ideal. This is the first concrete `GaugeGroup` proved simple in this project or in their library.
* `scalar_eq_one`: its only scalar element is the identity. `one_le_re_trace`: the trace of every element has real
  part at least one (three diagonal entries of norm at most one, four equal to one).
* `not_familyScalarCentreHalves_of` (any simple group with no scalar but the identity) and
  **`not_familyScalarCentreHalves`**: `WilsonAreaLaw.FamilyScalarCentreHalves` is false. The door
  `WilsonAreaLaw.jointExistenceWithGap_and_wilsonArea` has a false input.
* `norm_walkWilson_le_one` (every group), `re_walkWilson_ge` and **`norm_integral_walkWilson_ge`**: for `gauge`,
  in every Wilson law at every coupling, every loop's mean has norm at least `1/7`. No area law in the defining
  representation (`FamilyWilsonArea`, `FamilyCoarseArea` at a half-step whose loops grow) holds for it, so none can be
  asked of every simple group.
* `familyCoarseArea_unit` and **`familyCoarseAreaAll_holds`**: `FamilyCoarseAreaAll` holds, at the unit half-step
  `α = 1`, whose coarse loop is one plaquette of lattice area one (`latticeArea_unit`, `coarseWalk_unit`), the mesh
  being at most one (`mesh_le_one`). **`jointExistenceWithGap_of_coarseClass`**: the door
  `jointExistenceWithGap_of_coarseArea` needs `CoarseClassInput` alone. `coarseSmall_unit`,
  **`coarseClassInput_models`**: at the unit half-step the coarse loops are small for every `ε` (no plaquette has
  physical area two), so `CoarseClassInput` gives, for every family, class models with link term below every `ε`;
  that is what the door asks.

## What it means for the routes

Nothing here is about their proof: `YangMills.jointExistence` is untouched, and their construction is used. It is
about this project's inputs. For a simple group with no nontrivial scalar centre the flux half of the vortex line
(route R7) is impossible (the doors that ask a scalar centre with `q ≥ 1`) or empty (the doors that allow `q = 0`,
`VortexDecay.FamilyCentreHalves`, `FluxTelescope.FamilyAreaStartHalves`, whose twist is then trivial, so that they
ask line A's start: `CentrelessDoors`). So the vortex
line cannot carry the gap for every simple group, and the gap has to come from an input that needs no centre: the
start of line A, `ReferenceGapAbove` of line B, R1, R5.

Physics, not Lean: `G₂` (7-dimensional) and `SO(3)` are expected to be gapped with no area law in any representation
(the charge is screened by gluons). `gauge` is `O(3)` Yang–Mills with four spectator coordinates, which makes the
failure of the defining-representation area law exact.

## Not here

* `FamilyWilsonArea` refuted along a family of `gauge`: it needs rectangles of the door's shape (`2^p R = side`,
  `p + q' ≥ 1`) of growing physical area, so the divisibility of the family's side, which was not read.
* The doors that allow `q = 0`: proved to ask line A's start at a group with no centre in `CentrelessDoors`, which
  also builds `SO(3) ⊕ 1₄` (`isSimpleSO`, `noCentreSO`).
* `G₂` as a `GaugeGroup`.
-/

set_option autoImplicit false
noncomputable section
namespace YangMills.Centreless
open Matrix NormedSpace
open scoped Matrix.Norms.Frobenius

/-- Complex `7 × 7` matrices, indexed as their `UnitaryRepresentation 6`. -/
abbrev M7 := Matrix (Fin (6 + 1)) (Fin (6 + 1)) ℂ
/-- The projection on the last four coordinates. -/
def E : M7 := Matrix.diagonal fun k => if 3 ≤ k.val then 1 else 0
/-- A matrix with real entries. -/
def IsReal (M : M7) : Prop := ∀ i j, star (M i j) = M i j

lemma isReal_one : IsReal 1 := by
  intro i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
lemma IsReal.mul {M N : M7} (hM : IsReal M) (hN : IsReal N) : IsReal (M * N) := by
  intro i j
  simp only [Matrix.mul_apply, star_sum, star_mul']
  exact Finset.sum_congr rfl fun k _ => by rw [hM i k, hN k j]
lemma IsReal.add {M N : M7} (hM : IsReal M) (hN : IsReal N) : IsReal (M + N) := by
  intro i j; simp [hM i j, hN i j]
lemma IsReal.sub {M N : M7} (hM : IsReal M) (hN : IsReal N) : IsReal (M - N) := by
  intro i j; simp [hM i j, hN i j]
lemma IsReal.smul {M : M7} (hM : IsReal M) (r : ℝ) : IsReal (r • M) := by
  intro i j; simp [Matrix.smul_apply, hM i j, Complex.real_smul, Complex.conj_ofReal]
lemma IsReal.star {M : M7} (hM : IsReal M) : IsReal (star M) := by
  intro i j; simp [Matrix.star_apply, hM j i]
lemma isReal_single (a b : Fin (6 + 1)) : IsReal (Matrix.single a b (1 : ℂ)) := by
  intro i j; by_cases h : a = i ∧ b = j <;> simp [h]

/-- `O(3) ⊕ 1₄` inside `U(7)`: the real unitary matrices fixing the last four basis vectors. -/
def image : Subgroup (Matrix.unitaryGroup (Fin (6 + 1)) ℂ) where
  carrier := {u | IsReal (u : M7) ∧ (u : M7) * E = E}
  one_mem' := ⟨isReal_one, by simp⟩
  mul_mem' := by
    rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
    refine ⟨hu.mul hv, ?_⟩
    show (u : M7) * (v : M7) * E = E
    rw [mul_assoc, hv', hu']
  inv_mem' := by
    rintro u ⟨hu, hu'⟩
    refine ⟨?_, ?_⟩
    · show IsReal (star (u : M7))
      exact hu.star
    · show star (u : M7) * E = E
      have h1 : star (u : M7) * (u : M7) = 1 := (Matrix.mem_unitaryGroup_iff'.mp u.2)
      calc star (u : M7) * E = star (u : M7) * ((u : M7) * E) := by rw [hu']
        _ = E := by rw [← mul_assoc, h1, one_mul]

lemma isClosed_image : IsClosed (image : Set (Matrix.unitaryGroup (Fin (6 + 1)) ℂ)) := by
  have h1 : IsClosed {u : Matrix.unitaryGroup (Fin (6 + 1)) ℂ | IsReal (u : M7)} := by
    simp only [IsReal, Set.setOf_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq ?_ ?_
    · exact (continuous_star.comp ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)))
    · exact ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))
  have h2 : IsClosed {u : Matrix.unitaryGroup (Fin (6 + 1)) ℂ | (u : M7) * E = E} :=
    isClosed_eq ((continuous_subtype_val).matrix_mul continuous_const) continuous_const
  exact h1.inter h2

/-- The gauge structure of their library. -/
abbrev G : YM.Gauge := ⟨6, image, isClosed_image⟩

/-- **`O(3) ⊕ 1₄` as a `GaugeGroup`**, with their `YM.Gauge.lie` as its Lie algebra. -/
def gauge : GaugeGroup where
  n := 6
  image := image
  imageClosed := isClosed_image
  lieAlgebra := G.lie
  generates _ := Iff.rfl

/-- The rotation curve of a generator: `1 + sin t · J + (1 − cos t) · J²`, Rodrigues' formula when `J³ = −J`. -/
def rot (J : M7) (t : ℝ) : M7 := 1 + Real.sin t • J + (1 - Real.cos t) • (J * J)

lemma rot_mul_star (J : M7) (hs : star J = -J) (h3 : J * J * J = -J) (t : ℝ) :
    rot J t * star (rot J t) = 1 := by
  set s := Real.sin t
  set c := 1 - Real.cos t
  have hP : star (J * J) = J * J := by rw [star_mul, hs, neg_mul_neg]
  have hst : star (rot J t) = 1 - s • J + c • (J * J) := by
    simp only [rot, star_add, star_one, star_smul, hs, hP, star_trivial, smul_neg]
    abel
  have h3' : J * (J * J) = -J := by rw [← mul_assoc, h3]
  have h4 : J * J * (J * J) = -(J * J) := by rw [← mul_assoc, h3, neg_mul]
  have hsc : 2 * c - s ^ 2 - c ^ 2 = 0 := by
    have := Real.sin_sq_add_cos_sq t
    simp only [s, c]; nlinarith
  rw [hst]
  simp only [rot, add_mul, mul_add, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    h3, h3', h4, smul_neg]
  rw [← sub_eq_zero]
  calc _ = (2 * c - s ^ 2 - c ^ 2) • (J * J) := by module
    _ = 0 := by rw [hsc, zero_smul]

lemma rot_mem (J : M7) (hs : star J = -J) (h3 : J * J * J = -J) (hr : IsReal J) (hE : J * E = 0) (t : ℝ) :
    rot J t ∈ Set.range G.mat := by
  have hu : rot J t ∈ Matrix.unitaryGroup (Fin (6 + 1)) ℂ :=
    Matrix.mem_unitaryGroup_iff.mpr (rot_mul_star J hs h3 t)
  have hreal : IsReal (rot J t) :=
    (isReal_one.add (hr.smul _)).add ((hr.mul hr).smul _)
  have hfix : rot J t * E = E := by
    simp only [rot, add_mul, one_mul, smul_mul_assoc, hE, mul_assoc, mul_zero, smul_zero, add_zero]
  exact ⟨⟨⟨rot J t, hu⟩, hreal, hfix⟩, rfl⟩

lemma hasDerivAt_rot (J : M7) : HasDerivAt (rot J) J 0 := by
  have h1 := (Real.hasDerivAt_sin 0).smul_const J
  have h2 := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (Real.hasDerivAt_cos 0)).smul_const (J * J)
  have h := ((hasDerivAt_const (0 : ℝ) (1 : M7)).add h1).add h2
  simpa [rot] using! h

lemma mem_lie_of_rot (J : M7) (hs : star J = -J) (h3 : J * J * J = -J) (hr : IsReal J)
    (hE : J * E = 0) : J ∈ G.lie :=
  G.tangent_generates (hasDerivAt_rot J) (by simp [rot]) (rot_mem J hs h3 hr hE)

/-- The three generators of `so(3)`, in the first three coordinates. -/
def A : M7 := Matrix.single 0 1 1 - Matrix.single 1 0 1
def B : M7 := Matrix.single 0 2 1 - Matrix.single 2 0 1
def C : M7 := Matrix.single 1 2 1 - Matrix.single 2 1 1

lemma star_A : star A = -A := by simp [A, Matrix.star_eq_conjTranspose]
lemma star_B : star B = -B := by simp [B, Matrix.star_eq_conjTranspose]
lemma star_C : star C = -C := by simp [C, Matrix.star_eq_conjTranspose]

lemma cube_A : A * A * A = -A := by simp [A, sub_mul, mul_sub]; abel
lemma cube_B : B * B * B = -B := by simp [B, sub_mul, mul_sub]; abel
lemma cube_C : C * C * C = -C := by simp [C, sub_mul, mul_sub]; abel

lemma A_E : A * E = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [A, E, Matrix.mul_diagonal]
lemma B_E : B * E = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [B, E, Matrix.mul_diagonal]
lemma C_E : C * E = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [C, E, Matrix.mul_diagonal]

lemma real_A : IsReal A := (isReal_single _ _).sub (isReal_single _ _)
lemma real_B : IsReal B := (isReal_single _ _).sub (isReal_single _ _)
lemma real_C : IsReal C := (isReal_single _ _).sub (isReal_single _ _)

lemma A_mem : A ∈ G.lie := mem_lie_of_rot A star_A cube_A real_A A_E
lemma B_mem : B ∈ G.lie := mem_lie_of_rot B star_B cube_B real_B B_E
lemma C_mem : C ∈ G.lie := mem_lie_of_rot C star_C cube_C real_C C_E

/-! ### The Lie algebra is `so(3)` -/

lemma exp_curve (X : M7) : HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by
  simpa using! (hasDerivAt_exp_smul_const X (0 : ℝ))

lemma lie_mul_E {X : M7} (h : X ∈ G.lie) : X * E = 0 := by
  have hc : (fun t : ℝ => exp (t • X) * E) = fun _ => E := by
    funext t
    obtain ⟨u, hu⟩ := (YM.Gauge.mem_lie G).mp h t
    have h2 : G.mat u * E = E := u.2.2
    rw [hu] at h2
    exact h2
  have d := (exp_curve X).mul_const E
  rw [hc] at d
  exact d.unique (hasDerivAt_const _ _)

lemma lie_real {X : M7} (h : X ∈ G.lie) : IsReal X := by
  let f : M7 →+* M7 := (starRingEnd ℂ).mapMatrix
  have hf : Continuous f := continuous_id.matrix_map Complex.continuous_conj
  have hc : (fun t : ℝ => exp (t • X.map (starRingEnd ℂ))) = fun t : ℝ => exp (t • X) := by
    funext t
    obtain ⟨u, hu⟩ := (YM.Gauge.mem_lie G).mp h t
    have hr : IsReal (exp (t • X)) := by
      have h1 : IsReal (G.mat u) := u.2.1
      rw [hu] at h1
      exact h1
    have e1 : (t • X).map (starRingEnd ℂ) = t • X.map (starRingEnd ℂ) := by
      ext i j; simp [Matrix.smul_apply, Complex.real_smul, Complex.conj_ofReal]
    have e2 : f (exp (t • X)) = exp (t • X) := by
      ext i j; exact hr i j
    rw [← e1, ← e2]
    exact (NormedSpace.map_exp f hf (t • X)).symm
  have d := exp_curve (X.map (starRingEnd ℂ))
  rw [hc] at d
  have e := d.unique (exp_curve X)
  intro i j
  exact congrFun (congrFun e i) j

/-- **Every generator of this group is a real combination of `A`, `B`, `C`.** -/
theorem lie_eq {X : M7} (h : X ∈ G.lie) :
    X = (X 0 1).re • A + (X 0 2).re • B + (X 1 2).re • C := by
  have hs : star X = -X := G.generates_skew h
  have hr := lie_real h
  have hE := lie_mul_E h
  have hcol : ∀ i j : Fin (6 + 1), 3 ≤ j.val → X i j = 0 := by
    intro i j hj
    have := congrFun (congrFun hE i) j
    simpa [E, Matrix.mul_diagonal, hj] using this
  have hskew : ∀ i j : Fin (6 + 1), X j i = -X i j := by
    intro i j
    have := congrFun (congrFun hs i) j
    simp only [Matrix.star_apply, Matrix.neg_apply, hr j i] at this
    exact this
  have hre : ∀ i j : Fin (6 + 1), ((X i j).re : ℂ) = X i j := fun i j =>
    Complex.conj_eq_iff_re.mp (hr i j)
  have hrow : ∀ i j : Fin (6 + 1), 3 ≤ i.val → X i j = 0 := by
    intro i j hi; rw [hskew j i, hcol j i hi, neg_zero]
  have hdiag : ∀ i : Fin (6 + 1), X i i = 0 := by
    intro i; have := hskew i i; linear_combination this / 2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A, B, C, hre, hcol, hrow, hdiag] <;>
    first
    | exact hcol _ _ (by decide)
    | exact hrow _ _ (by decide)
    | (rw [hskew]; try simp [hre])

/-! ### The bracket table and simplicity -/

lemma br_AB : A * B - B * A = -C := by simp [A, B, C, sub_mul, mul_sub]; abel
lemma br_AC : A * C - C * A = B := by simp [A, B, C, sub_mul, mul_sub]
lemma br_BC : B * C - C * B = -A := by simp [A, B, C, sub_mul, mul_sub]; abel
lemma br_BA : B * A - A * B = C := by rw [← neg_sub, br_AB, neg_neg]
lemma br_CA : C * A - A * C = -B := by rw [← neg_sub, br_AC]
lemma br_CB : C * B - B * C = A := by rw [← neg_sub, br_BC, neg_neg]

lemma C_ne_zero : C ≠ 0 := by
  intro h
  have := congrFun (congrFun h 1) 2
  simp [C] at this

/-- The bracket with a combination of the generators. -/
lemma ad_comb (X : M7) (a b c : ℝ) :
    X * (a • A + b • B + c • C) - (a • A + b • B + c • C) * X =
      a • (X * A - A * X) + b • (X * B - B * X) + c • (X * C - C * X) := by
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  module

lemma double_A (a b c : ℝ) :
    let Y := a • A + b • B + c • C
    Y + (A * (A * Y - Y * A) - (A * Y - Y * A) * A) = a • A := by
  intro Y
  have h1 : A * Y - Y * A = (0 : ℝ) • A + c • B + (-b) • C := by
    simp only [Y]; rw [ad_comb, sub_self, br_AB, br_AC]; module
  rw [h1, ad_comb, sub_self, br_AB, br_AC]
  simp only [Y]; module

lemma double_B (a b c : ℝ) :
    let Y := a • A + b • B + c • C
    Y + (B * (B * Y - Y * B) - (B * Y - Y * B) * B) = b • B := by
  intro Y
  have h1 : B * Y - Y * B = (-c) • A + (0 : ℝ) • B + a • C := by
    simp only [Y]; rw [ad_comb, sub_self, br_BA, br_BC]; module
  rw [h1, ad_comb, sub_self, br_BA, br_BC]
  simp only [Y]; module

lemma double_C (a b c : ℝ) :
    let Y := a • A + b • B + c • C
    Y + (C * (C * Y - Y * C) - (C * Y - Y * C) * C) = c • C := by
  intro Y
  have h1 : C * Y - Y * C = b • A + (-a) • B + (0 : ℝ) • C := by
    simp only [Y]; rw [ad_comb, sub_self, br_CA, br_CB]; module
  rw [h1, ad_comb, sub_self, br_CA, br_CB]
  simp only [Y]; module

/-- **The group is simple**: its Lie algebra is `so(3)`. -/
theorem isSimple : gauge.IsSimple := by
  unfold gauge GaugeGroup.IsSimple
  refine ⟨⟨A, A_mem, B, B_mem, ?_⟩, ?_⟩
  · show A * B - B * A ≠ 0
    rw [br_AB]; exact neg_ne_zero.mpr C_ne_zero
  · intro I hI hbr
    by_cases hbot : I = ⊥
    · exact Or.inl hbot
    right
    obtain ⟨Y, hY, hY0⟩ := (Submodule.ne_bot_iff I).mp hbot
    have hYe : Y = (Y 0 1).re • A + (Y 0 2).re • B + (Y 1 2).re • C := lie_eq (hI hY)
    set a := (Y 0 1).re
    set b := (Y 0 2).re
    set c := (Y 1 2).re
    have dbl : ∀ X ∈ G.lie, Y + (X * (X * Y - Y * X) - (X * Y - Y * X) * X) ∈ I := fun X hX =>
      I.add_mem hY (hbr X hX _ (hbr X hX Y hY))
    have haA : a • A ∈ I := by
      have e := double_A a b c
      simp only at e
      rw [← hYe] at e
      exact e ▸ dbl A A_mem
    have hbB : b • B ∈ I := by
      have e := double_B a b c
      simp only at e
      rw [← hYe] at e
      exact e ▸ dbl B B_mem
    have hcC : c • C ∈ I := by
      have e := double_C a b c
      simp only at e
      rw [← hYe] at e
      exact e ▸ dbl C C_mem
    have unsmul : ∀ (r : ℝ) (X : M7), r ≠ 0 → r • X ∈ I → X ∈ I := fun r X hr h => by
      have := I.smul_mem r⁻¹ h
      rwa [smul_smul, inv_mul_cancel₀ hr, one_smul] at this
    have hgens : A ∈ I ∧ B ∈ I ∧ C ∈ I := by
      by_cases ha : a = 0
      · by_cases hb : b = 0
        · by_cases hc : c = 0
          · exact absurd (by rw [hYe, ha, hb, hc]; simp) hY0
          · have hC := unsmul c C hc hcC
            have hB : B ∈ I := by have := hbr A A_mem C hC; rwa [br_AC] at this
            have hA : A ∈ I := by
              have := hbr B B_mem C hC; rw [br_BC] at this; exact I.neg_mem_iff.mp this
            exact ⟨hA, hB, hC⟩
        · have hB := unsmul b B hb hbB
          have hC : C ∈ I := by
            have := hbr A A_mem B hB; rw [br_AB] at this; exact I.neg_mem_iff.mp this
          have hA : A ∈ I := by have := hbr C C_mem B hB; rwa [br_CB] at this
          exact ⟨hA, hB, hC⟩
      · have hA := unsmul a A ha haA
        have hB : B ∈ I := by
          have := hbr C C_mem A hA; rw [br_CA] at this; exact I.neg_mem_iff.mp this
        have hC : C ∈ I := by have := hbr B B_mem A hA; rwa [br_BA] at this
        exact ⟨hA, hB, hC⟩
    obtain ⟨hA, hB, hC⟩ := hgens
    refine le_antisymm hI fun X hX => ?_
    rw [lie_eq hX]
    exact I.add_mem (I.add_mem (I.smul_mem _ hA) (I.smul_mem _ hB)) (I.smul_mem _ hC)

/-- **No scalar but the identity**: a scalar matrix `ω · 1` of the group has `ω = 1` (the last four coordinates
are fixed). -/
theorem scalar_eq_one (u : image) (ω : ℂ) (h : (u : M7) = ω • (1 : M7)) : ω = 1 := by
  have hfix : (u : M7) * E = E := u.2.2
  rw [h] at hfix
  have := congrFun (congrFun hfix 6) 6
  simpa [E, Matrix.mul_diagonal] using this

/-- **The trace of every element has real part at least one**: three entries of norm at most one, four equal to
one. -/
theorem one_le_re_trace (u : image) : 1 ≤ ((u : M7).trace).re := by
  have hfix : (u : M7) * E = E := u.2.2
  have hone : ∀ i : Fin (6 + 1), 3 ≤ i.val → (u : M7) i i = 1 := by
    intro i hi
    have := congrFun (congrFun hfix i) i
    simpa [E, Matrix.mul_diagonal, hi] using this
  have hlow : ∀ i : Fin (6 + 1), -1 ≤ ((u : M7) i i).re := by
    intro i
    have h1 := entry_norm_bound_of_unitary (u : Matrix.unitaryGroup (Fin (6 + 1)) ℂ).2 i i
    have h2 := Complex.abs_re_le_norm ((u : M7) i i)
    have h3 := neg_abs_le ((u : M7) i i).re
    linarith
  have hle : ∀ i : Fin (6 + 1), (if 3 ≤ i.val then (1 : ℝ) else -1) ≤ ((u : M7) i i).re := by
    intro i
    split_ifs with hi
    · rw [hone i hi, Complex.one_re]
    · exact hlow i
  calc (1 : ℝ) = ∑ i : Fin (6 + 1), (if 3 ≤ i.val then (1 : ℝ) else -1) := by
        norm_num [Fin.sum_univ_succ]
    _ ≤ ∑ i : Fin (6 + 1), ((u : M7) i i).re := Finset.sum_le_sum fun i _ => hle i
    _ = ((u : M7).trace).re := by simp [Matrix.trace, Complex.re_sum]

end YangMills.Centreless

/-! ## The doors that ask a centre or an area law of every simple group -/

namespace YangMills.Centreless

open MeasureTheory Filter
open YangMills.PlaquetteAngle YangMills.WilsonAreaLaw YangMills.FluxSectors YangMills.WilsonDoubling

/-- The full extraction order. -/
def fullOrder : YM.Extraction.Order := ⟨.full, ⟨id, strictMono_id⟩⟩

/-- The `(q + 1)`-th root of unity `χ(1) = e^{2πi/(q+1)}` is not one for `q ≥ 1`. -/
lemma chi_one_ne_one (q : ℕ) (hq : 1 ≤ q) : chi (q + 1) 1 ≠ 1 := by
  intro h
  have h0 : chi (q + 1) (1 : ZMod (q + 1)) = chi (q + 1) 0 := by rw [h, AddChar.map_zero_eq_one]
  have h1 : (1 : ZMod (q + 1)) = 0 := ZMod.injective_stdAddChar h0
  haveI : Fact (1 < q + 1) := ⟨by omega⟩
  exact one_ne_zero h1

/-- **A simple group with no scalar but the identity refutes `FamilyScalarCentreHalves`.** Their construction gives
the group a family with `Makes` and a `Final` (`YangMills.constructed`); the statement then asks for a scalar element
`ω · 1` with `ω = χ(1) ≠ 1`. -/
theorem not_familyScalarCentreHalves_of {g : GaugeGroup} (hg : g.IsSimple)
    (h : ∀ (z : g.image) (ω : ℂ), IsScalar z ω → ω = 1) : ¬ FamilyScalarCentreHalves := by
  intro H
  obtain ⟨C, -, hm, -, horders⟩ := YangMills.constructed.{0, 0} g hg 1 one_pos
  obtain ⟨q, S, F, -⟩ := horders fullOrder
  obtain ⟨D, ω, -, hz, hω, hq, -⟩ := H g hg C hm (fullOrder.refine q) S F
  have h1 := h D.z ω hz
  rw [hω] at h1
  exact chi_one_ne_one D.q hq h1

/-- **`FamilyScalarCentreHalves` is false**: `O(3) ⊕ 1₄` is simple and has no scalar but the identity. So the input
of `WilsonAreaLaw.jointExistenceWithGap_and_wilsonArea` does not hold. -/
theorem not_familyScalarCentreHalves : ¬ FamilyScalarCentreHalves :=
  not_familyScalarCentreHalves_of isSimple fun z ω hz => scalar_eq_one z ω hz

/-! ### Wilson loops of `O(3) ⊕ 1₄` -/

/-- Every normalised Wilson loop has norm at most one, for every gauge group. -/
theorem norm_walkWilson_le_one {H : YM.Gauge} {n : YM.Lattice.Side} (U : YM.Wilson.Config H n)
    (x : YM.Lattice.Site n) (w : YM.Lattice.Walk) : ‖walkWilson U x w‖ ≤ 1 := by
  unfold walkWilson
  have hd : (0 : ℝ) < H.repDim := by exact_mod_cast H.dimPos
  rw [norm_div, Complex.norm_natCast, div_le_one hd]
  set u := YM.Lattice.travel U x w
  have hu : H.mat u ∈ Matrix.unitaryGroup (Fin H.repDim) ℂ := u.val.property
  calc ‖(H.mat u).trace‖ ≤ ∑ i, ‖H.mat u i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin H.repDim, (1 : ℝ) := Finset.sum_le_sum fun i _ => entry_norm_bound_of_unitary hu i i
    _ = H.repDim := by simp

/-- **Every Wilson loop of `O(3) ⊕ 1₄` has real part at least `1/7`**, pointwise: the trace of every element of the
group has real part at least one (`one_le_re_trace`). -/
theorem re_walkWilson_ge {n : YM.Lattice.Side} (U : YM.Wilson.Config gauge.core n) (x : YM.Lattice.Site n)
    (w : YM.Lattice.Walk) : 1 / 7 ≤ (walkWilson U x w).re := by
  unfold walkWilson
  have h := one_le_re_trace (YM.Lattice.travel U x w)
  have e : ((gauge.core.repDim : ℕ) : ℂ) = ((7 : ℝ) : ℂ) := by
    show ((6 + 1 : ℕ) : ℂ) = _; norm_num
  rw [e, Complex.div_ofReal_re]
  exact div_le_div_of_nonneg_right h (by norm_num)

/-- **No area law for `O(3) ⊕ 1₄`**: in every Wilson law, every loop, at every coupling, has mean of norm at least
`1/7`. So no bound `K e^{−σA}` that tends to zero with the area `A` holds for it, in any plane, on any walk. -/
theorem norm_integral_walkWilson_ge (l : ℕ+) (β : ℝ) (x : YM.Lattice.Site l) (w : YM.Lattice.Walk) :
    1 / 7 ≤ ‖∫ U, walkWilson (G := gauge.core) (n := l) U x w ∂wilsonLaw gauge l β (coreHaar gauge)‖ := by
  haveI : IsProbabilityMeasure (coreHaar gauge) := inferInstanceAs (IsProbabilityMeasure gauge.core.probHaar)
  haveI := isProbabilityMeasure_wilsonLaw (g := gauge) (l := l) β (coreHaar gauge)
  have hc : Continuous fun U : YM.Wilson.Config gauge.core l => walkWilson U x w := by
    unfold walkWilson; fun_prop
  have hint : Integrable (fun U : Configuration gauge l => walkWilson (G := gauge.core) (n := l) U x w)
      (wilsonLaw gauge l β (coreHaar gauge)) :=
    Integrable.of_bound hc.measurable.aestronglyMeasurable 1
      (ae_of_all _ fun U => norm_walkWilson_le_one (H := gauge.core) (n := l) U x w)
  calc (1 : ℝ) / 7 = ∫ _U, (1 / 7 : ℝ) ∂wilsonLaw gauge l β (coreHaar gauge) := by simp
    _ ≤ ∫ U, (walkWilson (G := gauge.core) (n := l) U x w).re ∂wilsonLaw gauge l β (coreHaar gauge) :=
        integral_mono (integrable_const _) hint.re fun U => re_walkWilson_ge U x w
    _ = (∫ U, walkWilson (G := gauge.core) (n := l) U x w ∂wilsonLaw gauge l β (coreHaar gauge)).re :=
        integral_re hint
    _ ≤ _ := Complex.re_le_norm _

/-! ### The coarse area at the unit half-step -/

/-- The unit quaternion. -/
def unit : HalfBlock.Q4 := (1, 0, 0, 0)

lemma mul_unit (x : HalfBlock.Q4) : HalfBlock.mul unit x = x := by
  obtain ⟨a, b, c, d⟩ := x
  simp [HalfBlock.mul, unit]

lemma side_unit (n : ℕ) : side unit n = side unit 0 := by
  funext μ
  have h : HalfBlock.mul unit = id := funext mul_unit
  simp [side, h]

lemma coarseWalk_unit (n : ℕ) (k : Fin 6) : coarseWalk unit n k = coarseWalk unit 0 k := by
  simp only [coarseWalk, coarseWord, side_unit n]

lemma latticeArea_unit (n : ℕ) (k : Fin 6) : latticeArea unit n k = 1 := by
  have h : latticeArea unit n k = latticeArea unit 0 k := by simp only [latticeArea, side_unit n]
  rw [h]
  exact (by decide +kernel : ∀ k : Fin 6, latticeArea unit 0 k = 1) k

lemma mesh_le_one {H : YM.Gauge} (C : YM.Family H) (m : ℕ) : C.S.a m ≤ 1 := by
  unfold YM.Schedule.a
  exact inv_le_one_of_one_le₀ (by exact_mod_cast (C.S.denominator m).property)

/-- **The coarse area law holds at the unit half-step, for every family**: its loop is one plaquette of lattice area
one, and `|⟨W⟩| ≤ 1 ≤ e · e^{−a²}` since the mesh is at most one. -/
theorem familyCoarseArea_unit {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order) :
    FamilyCoarseArea C o unit := by
  refine ⟨1, Real.exp 1, one_pos, Real.exp_pos 1, Eventually.of_forall fun x y n k _ => ?_⟩
  haveI := isProbabilityMeasure_wilsonLaw (g := g) (l := C.side x.1 x.2) (C.beta x.1 x.2) (coreHaar g)
  have h1 := norm_integral_le_of_norm_le_const (μ := wilsonLaw g (C.side x.1 x.2) (C.beta x.1 x.2) (coreHaar g))
    (ae_of_all _ fun U => norm_walkWilson_le_one (H := g.core) (n := C.side x.1 x.2) U y (coarseWalk unit n k))
  rw [probReal_univ, mul_one] at h1
  refine h1.trans ?_
  rw [latticeArea_unit, areaLetter_one, tensionLetter, ← Real.exp_nat_mul, ← Real.exp_add]
  have ha := mesh_le_one C x.1
  have ha0 := (C.S.a_pos x.1).le
  apply Real.one_le_exp
  nlinarith

/-- **`FamilyCoarseAreaAll` holds**, at the unit half-step. -/
theorem familyCoarseAreaAll_holds : FamilyCoarseAreaAll :=
  fun _ _ C _ => ⟨fullOrder, unit, familyCoarseArea_unit C fullOrder⟩

/-- **The coarse-area door needs only its class-model input** (`jointExistenceWithGap_of_coarseArea` with its first
input discharged). -/
theorem jointExistenceWithGap_of_coarseClass (h : CoarseClassInput) : JointExistenceWithGap :=
  jointExistenceWithGap_of_coarseArea familyCoarseAreaAll_holds h

/-- At the unit half-step the coarse loops are small for every `ε`: no plaquette has physical area two. -/
theorem coarseSmall_unit {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order) (ε : ℝ) :
    CoarseSmall C o unit ε := by
  refine ⟨2, Eventually.of_forall fun x y n k _ hA => ?_⟩
  rw [latticeArea_unit] at hA
  have ha := mesh_le_one C x.1
  have ha0 := (C.S.a_pos x.1).le
  exfalso
  push_cast at hA
  nlinarith

/-- **What `CoarseClassInput` asks**: read at the unit half-step, where the coarse loops are small for every `ε`, it
gives class models of every family with link term below every `ε`. -/
theorem coarseClassInput_models (h : CoarseClassInput) {g : GaugeGroup} (hg : g.IsSimple) (C : YM.Family g.core)
    (hm : C.Makes) :
    ∃ (ι : Type) (_ : Fintype ι) (F : HalfStepFamily ι), F.Ramanujan ∧ 0 < F.kappa ∧ F.kappa < 1 ∧
      ∀ ε : ℝ, 0 < ε → ∃ M : ClassClock.ClassBlockModel C F, linkTerm g.core M.β ^ 2 ≤ ε := by
  obtain ⟨ι, hι, F, hR, hk0, hk1, hM⟩ := h g hg C hm
  exact ⟨ι, hι, F, hR, hk0, hk1, fun ε hε => hM fullOrder unit ε hε (coarseSmall_unit C fullOrder ε)⟩

end YangMills.Centreless
