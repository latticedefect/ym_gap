import YMGap.MixedObservable

/-!
# The contraction over a family (2026-11-18)

Tom, 2026-11-18: "Yes, the contraction" (the second of the three pieces that the lower bound on the mixed
fourth responses of a family needs; `MixedObservable.lean`, "What is not here").

## Their contraction

`four_family_contraction` (`openai-math/lean/OAI/Probability/ClassicalON/FamilyAlgebra.lean`): for coefficients
that are numbers on the bonds, the sum over the pairs `(i, j)` of two families of the fifteen terms `four` at
`(p_i, q_i, r_j, s_j)` is the product of the two paired sums, plus eleven sums in which the families enter only
through the kernels `Σ_i p_i(e) q_i(l)` and `Σ_j r_j(e) s_j(l)`. `familyObservable_contraction`
(`FamilyBound.lean`) is this at `p = u`, `q = ū`, `r = ū`, `s = u`, for complex profiles `u_i`: the square of the
modulus of the paired current, plus the remainder in the kernel `T(e, l) = Σ_i u_i(e) conj(u_i(l))`.

## The same on the lattice

On the lattice the coefficient of a derivative of order `k` is not a number on a bond: it is a tensor over `k`
corners of plaquettes (`MixedObservable.ordw`). So the contraction is written for coefficient tensors.

* Section 1 (any commutative ring, any finite index set): `Coef` (the coefficient tensors `a`, `b`, `aa`, `ab`,
  `bb`, `aab`, `abb`, `aabb`), `lin1`, …, `lin4` (the forms they give), `four` (the fifteen terms), `paired`,
  `famKernel`, `remK` (the eleven sums, in two kernels). `remK_outer`: on kernels of rank one the eleven sums are
  the eleven terms. `remK_add_left`, `remK_add_right`: additive in each kernel.
  **`four_family_contraction`**:

    `Σ_i Σ_j four C (p_i) (q_i) (r_j) (s_j) = paired C p q · paired C r s + remK C (kernel p q) (kernel r s)`.

* Section 2: `expand1`, …, `expand4`: a function of one to four real functions on a finite set that is linear
  in each is the sum over the points of its values on the unit functions.
* Section 3 (the cell): the corners of the plaquettes `Cn`; `fld u C` (the field `u • C`), `dS φ` (the
  differences of a function on the links at the corners); `ordE_entry_add`, `ordE_entry_smul`; `g1`, …, `g4`
  (the forms of the energy in one to four speeds, symmetrised, with `−β`), linear in each speed.
  **`latC`**: the coefficient tensors of a configuration, the forms on the unit speeds.
  **`mixedObs_eq_four`**: the mixed observable of `MixedObservable.lean` is `four` on them, at the differences
  of the four functions.
* Section 4 (a family of pairs of real functions `(a_i, b_i)`, for the complex profiles `a_i + i b_i`):
  `mixedCObs` (the observable of `MixedWard.mixedC`), `mixedC_eq_mean`.
  **`family_contraction`**, at every configuration:

    `Σ_i Σ_j mixedCObs (a_i, b_i, a_j, b_j) = P_re² + P_im² + remK C T_re T_re + remK C T_im T_im`,

  where `P_re + i P_im` is the paired current of the family and `T_re + i T_im` its kernel
  (`pRe`, `pIm`, `kRe`, `kIm`): the real form of their `familyObservable_contraction`.
  **`family_mean`**: the sum over the pairs of the family of `MixedWard.mixedC` is the mean of the right side
  against the Wilson weight.

## What is not here

* **The eleven bounds** (their `norm_familyRemainder_le`): the means of `remK C T_re T_re` and
  `remK C T_im T_im` bounded by the Hilbert–Schmidt square of the kernel, with
  `CurrentMoment.current_moment` for the rows and `MixedObservable.abs_ordE_le` for the coefficient tensors.
  With them, and the square dropped, the lower bound on the sum of `mixedC` over the pairs of the family
  (their `fourth_family_lower`) follows; it is not written. (Same day, `RemainderBound.lean`: proved;
  `remK_mean_le`, `fourth_family_lower`, `family_response_lower`.)
* That the forms are continuous in the configuration, which the means of the eleven sums one at a time need.
  (Not needed in the end: the bound is in the currents, which `CurrentMoment.lean` has continuous.)

`FamilyBlockStart` is not reduced. No door uses this file.
-/

namespace YangMills

namespace FamilyContraction

open MeasureTheory

noncomputable section

/-! ### 1. The fifteen terms on coefficient tensors, and the contraction over a family -/

section algebra

variable {E : Type*} {I : Type*} {J : Type*} {𝕂 : Type*} [Fintype E] [Fintype I] [Fintype J]
  [CommRing 𝕂]

/-- **The coefficient tensors.** Two kinds of slots, `A` and `B`: `a`, `b` for one slot; `aa`, `ab`, `bb` for
two; `aab` (two `A`, one `B`), `abb` (one `A`, two `B`); `aabb`. The `A` slots come first. -/
structure Coef (E : Type*) (𝕂 : Type*) where
  a : E → 𝕂
  b : E → 𝕂
  aa : E → E → 𝕂
  ab : E → E → 𝕂
  bb : E → E → 𝕂
  aab : E → E → E → 𝕂
  abb : E → E → E → 𝕂
  aabb : E → E → E → E → 𝕂

/-- The form of one function. -/
def lin1 (c : E → 𝕂) (u : E → 𝕂) : 𝕂 := ∑ e, c e * u e

/-- The form of two functions. -/
def lin2 (c : E → E → 𝕂) (u w : E → 𝕂) : 𝕂 := ∑ e, ∑ e', c e e' * (u e * w e')

/-- The form of three functions. -/
def lin3 (c : E → E → E → 𝕂) (u w v : E → 𝕂) : 𝕂 :=
  ∑ e, ∑ e', ∑ l, c e e' l * (u e * w e' * v l)

/-- The form of four functions. -/
def lin4 (c : E → E → E → E → 𝕂) (u w v z : E → 𝕂) : 𝕂 :=
  ∑ e, ∑ e', ∑ l, ∑ l', c e e' l l' * (u e * w e' * v l * z l')

/-- The paired term of one function in an `A` slot and one in a `B` slot: the two blocks `{u} {v}` and
`{u, v}`. -/
def pairT (C : Coef E 𝕂) (u v : E → 𝕂) : 𝕂 := lin1 C.a u * lin1 C.b v + lin2 C.ab u v

/-- **The fifteen terms** (their `MixedAlgebra.four`), for `u`, `w` in the `A` slots and `v`, `z` in the `B`
slots: the product of the paired terms of `(u, v)` and `(w, z)`, which is four of them, and the other eleven. -/
def four (C : Coef E 𝕂) (u v w z : E → 𝕂) : 𝕂 :=
  pairT C u v * pairT C w z
    + lin2 C.aa u w * lin1 C.b v * lin1 C.b z
    + lin2 C.ab u z * lin1 C.b v * lin1 C.a w
    + lin2 C.ab w v * lin1 C.a u * lin1 C.b z
    + lin2 C.bb v z * lin1 C.a u * lin1 C.a w
    + lin2 C.aa u w * lin2 C.bb v z
    + lin2 C.ab u z * lin2 C.ab w v
    + lin3 C.aab u w v * lin1 C.b z
    + lin3 C.abb u v z * lin1 C.a w
    + lin3 C.aab u w z * lin1 C.b v
    + lin3 C.abb w v z * lin1 C.a u
    + lin4 C.aabb u w v z

/-- The paired sum of a family (their `paired`). -/
def paired (C : Coef E 𝕂) (p q : I → E → 𝕂) : 𝕂 := ∑ i, pairT C (p i) (q i)

/-- The kernel of rank one of two functions. -/
def outer (u v : E → 𝕂) : E → E → 𝕂 := fun e l => u e * v l

/-- **The kernel of a family** (their `kernel`): `Σ_i p_i(e) q_i(l)`. -/
def famKernel (p q : I → E → 𝕂) : E → E → 𝕂 := ∑ i, outer (p i) (q i)

/-! #### The eleven sums in two kernels -/

def r1 (C : Coef E 𝕂) (K1 K2 : E → E → 𝕂) : 𝕂 :=
  ∑ e, ∑ e', C.aa e e' * (lin1 C.b (K1 e) * lin1 C.b (K2 e'))

def r2 (C : Coef E 𝕂) (K1 K2 : E → E → 𝕂) : 𝕂 :=
  ∑ e, ∑ l', C.ab e l' * (lin1 C.b (K1 e) * lin1 C.a (fun e' => K2 e' l'))

def r3 (C : Coef E 𝕂) (K1 K2 : E → E → 𝕂) : 𝕂 :=
  ∑ e', ∑ l, C.ab e' l * (lin1 C.a (fun e => K1 e l) * lin1 C.b (K2 e'))

def r4 (C : Coef E 𝕂) (K1 K2 : E → E → 𝕂) : 𝕂 :=
  ∑ l, ∑ l', C.bb l l' * (lin1 C.a (fun e => K1 e l) * lin1 C.a (fun e' => K2 e' l'))

def r5 (C : Coef E 𝕂) (K1 K2 : E → E → 𝕂) : 𝕂 :=
  ∑ e, ∑ e', ∑ l, ∑ l', C.aa e e' * C.bb l l' * (K1 e l * K2 e' l')

def r6 (C : Coef E 𝕂) (K1 K2 : E → E → 𝕂) : 𝕂 :=
  ∑ e, ∑ l', ∑ e', ∑ l, C.ab e l' * C.ab e' l * (K1 e l * K2 e' l')

def r7 (C : Coef E 𝕂) (K1 K2 : E → E → 𝕂) : 𝕂 :=
  ∑ e, ∑ e', ∑ l, C.aab e e' l * (K1 e l * lin1 C.b (K2 e'))

def r8 (C : Coef E 𝕂) (K1 K2 : E → E → 𝕂) : 𝕂 :=
  ∑ e, ∑ l, ∑ l', C.abb e l l' * (K1 e l * lin1 C.a (fun e' => K2 e' l'))

def r9 (C : Coef E 𝕂) (K1 K2 : E → E → 𝕂) : 𝕂 :=
  ∑ e, ∑ e', ∑ l', C.aab e e' l' * (lin1 C.b (K1 e) * K2 e' l')

def r10 (C : Coef E 𝕂) (K1 K2 : E → E → 𝕂) : 𝕂 :=
  ∑ e', ∑ l, ∑ l', C.abb e' l l' * (lin1 C.a (fun e => K1 e l) * K2 e' l')

def r11 (C : Coef E 𝕂) (K1 K2 : E → E → 𝕂) : 𝕂 :=
  ∑ e, ∑ e', ∑ l, ∑ l', C.aabb e e' l l' * (K1 e l * K2 e' l')

/-- **The eleven sums in two kernels** (the remainder of their `four_family_contraction`). `K1 e l` has an `A`
slot at `e` and a `B` slot at `l`, for the first pair; `K2` the same for the second pair. A kernel enters
through its entries, through the forms `b` of its rows and through the forms `a` of its columns. -/
def remK (C : Coef E 𝕂) (K1 K2 : E → E → 𝕂) : 𝕂 :=
  r1 C K1 K2 + r2 C K1 K2 + r3 C K1 K2 + r4 C K1 K2 + r5 C K1 K2 + r6 C K1 K2 + r7 C K1 K2
    + r8 C K1 K2 + r9 C K1 K2 + r10 C K1 K2 + r11 C K1 K2

lemma lin1_row (c u v : E → 𝕂) (e : E) : lin1 c (outer u v e) = u e * lin1 c v := by
  show ∑ l, c l * (u e * v l) = u e * ∑ l, c l * v l
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

lemma lin1_col (c u v : E → 𝕂) (l : E) : lin1 c (fun e => outer u v e l) = lin1 c u * v l := by
  show ∑ e, c e * (u e * v l) = (∑ e, c e * u e) * v l
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

lemma sum2_mul_sum2g {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (x : α → β → 𝕂) (y : γ → δ → 𝕂) :
    (∑ i, ∑ j, x i j) * (∑ k, ∑ m, y k m) = ∑ i, ∑ j, ∑ k, ∑ m, x i j * y k m := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.mul_sum]

variable (C : Coef E 𝕂) (u v w z : E → 𝕂)

lemma r1_outer : r1 C (outer u v) (outer w z) = lin2 C.aa u w * lin1 C.b v * lin1 C.b z := by
  unfold r1
  simp only [lin1_row]
  simp only [lin2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
  ring

lemma r2_outer : r2 C (outer u v) (outer w z) = lin2 C.ab u z * lin1 C.b v * lin1 C.a w := by
  unfold r2
  simp only [lin1_row, lin1_col]
  simp only [lin2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun l' _ => ?_
  ring

lemma r3_outer : r3 C (outer u v) (outer w z) = lin2 C.ab w v * lin1 C.a u * lin1 C.b z := by
  unfold r3
  simp only [lin1_row, lin1_col]
  simp only [lin2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma r4_outer : r4 C (outer u v) (outer w z) = lin2 C.bb v z * lin1 C.a u * lin1 C.a w := by
  unfold r4
  simp only [lin1_col]
  simp only [lin2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
  ring

lemma r5_outer : r5 C (outer u v) (outer w z) = lin2 C.aa u w * lin2 C.bb v z := by
  unfold r5 lin2
  rw [sum2_mul_sum2g]
  simp only [outer]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ =>
    Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
  ring

lemma r6_outer : r6 C (outer u v) (outer w z) = lin2 C.ab u z * lin2 C.ab w v := by
  unfold r6 lin2
  rw [sum2_mul_sum2g]
  simp only [outer]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun l' _ =>
    Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma r7_outer : r7 C (outer u v) (outer w z) = lin3 C.aab u w v * lin1 C.b z := by
  unfold r7
  simp only [lin1_row]
  simp only [outer, lin3, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ =>
    Finset.sum_congr rfl fun l _ => ?_
  ring

lemma r8_outer : r8 C (outer u v) (outer w z) = lin3 C.abb u v z * lin1 C.a w := by
  unfold r8
  simp only [lin1_col]
  simp only [outer, lin3, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun l' _ => ?_
  ring

lemma r9_outer : r9 C (outer u v) (outer w z) = lin3 C.aab u w z * lin1 C.b v := by
  unfold r9
  simp only [lin1_row]
  simp only [outer, lin3, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ =>
    Finset.sum_congr rfl fun l' _ => ?_
  ring

lemma r10_outer : r10 C (outer u v) (outer w z) = lin3 C.abb w v z * lin1 C.a u := by
  unfold r10
  simp only [lin1_col]
  simp only [outer, lin3, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun l' _ => ?_
  ring

lemma r11_outer : r11 C (outer u v) (outer w z) = lin4 C.aabb u w v z := by
  unfold r11 lin4
  simp only [outer]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ =>
    Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
  ring

/-- **On kernels of rank one the eleven sums are the eleven terms.** -/
theorem remK_outer :
    remK C (outer u v) (outer w z)
      = lin2 C.aa u w * lin1 C.b v * lin1 C.b z
        + lin2 C.ab u z * lin1 C.b v * lin1 C.a w
        + lin2 C.ab w v * lin1 C.a u * lin1 C.b z
        + lin2 C.bb v z * lin1 C.a u * lin1 C.a w
        + lin2 C.aa u w * lin2 C.bb v z
        + lin2 C.ab u z * lin2 C.ab w v
        + lin3 C.aab u w v * lin1 C.b z
        + lin3 C.abb u v z * lin1 C.a w
        + lin3 C.aab u w z * lin1 C.b v
        + lin3 C.abb w v z * lin1 C.a u
        + lin4 C.aabb u w v z := by
  unfold remK
  rw [r1_outer, r2_outer, r3_outer, r4_outer, r5_outer, r6_outer, r7_outer, r8_outer, r9_outer,
    r10_outer, r11_outer]

/-- The fifteen terms are the product of the paired terms and the eleven sums on the kernels of rank one. -/
theorem four_eq : four C u v w z = pairT C u v * pairT C w z + remK C (outer u v) (outer w z) := by
  rw [remK_outer]
  unfold four
  ring

variable (K1 K1' K2 K2' : E → E → 𝕂)

theorem remK_add_left : remK C (K1 + K1') K2 = remK C K1 K2 + remK C K1' K2 := by
  unfold remK r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 lin1
  simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  ring

theorem remK_add_right : remK C K1 (K2 + K2') = remK C K1 K2 + remK C K1 K2' := by
  unfold remK r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 lin1
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

theorem remK_sub_left : remK C (K1 - K1') K2 = remK C K1 K2 - remK C K1' K2 := by
  unfold remK r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 lin1
  simp only [Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  ring

theorem remK_sub_right : remK C K1 (K2 - K2') = remK C K1 K2 - remK C K1 K2' := by
  unfold remK r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 lin1
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

lemma remK_zero_left : remK C 0 K2 = 0 := by
  unfold remK r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 lin1
  simp

lemma remK_zero_right : remK C K1 0 = 0 := by
  unfold remK r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 lin1
  simp

lemma remK_sum_left {ι : Type*} (s : Finset ι) (K : ι → E → E → 𝕂) :
    remK C (∑ i ∈ s, K i) K2 = ∑ i ∈ s, remK C (K i) K2 := by
  classical
  refine Finset.induction_on s ?_ (fun i s hi ih => ?_)
  · rw [Finset.sum_empty, Finset.sum_empty, remK_zero_left]
  · rw [Finset.sum_insert hi, Finset.sum_insert hi, remK_add_left, ih]

lemma remK_sum_right {ι : Type*} (s : Finset ι) (K : ι → E → E → 𝕂) :
    remK C K1 (∑ i ∈ s, K i) = ∑ i ∈ s, remK C K1 (K i) := by
  classical
  refine Finset.induction_on s ?_ (fun i s hi ih => ?_)
  · rw [Finset.sum_empty, Finset.sum_empty, remK_zero_right]
  · rw [Finset.sum_insert hi, Finset.sum_insert hi, remK_add_right, ih]

/-- **The contraction over a family** (their `four_family_contraction`, for coefficient tensors). The sum over
the pairs `(i, j)` of two families of the fifteen terms at `(p_i, q_i, r_j, s_j)` is the product of the two
paired sums, plus the eleven sums in the kernels of the two families. -/
theorem four_family_contraction (p q : I → E → 𝕂) (r s : J → E → 𝕂) :
    ∑ i, ∑ j, four C (p i) (q i) (r j) (s j)
      = paired C p q * paired C r s + remK C (famKernel p q) (famKernel r s) := by
  simp only [four_eq, Finset.sum_add_distrib]
  congr 1
  · unfold paired
    rw [Finset.sum_mul_sum]
  · unfold famKernel
    rw [remK_sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [remK_sum_right]

end algebra

/-! ### 2. A function that is linear in each of its arguments, on the unit functions -/

section expand

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The unit function at a point. -/
def unitE (e : E) : E → ℝ := fun j => if e = j then 1 else 0

lemma expand1 (F : (E → ℝ) → ℝ) (hadd : ∀ x y, F (x + y) = F x + F y)
    (hsmul : ∀ (c : ℝ) x, F (c • x) = c * F x) (u : E → ℝ) :
    F u = ∑ e, F (unitE e) * u e := by
  have h := LinearMap.pi_apply_eq_sum_univ
    ({ toFun := F
       map_add' := hadd
       map_smul' := fun c x => by
        rw [RingHom.id_apply, smul_eq_mul]
        exact hsmul c x } : (E → ℝ) →ₗ[ℝ] ℝ) u
  calc F u = ∑ e, u e • F (fun j => if e = j then 1 else 0) := h
    _ = ∑ e, F (unitE e) * u e := Finset.sum_congr rfl fun e _ => by
        rw [smul_eq_mul, mul_comm]
        rfl

lemma expand2 (F : (E → ℝ) → (E → ℝ) → ℝ)
    (a1 : ∀ x y w, F (x + y) w = F x w + F y w) (s1 : ∀ (c : ℝ) x w, F (c • x) w = c * F x w)
    (a2 : ∀ u x y, F u (x + y) = F u x + F u y) (s2 : ∀ u (c : ℝ) x, F u (c • x) = c * F u x)
    (u w : E → ℝ) : F u w = ∑ e, ∑ e', F (unitE e) (unitE e') * (u e * w e') := by
  rw [expand1 (fun x => F x w) (fun x y => a1 x y w) (fun c x => s1 c x w) u]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [expand1 (F (unitE e)) (a2 (unitE e)) (s2 (unitE e)) w, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e' _ => ?_
  ring

lemma expand3 (F : (E → ℝ) → (E → ℝ) → (E → ℝ) → ℝ)
    (a1 : ∀ x y w v, F (x + y) w v = F x w v + F y w v)
    (s1 : ∀ (c : ℝ) x w v, F (c • x) w v = c * F x w v)
    (a2 : ∀ u x y v, F u (x + y) v = F u x v + F u y v)
    (s2 : ∀ u (c : ℝ) x v, F u (c • x) v = c * F u x v)
    (a3 : ∀ u w x y, F u w (x + y) = F u w x + F u w y)
    (s3 : ∀ u w (c : ℝ) x, F u w (c • x) = c * F u w x) (u w v : E → ℝ) :
    F u w v = ∑ e, ∑ e', ∑ l, F (unitE e) (unitE e') (unitE l) * (u e * w e' * v l) := by
  rw [expand1 (fun x => F x w v) (fun x y => a1 x y w v) (fun c x => s1 c x w v) u]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [expand2 (F (unitE e)) (a2 (unitE e)) (s2 (unitE e)) (a3 (unitE e)) (s3 (unitE e)) w v]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma expand4 (F : (E → ℝ) → (E → ℝ) → (E → ℝ) → (E → ℝ) → ℝ)
    (a1 : ∀ x y w v z, F (x + y) w v z = F x w v z + F y w v z)
    (s1 : ∀ (c : ℝ) x w v z, F (c • x) w v z = c * F x w v z)
    (a2 : ∀ u x y v z, F u (x + y) v z = F u x v z + F u y v z)
    (s2 : ∀ u (c : ℝ) x v z, F u (c • x) v z = c * F u x v z)
    (a3 : ∀ u w x y z, F u w (x + y) z = F u w x z + F u w y z)
    (s3 : ∀ u w (c : ℝ) x z, F u w (c • x) z = c * F u w x z)
    (a4 : ∀ u w v x y, F u w v (x + y) = F u w v x + F u w v y)
    (s4 : ∀ u w v (c : ℝ) x, F u w v (c • x) = c * F u w v x) (u w v z : E → ℝ) :
    F u w v z
      = ∑ e, ∑ e', ∑ l, ∑ l',
          F (unitE e) (unitE e') (unitE l) (unitE l') * (u e * w e' * v l * z l') := by
  rw [expand1 (fun x => F x w v z) (fun x y => a1 x y w v z) (fun c x => s1 c x w v z) u]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [expand3 (F (unitE e)) (a2 (unitE e)) (s2 (unitE e)) (a3 (unitE e)) (s3 (unitE e))
    (a4 (unitE e)) (s4 (unitE e)) w v z]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun l' _ => ?_
  ring

end expand

/-! ### 3. The cell: the forms of the energy as coefficient tensors on the corners of the plaquettes -/

section cell

open scoped Matrix.Norms.L2Operator
open TwistCalculus CornerTwist PinnedStiffness CommutatorForm FourthWard CommutatorBound TwoSidedWard
open MixedWard MixedObservable

variable {g : GaugeGroup} {l : ℕ+}

/-- The corners of the plaquettes. -/
abbrev Cn (l : ℕ+) := (Site l × Directions) × Fin 4

/-- The field of matrices `u • C`: the speed `u` at each corner, along the axis `C`. -/
def fld (u : Cn l → ℝ) (C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) :
    Site l × Directions → Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ :=
  fun p i => u (p, i) • C

/-- The differences of a function on the links at the corners of the plaquettes: at each corner, between the
link after it and the link before it. -/
def dS (φ : Site l × Axis → ℝ) : Cn l → ℝ := fun e => φ (nextL e.1 e.2) - φ (prevL e.1 e.2)

lemma fld_add (u u' : Cn l → ℝ) (C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) :
    fld (u + u') C = fld u C + fld u' C := by
  funext p i
  show (u (p, i) + u' (p, i)) • C = u (p, i) • C + u' (p, i) • C
  rw [add_smul]

lemma fld_smul (c : ℝ) (u : Cn l → ℝ) (C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) :
    fld (c • u) C = c • fld u C := by
  funext p i
  show (c * u (p, i)) • C = c • (u (p, i) • C)
  rw [mul_smul]

/-- The four directions of `MixedObservable.lean` are the fields of the differences of the four functions. -/
lemma dirY_eq (A B : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (f gg h k : Site l × Axis → ℝ)
    (j : Fin 4) : dirY A B f gg h k j = fld (dS (fn4 f gg h k j)) (ax4 A B j) := rfl

variable (W : Configuration g l)

/-- The ordered form of the energy is additive in each entry. -/
theorem ordE_entry_add
    (L1 L2 : List (Site l × Directions → Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ))
    (X X' : Site l × Directions → Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) :
    ordE (L1 ++ (X + X') :: L2) W = ordE (L1 ++ X :: L2) W + ordE (L1 ++ X' :: L2) W := by
  unfold ordE
  simp only [List.map_append, List.map_cons, Pi.add_apply, ordw_entry_add]
  rw [← neg_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- And homogeneous. -/
theorem ordE_entry_smul
    (L1 L2 : List (Site l × Directions → Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)) (c : ℝ)
    (X : Site l × Directions → Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) :
    ordE (L1 ++ (c • X) :: L2) W = c * ordE (L1 ++ X :: L2) W := by
  unfold ordE
  simp only [List.map_append, List.map_cons, Pi.smul_apply, ordw_entry_smul]
  rw [mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

variable (D0 D1 D2 X X' : Site l × Directions → Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)
  (L : List (Site l × Directions → Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)) (c : ℝ)

lemma ordE_add0 : ordE ((X + X') :: L) W = ordE (X :: L) W + ordE (X' :: L) W :=
  ordE_entry_add W [] L X X'

lemma ordE_add1 : ordE (D0 :: (X + X') :: L) W = ordE (D0 :: X :: L) W + ordE (D0 :: X' :: L) W :=
  ordE_entry_add W [D0] L X X'

lemma ordE_add2 :
    ordE (D0 :: D1 :: (X + X') :: L) W
      = ordE (D0 :: D1 :: X :: L) W + ordE (D0 :: D1 :: X' :: L) W :=
  ordE_entry_add W [D0, D1] L X X'

lemma ordE_add3 :
    ordE (D0 :: D1 :: D2 :: (X + X') :: L) W
      = ordE (D0 :: D1 :: D2 :: X :: L) W + ordE (D0 :: D1 :: D2 :: X' :: L) W :=
  ordE_entry_add W [D0, D1, D2] L X X'

lemma ordE_smul0 : ordE ((c • X) :: L) W = c * ordE (X :: L) W := ordE_entry_smul W [] L c X

lemma ordE_smul1 : ordE (D0 :: (c • X) :: L) W = c * ordE (D0 :: X :: L) W :=
  ordE_entry_smul W [D0] L c X

lemma ordE_smul2 : ordE (D0 :: D1 :: (c • X) :: L) W = c * ordE (D0 :: D1 :: X :: L) W :=
  ordE_entry_smul W [D0, D1] L c X

lemma ordE_smul3 :
    ordE (D0 :: D1 :: D2 :: (c • X) :: L) W = c * ordE (D0 :: D1 :: D2 :: X :: L) W :=
  ordE_entry_smul W [D0, D1, D2] L c X

/-! #### The symmetrised forms of the energy in one to four speeds -/

/-- The form of two fields, symmetrised. -/
def S2 (W : Configuration g l)
    (E0 E1 : Site l × Directions → Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) : ℝ :=
  (ordE [E0, E1] W + ordE [E1, E0] W) / 2

/-- The form of three fields, symmetrised. -/
def S3 (W : Configuration g l)
    (E0 E1 E2 : Site l × Directions → Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) : ℝ :=
  (ordE [E0, E1, E2] W + ordE [E0, E2, E1] W + ordE [E1, E0, E2] W + ordE [E1, E2, E0] W
    + ordE [E2, E0, E1] W + ordE [E2, E1, E0] W) / 6

/-- The form of four fields, symmetrised. -/
def S4 (W : Configuration g l)
    (E0 E1 E2 E3 : Site l × Directions → Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) : ℝ :=
  (ordE [E0, E1, E2, E3] W + ordE [E0, E1, E3, E2] W + ordE [E0, E2, E1, E3] W
    + ordE [E0, E2, E3, E1] W + ordE [E0, E3, E1, E2] W + ordE [E0, E3, E2, E1] W
    + ordE [E1, E0, E2, E3] W + ordE [E1, E0, E3, E2] W + ordE [E1, E2, E0, E3] W
    + ordE [E1, E2, E3, E0] W + ordE [E1, E3, E0, E2] W + ordE [E1, E3, E2, E0] W
    + ordE [E2, E0, E1, E3] W + ordE [E2, E0, E3, E1] W + ordE [E2, E1, E0, E3] W
    + ordE [E2, E1, E3, E0] W + ordE [E2, E3, E0, E1] W + ordE [E2, E3, E1, E0] W
    + ordE [E3, E0, E1, E2] W + ordE [E3, E0, E2, E1] W + ordE [E3, E1, E0, E2] W
    + ordE [E3, E1, E2, E0] W + ordE [E3, E2, E0, E1] W + ordE [E3, E2, E1, E0] W) / 24

/-- **The form of the energy in one speed**, along the axis `C1`, with `−β`. -/
def g1 (β : ℝ) (C1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (W : Configuration g l)
    (u : Cn l → ℝ) : ℝ := -β * ordE [fld u C1] W

/-- In two speeds. -/
def g2 (β : ℝ) (C1 C2 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (W : Configuration g l)
    (u1 u2 : Cn l → ℝ) : ℝ := -β * S2 W (fld u1 C1) (fld u2 C2)

/-- In three speeds. -/
def g3 (β : ℝ) (C1 C2 C3 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (W : Configuration g l)
    (u1 u2 u3 : Cn l → ℝ) : ℝ := -β * S3 W (fld u1 C1) (fld u2 C2) (fld u3 C3)

/-- In four speeds. -/
def g4 (β : ℝ) (C1 C2 C3 C4 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (W : Configuration g l)
    (u1 u2 u3 u4 : Cn l → ℝ) : ℝ :=
  -β * S4 W (fld u1 C1) (fld u2 C2) (fld u3 C3) (fld u4 C4)

variable (β : ℝ) (C1 C2 C3 C4 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)

lemma g1_add (x y : Cn l → ℝ) : g1 β C1 W (x + y) = g1 β C1 W x + g1 β C1 W y := by
  simp only [g1, fld_add, ordE_add0]
  ring

lemma g1_smul (c : ℝ) (x : Cn l → ℝ) : g1 β C1 W (c • x) = c * g1 β C1 W x := by
  simp only [g1, fld_smul, ordE_smul0]
  ring

lemma g2_add1 (x y w : Cn l → ℝ) :
    g2 β C1 C2 W (x + y) w = g2 β C1 C2 W x w + g2 β C1 C2 W y w := by
  simp only [g2, S2, fld_add, ordE_add0, ordE_add1]
  ring

lemma g2_smul1 (c : ℝ) (x w : Cn l → ℝ) : g2 β C1 C2 W (c • x) w = c * g2 β C1 C2 W x w := by
  simp only [g2, S2, fld_smul, ordE_smul0, ordE_smul1]
  ring

lemma g2_add2 (u x y : Cn l → ℝ) :
    g2 β C1 C2 W u (x + y) = g2 β C1 C2 W u x + g2 β C1 C2 W u y := by
  simp only [g2, S2, fld_add, ordE_add0, ordE_add1]
  ring

lemma g2_smul2 (u : Cn l → ℝ) (c : ℝ) (x : Cn l → ℝ) :
    g2 β C1 C2 W u (c • x) = c * g2 β C1 C2 W u x := by
  simp only [g2, S2, fld_smul, ordE_smul0, ordE_smul1]
  ring

lemma g3_add1 (x y w v : Cn l → ℝ) :
    g3 β C1 C2 C3 W (x + y) w v = g3 β C1 C2 C3 W x w v + g3 β C1 C2 C3 W y w v := by
  simp only [g3, S3, fld_add, ordE_add0, ordE_add1, ordE_add2]
  ring

lemma g3_smul1 (c : ℝ) (x w v : Cn l → ℝ) :
    g3 β C1 C2 C3 W (c • x) w v = c * g3 β C1 C2 C3 W x w v := by
  simp only [g3, S3, fld_smul, ordE_smul0, ordE_smul1, ordE_smul2]
  ring

lemma g3_add2 (u x y v : Cn l → ℝ) :
    g3 β C1 C2 C3 W u (x + y) v = g3 β C1 C2 C3 W u x v + g3 β C1 C2 C3 W u y v := by
  simp only [g3, S3, fld_add, ordE_add0, ordE_add1, ordE_add2]
  ring

lemma g3_smul2 (u : Cn l → ℝ) (c : ℝ) (x v : Cn l → ℝ) :
    g3 β C1 C2 C3 W u (c • x) v = c * g3 β C1 C2 C3 W u x v := by
  simp only [g3, S3, fld_smul, ordE_smul0, ordE_smul1, ordE_smul2]
  ring

lemma g3_add3 (u w x y : Cn l → ℝ) :
    g3 β C1 C2 C3 W u w (x + y) = g3 β C1 C2 C3 W u w x + g3 β C1 C2 C3 W u w y := by
  simp only [g3, S3, fld_add, ordE_add0, ordE_add1, ordE_add2]
  ring

lemma g3_smul3 (u w : Cn l → ℝ) (c : ℝ) (x : Cn l → ℝ) :
    g3 β C1 C2 C3 W u w (c • x) = c * g3 β C1 C2 C3 W u w x := by
  simp only [g3, S3, fld_smul, ordE_smul0, ordE_smul1, ordE_smul2]
  ring

lemma g4_add1 (x y w v z : Cn l → ℝ) :
    g4 β C1 C2 C3 C4 W (x + y) w v z = g4 β C1 C2 C3 C4 W x w v z + g4 β C1 C2 C3 C4 W y w v z := by
  simp only [g4, S4, fld_add, ordE_add0, ordE_add1, ordE_add2, ordE_add3]
  ring

lemma g4_smul1 (c : ℝ) (x w v z : Cn l → ℝ) :
    g4 β C1 C2 C3 C4 W (c • x) w v z = c * g4 β C1 C2 C3 C4 W x w v z := by
  simp only [g4, S4, fld_smul, ordE_smul0, ordE_smul1, ordE_smul2, ordE_smul3]
  ring

lemma g4_add2 (u x y v z : Cn l → ℝ) :
    g4 β C1 C2 C3 C4 W u (x + y) v z = g4 β C1 C2 C3 C4 W u x v z + g4 β C1 C2 C3 C4 W u y v z := by
  simp only [g4, S4, fld_add, ordE_add0, ordE_add1, ordE_add2, ordE_add3]
  ring

lemma g4_smul2 (u : Cn l → ℝ) (c : ℝ) (x v z : Cn l → ℝ) :
    g4 β C1 C2 C3 C4 W u (c • x) v z = c * g4 β C1 C2 C3 C4 W u x v z := by
  simp only [g4, S4, fld_smul, ordE_smul0, ordE_smul1, ordE_smul2, ordE_smul3]
  ring

lemma g4_add3 (u w x y z : Cn l → ℝ) :
    g4 β C1 C2 C3 C4 W u w (x + y) z = g4 β C1 C2 C3 C4 W u w x z + g4 β C1 C2 C3 C4 W u w y z := by
  simp only [g4, S4, fld_add, ordE_add0, ordE_add1, ordE_add2, ordE_add3]
  ring

lemma g4_smul3 (u w : Cn l → ℝ) (c : ℝ) (x z : Cn l → ℝ) :
    g4 β C1 C2 C3 C4 W u w (c • x) z = c * g4 β C1 C2 C3 C4 W u w x z := by
  simp only [g4, S4, fld_smul, ordE_smul0, ordE_smul1, ordE_smul2, ordE_smul3]
  ring

lemma g4_add4 (u w v x y : Cn l → ℝ) :
    g4 β C1 C2 C3 C4 W u w v (x + y) = g4 β C1 C2 C3 C4 W u w v x + g4 β C1 C2 C3 C4 W u w v y := by
  simp only [g4, S4, fld_add, ordE_add0, ordE_add1, ordE_add2, ordE_add3]
  ring

lemma g4_smul4 (u w v : Cn l → ℝ) (c : ℝ) (x : Cn l → ℝ) :
    g4 β C1 C2 C3 C4 W u w v (c • x) = c * g4 β C1 C2 C3 C4 W u w v x := by
  simp only [g4, S4, fld_smul, ordE_smul0, ordE_smul1, ordE_smul2, ordE_smul3]
  ring

/-! #### The coefficient tensors of a configuration -/

variable (A B : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)

/-- **The coefficient tensors of a configuration**, on the corners of the plaquettes: the forms of the energy on
the unit speeds, along `A` in the `A` slots and along `B` in the `B` slots. -/
def latC : Coef (Cn l) ℝ where
  a := fun e => g1 β A W (unitE e)
  b := fun e => g1 β B W (unitE e)
  aa := fun e e' => g2 β A A W (unitE e) (unitE e')
  ab := fun e e' => g2 β A B W (unitE e) (unitE e')
  bb := fun e e' => g2 β B B W (unitE e) (unitE e')
  aab := fun e e' e'' => g3 β A A B W (unitE e) (unitE e') (unitE e'')
  abb := fun e e' e'' => g3 β A B B W (unitE e) (unitE e') (unitE e'')
  aabb := fun e e' e'' e''' => g4 β A A B B W (unitE e) (unitE e') (unitE e'') (unitE e''')

lemma lin1_a (u : Cn l → ℝ) : lin1 (latC W β A B).a u = g1 β A W u :=
  (expand1 (g1 β A W) (g1_add W β A) (g1_smul W β A) u).symm

lemma lin1_b (u : Cn l → ℝ) : lin1 (latC W β A B).b u = g1 β B W u :=
  (expand1 (g1 β B W) (g1_add W β B) (g1_smul W β B) u).symm

lemma lin2_aa (u w : Cn l → ℝ) : lin2 (latC W β A B).aa u w = g2 β A A W u w :=
  (expand2 (g2 β A A W) (g2_add1 W β A A) (g2_smul1 W β A A) (g2_add2 W β A A) (g2_smul2 W β A A)
    u w).symm

lemma lin2_ab (u v : Cn l → ℝ) : lin2 (latC W β A B).ab u v = g2 β A B W u v :=
  (expand2 (g2 β A B W) (g2_add1 W β A B) (g2_smul1 W β A B) (g2_add2 W β A B) (g2_smul2 W β A B)
    u v).symm

lemma lin2_bb (v z : Cn l → ℝ) : lin2 (latC W β A B).bb v z = g2 β B B W v z :=
  (expand2 (g2 β B B W) (g2_add1 W β B B) (g2_smul1 W β B B) (g2_add2 W β B B) (g2_smul2 W β B B)
    v z).symm

lemma lin3_aab (u w v : Cn l → ℝ) : lin3 (latC W β A B).aab u w v = g3 β A A B W u w v :=
  (expand3 (g3 β A A B W) (g3_add1 W β A A B) (g3_smul1 W β A A B) (g3_add2 W β A A B)
    (g3_smul2 W β A A B) (g3_add3 W β A A B) (g3_smul3 W β A A B) u w v).symm

lemma lin3_abb (u v z : Cn l → ℝ) : lin3 (latC W β A B).abb u v z = g3 β A B B W u v z :=
  (expand3 (g3 β A B B W) (g3_add1 W β A B B) (g3_smul1 W β A B B) (g3_add2 W β A B B)
    (g3_smul2 W β A B B) (g3_add3 W β A B B) (g3_smul3 W β A B B) u v z).symm

lemma lin4_aabb (u w v z : Cn l → ℝ) :
    lin4 (latC W β A B).aabb u w v z = g4 β A A B B W u w v z :=
  (expand4 (g4 β A A B B W) (g4_add1 W β A A B B) (g4_smul1 W β A A B B) (g4_add2 W β A A B B)
    (g4_smul2 W β A A B B) (g4_add3 W β A A B B) (g4_smul3 W β A A B B) (g4_add4 W β A A B B)
    (g4_smul4 W β A A B B) u w v z).symm

omit W in
/-- The fifteen terms of `MixedObservable.lean`, each block with its own `−β`. -/
lemma fourObs_blocks (β : ℝ) (a1 : Fin 4 → ℝ) (a2 : Fin 4 → Fin 4 → ℝ)
    (a3 : Fin 4 → Fin 4 → Fin 4 → ℝ) (a4 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    fourObs β a1 a2 a3 a4
      = -β * sym4 a4
        + -β * a1 0 * (-β * sym3 a3 1 2 3) + -β * a1 1 * (-β * sym3 a3 0 2 3)
        + -β * a1 2 * (-β * sym3 a3 0 1 3) + -β * a1 3 * (-β * sym3 a3 0 1 2)
        + -β * sym2 a2 0 1 * (-β * sym2 a2 2 3) + -β * sym2 a2 0 2 * (-β * sym2 a2 1 3)
        + -β * sym2 a2 0 3 * (-β * sym2 a2 1 2)
        + -β * a1 0 * (-β * a1 1) * (-β * sym2 a2 2 3) + -β * a1 0 * (-β * a1 2) * (-β * sym2 a2 1 3)
        + -β * a1 0 * (-β * a1 3) * (-β * sym2 a2 1 2) + -β * a1 1 * (-β * a1 2) * (-β * sym2 a2 0 3)
        + -β * a1 1 * (-β * a1 3) * (-β * sym2 a2 0 2) + -β * a1 2 * (-β * a1 3) * (-β * sym2 a2 0 1)
        + -β * a1 0 * (-β * a1 1) * (-β * a1 2) * (-β * a1 3) := by
  unfold fourObs
  ring

variable (f gg h k : Site l × Axis → ℝ)

/-- **The mixed observable is the fifteen terms on the coefficient tensors of the configuration**, at the
differences of the four functions: `f`, `h` in the `A` slots and `g`, `k` in the `B` slots. -/
theorem mixedObs_eq_four :
    mixedObs A B f gg h k β W = four (latC W β A B) (dS f) (dS gg) (dS h) (dS k) := by
  have hobs : mixedObs A B f gg h k β W
      = g4 β A A B B W (dS f) (dS h) (dS gg) (dS k)
        + g1 β A W (dS f) * g3 β A B B W (dS h) (dS gg) (dS k)
        + g1 β A W (dS h) * g3 β A B B W (dS f) (dS gg) (dS k)
        + g1 β B W (dS gg) * g3 β A A B W (dS f) (dS h) (dS k)
        + g1 β B W (dS k) * g3 β A A B W (dS f) (dS h) (dS gg)
        + g2 β A A W (dS f) (dS h) * g2 β B B W (dS gg) (dS k)
        + g2 β A B W (dS f) (dS gg) * g2 β A B W (dS h) (dS k)
        + g2 β A B W (dS f) (dS k) * g2 β A B W (dS h) (dS gg)
        + g1 β A W (dS f) * g1 β A W (dS h) * g2 β B B W (dS gg) (dS k)
        + g1 β A W (dS f) * g1 β B W (dS gg) * g2 β A B W (dS h) (dS k)
        + g1 β A W (dS f) * g1 β B W (dS k) * g2 β A B W (dS h) (dS gg)
        + g1 β A W (dS h) * g1 β B W (dS gg) * g2 β A B W (dS f) (dS k)
        + g1 β A W (dS h) * g1 β B W (dS k) * g2 β A B W (dS f) (dS gg)
        + g1 β B W (dS gg) * g1 β B W (dS k) * g2 β A A W (dS f) (dS h)
        + g1 β A W (dS f) * g1 β A W (dS h) * g1 β B W (dS gg) * g1 β B W (dS k) := by
    unfold mixedObs
    rw [fourObs_blocks]
    rfl
  rw [hobs]
  unfold four pairT
  simp only [lin1_a, lin1_b, lin2_aa, lin2_ab, lin2_bb, lin3_aab, lin3_abb, lin4_aabb]
  ring

end cell

/-! ### 4. A family of pairs of functions -/

section family

open scoped Matrix.Norms.L2Operator
open TwistCalculus CornerTwist PinnedStiffness CommutatorForm FourthWard CommutatorBound TwoSidedWard
open MixedWard MixedObservable

variable {g : GaugeGroup} {l : ℕ+}

variable (A B : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)

/-- The mixed observable against the Wilson weight. -/
def mW (β : ℝ) (f gg h k : Site l × Axis → ℝ) (W : Configuration g l) : ℝ :=
  mixedObs A B f gg h k β W * Real.exp (-β * wilsonEnergy W)

/-- **The observable of `MixedWard.mixedC`**: the real part of the mixed observable of `a + i b` and `c + i d`,
the combination of eight mixed observables of real functions. -/
def mixedCObs (a b c d : Site l × Axis → ℝ) (β : ℝ) (W : Configuration g l) : ℝ :=
  mixedObs A B a a c c β W + mixedObs A B b b c c β W + mixedObs A B a a d d β W
    + mixedObs A B b b d d β W + mixedObs A B b a d c β W - mixedObs A B b a c d β W
    - mixedObs A B a b d c β W + mixedObs A B a b c d β W

lemma mixedCObs_weight (a b c d : Site l × Axis → ℝ) (β : ℝ) :
    (fun W : Configuration g l => mixedCObs A B a b c d β W * Real.exp (-β * wilsonEnergy W))
      = fun W => mW A B β a a c c W + mW A B β b b c c W + mW A B β a a d d W + mW A B β b b d d W
          + mW A B β b a d c W - mW A B β b a c d W - mW A B β a b d c W + mW A B β a b c d W := by
  funext W
  unfold mixedCObs mW
  ring

variable (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (β : ℝ) (haar : Measure g.image)
  [IsProbabilityMeasure haar] (hA : A ∈ g.lieAlgebra) (hB : B ∈ g.lieAlgebra) (V : Configuration g l)

include hA hB in
lemma integrable_mW (f gg h k : Site l × Axis → ℝ) :
    Integrable (fun W : Configuration g l => mW A B β f gg h k W) (pinnedLaw Λ haar V) :=
  integrable_mixedObs A B f gg h k Λ β haar hA hB V

include hA hB in
lemma mixedR_mean_mW (f gg h k : Site l × Axis → ℝ) :
    mixedR A B Λ β haar V f gg h k = ∫ W, mW A B β f gg h k W ∂pinnedLaw Λ haar V :=
  mixedR_eq_mean A B f gg h k Λ β haar hA hB V

include hA hB in
/-- The observable of `mixedC` against the Wilson weight is integrable. -/
theorem integrable_mixedCObs (a b c d : Site l × Axis → ℝ) :
    Integrable (fun W : Configuration g l =>
      mixedCObs A B a b c d β W * Real.exp (-β * wilsonEnergy W)) (pinnedLaw Λ haar V) := by
  have I := integrable_mW A B Λ β haar hA hB V
  rw [mixedCObs_weight]
  exact ((((((I a a c c).add (I b b c c)).add (I a a d d)).add (I b b d d)).add (I b a d c)).sub
    (I b a c d)).sub (I a b d c) |>.add (I a b c d)

include hA hB in
/-- **`MixedWard.mixedC` is the mean of its observable** against the Wilson weight. -/
theorem mixedC_eq_mean (a b c d : Site l × Axis → ℝ) :
    mixedC A B Λ β haar V a b c d
      = ∫ W, mixedCObs A B a b c d β W * Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V := by
  have I := integrable_mW A B Λ β haar hA hB V
  have h2 : Integrable (fun W : Configuration g l => mW A B β a a c c W + mW A B β b b c c W)
      (pinnedLaw Λ haar V) := (I a a c c).add (I b b c c)
  have h3 : Integrable (fun W : Configuration g l =>
      mW A B β a a c c W + mW A B β b b c c W + mW A B β a a d d W) (pinnedLaw Λ haar V) :=
    h2.add (I a a d d)
  have h4 : Integrable (fun W : Configuration g l =>
      mW A B β a a c c W + mW A B β b b c c W + mW A B β a a d d W + mW A B β b b d d W)
      (pinnedLaw Λ haar V) := h3.add (I b b d d)
  have h5 : Integrable (fun W : Configuration g l =>
      mW A B β a a c c W + mW A B β b b c c W + mW A B β a a d d W + mW A B β b b d d W
        + mW A B β b a d c W) (pinnedLaw Λ haar V) := h4.add (I b a d c)
  have h6 : Integrable (fun W : Configuration g l =>
      mW A B β a a c c W + mW A B β b b c c W + mW A B β a a d d W + mW A B β b b d d W
        + mW A B β b a d c W - mW A B β b a c d W) (pinnedLaw Λ haar V) := h5.sub (I b a c d)
  have h7 : Integrable (fun W : Configuration g l =>
      mW A B β a a c c W + mW A B β b b c c W + mW A B β a a d d W + mW A B β b b d d W
        + mW A B β b a d c W - mW A B β b a c d W - mW A B β a b d c W) (pinnedLaw Λ haar V) :=
    h6.sub (I a b d c)
  rw [mixedCObs_weight, integral_add h7 (I a b c d), integral_sub h6 (I a b d c),
    integral_sub h5 (I b a c d), integral_add h4 (I b a d c), integral_add h3 (I b b d d),
    integral_add h2 (I a a d d), integral_add (I a a c c) (I b b c c)]
  unfold mixedC
  simp only [mixedR_mean_mW A B Λ β haar hA hB V]

/-! #### The family -/

variable {ι : Type*} [Fintype ι] (a b : ι → Site l × Axis → ℝ)

/-- **The real part of the kernel of the family** `u_i = d a_i + i d b_i`: of `Σ_i u_i(e) conj(u_i(e'))`. -/
def kRe : Cn l → Cn l → ℝ :=
  famKernel (fun i => dS (a i)) (fun i => dS (a i)) + famKernel (fun i => dS (b i)) (fun i => dS (b i))

/-- Its imaginary part. -/
def kIm : Cn l → Cn l → ℝ :=
  famKernel (fun i => dS (b i)) (fun i => dS (a i)) - famKernel (fun i => dS (a i)) (fun i => dS (b i))

/-- **The real part of the paired current of the family** (their `familyPaired`), at a configuration. -/
def pRe (β : ℝ) (W : Configuration g l) : ℝ :=
  paired (latC W β A B) (fun i => dS (a i)) (fun i => dS (a i))
    + paired (latC W β A B) (fun i => dS (b i)) (fun i => dS (b i))

/-- Its imaginary part. -/
def pIm (β : ℝ) (W : Configuration g l) : ℝ :=
  paired (latC W β A B) (fun i => dS (b i)) (fun i => dS (a i))
    - paired (latC W β A B) (fun i => dS (a i)) (fun i => dS (b i))

omit [DecidablePred (· ∈ Λ)] [IsProbabilityMeasure haar] in
/-- **The contraction over a family** (their `familyObservable_contraction`, in real and imaginary parts), at
every configuration. The sum over the pairs of the family of the observable of `mixedC` is the square of the
modulus of the paired current, plus the eleven sums on the real part of the kernel and on its imaginary
part. -/
theorem family_contraction (W : Configuration g l) :
    ∑ i, ∑ j, mixedCObs A B (a i) (b i) (a j) (b j) β W
      = pRe A B a b β W ^ 2 + pIm A B a b β W ^ 2
        + remK (latC W β A B) (kRe a b) (kRe a b) + remK (latC W β A B) (kIm a b) (kIm a b) := by
  have hm : ∀ f gg h k : Site l × Axis → ℝ,
      mixedObs A B f gg h k β W = four (latC W β A B) (dS f) (dS gg) (dS h) (dS k) :=
    fun f gg h k => mixedObs_eq_four W β A B f gg h k
  have c := fun p q r s : ι → Cn l → ℝ => four_family_contraction (latC W β A B) p q r s
  unfold mixedCObs
  simp only [hm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [c (fun i => dS (a i)) (fun i => dS (a i)) (fun i => dS (a i)) (fun i => dS (a i)),
    c (fun i => dS (b i)) (fun i => dS (b i)) (fun i => dS (a i)) (fun i => dS (a i)),
    c (fun i => dS (a i)) (fun i => dS (a i)) (fun i => dS (b i)) (fun i => dS (b i)),
    c (fun i => dS (b i)) (fun i => dS (b i)) (fun i => dS (b i)) (fun i => dS (b i)),
    c (fun i => dS (b i)) (fun i => dS (a i)) (fun i => dS (b i)) (fun i => dS (a i)),
    c (fun i => dS (b i)) (fun i => dS (a i)) (fun i => dS (a i)) (fun i => dS (b i)),
    c (fun i => dS (a i)) (fun i => dS (b i)) (fun i => dS (b i)) (fun i => dS (a i)),
    c (fun i => dS (a i)) (fun i => dS (b i)) (fun i => dS (a i)) (fun i => dS (b i))]
  unfold pRe pIm kRe kIm
  simp only [remK_add_left, remK_add_right, remK_sub_left, remK_sub_right]
  ring

include hA hB in
/-- **The sum over the pairs of the family of the mixed fourth responses is the mean of the square of the
paired current and the eleven sums in the kernel**, against the Wilson weight. -/
theorem family_mean :
    ∑ i, ∑ j, mixedC A B Λ β haar V (a i) (b i) (a j) (b j)
      = ∫ W, (pRe A B a b β W ^ 2 + pIm A B a b β W ^ 2
            + remK (latC W β A B) (kRe a b) (kRe a b) + remK (latC W β A B) (kIm a b) (kIm a b))
          * Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V := by
  have hI := fun i j => integrable_mixedCObs A B Λ β haar hA hB V (a i) (b i) (a j) (b j)
  simp only [mixedC_eq_mean A B Λ β haar hA hB V]
  calc ∑ i, ∑ j, ∫ W, mixedCObs A B (a i) (b i) (a j) (b j) β W * Real.exp (-β * wilsonEnergy W)
          ∂pinnedLaw Λ haar V
      = ∑ i, ∫ W, ∑ j, mixedCObs A B (a i) (b i) (a j) (b j) β W * Real.exp (-β * wilsonEnergy W)
          ∂pinnedLaw Λ haar V :=
        Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hI i j).symm
    _ = ∫ W, ∑ i, ∑ j, mixedCObs A B (a i) (b i) (a j) (b j) β W * Real.exp (-β * wilsonEnergy W)
          ∂pinnedLaw Λ haar V :=
        (integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j).symm
    _ = _ := integral_congr_ae (ae_of_all _ fun W => by
        show ∑ i, ∑ j, mixedCObs A B (a i) (b i) (a j) (b j) β W * Real.exp (-β * wilsonEnergy W)
          = (pRe A B a b β W ^ 2 + pIm A B a b β W ^ 2
              + remK (latC W β A B) (kRe a b) (kRe a b) + remK (latC W β A B) (kIm a b) (kIm a b))
            * Real.exp (-β * wilsonEnergy W)
        rw [← family_contraction A B β a b W]
        simp only [Finset.sum_mul])

end family

end

end FamilyContraction

end YangMills
