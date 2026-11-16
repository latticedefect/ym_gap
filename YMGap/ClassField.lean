import YMGap.LatticeClasses

/-!
# A field over the lattice classes: what the bound carries to, and what it does not (2026-11-16)

Tom: "now carry it to the gauge field"; "why at 167?".

`YMGap/LatticeClasses.lean` proves the contraction for observables that see only the class of a lattice. This file
puts a field on the lattices and asks what the bound of Ramanujan and Deligne then says about observables of the
field.

## The setting

`FieldFamily F X`, over a family `F` of lattice classes with half-steps of norm `q`:

* for each class `i` a space `X i` of fields on a lattice of that class, and for each depth `n` of blocking a law
  `μ n i` on it;
* the `q + 1` half-steps of a lattice of class `i`, numbered by `Fin (q + 1)`: the half-step `s` lands on a lattice
  of class `target i s` (counted by the table of `F`: `count_eq`) and carries a field to a field there
  (`block i s`);
* `consistent`: each half-step carries the law of depth `n` to the law of depth `n + 1` of the class it lands on.

`step Φ` is the average over the half-steps of an observable `Φ` read on the blocked field: it takes an observable
of the coarser fields to an observable of the finer ones. `classMean n Φ` is the class profile of `Φ`: its mean in
the law of each class.

## What carries

* `step_class`: on an observable of the class, `step` is the walk of the family.
* **`classMean_step`**, `classMean_iterate`: for every bounded observable of the field, the class profile of its
  step is one step of the family's walk on its class profile. The walk of `LatticeClasses.lean` is what the block
  step does to class profiles.
* **`classProfile_contracts`**: with the bound, the variance over the classes of the class profile of every
  observable of the field is multiplied by at most `4q/(q + 1)²` at every half-step. How much the mean of an
  observable depends on the class of the lattice the field lives on dies at the rate of the thesis's gap.
  `wsum_classMean_step`: the mean over the whole family is kept.
* `level167_classProfile`, `level167_three_classProfile`: the same at level 167 with no hypothesis on the bound,
  with the constant `8/9` for the half-steps of norm 2 and `3/4` for the norm 3 (the strong sector of the thesis).

Nothing here depends on 167. The theorems are for every family; 167 is an instance because its tables and its
bounds are in `LatticeClasses.lean` (it is the level the thesis calls the vacuum level).

## What does not carry

* **`sqNorm_of_agree`**, `step_of_agree`: if an observable of the coarser fields reads the same value on all the
  `q + 1` blocked fields of every field, its step has the same total square norm: it loses nothing. So in this
  setting no contraction of the square norm of all observables of the field, by any constant below one, is a
  theorem. A blocking is made to keep the observables of long distances, and those are of this kind.

The bound controls the class profile of an observable. What is left of the observable, its fluctuation within a
class, it does not control.

## What is not here

* **A gauge theory.** No member of `FieldFamily` with a gauge field is constructed. `FieldFamily.passive` (one space
  and one law, left alone by the half-steps) only shows that the structure has members. The candidate block map is
  the quaternion half-step of `YMGap/HalfBlockKernel.lean` on `ℤ⁴`, which has one class.
* **The consistency of the laws.** `consistent` is a hypothesis of the structure. For a lattice gauge theory it
  says that blocking by any of the half-steps gives the same law on the coarser lattice of a class, at every depth.
  Nothing here or in the submission proves it for Wilson's theory.
* **The mass gap.** This file is about the dependence on the lattice class. It says nothing about decay in
  Euclidean time, and `WordLossContraction` is untouched.
* The splitting of the square norm of an observable into its class profile and its fluctuation, with the loss of
  each.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory Finset Filter

/-! ### The variance over the classes contracts with the walk -/

namespace Walk

variable {ι : Type*} [Fintype ι] (w : Walk ι)

lemma var_of_wsum_zero {u : ι → ℝ} (h : w.wsum u = 0) : w.var u = w.ip u u := by
  unfold var
  rw [h]
  simp

/-- Ward: the variance does not see a constant. -/
lemma var_add_const [Nonempty ι] (u : ι → ℝ) (a : ℝ) : w.var (fun i => u i + a) = w.var u := by
  have hT := w.total_pos.ne'
  unfold var
  rw [w.ip_add_const, w.wsum_add_const]
  field_simp
  ring

/-- **One step contracts the variance by `κ`**, for every observable. -/
theorem var_step_le [Nonempty ι] {κ : ℝ} (hc : w.Contracts κ) (u : ι → ℝ) :
    w.var (w.step u) ≤ κ * w.var u := by
  have hT := w.total_pos
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = -(w.wsum u) / w.total := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ι → ℝ, v = fun i => u i + a := ⟨_, rfl⟩
  have hvs : w.wsum v = 0 := by
    rw [hv, w.wsum_add_const, ha, div_mul_cancel₀ _ hT.ne']
    ring
  have e1 : w.var u = w.ip v v := by rw [← w.var_of_wsum_zero hvs, hv, w.var_add_const]
  have e2 : w.var (w.step u) = w.ip (w.step v) (w.step v) := by
    have e : w.step v = fun i => w.step u i + a := by
      rw [hv]
      exact funext (w.step_add_const u a)
    have hs : w.wsum (w.step v) = 0 := by rw [w.wsum_step]; exact hvs
    rw [← w.var_of_wsum_zero hs, e, w.var_add_const]
  rw [e1, e2]
  exact hc v hvs

theorem var_iterate_le [Nonempty ι] {κ : ℝ} (hκ0 : 0 ≤ κ) (hc : w.Contracts κ) (u : ι → ℝ) (k : ℕ) :
    w.var (w.step^[k] u) ≤ κ ^ k * w.var u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    calc w.var (w.step (w.step^[k] u)) ≤ κ * w.var (w.step^[k] u) := w.var_step_le hc _
      _ ≤ κ * (κ ^ k * w.var u) := mul_le_mul_of_nonneg_left ih hκ0
      _ = κ ^ k * κ * w.var u := by ring

end Walk

namespace HalfStepFamily

variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- A step of the family's walk on an observable of the class: the average over the half-steps. -/
lemma walk_step (u : ι → ℝ) (i : ι) :
    F.walk.step u i = (∑ j, (F.count i j : ℝ) * u j) / ((F.q : ℝ) + 1) := by
  show ∑ j, (F.count i j : ℝ) / ((F.q : ℝ) + 1) * u j = _
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

end HalfStepFamily

/-! ### A field over the classes -/

/-- **A field over a family of lattice classes.** For every class `i` a space `X i` of fields on a lattice of that
class, and for every depth `n` of blocking a law `μ n i` on it. Each lattice of class `i` has its `q + 1`
half-steps, numbered by `Fin (q + 1)`: the half-step `s` lands on a lattice of class `target i s` and carries a
field to a field there (`block i s`). `consistent`: every half-step carries the law of depth `n` to the law of
depth `n + 1` of the class it lands on. -/
structure FieldFamily {ι : Type*} [Fintype ι] [DecidableEq ι] (F : HalfStepFamily ι)
    (X : ι → Type*) [∀ i, MeasurableSpace (X i)] where
  μ : ℕ → ∀ i, Measure (X i)
  prob : ∀ n i, IsProbabilityMeasure (μ n i)
  target : ι → Fin (F.q + 1) → ι
  /-- The half-steps are counted by the family's table. -/
  count_eq : ∀ i j, (Finset.univ.filter fun s => target i s = j).card = F.count i j
  block : ∀ i s, X i → X (target i s)
  block_meas : ∀ i s, Measurable (block i s)
  consistent : ∀ n i s, (μ n i).map (block i s) = μ (n + 1) (target i s)

namespace FieldFamily

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : HalfStepFamily ι}
variable {X : ι → Type*} [∀ i, MeasurableSpace (X i)] (A : FieldFamily F X)

/-- **The step on an observable of the field**: the average, over the `q + 1` half-steps, of the observable read
on the blocked field. It takes an observable of the coarser fields to an observable of the finer ones. -/
def step (Φ : ∀ j, X j → ℝ) : ∀ i, X i → ℝ :=
  fun i U => (∑ s, Φ (A.target i s) (A.block i s U)) / ((F.q : ℝ) + 1)

/-- **The class profile of an observable** at depth `n`: its mean in the law of each class. -/
def classMean (n : ℕ) (Φ : ∀ j, X j → ℝ) : ι → ℝ := fun j => ∫ x, Φ j x ∂A.μ n j

/-- **The total square norm** at depth `n`: the class masses times the mean squares. -/
def sqNorm (n : ℕ) (Φ : ∀ j, X j → ℝ) : ℝ := ∑ i, F.mass i * ∫ x, Φ i x ^ 2 ∂A.μ n i

/-- A sum over the half-steps of a function of the class they land on, by the table. -/
lemma sum_target (i : ι) (g : ι → ℝ) :
    ∑ s, g (A.target i s) = ∑ j, (F.count i j : ℝ) * g j := by
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := A.target i) (f := fun s => g (A.target i s))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : ∀ s ∈ Finset.univ.filter (fun s => A.target i s = j), g (A.target i s) = g j :=
    fun s hs => by rw [(Finset.mem_filter.mp hs).2]
  rw [Finset.sum_congr rfl h, Finset.sum_const, A.count_eq i j, nsmul_eq_mul]

/-- **On an observable of the class the step is the walk of the family.** -/
theorem step_class (f : ι → ℝ) : A.step (fun j _ => f j) = fun i _ => F.walk.step f i := by
  funext i U
  show (∑ s, f (A.target i s)) / ((F.q : ℝ) + 1) = _
  rw [A.sum_target, F.walk_step]

lemma step_measurable {Φ : ∀ j, X j → ℝ} (hm : ∀ j, Measurable (Φ j)) (i : ι) :
    Measurable (A.step Φ i) :=
  (Finset.measurable_fun_sum _ fun s _ => (hm _).comp (A.block_meas i s)).div_const _

lemma step_bound {Φ : ∀ j, X j → ℝ} {C : ℝ} (hC : ∀ j x, |Φ j x| ≤ C) (i : ι) (U : X i) :
    |A.step Φ i U| ≤ C := by
  have hq : (0 : ℝ) < (F.q : ℝ) + 1 := by positivity
  unfold step
  rw [abs_div, abs_of_pos hq, div_le_iff₀ hq]
  calc |∑ s, Φ (A.target i s) (A.block i s U)|
      ≤ ∑ s, |Φ (A.target i s) (A.block i s U)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : Fin (F.q + 1), C := Finset.sum_le_sum fun s _ => hC _ _
    _ = C * ((F.q : ℝ) + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

lemma iterate_measurable (k : ℕ) {Φ : ∀ j, X j → ℝ} (hm : ∀ j, Measurable (Φ j)) (i : ι) :
    Measurable (A.step^[k] Φ i) := by
  induction k generalizing i with
  | zero => exact hm i
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact A.step_measurable ih i

lemma iterate_bound (k : ℕ) {Φ : ∀ j, X j → ℝ} {C : ℝ} (hC : ∀ j x, |Φ j x| ≤ C) (i : ι)
    (U : X i) : |A.step^[k] Φ i U| ≤ C := by
  induction k generalizing i with
  | zero => exact hC i U
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact A.step_bound ih i U

/-- **The class profile is carried by the walk of the family.** For a bounded observable of the field, the class
profile at depth `n` of its step is one step of the family's walk on its class profile at depth `n + 1`. -/
theorem classMean_step (n : ℕ) {Φ : ∀ j, X j → ℝ} (hm : ∀ j, Measurable (Φ j)) {C : ℝ}
    (hC : ∀ j x, |Φ j x| ≤ C) :
    A.classMean n (A.step Φ) = F.walk.step (A.classMean (n + 1) Φ) := by
  funext i
  haveI := A.prob n i
  have hint : ∀ s ∈ (Finset.univ : Finset (Fin (F.q + 1))),
      Integrable (fun U => Φ (A.target i s) (A.block i s U)) (A.μ n i) := fun s _ =>
    Integrable.of_bound ((hm _).comp (A.block_meas i s)).aestronglyMeasurable C
      (Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs]
        exact hC _ _)
  have hmap : ∀ s, ∫ U, Φ (A.target i s) (A.block i s U) ∂A.μ n i
      = A.classMean (n + 1) Φ (A.target i s) := fun s => by
    show _ = ∫ x, Φ (A.target i s) x ∂A.μ (n + 1) (A.target i s)
    rw [← A.consistent n i s,
      integral_map (A.block_meas i s).aemeasurable (hm _).aestronglyMeasurable]
  show ∫ U, (∑ s, Φ (A.target i s) (A.block i s U)) / ((F.q : ℝ) + 1) ∂A.μ n i = _
  rw [integral_div, integral_finsetSum _ hint, F.walk_step]
  congr 1
  rw [Finset.sum_congr rfl (fun s _ => hmap s)]
  exact A.sum_target i (A.classMean (n + 1) Φ)

/-- The class profile after `k` steps is `k` steps of the walk on the class profile `k` depths further. -/
theorem classMean_iterate (k n : ℕ) {Φ : ∀ j, X j → ℝ} (hm : ∀ j, Measurable (Φ j)) {C : ℝ}
    (hC : ∀ j x, |Φ j x| ≤ C) :
    A.classMean n (A.step^[k] Φ) = F.walk.step^[k] (A.classMean (n + k) Φ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      A.classMean_step n (A.iterate_measurable k hm) (A.iterate_bound k hC), ih (n + 1),
      show n + 1 + k = n + (k + 1) by omega]

/-- **The bound, carried to the field: the class profile of every observable contracts.** With the bound of
Ramanujan and Deligne for the family, the variance over the classes of the class profile of an observable of the
field is multiplied by at most `4q/(q + 1)²` at every half-step. -/
theorem classProfile_contracts [Nonempty ι] (h : F.Ramanujan) (k n : ℕ) {Φ : ∀ j, X j → ℝ}
    (hm : ∀ j, Measurable (Φ j)) {C : ℝ} (hC : ∀ j x, |Φ j x| ≤ C) :
    F.walk.var (A.classMean n (A.step^[k] Φ)) ≤ F.kappa ^ k * F.walk.var (A.classMean (n + k) Φ) := by
  rw [A.classMean_iterate k n hm hC]
  exact F.walk.var_iterate_le F.kappa_nonneg (F.contracts h) _ k

/-- The mean over the whole family is kept by the step. -/
theorem wsum_classMean_step (n : ℕ) {Φ : ∀ j, X j → ℝ} (hm : ∀ j, Measurable (Φ j)) {C : ℝ}
    (hC : ∀ j x, |Φ j x| ≤ C) :
    F.walk.wsum (A.classMean n (A.step Φ)) = F.walk.wsum (A.classMean (n + 1) Φ) := by
  rw [A.classMean_step n hm hC, F.walk.wsum_step]

/-- **What is not carried: an observable on which the half-steps agree loses nothing.** If the observable `Φ` of
the coarser fields reads the same value `Ψ i U` on all the `q + 1` blocked fields of every field `U`, its step is
`Ψ` and the total square norm of `Ψ` at depth `n` is that of `Φ` at depth `n + 1`. No contraction of the square
norm can hold for all observables of the field: a blocking is made to keep such observables. -/
theorem sqNorm_of_agree (n : ℕ) {Φ Ψ : ∀ j, X j → ℝ} (hm : ∀ j, Measurable (Φ j))
    (hag : ∀ i s U, Φ (A.target i s) (A.block i s U) = Ψ i U) :
    A.sqNorm n Ψ = A.sqNorm (n + 1) Φ := by
  obtain ⟨N, hN⟩ : ∃ N : ι → ℝ, N = fun j => ∫ x, Φ j x ^ 2 ∂A.μ (n + 1) j := ⟨_, rfl⟩
  have hq : (0 : ℝ) < (F.q : ℝ) + 1 := by positivity
  have h1 : ∀ i s, ∫ U, Ψ i U ^ 2 ∂A.μ n i = N (A.target i s) := fun i s => by
    have e : (fun U => Ψ i U ^ 2) = fun U => Φ (A.target i s) (A.block i s U) ^ 2 :=
      funext fun U => by rw [hag i s U]
    rw [e, hN]
    show _ = ∫ x, Φ (A.target i s) x ^ 2 ∂A.μ (n + 1) (A.target i s)
    rw [← A.consistent n i s,
      integral_map (A.block_meas i s).aemeasurable ((hm _).pow_const 2).aestronglyMeasurable]
  have h2 : ∀ i, ∫ U, Ψ i U ^ 2 ∂A.μ n i = F.walk.step N i := fun i => by
    have e : ∑ s, N (A.target i s) = ∑ _s : Fin (F.q + 1), ∫ U, Ψ i U ^ 2 ∂A.μ n i :=
      Finset.sum_congr rfl fun s _ => (h1 i s).symm
    rw [F.walk_step, ← A.sum_target i N, eq_div_iff hq.ne', e, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h3 : ∑ i, F.mass i * F.walk.step N i = ∑ i, F.mass i * N i := F.walk.wsum_step N
  calc A.sqNorm n Ψ = ∑ i, F.mass i * F.walk.step N i :=
        Finset.sum_congr rfl fun i _ => by rw [h2 i]
    _ = ∑ i, F.mass i * N i := h3
    _ = A.sqNorm (n + 1) Φ := by rw [hN]; rfl

theorem step_of_agree {Φ Ψ : ∀ j, X j → ℝ}
    (hag : ∀ i s U, Φ (A.target i s) (A.block i s U) = Ψ i U) : A.step Φ = Ψ := by
  funext i U
  have hq : (0 : ℝ) < (F.q : ℝ) + 1 := by positivity
  show (∑ s, Φ (A.target i s) (A.block i s U)) / ((F.q : ℝ) + 1) = Ψ i U
  rw [Finset.sum_congr rfl (fun s _ => hag i s U), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, div_eq_iff hq.ne']
  push_cast
  ring

end FieldFamily

/-! ### Level 167 -/

/-- **At level 167, for any field over the fifteen classes: the class profile of every observable contracts by
`8/9` at every half-step.** No hypothesis on the bound. -/
theorem level167_classProfile {X : Fin 15 → Type*} [∀ i, MeasurableSpace (X i)]
    (A : FieldFamily level167_two X) (k n : ℕ) {Φ : ∀ j, X j → ℝ} (hm : ∀ j, Measurable (Φ j))
    {C : ℝ} (hC : ∀ j x, |Φ j x| ≤ C) :
    level167_two.walk.var (A.classMean n (A.step^[k] Φ))
      ≤ (8 / 9) ^ k * level167_two.walk.var (A.classMean (n + k) Φ) := by
  have h := A.classProfile_contracts level167_two_ramanujan k n hm hC
  have e : level167_two.kappa = 8 / 9 := by
    unfold HalfStepFamily.kappa
    simp [level167_two]
    norm_num
  rwa [e] at h

/-- **At level 167, norm 3, for any field over the fifteen classes: the class profile of every observable
contracts by `3/4` at every half-step.** No hypothesis on the bound. -/
theorem level167_three_classProfile {X : Fin 15 → Type*} [∀ i, MeasurableSpace (X i)]
    (A : FieldFamily level167_three X) (k n : ℕ) {Φ : ∀ j, X j → ℝ} (hm : ∀ j, Measurable (Φ j))
    {C : ℝ} (hC : ∀ j x, |Φ j x| ≤ C) :
    level167_three.walk.var (A.classMean n (A.step^[k] Φ))
      ≤ (3 / 4) ^ k * level167_three.walk.var (A.classMean (n + k) Φ) := by
  have h := A.classProfile_contracts level167_three_ramanujan k n hm hC
  have e : level167_three.kappa = 3 / 4 := by
    unfold HalfStepFamily.kappa
    simp [level167_three]
    norm_num
  rwa [e] at h

/-! ### A field that the half-steps do not touch -/

/-- A field with one space and one law for every class and every depth, left alone by the half-steps. It shows
that the structure has members with a field; it is not a gauge field. -/
def FieldFamily.passive {ι : Type*} [Fintype ι] [DecidableEq ι] (F : HalfStepFamily ι)
    (target : ι → Fin (F.q + 1) → ι)
    (count_eq : ∀ i j, (Finset.univ.filter fun s => target i s = j).card = F.count i j)
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    FieldFamily F (fun _ => Ω) where
  μ := fun _ _ => P
  prob := fun _ _ => inferInstance
  target := target
  count_eq := count_eq
  block := fun _ _ => id
  block_meas := fun _ _ => measurable_id
  consistent := fun _ _ _ => Measure.map_id

end YangMills
