import YMGap.ClassField

/-!
# The class part and the fluctuation within a class (2026-11-16)

Tom: "All, 1a first" (item 1b of the list of 2026-11-16).

`YMGap/ClassField.lean` proves two things about a field over a family of lattice classes: the class profile of every
observable contracts with the bound of Ramanujan and Deligne (`classProfile_contracts`), and an observable that
reads the same value on all the blocked fields loses nothing (`sqNorm_of_agree`). Its header lists as not done "the
splitting of the square norm of an observable into its class profile and its fluctuation, with the loss of each".
This file does that splitting.

## The splitting

For an observable `Φ` of the field at depth `n`:

* `classVar n Φ j = ∫ (Φ_j − ⟨Φ_j⟩)² dμ_{n,j}`: its variance in the law of the class `j`;
* `within n Φ = Σ_j m_j · classVar n Φ j`: **the fluctuation within the classes**;
* `between n Φ`: the variance over the classes of its class profile, `F.walk.var (classMean n Φ)`: **the class part**;
* `totalVar n Φ`: the total square norm (`sqNorm`) with the square of the mean over the whole family removed.

**`totalVar_eq`**: `totalVar = within + between` (the law of total variance for the family).

## The loss of each part in one half-step

* **`between_step_le`**: with the bound, `between n (step Φ) ≤ 4q/(q+1)² · between (n+1) Φ`.
* **`classVar_step_le`**, **`within_step_le`**: with no hypothesis, `within n (step Φ) ≤ within (n+1) Φ`. The
  variance of the average over the half-steps is at most the average of the variances (pointwise
  `(Σ_s Z_s/(q+1))² ≤ Σ_s Z_s²/(q+1)`), each half-step carries the variance in the law of its class to the variance in
  the law of the class it lands on (`consistent`), and the masses are kept by the walk.
* **`totalVar_step_le`**: so `totalVar n (step Φ) ≤ 4q/(q+1)² · between (n+1) Φ + within (n+1) Φ`.
  `level167_totalVar_step_le` (`8/9`), `level167_three_totalVar_step_le` (`3/4`), with no hypothesis on the bound.

## What the bound does not reach

* **`classVar_of_agree`**, **`within_of_agree`**: for an observable `Ψ` on which the half-steps agree (`Ψ_i(U)` is
  `Φ` read on every blocked field of `U`), `within n Ψ = within (n+1) Φ` exactly. The fluctuation within the classes
  is kept, while its class part contracts. This is `sqNorm_of_agree` part by part.

So the bound of Ramanujan and Deligne contracts the class part of every observable of the field and nothing else.
A contraction of the fluctuation within a class has to come from the field's own law; it is not a consequence of the
lattice classes.

## What is not here

* A gauge theory on the classes (the members of `FieldFamily` with a gauge field are the business of the half-step
  kernel, item 2 of the same list).
* Any contraction of `within`. `within_step_le` is the inequality `≤ 1`, and `within_of_agree` shows it is attained.
* Anything in Euclidean time. The step here is a blocking; `WordLossContraction` is untouched.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory Finset Filter

namespace FieldFamily

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : HalfStepFamily ι}
variable {X : ι → Type*} [∀ i, MeasurableSpace (X i)] (A : FieldFamily F X)

/-! ### The parts -/

/-- The variance of an observable in the law of the class `j` at depth `n`. -/
def classVar (n : ℕ) (Φ : ∀ j, X j → ℝ) (j : ι) : ℝ :=
  ∫ x, (Φ j x - A.classMean n Φ j) ^ 2 ∂A.μ n j

/-- **The fluctuation within the classes**: the class masses times the variances in each class. -/
def within (n : ℕ) (Φ : ∀ j, X j → ℝ) : ℝ := ∑ i, F.mass i * A.classVar n Φ i

/-- **The class part**: the variance over the classes of the class profile. -/
def between (n : ℕ) (Φ : ∀ j, X j → ℝ) : ℝ := F.walk.var (A.classMean n Φ)

/-- The total square norm with the square of the mean over the family removed. -/
def totalVar (n : ℕ) (Φ : ∀ j, X j → ℝ) : ℝ :=
  A.sqNorm n Φ - F.walk.wsum (A.classMean n Φ) ^ 2 / F.walk.total

omit [DecidableEq ι] in
lemma walk_π : F.walk.π = F.mass := rfl

lemma integrable_of_bound {n : ℕ} {j : ι} {f : X j → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable f (A.μ n j) := by
  haveI := A.prob n j
  exact Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact hC x)

lemma integrable_sq_sub {n : ℕ} {j : ι} {f : X j → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (c : ℝ) : Integrable (fun x => (f x - c) ^ 2) (A.μ n j) :=
  A.integrable_of_bound ((hf.sub_const c).pow_const 2) (C := (C + |c|) ^ 2) fun x => by
    rw [abs_pow]
    have h1 : |f x - c| ≤ C + |c| := (abs_sub _ _).trans (by linarith [hC x])
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2

/-- The variance is the mean square minus the square of the mean. -/
lemma classVar_eq (n : ℕ) {Φ : ∀ j, X j → ℝ} (hm : ∀ j, Measurable (Φ j)) {C : ℝ} (hC : ∀ j x, |Φ j x| ≤ C)
    (j : ι) : A.classVar n Φ j = ∫ x, Φ j x ^ 2 ∂A.μ n j - A.classMean n Φ j ^ 2 := by
  haveI := A.prob n j
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = A.classMean n Φ j := ⟨_, rfl⟩
  have hi : Integrable (Φ j) (A.μ n j) := A.integrable_of_bound (hm j) (hC j)
  have hi2 : Integrable (fun x => Φ j x ^ 2) (A.μ n j) := by
    have h := A.integrable_sq_sub (n := n) (hm j) (hC j) 0
    simpa using h
  have hiM : Integrable (fun x => 2 * M * Φ j x) (A.μ n j) := hi.const_mul _
  have hd : Integrable (fun x => Φ j x ^ 2 - 2 * M * Φ j x) (A.μ n j) := hi2.sub hiM
  have e : ∀ x, (Φ j x - M) ^ 2 = (Φ j x ^ 2 - 2 * M * Φ j x) + M ^ 2 := fun x => by ring
  unfold classVar
  rw [← hM]
  simp_rw [e]
  rw [integral_add hd (integrable_const _), integral_sub hi2 hiM, integral_const_mul, integral_const]
  have hmean : ∫ x, Φ j x ∂A.μ n j = M := by rw [hM]; rfl
  rw [hmean]
  simp
  ring

/-- **The law of total variance for the family: `totalVar = within + between`.** -/
theorem totalVar_eq (n : ℕ) {Φ : ∀ j, X j → ℝ} (hm : ∀ j, Measurable (Φ j)) {C : ℝ}
    (hC : ∀ j x, |Φ j x| ≤ C) : A.totalVar n Φ = A.within n Φ + A.between n Φ := by
  unfold totalVar within between Walk.var Walk.ip sqNorm
  simp_rw [A.classVar_eq n hm hC]
  rw [walk_π]
  simp only [mul_sub, Finset.sum_sub_distrib]
  have e : ∑ i, F.mass i * A.classMean n Φ i ^ 2 = ∑ i, F.mass i * (A.classMean n Φ i * A.classMean n Φ i) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  ring

/-! ### The class part contracts -/

/-- **With the bound, the class part contracts by `4q/(q + 1)²` in one half-step.** -/
theorem between_step_le [Nonempty ι] (h : F.Ramanujan) (n : ℕ) {Φ : ∀ j, X j → ℝ}
    (hm : ∀ j, Measurable (Φ j)) {C : ℝ} (hC : ∀ j x, |Φ j x| ≤ C) :
    A.between n (A.step Φ) ≤ F.kappa * A.between (n + 1) Φ := by
  unfold between
  rw [A.classMean_step n hm hC]
  exact F.walk.var_step_le (F.contracts h) _

/-! ### The fluctuation within a class does not grow -/

/-- **The variance in a class of the step is at most the walk's average of the variances it lands on.** -/
theorem classVar_step_le (n : ℕ) {Φ : ∀ j, X j → ℝ} (hm : ∀ j, Measurable (Φ j)) {C : ℝ}
    (hC : ∀ j x, |Φ j x| ≤ C) (i : ι) :
    A.classVar n (A.step Φ) i ≤ F.walk.step (A.classVar (n + 1) Φ) i := by
  haveI := A.prob n i
  have hN : (0 : ℝ) < (F.q : ℝ) + 1 := by positivity
  -- the mean of the step is the average of the means it lands on
  have hmean : A.classMean n (A.step Φ) i =
      (∑ s, A.classMean (n + 1) Φ (A.target i s)) / ((F.q : ℝ) + 1) := by
    rw [A.classMean_step n hm hC, F.walk_step, A.sum_target]
  -- the deviations of the blocked observables
  obtain ⟨Z, hZ⟩ : ∃ Z : Fin (F.q + 1) → X i → ℝ,
      Z = fun s U => Φ (A.target i s) (A.block i s U) - A.classMean (n + 1) Φ (A.target i s) := ⟨_, rfl⟩
  have hpt : ∀ U, (A.step Φ i U - A.classMean n (A.step Φ) i) ^ 2 ≤
      (∑ s, Z s U ^ 2) / ((F.q : ℝ) + 1) := by
    intro U
    have e : A.step Φ i U - A.classMean n (A.step Φ) i = (∑ s, Z s U) / ((F.q : ℝ) + 1) := by
      rw [hmean, hZ]
      unfold step
      rw [← sub_div, ← Finset.sum_sub_distrib]
    rw [e, div_pow, div_le_div_iff₀ (by positivity) hN]
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (F.q + 1)))) (f := fun s => Z s U)
    rw [Finset.card_univ, Fintype.card_fin] at hcs
    push_cast at hcs
    nlinarith [hcs, sq_nonneg (∑ s, Z s U)]
  -- each half-step carries the variance to the class it lands on
  have hZint : ∀ s, Integrable (fun U => Z s U ^ 2) (A.μ n i) := fun s => by
    rw [hZ]
    exact A.integrable_sq_sub ((hm _).comp (A.block_meas i s)) (fun U => hC _ _) _
  have hZs : ∀ s, ∫ U, Z s U ^ 2 ∂A.μ n i = A.classVar (n + 1) Φ (A.target i s) := fun s => by
    rw [hZ]
    unfold classVar
    rw [← A.consistent n i s,
      integral_map (A.block_meas i s).aemeasurable
        (((hm _).sub_const _).pow_const 2).aestronglyMeasurable]
  have hR : Integrable (fun U => (∑ s, Z s U ^ 2) / ((F.q : ℝ) + 1)) (A.μ n i) :=
    (integrable_finsetSum _ fun s _ => hZint s).div_const _
  calc A.classVar n (A.step Φ) i
      = ∫ U, (A.step Φ i U - A.classMean n (A.step Φ) i) ^ 2 ∂A.μ n i := rfl
    _ ≤ ∫ U, (∑ s, Z s U ^ 2) / ((F.q : ℝ) + 1) ∂A.μ n i :=
        integral_mono_of_nonneg (Eventually.of_forall fun U => sq_nonneg _) hR
          (Eventually.of_forall hpt)
    _ = (∑ s, A.classVar (n + 1) Φ (A.target i s)) / ((F.q : ℝ) + 1) := by
        rw [integral_div, integral_finsetSum _ fun s _ => hZint s]
        simp_rw [hZs]
    _ = F.walk.step (A.classVar (n + 1) Φ) i := by
        rw [F.walk_step, A.sum_target]

/-- **The fluctuation within the classes does not grow in a half-step.** No hypothesis. -/
theorem within_step_le (n : ℕ) {Φ : ∀ j, X j → ℝ} (hm : ∀ j, Measurable (Φ j)) {C : ℝ}
    (hC : ∀ j x, |Φ j x| ≤ C) : A.within n (A.step Φ) ≤ A.within (n + 1) Φ := by
  unfold within
  calc ∑ i, F.mass i * A.classVar n (A.step Φ) i
      ≤ ∑ i, F.mass i * F.walk.step (A.classVar (n + 1) Φ) i :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (A.classVar_step_le n hm hC i) (F.mass_pos i).le
    _ = ∑ i, F.mass i * A.classVar (n + 1) Φ i := F.walk.wsum_step _

/-- **One half-step: the class part contracts, the fluctuation does not grow.** -/
theorem totalVar_step_le [Nonempty ι] (h : F.Ramanujan) (n : ℕ) {Φ : ∀ j, X j → ℝ}
    (hm : ∀ j, Measurable (Φ j)) {C : ℝ} (hC : ∀ j x, |Φ j x| ≤ C) :
    A.totalVar n (A.step Φ) ≤ F.kappa * A.between (n + 1) Φ + A.within (n + 1) Φ := by
  rw [A.totalVar_eq n (A.step_measurable hm) (A.step_bound hC)]
  linarith [A.between_step_le h n hm hC, A.within_step_le n hm hC]

/-! ### What the bound does not reach -/

/-- For an observable on which the half-steps agree, its variance in a class is the variance of `Φ` in the class
that any half-step lands on. -/
theorem classVar_of_agree (n : ℕ) {Φ Ψ : ∀ j, X j → ℝ} (hm : ∀ j, Measurable (Φ j))
    (hag : ∀ i s U, Φ (A.target i s) (A.block i s U) = Ψ i U) (i : ι) (s : Fin (F.q + 1)) :
    A.classVar n Ψ i = A.classVar (n + 1) Φ (A.target i s) := by
  have e : Ψ i = fun U => Φ (A.target i s) (A.block i s U) := funext fun U => (hag i s U).symm
  have hmean : A.classMean n Ψ i = A.classMean (n + 1) Φ (A.target i s) := by
    unfold classMean
    rw [e, ← A.consistent n i s, integral_map (A.block_meas i s).aemeasurable (hm _).aestronglyMeasurable]
  unfold classVar
  rw [hmean, e, ← A.consistent n i s,
    integral_map (A.block_meas i s).aemeasurable (((hm _).sub_const _).pow_const 2).aestronglyMeasurable]

/-- **The fluctuation of an agreeing observable is kept exactly**: `within n Ψ = within (n + 1) Φ`. -/
theorem within_of_agree (n : ℕ) {Φ Ψ : ∀ j, X j → ℝ} (hm : ∀ j, Measurable (Φ j))
    (hag : ∀ i s U, Φ (A.target i s) (A.block i s U) = Ψ i U) :
    A.within n Ψ = A.within (n + 1) Φ := by
  have hN : (0 : ℝ) < (F.q : ℝ) + 1 := by positivity
  have h1 : ∀ i, A.classVar n Ψ i = F.walk.step (A.classVar (n + 1) Φ) i := fun i => by
    rw [F.walk_step, ← A.sum_target, eq_div_iff hN.ne']
    rw [Finset.sum_congr rfl fun s _ => (A.classVar_of_agree n hm hag i s).symm, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  unfold within
  simp_rw [h1]
  exact F.walk.wsum_step _

end FieldFamily

/-! ### Level 167 -/

/-- **At level 167, norm 2: one half-step contracts the class part by `8/9` and does not increase the fluctuation.**
No hypothesis on the bound. -/
theorem level167_totalVar_step_le {X : Fin 15 → Type*} [∀ i, MeasurableSpace (X i)]
    (A : FieldFamily level167_two X) (n : ℕ) {Φ : ∀ j, X j → ℝ} (hm : ∀ j, Measurable (Φ j))
    {C : ℝ} (hC : ∀ j x, |Φ j x| ≤ C) :
    A.totalVar n (A.step Φ) ≤ 8 / 9 * A.between (n + 1) Φ + A.within (n + 1) Φ := by
  have h := A.totalVar_step_le level167_two_ramanujan n hm hC
  have e : level167_two.kappa = 8 / 9 := by
    unfold HalfStepFamily.kappa
    simp [level167_two]
    norm_num
  rwa [e] at h

/-- **At level 167, norm 3: the class part contracts by `3/4`.** No hypothesis on the bound. -/
theorem level167_three_totalVar_step_le {X : Fin 15 → Type*} [∀ i, MeasurableSpace (X i)]
    (A : FieldFamily level167_three X) (n : ℕ) {Φ : ∀ j, X j → ℝ} (hm : ∀ j, Measurable (Φ j))
    {C : ℝ} (hC : ∀ j x, |Φ j x| ≤ C) :
    A.totalVar n (A.step Φ) ≤ 3 / 4 * A.between (n + 1) Φ + A.within (n + 1) Φ := by
  have h := A.totalVar_step_le level167_three_ramanujan n hm hC
  have e : level167_three.kappa = 3 / 4 := by
    unfold HalfStepFamily.kappa
    simp [level167_three]
    norm_num
  rwa [e] at h

end YangMills
