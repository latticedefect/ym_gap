import YMGap.WalkEntropy

/-!
# The half-step between lattice classes (2026-11-16)

Tom: "so what does it unlock fo rus here"; "Yes, build it"; then, for the norm 3 at level 167, "why at 167?" and
"Yes, norm 3".

`YMGap/HalfBlock.lean` and `YMGap/E8Block.lean` have the half-step of a block on `ℤ⁴` and on `E₈`. Those lattices
have one class: every half-step sublattice has the shape of the lattice itself, and the average over the
half-steps of a given norm is a number. The thesis's gap is a statement about the families with several classes,
where a half-step moves from one class to another. This file states that case.

## The family

`HalfStepFamily ι`: classes `ι` (the shapes of the lattices), a norm `q`, a table `count i j` (how many of the
`q + 1` half-step sublattices of a lattice of class `i` have class `j`) and masses. Two fields: `ward` (every row
sums to `q + 1`) and `balance` (the table is symmetric for the masses: Eichler). For the classes of a quaternion
order of level `p` the table is the Brandt matrix `B_q(p)`.

* `HalfStepFamily.walk`: the walk of the family, a `Walk` of `YMGap/WalkEntropy.lean`: from a lattice to one of its
  `q + 1` half-step sublattices. On an observable of the class, a step is the average over the half-steps.
* `HalfStepFamily.Ramanujan`: the bound of Ramanujan and Deligne, `Σ mᵢ (Σⱼ count i j · uⱼ)² ≤ 4q Σ mᵢ uᵢ²` on the
  observables with weighted sum zero. A hypothesis for a general family.

## What the bound gives

For any reversible walk whose step contracts the square norm by `κ` off the constants (`Walk.Contracts κ`):

* **`Walk.sqLoss_step_le`**: for every observable, the loss of the square norm in one step is at most `κ` times
  the loss of the step before, at every step. Nothing is subtracted from the observable: the constants drop out
  (`sqLoss_add_const`, Ward), and the perfect square `y² ≤ xz` does the rest (`ip_sq_le`, `gap_form_of_sq`). This
  is the statement `WordLossContraction` (`YMGap/LossContraction.lean`) asks of the mixed theory, for a walk.
* **`Walk.poincare`**, **`Walk.dissipation_ge`**: with `κ = r²`, the loss `½ Σ c_ij (uᵢ − uⱼ)²` is at least
  `(1 − r)` times the variance, and the entropy `−Σ πᵢ log fᵢ` is dissipated at least at `(1 − r)` times the
  variance of `log f`.

For a family with the bound (`HalfStepFamily.contracts`): `κ = 4q/(q + 1)²`, `r = 2√q/(q + 1)`, and
`1 − r = (√q − 1)²/(q + 1)` (`one_sub_r`): the thesis's gap `(√q − 1)²` over the number of half-steps.

## The families

* `oneClass q`: one class (`ℤ⁴`, `E₈`). The bound is empty (`oneClass_ramanujan`).
* `level11_two`, `level11_three`: level 11, two classes, `B₂(11) = (1 2; 3 0)`, `B₃(11) = (2 2; 3 1)`, masses
  `3 : 2`. The bound is proved (`level11_two_ramanujan`, `level11_three_ramanujan`: off the constants the tables
  act by `−2` and by `−1`), so the loss contracts by `8/9` and by `3/4` (`level11_two_sqLoss`,
  `level11_three_sqLoss`).
* `level167_two`: level 167, the fifteen classes, `brandt167 = B₂(167)`, `mass167`. Ward and Eichler by the
  kernel (`brandt167_ward`, `brandt167_balance`). **The bound is proved** (`level167_two_ramanujan`) from an exact
  certificate: integers `N > 0`, `a_k ≥ 0` and integer vectors `v_k` with `N · G = Σ a_k v_k v_kᵀ` for
  `G = 83 (8 M − Bᵀ M B) + m mᵀ` (`cert167_entry`, by the kernel), so `N · 83 · (8 Σ m u² − Σ m (Bu)²)` is a sum of
  squares when `Σ m u = 0`. Hence **`level167_two_sqLoss`** (the loss contracts by `8/9` at every half-step) and
  **`level167_two_dissipation`** (the entropy is dissipated at the rate `(√2 − 1)²/3`), with no hypothesis.
* `level167_three`: level 167, the same fifteen classes, the half-steps of norm 3, `brandt167_three = B₃(167)`.
  In the thesis the norm 3 is the strong sector. **The bound is proved** (`level167_three_ramanujan`) from its own
  certificate (`cert167_three_entry`), so **`level167_three_sqLoss`** (the loss contracts by `3/4` at every
  half-step) and **`level167_three_dissipation`** (the rate `(√3 − 1)²/4`), with no hypothesis.
* **`HalfStepFamily.ramanujan_of_certificate`**: the step from a certificate to the bound, for any family on
  `Fin n` with integer masses. Both proofs at 167 are instances; another level or norm needs only its table and
  its certificate.

Nothing depends on 167. It is the level the thesis calls the vacuum level, and the level whose tables are here.

The tables and the certificate come from Sage: `BrandtModule(11)`, `BrandtModule(167)` (`hecke_matrix`,
`monodromy_weights`), and `scripts/cert167.sage` (the rational `LDLᵀ` elimination of `G`; `sage scripts/cert167.sage`
for the norm 2, with the argument `3` for the norm 3). Sage's largest eigenvalue off the constants is `2.6393` in
absolute value for `B₂(167)`, against `2√2 = 2.8284`, and `3.3646` for `B₃(167)`, against `2√3 = 3.4641`. rh-lean has the
bound at 167 as a sealed statement (`ramanujan167_form_nonneg`, used by
`intake/raw/plans_2026-11-15/hecke_walk/HeckeWalk.lean`); the proof here is a separate one, at this project's pin.

## What is not here

* **The lattices.** `count` is a table. That the tables are the Brandt matrices of the quaternion orders of
  levels 11 and 167 is Sage's computation, not a Lean statement. No quaternion order of level `p`, no ideal class
  and no half-step map between lattices of different classes is constructed (`HalfBlock.lean` and `E8Block.lean`
  have the maps for one class).
* **Deligne's theorem.** `Ramanujan` is a hypothesis for a general family. It is proved for the four tables here
  by computation.
* **A gauge field.** The observables see the class of the lattice only. The average over the half-steps of an
  observable of a gauge field on these lattices is not defined, and nothing here bears on `WordLossContraction`
  for the Yang–Mills construction. `level167_two_sqLoss` is that statement's shape for a walk on fifteen states.
* The norms beyond 2 and 3 at 167, and other levels.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open Finset

/-! ### A reversible walk that contracts off the constants -/

namespace Walk

variable {ι : Type*} [Fintype ι] (w : Walk ι)

/-- The pairing with the weights: `Σ π_i u_i v_i`. -/
def ip (u v : ι → ℝ) : ℝ := ∑ i, w.π i * (u i * v i)

/-- The total weight. -/
def total : ℝ := ∑ i, w.π i

/-- The weighted sum of an observable: its pairing with the constant `1`. -/
def wsum (u : ι → ℝ) : ℝ := ∑ i, w.π i * u i

lemma ip_self_nonneg (u : ι → ℝ) : 0 ≤ w.ip u u :=
  Finset.sum_nonneg fun i _ => mul_nonneg (w.π_pos i).le (mul_self_nonneg _)

lemma total_pos [Nonempty ι] : 0 < w.total :=
  Finset.sum_pos (fun i _ => w.π_pos i) Finset.univ_nonempty

/-- **The step is self-adjoint for the weights** (detailed balance). -/
theorem ip_step_left (u v : ι → ℝ) : w.ip (w.step u) v = w.ip u (w.step v) := by
  have h1 : w.ip (w.step u) v = ∑ i, ∑ j, w.c i j * (u j * v i) := by
    unfold ip step
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [c]; ring
  have h2 : w.ip u (w.step v) = ∑ i, ∑ j, w.c i j * (u i * v j) := by
    unfold ip step
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [c]; ring
  rw [h1, h2, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [w.c_symm j i]

/-- **Ward: the step commutes with adding a constant.** -/
lemma step_add_const (u : ι → ℝ) (a : ℝ) (i : ι) :
    w.step (fun j => u j + a) i = w.step u i + a := by
  unfold step
  simp only [mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, w.ward i, one_mul]

/-- The weights are stationary: the weighted sum is kept by the step. -/
lemma wsum_step (u : ι → ℝ) : w.wsum (w.step u) = w.wsum u := by
  unfold wsum step
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← w.sum_c_col j, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by simp only [c]; ring

lemma wsum_add_const (u : ι → ℝ) (a : ℝ) : w.wsum (fun i => u i + a) = w.wsum u + a * w.total := by
  unfold wsum total
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma ip_add_const (u : ι → ℝ) (a : ℝ) :
    w.ip (fun i => u i + a) (fun i => u i + a) = w.ip u u + 2 * a * w.wsum u + a ^ 2 * w.total := by
  unfold ip wsum total
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The Cauchy–Schwarz inequality of the pairing. -/
theorem ip_sq_le (u v : ι → ℝ) : w.ip u v ^ 2 ≤ w.ip u u * w.ip v v := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (w.π i) * u i)
    (fun i => Real.sqrt (w.π i) * v i)
  have hs : ∀ i, Real.sqrt (w.π i) * Real.sqrt (w.π i) = w.π i := fun i =>
    Real.mul_self_sqrt (w.π_pos i).le
  have e1 : ∑ i, Real.sqrt (w.π i) * u i * (Real.sqrt (w.π i) * v i) = w.ip u v :=
    Finset.sum_congr rfl fun i _ => by
      calc Real.sqrt (w.π i) * u i * (Real.sqrt (w.π i) * v i)
          = (Real.sqrt (w.π i) * Real.sqrt (w.π i)) * (u i * v i) := by ring
        _ = w.π i * (u i * v i) := by rw [hs i]
  have e2 : ∀ x : ι → ℝ, ∑ i, (Real.sqrt (w.π i) * x i) ^ 2 = w.ip x x := fun x =>
    Finset.sum_congr rfl fun i _ => by
      calc (Real.sqrt (w.π i) * x i) ^ 2
          = (Real.sqrt (w.π i) * Real.sqrt (w.π i)) * (x i * x i) := by ring
        _ = w.π i * (x i * x i) := by rw [hs i]
  rw [e1, e2 u, e2 v] at h
  exact h

/-- **One step contracts the square norm by `κ` off the constants**: on the observables with weighted sum zero. -/
def Contracts (κ : ℝ) : Prop :=
  ∀ u : ι → ℝ, w.wsum u = 0 → w.ip (w.step u) (w.step u) ≤ κ * w.ip u u

/-- **The loss of the square norm in one step.** For the walk `P = e^{−hH}` this is the `D_k` of
`YMGap/LossContraction.lean` at the vector `P^k u`. -/
def sqLoss (u : ι → ℝ) : ℝ := w.ip u u - w.ip (w.step u) (w.step u)

/-- **Ward: the constants drop out of the loss.** -/
theorem sqLoss_add_const (u : ι → ℝ) (a : ℝ) : w.sqLoss (fun i => u i + a) = w.sqLoss u := by
  have e : w.step (fun i => u i + a) = fun i => w.step u i + a := funext (w.step_add_const u a)
  unfold sqLoss
  rw [e, w.ip_add_const, w.ip_add_const, w.wsum_step]
  ring

/-- With `x`, `y`, `z` the square norms of `v`, `Pv`, `P²v`: contraction `y ≤ κx` and the perfect square
`y² ≤ xz` give `y − z ≤ κ (x − y)`. -/
lemma gap_form_of_sq {κ x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hκ1 : κ ≤ 1)
    (h1 : y ≤ κ * x) (hcs : y ^ 2 ≤ x * z) : y - z ≤ κ * (x - y) := by
  rcases hx.eq_or_lt with hx0 | hxpos
  · have hy0 : y = 0 := le_antisymm (by rw [← hx0] at h1; simpa using h1) hy
    rw [← hx0, hy0]
    simpa using hz
  · have hyx : y ≤ x := h1.trans (by nlinarith)
    have key : 0 ≤ x * (κ * (x - y) - (y - z)) := by
      have e : x * (κ * (x - y) - (y - z)) = (κ * x - y) * (x - y) + (x * z - y ^ 2) := by ring
      rw [e]
      exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have h2 := (mul_nonneg_iff_of_pos_left hxpos).mp key
    linarith

/-- **The loss contracts at every step, for every observable.** If one step contracts the square norm by `κ ≤ 1`
off the constants, the loss of each step is at most `κ` times the loss of the step before. Nothing is subtracted
from the observable: the constants drop out. This is the statement `WordLossContraction` asks of the mixed
theory, for a walk. -/
theorem sqLoss_step_le [Nonempty ι] {κ : ℝ} (hκ1 : κ ≤ 1) (hc : w.Contracts κ) (u : ι → ℝ) :
    w.sqLoss (w.step u) ≤ κ * w.sqLoss u := by
  have hT := w.total_pos
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = -(w.wsum u) / w.total := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ι → ℝ, v = fun i => u i + a := ⟨_, rfl⟩
  have hvs : w.wsum v = 0 := by
    rw [hv, w.wsum_add_const, ha, div_mul_cancel₀ _ hT.ne']
    ring
  have e1 : w.sqLoss u = w.sqLoss v := by rw [hv, w.sqLoss_add_const]
  have e2 : w.sqLoss (w.step u) = w.sqLoss (w.step v) := by
    have e : w.step v = fun i => w.step u i + a := by
      rw [hv]
      exact funext (w.step_add_const u a)
    rw [e, w.sqLoss_add_const]
  rw [e1, e2]
  have h1 := hc v hvs
  have hcs : w.ip (w.step v) (w.step v) ^ 2
      ≤ w.ip v v * w.ip (w.step (w.step v)) (w.step (w.step v)) := by
    have h := w.ip_sq_le v (w.step (w.step v))
    rwa [← w.ip_step_left v (w.step v)] at h
  exact gap_form_of_sq (w.ip_self_nonneg v) (w.ip_self_nonneg _) (w.ip_self_nonneg _) hκ1 h1 hcs

/-- After `k` steps the loss is at most `κ^k` times the first loss. -/
theorem sqLoss_iterate_le [Nonempty ι] {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hc : w.Contracts κ)
    (u : ι → ℝ) (k : ℕ) : w.sqLoss (w.step^[k] u) ≤ κ ^ k * w.sqLoss u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    calc w.sqLoss (w.step (w.step^[k] u)) ≤ κ * w.sqLoss (w.step^[k] u) :=
          w.sqLoss_step_le hκ1 hc _
      _ ≤ κ * (κ ^ k * w.sqLoss u) := mul_le_mul_of_nonneg_left ih hκ0
      _ = κ ^ k * κ * w.sqLoss u := by ring

/-- The square norm of the observable with its weighted mean removed. -/
def var (u : ι → ℝ) : ℝ := w.ip u u - w.wsum u ^ 2 / w.total

lemma loss_add_const (u : ι → ℝ) (a : ℝ) : w.loss (fun i => u i + a) = w.loss u := by
  unfold loss
  simp only [add_sub_add_right_eq_sub]

/-- **A gap gives a Poincaré inequality.** If one step contracts the square norm by `r²` off the constants, the
loss `½ Σ c_ij (u_i − u_j)²` is at least `(1 − r)` times the variance. -/
theorem poincare [Nonempty ι] {r : ℝ} (hr0 : 0 ≤ r) (hc : w.Contracts (r ^ 2)) (u : ι → ℝ) :
    (1 - r) * w.var u ≤ w.loss u := by
  have hT := w.total_pos
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = -(w.wsum u) / w.total := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ι → ℝ, v = fun i => u i + a := ⟨_, rfl⟩
  have hvs : w.wsum v = 0 := by
    rw [hv, w.wsum_add_const, ha, div_mul_cancel₀ _ hT.ne']
    ring
  have hvar : w.var u = w.ip v v := by
    show w.ip u u - w.wsum u ^ 2 / w.total = w.ip v v
    rw [hv, w.ip_add_const, ha]
    field_simp
    ring
  have hloss : w.loss u = w.loss v := by rw [hv, w.loss_add_const]
  have hle : w.loss v = w.ip v v - w.ip v (w.step v) := by
    rw [w.loss_eq]
    unfold ip
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have h1 := hc v hvs
  have hcs := w.ip_sq_le v (w.step v)
  have h2 : w.ip v (w.step v) ≤ r * w.ip v v := by
    have hsq : w.ip v (w.step v) ^ 2 ≤ (r * w.ip v v) ^ 2 := by
      calc w.ip v (w.step v) ^ 2 ≤ w.ip v v * w.ip (w.step v) (w.step v) := hcs
        _ ≤ w.ip v v * (r ^ 2 * w.ip v v) := mul_le_mul_of_nonneg_left h1 (w.ip_self_nonneg v)
        _ = (r * w.ip v v) ^ 2 := by ring
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq (mul_nonneg hr0 (w.ip_self_nonneg v)))
  rw [hvar, hloss, hle]
  have e : (1 - r) * w.ip v v = w.ip v v - r * w.ip v v := by ring
  rw [e]
  linarith

/-- **A gap gives a rate to the entropy.** The entropy `R(f) = −Σ π_i log f_i` is dissipated at least at
`(1 − r)` times the variance of `log f`. -/
theorem dissipation_ge [Nonempty ι] {r : ℝ} (hr0 : 0 ≤ r) (hc : w.Contracts (r ^ 2)) (f : ι → ℝ)
    (hf : ∀ i, 0 < f i) : (1 - r) * w.var (fun i => Real.log (f i)) ≤ w.dissipation f :=
  (w.poincare hr0 hc _).trans (w.loss_log_le_dissipation f hf)

end Walk

/-! ### A family of lattice classes with half-steps between them -/

/-- **A family of lattice classes with half-steps of norm `q`.** `ι` indexes the classes (the shapes of the
lattices). A lattice of class `i` has `q + 1` half-step sublattices, `count i j` of them of class `j`; `mass` is
the weight of a class. For the left ideal classes of a quaternion order of level `p`, `count` is the Brandt matrix
`B_q(p)` and `mass i` is the reciprocal of the number of units of the class. -/
structure HalfStepFamily (ι : Type*) [Fintype ι] where
  q : ℕ
  count : ι → ι → ℕ
  mass : ι → ℝ
  mass_pos : ∀ i, 0 < mass i
  /-- Ward: every lattice has `q + 1` half-step sublattices. -/
  ward : ∀ i, ∑ j, count i j = q + 1
  /-- Eichler: the counts are symmetric for the masses. -/
  balance : ∀ i j, mass i * (count i j : ℝ) = mass j * (count j i : ℝ)

namespace HalfStepFamily

variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- **The walk of the family**: from a lattice to one of its `q + 1` half-step sublattices, each with the same
chance. On an observable of the class, its step is the average over the half-steps. -/
def walk : Walk ι :=
  Walk.ofRowSum F.mass (fun i j => (F.count i j : ℝ)) ((F.q : ℝ) + 1) F.mass_pos
    (fun _ _ => Nat.cast_nonneg _) (by positivity) (fun i => by exact_mod_cast F.ward i) F.balance

/-- **The bound of Ramanujan and Deligne for the family** (a hypothesis in general). On the observables with
weighted sum zero, the sum over the half-steps is at most `2√q` in norm:
`Σ m_i (Σ_j count i j · u_j)² ≤ 4q Σ m_i u_i²`. -/
def Ramanujan : Prop :=
  ∀ u : ι → ℝ, (∑ i, F.mass i * u i = 0) →
    ∑ i, F.mass i * (∑ j, (F.count i j : ℝ) * u j) ^ 2 ≤ 4 * (F.q : ℝ) * ∑ i, F.mass i * u i ^ 2

/-- The contraction of one averaged half-step: `4q/(q + 1)²`. -/
def kappa : ℝ := 4 * (F.q : ℝ) / ((F.q : ℝ) + 1) ^ 2

/-- Its square root, `2√q/(q + 1)`. -/
def r : ℝ := 2 * Real.sqrt F.q / ((F.q : ℝ) + 1)

theorem kappa_nonneg : 0 ≤ F.kappa := by
  unfold kappa
  positivity

theorem kappa_le_one : F.kappa ≤ 1 := by
  unfold kappa
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg ((F.q : ℝ) - 1)]

theorem r_nonneg : 0 ≤ F.r := by
  unfold r
  positivity

theorem r_sq : F.r ^ 2 = F.kappa := by
  unfold r kappa
  rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  norm_num

/-- **The gap of the averaged half-step is the thesis's `(√q − 1)²`, over `q + 1`.** -/
theorem one_sub_r : 1 - F.r = (Real.sqrt F.q - 1) ^ 2 / ((F.q : ℝ) + 1) := by
  have hq : (0 : ℝ) < (F.q : ℝ) + 1 := by positivity
  have h : Real.sqrt F.q ^ 2 = (F.q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  unfold r
  rw [eq_div_iff hq.ne', sub_mul, one_mul, div_mul_cancel₀ _ hq.ne']
  linear_combination (-1 : ℝ) * h

/-- **With the bound, one averaged half-step contracts the square norm by `4q/(q + 1)²` off the constants.** -/
theorem contracts (h : F.Ramanujan) : F.walk.Contracts F.kappa := by
  intro u hu
  have hq : (0 : ℝ) < (F.q : ℝ) + 1 := by positivity
  have hstep : ∀ i, F.walk.step u i = (∑ j, (F.count i j : ℝ) * u j) / ((F.q : ℝ) + 1) := fun i => by
    show ∑ j, (F.count i j : ℝ) / ((F.q : ℝ) + 1) * u j = _
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hR := h u hu
  show ∑ i, F.mass i * (F.walk.step u i * F.walk.step u i)
    ≤ F.kappa * ∑ i, F.mass i * (u i * u i)
  have e1 : ∑ i, F.mass i * (F.walk.step u i * F.walk.step u i)
      = (∑ i, F.mass i * (∑ j, (F.count i j : ℝ) * u j) ^ 2) / ((F.q : ℝ) + 1) ^ 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hstep i, ← pow_two, div_pow, mul_div_assoc]
  have e2 : ∑ i, F.mass i * (u i * u i) = ∑ i, F.mass i * u i ^ 2 :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2, kappa, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
  exact hR

/-- **In the class sector the loss contracts at every step.** For every observable of the class, the loss of one
averaged half-step is at most `4q/(q + 1)²` times the loss of the one before. -/
theorem sqLoss_step_le [Nonempty ι] (h : F.Ramanujan) (u : ι → ℝ) :
    F.walk.sqLoss (F.walk.step u) ≤ F.kappa * F.walk.sqLoss u :=
  F.walk.sqLoss_step_le F.kappa_le_one (F.contracts h) u

theorem sqLoss_iterate_le [Nonempty ι] (h : F.Ramanujan) (u : ι → ℝ) (k : ℕ) :
    F.walk.sqLoss (F.walk.step^[k] u) ≤ F.kappa ^ k * F.walk.sqLoss u :=
  F.walk.sqLoss_iterate_le F.kappa_nonneg F.kappa_le_one (F.contracts h) u k

/-- **The Poincaré inequality of the family**, with the constant `(√q − 1)²/(q + 1)`. -/
theorem poincare [Nonempty ι] (h : F.Ramanujan) (u : ι → ℝ) :
    (Real.sqrt F.q - 1) ^ 2 / ((F.q : ℝ) + 1) * F.walk.var u ≤ F.walk.loss u := by
  rw [← F.one_sub_r]
  exact F.walk.poincare F.r_nonneg (by rw [F.r_sq]; exact F.contracts h) u

/-- **The entropy of the family is dissipated at the rate of the gap.** -/
theorem dissipation_ge [Nonempty ι] (h : F.Ramanujan) (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    (Real.sqrt F.q - 1) ^ 2 / ((F.q : ℝ) + 1) * F.walk.var (fun i => Real.log (f i))
      ≤ F.walk.dissipation f := by
  rw [← F.one_sub_r]
  exact F.walk.dissipation_ge F.r_nonneg (by rw [F.r_sq]; exact F.contracts h) f hf

end HalfStepFamily

/-! ### The families -/

/-- **One class.** A lattice all of whose half-step sublattices have its own shape: `ℤ⁴` with the integer
quaternions (`YMGap/HalfBlock.lean`), `E₈` with the octonions or the icosians (`YMGap/E8Block.lean`). -/
def oneClass (q : ℕ) : HalfStepFamily Unit where
  q := q
  count := fun _ _ => q + 1
  mass := fun _ => 1
  mass_pos := fun _ => one_pos
  ward := fun _ => by simp
  balance := fun _ _ => rfl

/-- With one class the bound is empty: an observable of the class with weighted sum zero is zero. -/
theorem oneClass_ramanujan (q : ℕ) : (oneClass q).Ramanujan := by
  intro u hu
  have h0 : u () = 0 := by simpa [oneClass] using hu
  simp [oneClass, h0]

/-- **Level 11, half-steps of norm 2.** The quaternion algebra ramified at `11` and `∞` has two classes of
maximal lattices; the Brandt matrix is `B₂(11) = (1 2; 3 0)` and the classes have `4` and `6` units, so the
masses are in the ratio `3 : 2` (Sage, `BrandtModule(11)`: `hecke_matrix(2)`, `monodromy_weights()`). -/
def level11_two : HalfStepFamily (Fin 2) where
  q := 2
  count := ![![1, 2], ![3, 0]]
  mass := ![3, 2]
  mass_pos := by
    intro i
    fin_cases i <;> simp
  ward := by decide
  balance := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- **The bound holds at level 11 for the half-steps of norm 2.** Off the constants the sum over the half-steps is
multiplication by `−2` (the coefficient `a₂` of the elliptic curve of conductor `11`), and `4 ≤ 8`. -/
theorem level11_two_ramanujan : level11_two.Ramanujan := by
  intro u hu
  have h0 : 3 * u 0 + 2 * u 1 = 0 := by simpa [level11_two, Fin.sum_univ_two] using hu
  have h1 : u 1 = -(3 / 2) * u 0 := by linarith
  simp only [level11_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  rw [h1]
  nlinarith [sq_nonneg (u 0)]

/-- **Level 11, half-steps of norm 3**: `B₃(11) = (2 2; 3 1)`. -/
def level11_three : HalfStepFamily (Fin 2) where
  q := 3
  count := ![![2, 2], ![3, 1]]
  mass := ![3, 2]
  mass_pos := by
    intro i
    fin_cases i <;> simp
  ward := by decide
  balance := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- **The bound holds at level 11 for the half-steps of norm 3**: off the constants the sum is multiplication by
`−1`, and `1 ≤ 12`. -/
theorem level11_three_ramanujan : level11_three.Ramanujan := by
  intro u hu
  have h0 : 3 * u 0 + 2 * u 1 = 0 := by simpa [level11_three, Fin.sum_univ_two] using hu
  have h1 : u 1 = -(3 / 2) * u 0 := by linarith
  simp only [level11_three, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Nat.cast_ofNat, Nat.cast_one]
  rw [h1]
  nlinarith [sq_nonneg (u 0)]

/-- **At level 11 the loss of a class observable contracts by `8/9` at every half-step of norm 2.** No hypothesis. -/
theorem level11_two_sqLoss (u : Fin 2 → ℝ) :
    level11_two.walk.sqLoss (level11_two.walk.step u) ≤ 8 / 9 * level11_two.walk.sqLoss u := by
  have h := level11_two.sqLoss_step_le level11_two_ramanujan u
  have e : level11_two.kappa = 8 / 9 := by
    unfold HalfStepFamily.kappa
    simp [level11_two]
    norm_num
  rwa [e] at h

/-- **and by `3/4` at every half-step of norm 3.** -/
theorem level11_three_sqLoss (u : Fin 2 → ℝ) :
    level11_three.walk.sqLoss (level11_three.walk.step u) ≤ 3 / 4 * level11_three.walk.sqLoss u := by
  have h := level11_three.sqLoss_step_le level11_three_ramanujan u
  have e : level11_three.kappa = 3 / 4 := by
    unfold HalfStepFamily.kappa
    simp [level11_three]
    norm_num
  rwa [e] at h

/-- **The Brandt matrix `B₂(167)`**: the fifteen classes of maximal lattices of the quaternion algebra ramified at
`167` and `∞`, and for each the classes of its three half-step sublattices of norm 2 (Sage,
`BrandtModule(167).hecke_matrix(2)`). -/
def brandt167 : Fin 15 → Fin 15 → ℕ :=
  ![![1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0],
    ![0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1],
    ![0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1]]

/-- Six times the masses of the fifteen classes: the classes have `4`, `2` or `6` units (Sage,
`monodromy_weights()` = `(2, 1, …, 1, 3, 1, 1, 1)`). -/
def mass167 : Fin 15 → ℕ := ![3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 2, 6, 6, 6]

/-- Ward at 167: every one of the fifteen lattices has three half-step sublattices of norm 2. -/
theorem brandt167_ward : ∀ i, ∑ j, brandt167 i j = 2 + 1 := by decide +kernel

/-- Eichler at 167: the matrix is symmetric for the masses. -/
theorem brandt167_balance : ∀ i j, mass167 i * brandt167 i j = mass167 j * brandt167 j i := by
  decide +kernel

theorem mass167_pos : ∀ i, 0 < mass167 i := by decide +kernel

/-- **Level 167, half-steps of norm 2: the fifteen classes.** -/
def level167_two : HalfStepFamily (Fin 15) where
  q := 2
  count := brandt167
  mass := fun i => (mass167 i : ℝ)
  mass_pos := fun i => by exact_mod_cast mass167_pos i
  ward := brandt167_ward
  balance := fun i j => by exact_mod_cast brandt167_balance i j

/-! ### The bound at level 167, by an exact certificate -/

section certificate

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A weighted sum of squares of linear forms, as a quadratic form. -/
lemma sum_sq_linear (c : κ → ℝ) (W : κ → ι → ℝ) (u : ι → ℝ) :
    ∑ k, c k * (∑ i, W k i * u i) ^ 2 = ∑ i, ∑ j, (∑ k, c k * W k i * W k j) * (u i * u j) := by
  have h : ∀ k, c k * (∑ i, W k i * u i) ^ 2
      = ∑ i, ∑ j, c k * W k i * W k j * (u i * u j) := fun k => by
    rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]

/-- A weighted sum of squares of the coordinates, as a quadratic form. -/
lemma sum_sq_diag [DecidableEq ι] (m : ι → ℝ) (u : ι → ℝ) :
    ∑ i, m i * u i ^ 2 = ∑ i, ∑ j, (if i = j then m i else 0) * (u i * u j) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl]
    ring
  · intro j _ hji
    rw [if_neg (Ne.symm hji), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The square of a linear form, as a quadratic form. -/
lemma sq_linear (m : ι → ℝ) (u : ι → ℝ) :
    (∑ i, m i * u i) ^ 2 = ∑ i, ∑ j, (m i * m j) * (u i * u j) := by
  rw [pow_two, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- A combination of three quadratic forms is the quadratic form of the combination. -/
lemma qf_comb (D E F : ι → ι → ℝ) (N T c d : ℝ) (u : ι → ℝ) :
    N * (T * (c * ∑ i, ∑ j, D i j * (u i * u j) - ∑ i, ∑ j, E i j * (u i * u j))
        + d * ∑ i, ∑ j, F i j * (u i * u j))
      = ∑ i, ∑ j, (N * (T * (c * D i j - E i j) + d * F i j)) * (u i * u j) := by
  have h : ∀ i j, (N * (T * (c * D i j - E i j) + d * F i j)) * (u i * u j)
      = N * T * c * (D i j * (u i * u j)) - N * T * (E i j * (u i * u j))
        + N * d * (F i j * (u i * u j)) := fun i j => by ring
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

end certificate

/-- **A certificate proves the bound.** For a family on `Fin n` with integer masses `m`: positive integers `T`,
`N`, nonnegative integers `a_k` and integer vectors `v_k` with

  `N · (T (4q M − Bᵀ M B) + (q − 1)² m mᵀ) = Σ a_k v_k v_kᵀ`, entry by entry,

`B` the table and `M` the diagonal matrix of the masses. Then `N T (4q Σ m u² − Σ m (Bu)²)` is a sum of squares
whenever `Σ m u = 0`. -/
theorem HalfStepFamily.ramanujan_of_certificate {n r : ℕ} (F : HalfStepFamily (Fin n)) (m : Fin n → ℕ)
    (hm : ∀ i, F.mass i = (m i : ℝ)) (T N : ℤ) (hT : 0 < T) (hN : 0 < N) (a : Fin r → ℤ)
    (ha : ∀ k, 0 ≤ a k) (V : Fin r → Fin n → ℤ)
    (entry : ∀ i j : Fin n,
      N * (T * (4 * (F.q : ℤ) * (if i = j then (m i : ℤ) else 0)
            - ∑ k, (m k : ℤ) * (F.count k i : ℤ) * (F.count k j : ℤ))
          + ((F.q : ℤ) - 1) ^ 2 * ((m i : ℤ) * (m j : ℤ)))
        = ∑ k, a k * V k i * V k j) : F.Ramanujan := by
  intro u hu
  have hu' : ∑ i, (m i : ℝ) * u i = 0 := by
    rw [← hu]
    exact Finset.sum_congr rfl fun i _ => by rw [hm i]
  have hgoal : ∑ i, (m i : ℝ) * (∑ j, (F.count i j : ℝ) * u j) ^ 2
      ≤ 4 * (F.q : ℝ) * ∑ i, (m i : ℝ) * u i ^ 2 := by
    have key : (N : ℝ) * ((T : ℝ) * (4 * (F.q : ℝ) * ∑ i, (m i : ℝ) * u i ^ 2
          - ∑ i, (m i : ℝ) * (∑ j, (F.count i j : ℝ) * u j) ^ 2)
          + ((F.q : ℝ) - 1) ^ 2 * (∑ i, (m i : ℝ) * u i) ^ 2)
        = ∑ k, (a k : ℝ) * (∑ i, (V k i : ℝ) * u i) ^ 2 := by
      rw [sum_sq_diag (fun i => (m i : ℝ)) u,
        sum_sq_linear (fun k => (m k : ℝ)) (fun k i => (F.count k i : ℝ)) u,
        sum_sq_linear (fun k => (a k : ℝ)) (fun k i => (V k i : ℝ)) u,
        sq_linear (fun i => (m i : ℝ)) u, qf_comb]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have e' : (N : ℝ) * ((T : ℝ) * (4 * (F.q : ℝ) * (if i = j then (m i : ℝ) else 0)
            - ∑ k, (m k : ℝ) * (F.count k i : ℝ) * (F.count k j : ℝ))
          + ((F.q : ℝ) - 1) ^ 2 * ((m i : ℝ) * (m j : ℝ)))
          = ∑ k, (a k : ℝ) * (V k i : ℝ) * (V k j : ℝ) := by
        exact_mod_cast entry i j
      rw [e']
    rw [hu', zero_pow two_ne_zero, mul_zero, add_zero] at key
    have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hTr : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
    have hrhs : 0 ≤ ∑ k, (a k : ℝ) * (∑ i, (V k i : ℝ) * u i) ^ 2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (by exact_mod_cast ha k) (sq_nonneg _)
    rw [← key] at hrhs
    have h1 := (mul_nonneg_iff_of_pos_left hNr).mp hrhs
    have h2 := (mul_nonneg_iff_of_pos_left hTr).mp h1
    linarith
  have e1 : ∑ i, F.mass i * (∑ j, (F.count i j : ℝ) * u j) ^ 2
      = ∑ i, (m i : ℝ) * (∑ j, (F.count i j : ℝ) * u j) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [hm i]
  have e2 : ∑ i, F.mass i * u i ^ 2 = ∑ i, (m i : ℝ) * u i ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [hm i]
  rw [e1, e2]
  exact hgoal

/-- The certificate at `(167, 2)`: a positive integer `N`, nonnegative integers `a_k` and integer vectors `v_k`,
`k < 14`, with `N · G = Σ a_k v_k v_kᵀ` for the integer matrix `G = 83 (8 M − Bᵀ M B) + m mᵀ` (`B = B₂(167)`, `m`
the masses, `M` their diagonal matrix, `83 = Σ m`). Computed by the rational `LDLᵀ` elimination in Sage
(`scripts/cert167.sage`); the identity is checked here by the kernel (`cert167_entry`). -/
def cert167N : ℤ := 508345537070869510129187150907134312175291120

def cert167a : Fin 14 → ℤ :=
    ![14593651781938837611364224427956008961970080, 1564952322869410234810375487752388557937360,
      630810097357197182401867843664897220075040, 58430710310491936234926485279635046474160,
      2992672820268688589698165912726899945360, 146870589708718001782630939991695108440,
      143906737796767972420292713995927741995, 8642972924889909435246398013278202229,
      912863441166481160801245940335549660944, 53407725255031855502264929204565193192,
      709897599401535969058567875923983912, 10385722025956578429390242005677080,
      67203344375889869451053612648974320, 662318456363005911950821022834794725929614281360]

def cert167V : Fin 14 → Fin 15 → ℤ :=
  ![![209, -80, -80, -80, 3, 3, 3, 3, 3, 3, 3, 1, 3, 3, 3],
    ![0, 774, -62, -62, -191, 18, -191, 18, 18, -191, 18, -203, 18, 18, 18],
    ![0, 0, 1037, -511, 5, 36, 5, 36, 36, 5, -351, -19, -351, 36, 36],
    ![0, 0, 0, 4178, 20, -1930, 20, -893, -893, 20, -367, -76, -367, 144, 144],
    ![0, 0, 0, 0, 20247, 424, -8999, -3774, 404, -643, -3764, -899, 414, -3794, 384],
    ![0, 0, 0, 0, 0, 85132, 2968, -26571, -26995, -18127, -878, 382, -1302, 3031, -17640],
    ![0, 0, 0, 0, 0, 0, 82656, -5513, -17321, -4067, -27664, -6629, 3094, -28028, 3472],
    ![0, 0, 0, 0, 0, 0, 0, 354365, -129763, -18529, -20048, -1855, 2786, -92092, -94864],
    ![0, 0, 0, 0, 0, 0, 0, 0, 32086, -2647, -2864, -265, 398, -13156, -13552],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 147730, -1371, -39691, -60923, -4931, -40814],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1206963, -40207, -358541, -500777, -307438],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5048911, -2463190, -1023613, -1562108],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2238314, -772585, -1465729],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1]]

theorem cert167N_pos : 0 < cert167N := by decide +kernel

theorem cert167a_nonneg : ∀ k, 0 ≤ cert167a k := by decide +kernel

/-- **The certificate at `(167, 2)`, entry by entry**: `N · G = Σ a_k v_k v_kᵀ`. -/
theorem cert167_entry : ∀ i j : Fin 15,
    cert167N * (83 * (4 * (level167_two.q : ℤ) * (if i = j then (mass167 i : ℤ) else 0)
          - ∑ k, (mass167 k : ℤ) * (level167_two.count k i : ℤ) * (level167_two.count k j : ℤ))
        + ((level167_two.q : ℤ) - 1) ^ 2 * ((mass167 i : ℤ) * (mass167 j : ℤ)))
      = ∑ k, cert167a k * cert167V k i * cert167V k j := by
  decide +kernel

/-- **The bound holds at level 167 for the half-steps of norm 2.** For an observable `u` of the fifteen classes
with weighted sum zero, `Σ m_i (B u)_i² ≤ 8 Σ m_i u_i²`: every eigenvalue of `B₂(167)` off the constants is at most
`2√2` in absolute value. The proof is the sum of squares of the certificate. -/
theorem level167_two_ramanujan : level167_two.Ramanujan :=
  level167_two.ramanujan_of_certificate mass167 (fun _ => rfl) 83 cert167N (by norm_num) cert167N_pos
    cert167a cert167a_nonneg cert167V cert167_entry

/-- **At level 167 the loss of a class observable contracts by `8/9` at every half-step of norm 2.** No
hypothesis. -/
theorem level167_two_sqLoss (u : Fin 15 → ℝ) :
    level167_two.walk.sqLoss (level167_two.walk.step u) ≤ 8 / 9 * level167_two.walk.sqLoss u := by
  have h1 := level167_two.sqLoss_step_le level167_two_ramanujan u
  have e : level167_two.kappa = 8 / 9 := by
    unfold HalfStepFamily.kappa
    simp [level167_two]
    norm_num
  rwa [e] at h1

/-- **At level 167 the entropy of a distribution over the fifteen classes is dissipated at the rate
`(√2 − 1)²/3`** times the variance of its logarithm. No hypothesis. -/
theorem level167_two_dissipation (f : Fin 15 → ℝ) (hf : ∀ i, 0 < f i) :
    (Real.sqrt 2 - 1) ^ 2 / 3 * level167_two.walk.var (fun i => Real.log (f i))
      ≤ level167_two.walk.dissipation f := by
  have h := level167_two.dissipation_ge level167_two_ramanujan f hf
  have e : (Real.sqrt ((level167_two.q : ℕ) : ℝ) - 1) ^ 2 / (((level167_two.q : ℕ) : ℝ) + 1)
      = (Real.sqrt 2 - 1) ^ 2 / 3 := by
    show (Real.sqrt ((2 : ℕ) : ℝ) - 1) ^ 2 / (((2 : ℕ) : ℝ) + 1) = _
    norm_num
  rwa [e] at h

/-! ### Level 167, half-steps of norm 3 -/

/-- **The Brandt matrix `B₃(167)`**: for each of the fifteen classes, the classes of its four half-step
sublattices of norm 3 (Sage, `BrandtModule(167).hecke_matrix(3)`). In the thesis the norm 3 is the strong
sector. -/
def brandt167_three : Fin 15 → Fin 15 → ℕ :=
  ![![0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1],
    ![0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0],
    ![0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0],
    ![0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0],
    ![0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0],
    ![0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0],
    ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]]

theorem brandt167_three_ward : ∀ i, ∑ j, brandt167_three i j = 3 + 1 := by decide +kernel

theorem brandt167_three_balance :
    ∀ i j, mass167 i * brandt167_three i j = mass167 j * brandt167_three j i := by
  decide +kernel

/-- **Level 167, half-steps of norm 3: the fifteen classes.** -/
def level167_three : HalfStepFamily (Fin 15) where
  q := 3
  count := brandt167_three
  mass := fun i => (mass167 i : ℝ)
  mass_pos := fun i => by exact_mod_cast mass167_pos i
  ward := brandt167_three_ward
  balance := fun i j => by exact_mod_cast brandt167_three_balance i j

/-- The certificate at `(167, 3)`: `N · G = Σ a_k v_k v_kᵀ` for `G = 83 (12 M − Bᵀ M B) + 4 m mᵀ`, `B = B₃(167)`
(`sage scripts/cert167.sage 3`). -/
def cert167N3 : ℤ := 107519565181824083407155030657603947350314671374711508260551020518158900

def cert167a3 : Fin 14 → ℤ :=
    ![1908631334588593196576716520549182497342863988900204288648834683754300,
      226309143958361764736953530293688781827796730112452794225504683930867,
      3322582341148739313747297942805438635122721517592261508479740386093,
      5226534019784533751962041707783836055249224859133894507720939933180,
      103304594589692603328122074893067831594735795559076033865074134580,
      24670111385769914080131202076737887362799248487538754917372200,
      572194075305745768180933995689755341054014570423305275791385,
      11223839770873446060213628976142217080078220873631610436515,
      2889896901356107031214376764666565039191016251857399390863800,
      23651811359777339913670537574870833995771088227600635431700,
      1204581812753780866196179954512286593269359234777172330680,
      210688360506973294110272402119125740204827109364519829080,
      35326441852701435848048354580787534662871505186890009620,
      40447022731415111872896449737354214729852785183411294870876633201947964980]

def cert167V3 : Fin 14 → Fin 15 → ℤ :=
  ![![338, 12, 12, 12, 12, 12, 12, -71, -71, -71, 12, 4, -71, -154, 12],
    ![0, 1400, -121, 48, -121, 48, -121, -284, -284, 54, -121, 16, -284, 60, -290],
    ![0, 0, 11511, 432, -1089, -2368, -1089, -1156, -1156, -2314, 311, 144, 244, 540, -4010],
    ![0, 0, 0, 8010, -847, -847, -847, 522, 522, 474, -2174, -1167, -2084, -2138, 576],
    ![0, 0, 0, 0, 64709, -15391, -15391, 1116, -6894, -14178, 508, 129, -7862, 1966, -8712],
    ![0, 0, 0, 0, 0, 3726821, -1385190, 165149, 26630, -1405438, -1054333, 11610, 4219, 176940, -266408],
    ![0, 0, 0, 0, 0, 0, 25109320, -2691271, -180339, -11508440, -2215150, 101910, -4517970, 1553140, -5651200],
    ![0, 0, 0, 0, 0, 0, 0, 189994239, -83697349, -5257060, -17004290, 4953450, -55769530, 3667780, -36887240],
    ![0, 0, 0, 0, 0, 0, 0, 0, 10629689, -525706, -1700429, 495345, -5576953, 366778, -3688724],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 106488297, -10966666, 4690262, -14496849, -33250034, -52465010],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 417425195, -218705986, -122534568, -7661456, -68523185],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 608832237, -197381854, -467362753, 55912370],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2489541130, -1102559549, -1386981581],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1]]

theorem cert167N3_pos : 0 < cert167N3 := by decide +kernel

theorem cert167a3_nonneg : ∀ k, 0 ≤ cert167a3 k := by decide +kernel

/-- **The certificate at `(167, 3)`, entry by entry.** -/
theorem cert167_three_entry : ∀ i j : Fin 15,
    cert167N3 * (83 * (4 * (level167_three.q : ℤ) * (if i = j then (mass167 i : ℤ) else 0)
          - ∑ k, (mass167 k : ℤ) * (level167_three.count k i : ℤ) * (level167_three.count k j : ℤ))
        + ((level167_three.q : ℤ) - 1) ^ 2 * ((mass167 i : ℤ) * (mass167 j : ℤ)))
      = ∑ k, cert167a3 k * cert167V3 k i * cert167V3 k j := by
  decide +kernel

/-- **The bound holds at level 167 for the half-steps of norm 3**: `Σ m_i (B u)_i² ≤ 12 Σ m_i u_i²` off the
constants. Every eigenvalue of `B₃(167)` off the constants is at most `2√3` in absolute value. -/
theorem level167_three_ramanujan : level167_three.Ramanujan :=
  level167_three.ramanujan_of_certificate mass167 (fun _ => rfl) 83 cert167N3 (by norm_num)
    cert167N3_pos cert167a3 cert167a3_nonneg cert167V3 cert167_three_entry

/-- **At level 167 the loss of a class observable contracts by `3/4` at every half-step of norm 3.** No
hypothesis. -/
theorem level167_three_sqLoss (u : Fin 15 → ℝ) :
    level167_three.walk.sqLoss (level167_three.walk.step u) ≤ 3 / 4 * level167_three.walk.sqLoss u := by
  have h1 := level167_three.sqLoss_step_le level167_three_ramanujan u
  have e : level167_three.kappa = 3 / 4 := by
    unfold HalfStepFamily.kappa
    simp [level167_three]
    norm_num
  rwa [e] at h1

/-- **At level 167, norm 3, the entropy of a distribution over the fifteen classes is dissipated at the rate
`(√3 − 1)²/4`** times the variance of its logarithm: the thesis's gap `(√3 − 1)²` over the four half-steps. -/
theorem level167_three_dissipation (f : Fin 15 → ℝ) (hf : ∀ i, 0 < f i) :
    (Real.sqrt 3 - 1) ^ 2 / 4 * level167_three.walk.var (fun i => Real.log (f i))
      ≤ level167_three.walk.dissipation f := by
  have h := level167_three.dissipation_ge level167_three_ramanujan f hf
  have e : (Real.sqrt ((level167_three.q : ℕ) : ℝ) - 1) ^ 2 / (((level167_three.q : ℕ) : ℝ) + 1)
      = (Real.sqrt 3 - 1) ^ 2 / 4 := by
    show (Real.sqrt ((3 : ℕ) : ℝ) - 1) ^ 2 / (((3 : ℕ) : ℝ) + 1) = _
    norm_num
  rwa [e] at h

end YangMills
