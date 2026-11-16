import Mathlib

/-!
# Entropy on a reversible walk (2026-11-15)

Tom: "look at turok work please and the correspondance grep the entropy please"; "Yes, promote it".

## Where it comes from

The entropy of the thesis is written up in `thesis_final/notes/Turok Correspondance/`: `4_writeup_for_turok.md`
§2c ("The five, on one object": the `φ⁴` field, the Ward identity, the Born rule, the Krein space and the entropy,
on `B = B₂(167)`) and §7, and `8_letter_to_send.md`, "Entropy on the walk". For the reversible walk `P = B/(q+1)`
with the Eichler masses as stationary weights, the conductances `c_ij = π_i P_ij` are symmetric, and for a positive
density `f` the reverse relative entropy

  `R(f) = D(π ‖ πf) = −Σ π_i log f_i`

obeys, along `df/dt = (P − 1) f`,

  `dR/dt = −½ Σ_{i,j} c_ij (f_i − f_j)² / (f_i f_j)`.

The thesis has this on `B₂(167)` (receipt `04_substrate/sage/64`, five trials exact over `ℚ`) and calls it "on
this object the second law is an identity". This file proves it for every reversible walk.

## The five structures, on a `Walk`

* **Ward**: the row sums are one (`Walk.ward`), so the constants are fixed by the step.
* **Born**: the weights `π` are the pairing in which the step is self-adjoint (`Walk.balance`); for a transfer
  step they are the square of the ground state.
* **Perfect squares**: the quadratic loss of a step is `½ Σ c_ij (u_i − u_j)²` (`loss_eq`).
* **Entropy**: its rate is the same sum over the same conductances with each square divided by `f_i f_j`
  (`sum_rate_eq_dissipation`, `hasDerivAt_R`), and one step does not increase it (`R_step_le`).
* **The two together**: `(f_i − f_j)²/(f_i f_j) ≥ (log f_i − log f_j)²`, so the entropy is dissipated at least as
  fast as the loss of `log f` (`loss_log_le_dissipation`). A gap, which is a bound from below on the loss, is a
  bound from below on the dissipation of entropy.

The Krein form and the `φ⁴` reading of the write-up's table are not in this file.

## What is here

* `Walk`, `Walk.ofRowSum` (a nonnegative matrix with constant row sum, self-adjoint for positive masses, is a
  multiple of a reversible walk), `c`, `step`, `R`, `loss`, `dissipation`.
* **`loss_eq`**, **`sum_rate_eq_dissipation`**, **`hasDerivAt_R`**, **`R_step_le`**, `log_sub_log_sq_le`,
  **`loss_log_le_dissipation`**.

## What is not here

* A proof of a gap. The identity gives the arrow; the rate is the gap.
* Münch's `W(t) = t I(t) + N(t)`. The write-up records its monotonicity on `B₂(167)` as a computation, and says
  the chain Deligne ⇒ Li–Yau ⇒ Münch does not compose as a proof. Nothing here changes that.
* The Yang–Mills transfer step in time as a `Walk`. On the lattice the step between time slices is a conditional
  expectation, with the law of a slice as weights; that statement is not written. (The step of the
  renormalisation group, at every level, is in `YMGap/LevelEntropy.lean`.) In the Osterwalder–Schrader
  space of the limit (`YMGap/LossContraction.lean`) the vectors are abstract and there are no positive functions,
  so the entropy is not stated there; what is there is the quadratic loss and its logarithm.
* `B₂(167)` itself as a `Walk`. Its matrix is not in this project.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open Finset

/-- **A reversible walk.** Positive weights `π`, a nonnegative kernel `P` with row sums one (the Ward identity:
the constants are fixed), and detailed balance (the kernel is self-adjoint for the weights). -/
structure Walk (ι : Type*) [Fintype ι] where
  π : ι → ℝ
  P : ι → ι → ℝ
  π_pos : ∀ i, 0 < π i
  P_nonneg : ∀ i j, 0 ≤ P i j
  ward : ∀ i, ∑ j, P i j = 1
  balance : ∀ i j, π i * P i j = π j * P j i

namespace Walk

variable {ι : Type*} [Fintype ι] (w : Walk ι)

/-- **The walk of a Hecke operator.** A nonnegative matrix `B` with constant row sum `c > 0` (Ward) that is
self-adjoint for positive masses `m` (Eichler) is `c` times a reversible walk. -/
def ofRowSum (m : ι → ℝ) (B : ι → ι → ℝ) (c : ℝ) (hm : ∀ i, 0 < m i) (hB : ∀ i j, 0 ≤ B i j)
    (hc : 0 < c) (hrow : ∀ i, ∑ j, B i j = c) (hbal : ∀ i j, m i * B i j = m j * B j i) : Walk ι where
  π := m
  P := fun i j => B i j / c
  π_pos := hm
  P_nonneg := fun i j => div_nonneg (hB i j) hc.le
  ward := fun i => by rw [← Finset.sum_div, hrow i, div_self hc.ne']
  balance := fun i j => by rw [← mul_div_assoc, ← mul_div_assoc, hbal i j]

/-- The conductance of the pair `i`, `j`. -/
def c (i j : ι) : ℝ := w.π i * w.P i j

lemma c_symm (i j : ι) : w.c i j = w.c j i := w.balance i j

lemma c_nonneg (i j : ι) : 0 ≤ w.c i j := mul_nonneg (w.π_pos i).le (w.P_nonneg i j)

lemma sum_c_row (i : ι) : ∑ j, w.c i j = w.π i := by
  simp only [c]
  rw [← Finset.mul_sum, w.ward i, mul_one]

/-- The weights are stationary: `Σ_i π_i P_ij = π_j`. -/
lemma sum_c_col (j : ι) : ∑ i, w.c i j = w.π j := by
  have h : ∀ i, w.c i j = w.c j i := fun i => w.c_symm i j
  simp_rw [h]
  exact w.sum_c_row j

/-- One step of the walk on a function. -/
def step (f : ι → ℝ) (i : ι) : ℝ := ∑ j, w.P i j * f j

/-- **The reverse relative entropy** `R(f) = D(π ‖ πf) = −Σ π_i log f_i` of a positive density `f`. -/
def R (f : ι → ℝ) : ℝ := -∑ i, w.π i * Real.log (f i)

/-- **The loss**: the Dirichlet form `½ Σ c_ij (u_i − u_j)²`. -/
def loss (u : ι → ℝ) : ℝ := (1 / 2) * ∑ i, ∑ j, w.c i j * (u i - u j) ^ 2

/-- **The entropy dissipation**: `½ Σ c_ij (f_i − f_j)² / (f_i f_j)`. -/
def dissipation (f : ι → ℝ) : ℝ := (1 / 2) * ∑ i, ∑ j, w.c i j * ((f i - f j) ^ 2 / (f i * f j))

lemma loss_nonneg (u : ι → ℝ) : 0 ≤ w.loss u :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (w.c_nonneg i j) (sq_nonneg _))

lemma dissipation_nonneg (f : ι → ℝ) (hf : ∀ i, 0 < f i) : 0 ≤ w.dissipation f :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (w.c_nonneg i j) (div_nonneg (sq_nonneg _) (mul_pos (hf i) (hf j)).le))

/-- **The loss is what one step removes from the square norm**:
`Σ π_i u_i² − Σ π_i u_i (Pu)_i = ½ Σ c_ij (u_i − u_j)²`. Ward and detailed balance. -/
theorem loss_eq (u : ι → ℝ) :
    w.loss u = ∑ i, w.π i * u i ^ 2 - ∑ i, w.π i * (u i * w.step u i) := by
  have h1 : ∑ i, ∑ j, w.c i j * u i ^ 2 = ∑ i, w.π i * u i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, w.sum_c_row]
  have h2 : ∑ i, ∑ j, w.c i j * u j ^ 2 = ∑ i, w.π i * u i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, w.sum_c_col]
  have h3 : ∑ i, ∑ j, w.c i j * (u i * u j) = ∑ i, w.π i * (u i * w.step u i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [step, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [c]; ring
  have hexp : ∑ i, ∑ j, w.c i j * (u i - u j) ^ 2
      = (∑ i, ∑ j, w.c i j * u i ^ 2) + (∑ i, ∑ j, w.c i j * u j ^ 2)
        - 2 * ∑ i, ∑ j, w.c i j * (u i * u j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [loss, hexp, h1, h2, h3]
  ring

/-- **The dissipation identity** (the thesis's "the second law is an identity", for every reversible walk).
For a positive `f`, the rate `Σ π_i ((Pf)_i − f_i)/f_i` is `½ Σ c_ij (f_i − f_j)²/(f_i f_j)`. -/
theorem sum_rate_eq_dissipation (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∑ i, w.π i * ((w.step f i - f i) / f i) = w.dissipation f := by
  have hne : ∀ i, f i ≠ 0 := fun i => (hf i).ne'
  have hL : ∑ i, w.π i * ((w.step f i - f i) / f i)
      = (∑ i, ∑ j, w.c i j * (f j / f i)) - ∑ i, w.π i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hstep : w.step f i / f i = ∑ j, w.P i j * (f j / f i) := by
      rw [step, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [sub_div, div_self (hne i), hstep, mul_sub, mul_one, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by simp only [c]; ring
  have hsw : ∑ i, ∑ j, w.c i j * (f i / f j) = ∑ i, ∑ j, w.c i j * (f j / f i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [w.c_symm j i]
  have hR : w.dissipation f = (1 / 2) * ((∑ i, ∑ j, w.c i j * (f i / f j))
      + (∑ i, ∑ j, w.c i j * (f j / f i)) - 2 * ∑ i, ∑ j, w.c i j) := by
    rw [dissipation]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := hne i
    have h2 := hne j
    field_simp
    ring
  have hrow : ∑ i, ∑ j, w.c i j = ∑ i, w.π i := Finset.sum_congr rfl fun i _ => w.sum_c_row i
  rw [hL, hR, hsw, hrow]
  ring

/-- **The second law in continuous time, as an identity.** Along `df/dt = (P − 1)f`, at a time where `f` is
positive, `dR/dt = −½ Σ c_ij (f_i − f_j)²/(f_i f_j)`. -/
theorem hasDerivAt_R {f : ℝ → ι → ℝ} {t : ℝ} (hpos : ∀ i, 0 < f t i)
    (hd : ∀ i, HasDerivAt (fun s => f s i) (w.step (f t) i - f t i) t) :
    HasDerivAt (fun s => w.R (f s)) (-(w.dissipation (f t))) t := by
  have h1 : ∀ i ∈ (Finset.univ : Finset ι), HasDerivAt (fun s => w.π i * Real.log (f s i))
      (w.π i * ((w.step (f t) i - f t i) / f t i)) t :=
    fun i _ => ((hd i).log (hpos i).ne').const_mul (w.π i)
  have h2 := (HasDerivAt.fun_sum h1).neg
  rw [w.sum_rate_eq_dissipation (f t) hpos] at h2
  exact h2

/-- **The second law for one step.** `R(Pf) ≤ R(f)`: Jensen's inequality for the logarithm and stationarity of
the weights. -/
theorem R_step_le (f : ι → ℝ) (hf : ∀ i, 0 < f i) : w.R (w.step f) ≤ w.R f := by
  have hj : ∀ i, ∑ j, w.P i j * Real.log (f j) ≤ Real.log (w.step f i) := by
    intro i
    have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.univ)
      (w := fun j => w.P i j) (p := f) (fun j _ => w.P_nonneg i j) (w.ward i) (fun j _ => hf j)
    simpa [step, smul_eq_mul] using h
  have hswap : ∑ i, w.π i * ∑ j, w.P i j * Real.log (f j) = ∑ j, w.π j * Real.log (f j) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← w.sum_c_col j, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by simp only [c]; ring
  rw [R, R, neg_le_neg_iff, ← hswap]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hj i) (w.π_pos i).le

/-- `(log x − log y)² ≤ (x − y)²/(xy)`: with `v = ½ log(x/y)` it is `v² ≤ sinh² v`. -/
lemma log_sub_log_sq_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (Real.log x - Real.log y) ^ 2 ≤ (x - y) ^ 2 / (x * y) := by
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = (Real.log x - Real.log y) / 2 := ⟨_, rfl⟩
  have hu : Real.log x - Real.log y = 2 * v := by rw [hv]; ring
  have h1 : v ^ 2 ≤ Real.sinh v ^ 2 := by
    rw [sq_le_sq, Real.abs_sinh]
    exact Real.self_le_sinh_iff.mpr (abs_nonneg v)
  have he : Real.exp (2 * v) = x / y := by
    rw [← hu, Real.exp_sub, Real.exp_log hx, Real.exp_log hy]
  have hs : 4 * Real.sinh v ^ 2 = Real.exp (2 * v) + Real.exp (-(2 * v)) - 2 := by
    have e1 : Real.exp (2 * v) = Real.exp v ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
    have e2 : Real.exp (-(2 * v)) = Real.exp (-v) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have e3 : Real.exp v * Real.exp (-v) = 1 := by
      rw [← Real.exp_add]
      simp
    rw [Real.sinh_eq, e1, e2]
    linear_combination (-2) * e3
  have hxne := hx.ne'
  have hyne := hy.ne'
  have hfinal : (x - y) ^ 2 / (x * y) = Real.exp (2 * v) + Real.exp (-(2 * v)) - 2 := by
    rw [Real.exp_neg, he]
    field_simp
    ring
  rw [hu, hfinal, ← hs]
  nlinarith [h1]

/-- **The entropy's rate is at least the loss of `log f`.** Each term `(f_i − f_j)²/(f_i f_j)` is at least
`(log f_i − log f_j)²`, over the same conductances. So a bound from below on the loss (a gap) is a bound from
below on the dissipation of entropy. -/
theorem loss_log_le_dissipation (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    w.loss (fun i => Real.log (f i)) ≤ w.dissipation f := by
  unfold loss dissipation
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (log_sub_log_sq_le (hf i) (hf j)) (w.c_nonneg i j)

end Walk

end YangMills
