import YMGap.LatticeClasses

/-!
# `PolyakovClasses` — Polyakov-loop phases on the lattice classes

## What this file states

The holonomy model of the thesis (Chapter 5 §5.5.5 items (xiii), (xxix), (xxx), written 2026-11-16 against
*The Hawking–Page transition at weak coupling*, hexagon:2611.00175v1) puts one Polyakov loop `uᵢ = rᵢ e^{iχᵢ}`
on each lattice class and couples neighbouring classes through the half-step counts,
`z Σ πᵢ Pᵢⱼ rᵢ rⱼ cos(χᵢ − χⱼ)`. In the paper the effective action of the holonomy is invariant under the centre
of the gauge group, which at large `N` is the rotation `uₙ ↦ e^{inα} uₙ`; on the classes it is
`χᵢ ↦ χᵢ + α` for every class at once. In the ordered phase, at a uniform modulus, what is left is the coupling
of the phases. This file states that coupling for any reversible walk of `YMGap/WalkEntropy.lean` and proves:

* **`Walk.phaseEnergy_shift`**: the coupling `−Σ cᵢⱼ cos(χᵢ − χⱼ)` is invariant under the centre rotation.
* **`Walk.phaseEnergy_ge`**, **`Walk.phaseEnergy_const`**: its minimum `−Σ πᵢ` is reached at the flat (common)
  phase. The excess is `Σ cᵢⱼ (1 − cos(χᵢ − χⱼ))` (`phaseEnergy_add_total`).
* **`Walk.phaseExcess_le_loss`**, **`Walk.loss_le_phaseExcess_add`**: the excess is the walk's loss
  `½ Σ cᵢⱼ (χᵢ − χⱼ)²` (the Dirichlet form, the stiffness of the phases) up to a quartic remainder, from above
  exactly and from below for phase differences at most one radian (`Real.cos_bound`).
* **`HalfStepFamily.loss_mul`**: for a family of lattice classes the loss is the form of the Laplacian
  `(q + 1) − B_q`: `(q + 1) · loss u = Σ mᵢ uᵢ ((q + 1) uᵢ − Σⱼ countᵢⱼ uⱼ)`.
* **`HalfStepFamily.phase_stiffness`**: with the bound of Ramanujan and Deligne the relative phases are stiff,
  `(√q − 1)²/(q + 1) · var χ ≤ loss χ`, and the excess of the coupling is at least that minus the quartic
  remainder. The only flat direction is the centre rotation (`var_eq_zero_of_loss_eq_zero`).
* **`level167_two_phase_stiffness`**, **`level167_three_phase_stiffness`**: at level 167, norms 2 and 3, with
  no hypothesis (the certificates of `LatticeClasses.lean`).

## What it does not state

The holonomies here are placed on the classes by hand; no gauge field, no transfer matrix in time, and no
measure on the phases is constructed. The coupling is the leading strong-coupling form of a Polyakov-loop
effective action (Polónyi–Szlachányi; Green–Karsch; cited by name in the thesis, not derived). Nothing here is a
step on `WordLossContraction`, the open statement of `YMGap/LossContraction.lean`.
-/

namespace YangMills

open Finset

namespace Walk

variable {ι : Type*} [Fintype ι] (w : Walk ι)

/-- **The coupling of Polyakov-loop phases** at unit modulus: `−Σᵢⱼ cᵢⱼ cos(χᵢ − χⱼ)`. -/
noncomputable def phaseEnergy (χ : ι → ℝ) : ℝ := -∑ i, ∑ j, w.c i j * Real.cos (χ i - χ j)

/-- **The centre rotation is an exact symmetry**: shifting every phase by `α` changes nothing. -/
theorem phaseEnergy_shift (χ : ι → ℝ) (α : ℝ) :
    w.phaseEnergy (fun i => χ i + α) = w.phaseEnergy χ := by
  unfold phaseEnergy
  simp only [add_sub_add_right_eq_sub]

lemma sum_c_eq_total : ∑ i, ∑ j, w.c i j = w.total := by
  unfold total
  exact Finset.sum_congr rfl fun i _ => w.sum_c_row i

/-- **The excess over the flat phase**: `phaseEnergy χ + Σ πᵢ = Σᵢⱼ cᵢⱼ (1 − cos(χᵢ − χⱼ))`. -/
theorem phaseEnergy_add_total (χ : ι → ℝ) :
    w.phaseEnergy χ + w.total = ∑ i, ∑ j, w.c i j * (1 - Real.cos (χ i - χ j)) := by
  rw [← w.sum_c_eq_total, phaseEnergy]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  ring

/-- **The flat phase is the minimum**: `−Σ πᵢ ≤ phaseEnergy χ`. -/
theorem phaseEnergy_ge (χ : ι → ℝ) : -w.total ≤ w.phaseEnergy χ := by
  have h : 0 ≤ ∑ i, ∑ j, w.c i j * (1 - Real.cos (χ i - χ j)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (w.c_nonneg i j) (by linarith [Real.cos_le_one (χ i - χ j)])
  linarith [w.phaseEnergy_add_total χ]

/-- At a common phase the coupling takes its minimum. -/
theorem phaseEnergy_const (a : ℝ) : w.phaseEnergy (fun _ => a) = -w.total := by
  have h := w.phaseEnergy_add_total (fun _ => a)
  simp only [sub_self, Real.cos_zero, mul_zero, Finset.sum_const_zero] at h
  linarith

/-- **The excess is at most the loss** (the Dirichlet form `½ Σ cᵢⱼ (χᵢ − χⱼ)²`), since `1 − cos x ≤ x²/2`. -/
theorem phaseExcess_le_loss (χ : ι → ℝ) : w.phaseEnergy χ + w.total ≤ w.loss χ := by
  rw [w.phaseEnergy_add_total, loss, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hc := w.c_nonneg i j
  have hcos := Real.one_sub_sq_div_two_le_cos (x := χ i - χ j)
  nlinarith

/-- **The loss is the excess up to a quartic remainder**: for phase differences of at most one radian,
`loss χ ≤ excess + (5/96) Σ cᵢⱼ (χᵢ − χⱼ)⁴` (`Real.cos_bound`). So the second-order part of the coupling at the
flat phase is exactly the loss: the stiffness matrix of the phases is the walk's Laplacian. -/
theorem loss_le_phaseExcess_add (χ : ι → ℝ) (hsmall : ∀ i j, |χ i - χ j| ≤ 1) :
    w.loss χ ≤ w.phaseEnergy χ + w.total + 5 / 96 * ∑ i, ∑ j, w.c i j * (χ i - χ j) ^ 4 := by
  rw [w.phaseEnergy_add_total, loss, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hc := w.c_nonneg i j
  have hb := Real.cos_bound (hsmall i j)
  have h4 : |χ i - χ j| ^ 4 = (χ i - χ j) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
  rw [h4] at hb
  have hb' : (χ i - χ j) ^ 2 / 2 ≤ 1 - Real.cos (χ i - χ j) + (χ i - χ j) ^ 4 * (5 / 96) := by
    linarith [(abs_le.mp hb).2]
  nlinarith

/-- **The only flat direction is the centre rotation**: if one step contracts by `r² < 1` off the constants, a
phase configuration of zero loss has zero variance. -/
theorem var_eq_zero_of_loss_eq_zero [Nonempty ι] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hc : w.Contracts (r ^ 2)) (χ : ι → ℝ) (h0 : w.loss χ = 0) : w.var χ = 0 := by
  have hp := w.poincare hr0 hc χ
  have hv : 0 ≤ w.var χ := by
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = -(w.wsum χ) / w.total := ⟨_, rfl⟩
    have hT := w.total_pos
    have e : w.var χ = w.ip (fun i => χ i + a) (fun i => χ i + a) := by
      show w.ip χ χ - w.wsum χ ^ 2 / w.total = _
      rw [w.ip_add_const, ha]
      field_simp
      ring
    rw [e]
    exact w.ip_self_nonneg _
  rw [h0] at hp
  have h1r : 0 < 1 - r := by linarith
  nlinarith

end Walk

namespace HalfStepFamily

variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- **The loss is the form of the Laplacian `(q + 1) − B_q`**: `(q + 1) · loss u = Σ mᵢ uᵢ ((q + 1) uᵢ − Σⱼ
countᵢⱼ uⱼ)`. In the thesis this is `L_q = (q + 1)I − B_q`, the phase Hessian of the ordered phase at the place
`q` (Chapter 5 §5.5.5 item (xxix)). -/
theorem loss_mul (u : ι → ℝ) :
    ((F.q : ℝ) + 1) * F.walk.loss u
      = ∑ i, F.mass i * (u i * (((F.q : ℝ) + 1) * u i - ∑ j, (F.count i j : ℝ) * u j)) := by
  have hq : ((F.q : ℝ) + 1) ≠ 0 := by positivity
  rw [F.walk.loss_eq]
  simp only [walk, Walk.ofRowSum, Walk.step]
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ∑ j, (F.count i j : ℝ) / ((F.q : ℝ) + 1) * u j
      = (∑ j, (F.count i j : ℝ) * u j) / ((F.q : ℝ) + 1) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  field_simp

/-- **The relative phases are stiff.** With the bound of Ramanujan and Deligne, the loss of a phase
configuration is at least `(√q − 1)²/(q + 1)` times its variance, and the excess of the Polyakov coupling over
the flat phase is at least that minus the quartic remainder, for phase differences of at most one radian. -/
theorem phase_stiffness [Nonempty ι] (h : F.Ramanujan) (χ : ι → ℝ) (hsmall : ∀ i j, |χ i - χ j| ≤ 1) :
    (Real.sqrt F.q - 1) ^ 2 / ((F.q : ℝ) + 1) * F.walk.var χ
        - 5 / 96 * ∑ i, ∑ j, F.walk.c i j * (χ i - χ j) ^ 4
      ≤ F.walk.phaseEnergy χ + F.walk.total := by
  have h1 := F.poincare h χ
  have h2 := F.walk.loss_le_phaseExcess_add χ hsmall
  linarith

end HalfStepFamily

/-- **Level 167, norm 2: the Polyakov phases are stiff with no hypothesis**, at rate `(√2 − 1)²/3`. -/
theorem level167_two_phase_stiffness (χ : Fin 15 → ℝ) (hsmall : ∀ i j, |χ i - χ j| ≤ 1) :
    (Real.sqrt level167_two.q - 1) ^ 2 / ((level167_two.q : ℝ) + 1) * level167_two.walk.var χ
        - 5 / 96 * ∑ i, ∑ j, level167_two.walk.c i j * (χ i - χ j) ^ 4
      ≤ level167_two.walk.phaseEnergy χ + level167_two.walk.total :=
  level167_two.phase_stiffness level167_two_ramanujan χ hsmall

/-- **Level 167, norm 3 (the strong sector of the thesis): the same**, at rate `(√3 − 1)²/4`. -/
theorem level167_three_phase_stiffness (χ : Fin 15 → ℝ) (hsmall : ∀ i j, |χ i - χ j| ≤ 1) :
    (Real.sqrt level167_three.q - 1) ^ 2 / ((level167_three.q : ℝ) + 1) * level167_three.walk.var χ
        - 5 / 96 * ∑ i, ∑ j, level167_three.walk.c i j * (χ i - χ j) ^ 4
      ≤ level167_three.walk.phaseEnergy χ + level167_three.walk.total :=
  level167_three.phase_stiffness level167_three_ramanujan χ hsmall

end YangMills
