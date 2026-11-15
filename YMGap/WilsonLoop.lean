import ChallengeSpec

/-!
# Wilson loops on the submission's lattice (2026-11-14)

The OpenAI submission's observables are local: each lattice insertion depends on the links in a fixed finite stencil
(`WilsonRegularity.localSupport`). A Wilson loop of fixed physical size meets more and more links as the spacing
shrinks, so it is not one of those observables, and the assessment lists Wilson loops among the open questions. This
file defines the loop on the submission's own configurations (`YangMills.Configuration`, from `PublicWilson.lean`) and
proves the facts that do not need the measure.

## What is here

* `Step`, `IsPath`, `IsLoop`: steps along lattice axes, forward or backward, and paths made of them.
* `holonomy U γ`: the ordered product of the link variables along `γ`.
* `gaugeAct t U`: the gauge transformation of `WilsonRegularity.invariant`.
* `holonomy_gaugeAct`: along a path from `a` to `b` the holonomy transforms to `t a * holonomy U γ * (t b)⁻¹`.
* `wilsonLoop U γ`: the normalised trace of the holonomy, and
  * `wilsonLoop_gaugeAct`: it is gauge invariant on closed paths;
  * `norm_wilsonLoop_le_one`: it is bounded by one;
  * `holonomy_square`: the elementary square has holonomy `plaquette U x i j`;
  * `wilsonEnergy_eq_sum_wilsonLoop`: the submission's Wilson energy is `Σ (1 − Re W(square))`.
* `wilsonEnergy_nonneg`, `wilsonEnergy_le`: `0 ≤ wilsonEnergy U ≤ 2 · (number of plaquettes)`.

## What is not here

Nothing about expectations; see `YMGap/WilsonLaw.lean`. No area law and no continuum limit of loops.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open scoped BigOperators

variable {g : GaugeGroup} {l : ℕ+}

/-! ## Steps, paths and holonomy -/

/-- One step along a lattice axis. A forward step runs along the link `(site, axis)` from `site` to
`site + e_axis`; a backward step runs along the same link the other way. -/
structure Step (l : ℕ+) where
  site : Site l
  axis : Axis
  forward : Bool

namespace Step

/-- The link the step runs along. -/
def link (s : Step l) : Site l × Axis := (s.site, s.axis)

/-- Where the step starts. -/
def src (s : Step l) : Site l := if s.forward then s.site else s.site + Pi.single s.axis 1

/-- Where the step ends. -/
def tgt (s : Step l) : Site l := if s.forward then s.site + Pi.single s.axis 1 else s.site

/-- The transport along the step: the link variable, or its inverse for a backward step. -/
def transport (U : Configuration g l) (s : Step l) : g.image :=
  if s.forward then U s.link else (U s.link)⁻¹

end Step

/-- The ordered product of the transports along a list of steps. -/
def holonomy (U : Configuration g l) : List (Step l) → g.image
  | [] => 1
  | s :: γ => s.transport U * holonomy U γ

/-- The steps join up, from `a` to `b`. -/
def IsPath : Site l → List (Step l) → Site l → Prop
  | a, [], b => a = b
  | a, s :: γ, b => s.src = a ∧ IsPath s.tgt γ b

/-- A closed path. -/
def IsLoop (γ : List (Step l)) : Prop := ∃ a, IsPath a γ a

/-- The gauge transformation by `t`, in the convention of `WilsonRegularity.invariant`. -/
def gaugeAct (t : Site l → g.image) (U : Configuration g l) : Configuration g l :=
  fun e => t e.1 * U e * (t (e.1 + Pi.single e.2 1))⁻¹

lemma Step.transport_gaugeAct (t : Site l → g.image) (U : Configuration g l) (s : Step l) :
    s.transport (gaugeAct t U) = t s.src * s.transport U * (t s.tgt)⁻¹ := by
  unfold Step.transport Step.src Step.tgt gaugeAct Step.link
  by_cases h : s.forward
  · simp [h]
  · simp [h, mul_assoc]

/-- **Gauge covariance of the holonomy.** Along a path from `a` to `b` it transforms by `t a` on the left and
`(t b)⁻¹` on the right. -/
theorem holonomy_gaugeAct (t : Site l → g.image) (U : Configuration g l) :
    ∀ (γ : List (Step l)) (a b : Site l), IsPath a γ b →
      holonomy (gaugeAct t U) γ = t a * holonomy U γ * (t b)⁻¹
  | [], a, b, h => by
      have hab : a = b := h
      subst hab
      simp [holonomy]
  | s :: γ, a, b, h => by
      obtain ⟨hs, hγ⟩ := h
      simp only [holonomy]
      rw [Step.transport_gaugeAct, holonomy_gaugeAct t U γ _ _ hγ, hs]
      group

/-! ## The elementary square -/

/-- The boundary of the elementary square at `x` in the plane `(i, j)`, in the order of `plaquette`. -/
def square (x : Site l) (i j : Axis) : List (Step l) :=
  [⟨x, i, true⟩, ⟨x + Pi.single i 1, j, true⟩, ⟨x + Pi.single j 1, i, false⟩, ⟨x, j, false⟩]

lemma holonomy_square (U : Configuration g l) (x : Site l) (i j : Axis) :
    holonomy U (square x i j) = plaquette U x i j := by
  simp [holonomy, square, Step.transport, Step.link, plaquette]

lemma isPath_square (x : Site l) (i j : Axis) : IsPath x (square x i j) x := by
  simp [IsPath, square, Step.src, Step.tgt, add_right_comm]

lemma isLoop_square (x : Site l) (i j : Axis) : IsLoop (square x i j) := ⟨x, isPath_square x i j⟩

/-! ## Traces -/

lemma trace_conj (a h : g.image) : (a * h * a⁻¹).val.val.trace = h.val.val.trace := by
  have h1 : (a * h * a⁻¹).val.val = (a * h).val.val * (a⁻¹).val.val := rfl
  have h2 : (a⁻¹).val.val * (a * h).val.val = (a⁻¹ * (a * h)).val.val := rfl
  rw [h1, Matrix.trace_mul_comm, h2, inv_mul_cancel_left]

/-- The trace of a unitary matrix of size `n + 1` has norm at most `n + 1`. -/
lemma norm_trace_le (h : g.image) : ‖h.val.val.trace‖ ≤ ((g.n + 1 : ℕ) : ℝ) := by
  have hentry : ∀ i : Fin (g.n + 1), ‖h.val.val i i‖ ≤ 1 :=
    fun i => entry_norm_bound_of_unitary h.val.2 i i
  calc ‖h.val.val.trace‖ = ‖∑ i, h.val.val i i‖ := rfl
    _ ≤ ∑ i, ‖h.val.val i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (g.n + 1), (1 : ℝ) := Finset.sum_le_sum fun i _ => hentry i
    _ = ((g.n + 1 : ℕ) : ℝ) := by simp

/-! ## The Wilson loop -/

/-- **The Wilson loop**: the normalised trace of the holonomy around `γ`. -/
def wilsonLoop (U : Configuration g l) (γ : List (Step l)) : ℂ :=
  (holonomy U γ).val.val.trace / ((g.n + 1 : ℕ) : ℂ)

/-- **Gauge invariance.** The Wilson loop of a closed path does not change under a gauge transformation. -/
theorem wilsonLoop_gaugeAct (t : Site l → g.image) (U : Configuration g l) {γ : List (Step l)}
    (hγ : IsLoop γ) : wilsonLoop (gaugeAct t U) γ = wilsonLoop U γ := by
  obtain ⟨a, ha⟩ := hγ
  unfold wilsonLoop
  rw [holonomy_gaugeAct t U γ a a ha, trace_conj]

/-- **Boundedness.** A Wilson loop has norm at most one, on every configuration and every list of steps. -/
theorem norm_wilsonLoop_le_one (U : Configuration g l) (γ : List (Step l)) : ‖wilsonLoop U γ‖ ≤ 1 := by
  unfold wilsonLoop
  have hpos : (0 : ℝ) < ((g.n + 1 : ℕ) : ℝ) := by positivity
  rw [norm_div, Complex.norm_natCast, div_le_one hpos]
  exact norm_trace_le _

lemma wilsonLoop_square (U : Configuration g l) (x : Site l) (i j : Axis) :
    wilsonLoop U (square x i j) = (plaquette U x i j).val.val.trace / ((g.n + 1 : ℕ) : ℂ) := by
  unfold wilsonLoop
  rw [holonomy_square]

lemma re_wilsonLoop_square (U : Configuration g l) (x : Site l) (i j : Axis) :
    (wilsonLoop U (square x i j)).re
      = ((plaquette U x i j).val.val.trace).re / ((g.n + 1 : ℕ) : ℝ) := by
  rw [wilsonLoop_square, ← Complex.ofReal_natCast, Complex.div_ofReal_re]

/-- **The Wilson energy is a sum over elementary loops**: `Σ (1 − Re W(square))`. -/
theorem wilsonEnergy_eq_sum_wilsonLoop (U : Configuration g l) :
    wilsonEnergy U
      = ∑ p : Site l × Directions, (1 - (wilsonLoop U (square p.1 p.2.val.1 p.2.val.2)).re) := by
  unfold wilsonEnergy
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [re_wilsonLoop_square]

lemma abs_re_wilsonLoop_le_one (U : Configuration g l) (γ : List (Step l)) :
    |(wilsonLoop U γ).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (norm_wilsonLoop_le_one U γ)

/-- The Wilson energy is nonnegative. -/
theorem wilsonEnergy_nonneg (U : Configuration g l) : 0 ≤ wilsonEnergy U := by
  rw [wilsonEnergy_eq_sum_wilsonLoop]
  refine Finset.sum_nonneg fun p _ => ?_
  have := (abs_le.mp (abs_re_wilsonLoop_le_one U (square p.1 p.2.val.1 p.2.val.2))).2
  linarith

/-- The Wilson energy is at most twice the number of plaquettes. -/
theorem wilsonEnergy_le (U : Configuration g l) :
    wilsonEnergy U ≤ 2 * (Fintype.card (Site l × Directions) : ℝ) := by
  rw [wilsonEnergy_eq_sum_wilsonLoop]
  calc ∑ p : Site l × Directions, (1 - (wilsonLoop U (square p.1 p.2.val.1 p.2.val.2)).re)
      ≤ ∑ _p : Site l × Directions, (2 : ℝ) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have := (abs_le.mp (abs_re_wilsonLoop_le_one U (square p.1 p.2.val.1 p.2.val.2))).1
        linarith
    _ = 2 * (Fintype.card (Site l × Directions) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

end YangMills
