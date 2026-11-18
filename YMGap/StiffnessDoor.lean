import YMGap.BoxDoor
import YMGap.PinnedStiffness

/-!
# The door from the stiffness of a pinned cell to the start (2026-11-18)

Tom, 2026-11-18: "Yes, write it" (the statement that joins the stiffness line to the start, after the review found
that no module of the line from `PinnedStiffness` to `ModeGain` reaches a door).

## The statement

The O(3) paper's proposition "Preliminary mixing and rectangular doubling" (`preliminary.tex`) has a stiffness bound
as its hypothesis and the doubling defect as its conclusion: if every pinned square has stiffness `H_Q ≤ b`, then
`4 log Z(n, w) − log Z(2n, 2w) ≤ C e^{−c min(n, w) / X(b)}`, with a mixing length `X(b)`. Here, for the Wilson law on
the cubic tori of their submission:

* **`StiffnessBound g β b`**: every pinned cell of every torus (`PinnedStiffness.pinnedLaw`, any set of free links, any
  boundary), under every twist of the plaquettes of field energy at most one, has stiffness at most `b`.
  **`stiffnessBound_two_beta`**: it holds with `b = 2β` (`PinnedStiffness.pinned_stiffness_le`). This is the
  hypothesis of their proposition, and it is a theorem.
* **`PinnedMixing X K`** (open): at every coupling `β ≥ 0`, if `StiffnessBound g β b`, then on every torus of side
  `n ≥ X(b)` the doubling defect `log Z(n) − log Z(2n)/16` is at most `K e^{−n / X(b)}`. It is asked only beyond the
  mixing length: on smaller tori at weak coupling the defect carries the `log β` of the flat directions, so a bound
  on every torus with one `K` would be false.
* **`MixingLength X`** (open): along every family with their history and every `Final` on it, the lattice spacing
  times the mixing length at `b = 2β` stays bounded, `a · X(2β) ≤ L`.
* **`ownStart_of_mixing`**: the two give `BoxDoor.FamilyOwnStart`, with the start cube the whole torus (`k = 0`) and
  the rate `Δ = 1/(2L)`; **`jointExistenceWithGap_of_pinnedMixing`**: the terminal.

## What it joins, and what it does not

* Of the stiffness line only `PinnedStiffness` enters: its bound `H ≤ 2β` discharges the hypothesis of the proposition.
  Since that bound holds at every coupling, `PinnedMixing` is in effect a bound on the doubling defect with a mixing
  length that is a function of the coupling; the stiffness says which function the paper's method would give.
* The rest of the line (`CornerTwist` … `ModeGain`: the Ward identities, the commutator bound, the family bound) does
  not appear in the statement. In the paper those are tools inside the proof of the proposition: the stiffness
  iteration lowers the stiffness from `b` to a threshold over `log X(b)` scales. Writing that step as a statement
  needs the stiffness of a cell of side `m` under twists spread at scale `m` (a single plaquette's twist has stiffness
  of order `β` at every scale), which is not defined here. That step is where the four-dimensional gain is needed,
  and `ModeGain` counts that their modes do not give it.
* **`MixingLength` is where asymptotic freedom enters.** The family's spacing goes to zero as its coupling grows; the
  inequality asks the mixing length in lattice units to be at most a constant over the spacing, i.e. to grow no
  faster than the correlation length. The O(3) paper's own mixing length is `X(b) = C e^{(4π − η) b}`, within a factor
  two of the O(3) running in the exponent, which is too large for this; the paper runs its renormalisation group down
  to one fixed coupling first. For Yang–Mills that is line B (`ReferenceGapAbove`, at the reference coupling of their
  levels), whose statement is on their reference-level theory, not on the Wilson law of these cells.
* The pair is a factoring of `FamilyOwnStart` into a statement at each coupling (`PinnedMixing`) and a statement about
  the family's couplings and spacings (`MixingLength`), not a reduction of its content.
-/

namespace YangMills

namespace StiffnessDoor

open MeasureTheory PinnedStiffness Filter

noncomputable section

/-- **The stiffness bound** of the O(3) paper's preliminary mixing, for the Wilson law: every pinned cell of every
torus, under every twist of the plaquettes of field energy at most one, has stiffness at most `b`. -/
def StiffnessBound (g : GaugeGroup) (β b : ℝ) : Prop :=
  ∀ (l : ℕ+) (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (V : Configuration g l)
    (τ : Site l × Directions → g.image),
    fieldEnergy τ ≤ 1 → stiffness β (pinnedLaw Λ g.core.probHaar V) τ ≤ b

/-- **The stiffness bound holds with `b = 2β`**, at every coupling `β ≥ 0` (`PinnedStiffness.pinned_stiffness_le`). -/
theorem stiffnessBound_two_beta (g : GaugeGroup) {β : ℝ} (hβ : 0 ≤ β) : StiffnessBound g β (2 * β) := by
  intro l Λ _ V τ hτ
  have hP : @IsProbabilityMeasure g.image (inferInstance : MeasurableSpace g.image) g.core.probHaar :=
    inferInstanceAs (IsProbabilityMeasure g.core.probHaar)
  have h := @pinned_stiffness_le g l Λ _ β hβ g.core.probHaar hP V τ
  have h2 : 2 * β * fieldEnergy τ ≤ 2 * β * 1 := mul_le_mul_of_nonneg_left hτ (by linarith)
  linarith

/-- **The doubling defect** of the cubic torus of side `n` at the coupling `β`: `log Z(n) − log Z(2n)/16`, with their
Wilson partition function. -/
def doublingDefect (g : GaugeGroup) (n : YM.Lattice.Side) (β : ℝ) : ℝ :=
  Real.log (YM.Wilson.partition g.core n β) - Real.log (YM.Wilson.partition g.core (2 * n) β) / 16

/-- **Open input: the preliminary mixing, for the Wilson law.** There are a mixing length `X(b)` and a constant `K`
such that at every coupling `β ≥ 0`, if the stiffness bound holds with `b`, the doubling defect of every cubic torus of
side at least `X(b)` decays on the scale `X(b)`. -/
def PinnedMixing (X : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ β b : ℝ, 0 ≤ β → StiffnessBound g β b →
    ∀ n : YM.Lattice.Side, X b ≤ ((n : ℕ) : ℝ) →
      doublingDefect g n β ≤ K * Real.exp (-(((n : ℕ) : ℝ) / X b))

/-- **Open input: the mixing length against the family's spacing.** Along every family with their history and every
`Final` on it, the mixing length at the stiffness bound `2β` is positive and at most a constant over the lattice
spacing. -/
def MixingLength (X : ℝ → ℝ) : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∃ L : ℝ, 0 < L ∧ ∀ᶠ x in o.fuse,
        0 < X (2 * C.beta x.1 x.2) ∧ C.S.a x.1 * X (2 * C.beta x.1 x.2) ≤ L

/-- `K e^{−t₁} ≤ c e^{−t₂/2}` when `t₂ ≤ t₁` and `t₂/2 ≥ log(max K c / c)`. -/
lemma exp_chain {K c t₁ t₂ : ℝ} (hc : 0 < c) (h12 : t₂ ≤ t₁)
    (hlog : Real.log (max K c / c) ≤ t₂ / 2) :
    K * Real.exp (-t₁) ≤ c * Real.exp (-(t₂ / 2)) := by
  have hK'c : c ≤ max K c := le_max_right _ _
  have hK'0 : 0 < max K c := lt_of_lt_of_le hc hK'c
  have s1 : K * Real.exp (-t₁) ≤ max K c * Real.exp (-t₁) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  have s2 : max K c * Real.exp (-t₁) ≤ max K c * Real.exp (-t₂) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hK'0.le
  have s3 : Real.exp (-t₂) = Real.exp (-(t₂ / 2)) * Real.exp (-(t₂ / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e : Real.exp (-Real.log (max K c / c)) = c / max K c := by
    rw [Real.exp_neg, Real.exp_log (div_pos hK'0 hc), inv_div]
  have s4 : Real.exp (-(t₂ / 2)) ≤ c / max K c := by
    have h : Real.exp (-(t₂ / 2)) ≤ Real.exp (-Real.log (max K c / c)) :=
      Real.exp_le_exp.mpr (neg_le_neg hlog)
    rwa [e] at h
  have s5 : max K c * Real.exp (-(t₂ / 2)) ≤ c := by
    have h := mul_le_mul_of_nonneg_left s4 hK'0.le
    rwa [mul_div_cancel₀ c hK'0.ne'] at h
  calc K * Real.exp (-t₁) ≤ max K c * Real.exp (-t₂) := s1.trans s2
    _ = max K c * Real.exp (-(t₂ / 2)) * Real.exp (-(t₂ / 2)) := by rw [s3, mul_assoc]
    _ ≤ c * Real.exp (-(t₂ / 2)) := mul_le_mul_of_nonneg_right s5 (Real.exp_pos _).le

/-- **The preliminary mixing and the mixing length give the start** (`BoxDoor.FamilyOwnStart`), with the whole torus
as the start cube and the rate `1/(2L)`. -/
theorem ownStart_of_mixing {X : ℝ → ℝ} {K : ℝ} (hM : PinnedMixing X K) (hL : MixingLength X) :
    FamilyOwnStart := by
  intro g hg C hm o S F c hc
  obtain ⟨L, hL0, hev⟩ := hL g hg C hm o S F
  obtain ⟨P, hP⟩ := exists_nat_ge (max L (2 * L * Real.log (max K c / c)))
  refine ⟨1 / (2 * L), by positivity, ?_⟩
  filter_upwards [hev, eventually_period_ge C o P] with x hx hper
  obtain ⟨hX0, hXL⟩ := hx
  refine ⟨0, C.side x.1 x.2, 2 * C.side x.1 x.2, ?_, ?_, ?_⟩
  · rw [BlockRoute.W_zero, one_mul]
  · rw [PNat.mul_coe]
    rfl
  · have hβ := TimeDefectRoute.beta_nonneg hm x.1 x.2
    have hper' : C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) = (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) :=
      C.S.span_side x.1 x.2
    have hn0 : (0 : ℝ) < (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) := by exact_mod_cast (C.side x.1 x.2).pos
    have hPer : (P : ℝ) ≤ C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) := by
      rw [hper']
      exact_mod_cast hper
    have hPL := hP.trans hPer
    have hLan : L ≤ C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) := (le_max_left _ _).trans hPL
    have hlog : 2 * L * Real.log (max K c / c) ≤ C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) :=
      (le_max_right _ _).trans hPL
    have ha0 : 0 < C.S.a x.1 := by nlinarith
    have hXn : X (2 * C.beta x.1 x.2) ≤ (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) := by nlinarith
    have hmix := hM g hg (C.beta x.1 x.2) (2 * C.beta x.1 x.2) hβ (stiffnessBound_two_beta g hβ)
      (C.side x.1 x.2) hXn
    unfold doublingDefect at hmix
    have h12 : C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) / L
        ≤ (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) / X (2 * C.beta x.1 x.2) := by
      rw [div_le_div_iff₀ hL0 hX0]
      nlinarith
    have hl2 : Real.log (max K c / c) ≤ C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) / L / 2 := by
      rw [div_div, le_div_iff₀ (by positivity)]
      linarith
    refine hmix.trans ((exp_chain hc h12 hl2).trans_eq ?_)
    congr 2
    field_simp

/-- **The terminal from the preliminary mixing and the mixing length.** -/
theorem jointExistenceWithGap_of_pinnedMixing {X : ℝ → ℝ} {K : ℝ} (hM : PinnedMixing X K)
    (hL : MixingLength X) : JointExistenceWithGap :=
  jointExistenceWithGap_of_ownStart (ownStart_of_mixing hM hL)

end

end StiffnessDoor

end YangMills
