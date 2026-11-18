import YMGap.StiffnessIteration

/-!
# The stiffness iteration started at the reference scale: no rate against the running (2026-11-18)

Tom, 2026-11-18: "Yes, re-base it" (start the iteration at their reference level, so that only a bounded number of
doublings below the reference coupling is left and the rate condition `CoupledLengthAt` goes away).

## Why the door of `StiffnessIteration.lean` has no slack

`StiffnessIteration.ownStart_of_coupledByGroup` asks for a mixing scale `Xc(β)`, a function of the coupling alone,
with `a · Xc(β)` bounded along every family (`CoupledLengthAt`). From the initial bound the scale is
`Y · 2 e^{κβ + E}`. Their running (`History.Selected.running`, read in `MixingExponent.lean`) has
`β = bar + slope_g · log(1/a) + o(log(1/a))`, `slope_g = 11 C_A/(24π²)`, so:

* above the one-loop rate, `κ · slope_g > 1`, the bound fails along every family
  (`MixingExponent.not_bounded_above_exponent`, whose `κ` is `κ/2` here because it reads the scale at `2β`);
* below it, the scale would be shorter than the correlation length, which grows like `1/a ≈ e^{(β − bar)/slope_g}`
  (a mixing scale is at least a correlation length: `MixingExponent.lean`, *physics, not Lean*);
* at `κ · slope_g = 1` the bound is decided by the `o(log(1/a))` of the running, which their library does not pin.

So the iteration of that door would have to be sharp at one loop. A scale written as a function of `β` reads the
family's lengths through the running, and the running is known only to leading order.

## The door here

Read the lengths in the family's own spacing instead. Their renormalisation group runs the coupling at the one-loop
rate from the cutoff down to the reference level (`History.Selected.steps`), where it is `bar` at every cutoff and
volume (`History.reference_coupling`) and the spacing is one (`History.referenceClusters_iff_level_zero`). Cells of
the bare lattice of bounded physical size are the reference cells. Their stiffness is what that running predicts, of
the order of `bar`: a number of the family, not of the cutoff. From there a bounded number of doublings is left, and
every rate is allowed.

* **`ReferenceCellStiffnessAt g`** (open): along every family of the group, eventually, cells of some side `R₀ ≥ 2`
  and physical size `a · R₀ ≤ L₀` have stiffness at most `h₀` (`StiffAt`), with `h₀`, `L₀` fixed for the family.
  This is their running read on our cells: the weak-coupling half of the iteration, from the cutoff to the reference
  scale. Their library carries it as bounds on effective densities (`History.Selected.represents`), not as a bound on
  `cellStiff`; the reading is not in Lean.
* **`IteratesFrom g h₀ θ M`** (open): at every coupling and every side `R ≥ 2`, stiffness `h₀` at side `R` gives
  stiffness `θ` at some side `R' ∈ [R, M R]`. **`iteratesFrom_of_iteration`**: `StiffIterationAt` with constant `θ`
  and `E` gives it with `M = e^{κ h₀ + E}`, for every `κ`.
* The decorrelation is `StiffDecorrelationAt` with constant `θ` and `Y`.
* **`ownStart_of_familyScale`**: a mixing scale `X` for each lattice of a family, with `a · X` bounded along the
  family, gives `FamilyOwnStart` (the argument of `ownStart_of_coupledByGroup`, with the scale read per lattice
  instead of through `β`).
* **`ReferenceIterationByGroup`**, **`ownStart_of_reference`**, **`jointExistenceWithGap_of_referenceIteration`**:
  the three inputs, for every simple group, give the start and the terminal. The scale is `Y R'`, and
  `a · Y R' ≤ Y M L₀`.

The door lands on `FamilyOwnStart` (line A), whose route to the terminal has no other open input. It does not use
`ReferenceGap` or `ReferenceBridge`. `StiffnessIteration.lean`'s own door is unchanged.

## What it asks instead

* **Constants uniform in the bare coupling.** `θ`, `Y`, `M` may depend on the group and on `h₀`, not on `β`. Along a
  family `β` grows like `slope_g · log(1/a)`, so a power of `β` in the scale is unbounded against `a`. The O(3)
  paper's constants carry such powers (its decorrelation cells have side `R_* ⌈b^{D+C₀}⌉`, `preliminary.tex` l. 706;
  its strips cost `C b/M_*`, l. 722). On this door they have to come out as functions of the stiffness alone: above
  the reference scale the bare coupling may enter only through the stiffness. That is part of what is to be proved.
* **The open core is the same.** `IteratesFrom` from `h₀` of the order of `bar` down to a small `θ` is the passage
  from weak to strong coupling, now at one coupling per family. In four dimensions the quadratic count gives no gain
  (`ModeGain`); the fourth order vanishes on commuting twists (`FourthWard.fourth_axis`,
  `TwoSidedWard.fourth_two_axis`) and in a plane is the second response to the commutator form
  (`TwoSidedWard.fourth_two_plane_even`), the form `ModeGain` counts. So the gain has to come from the fluctuations
  transverse to the commuting (abelian) directions. Neither our Lean nor theirs has it.
* `ReferenceCellStiffnessAt` is not proved. The only bound on a cell stiffness here is `stiffAt_initial`, which is
  `β` and grows along the family.
-/

set_option autoImplicit false

namespace YangMills

namespace ReferenceStiffness

open Filter StiffnessDoor StiffnessIteration

noncomputable section

/-! ### 1. A mixing scale for each lattice of the family -/

/-- **A mixing scale read in the family's own spacing gives the start.** If along every family of every simple
group, eventually, each lattice has a scale `X > 0` with `a · X ≤ L` (one `L` for the family) such that its torus,
when at least `X` wide, has doubling defect at most `K e^{−n/X}`, then `FamilyOwnStart`, with the whole torus as the
start cube and the rate `1/(2L)`. -/
theorem ownStart_of_familyScale
    (h : ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
      ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
        ∃ K L : ℝ, 0 < L ∧ ∀ᶠ x in o.fuse, ∃ X : ℝ, 0 < X ∧ C.S.a x.1 * X ≤ L ∧
          (X ≤ (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) →
            doublingDefect g (C.side x.1 x.2) (C.beta x.1 x.2)
              ≤ K * Real.exp (-((((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) / X)))) :
    FamilyOwnStart := by
  intro g hg C hm o S F c hc
  obtain ⟨K, L, hL0, hev⟩ := h g hg C hm o S F
  obtain ⟨P, hP⟩ := exists_nat_ge (max L (2 * L * Real.log (max K c / c)))
  refine ⟨1 / (2 * L), by positivity, ?_⟩
  filter_upwards [hev, eventually_period_ge C o P] with x hx hper
  obtain ⟨X, hX0, hXL, hmixX⟩ := hx
  refine ⟨0, C.side x.1 x.2, 2 * C.side x.1 x.2, ?_, ?_, ?_⟩
  · rw [BlockRoute.W_zero, one_mul]
  · rw [PNat.mul_coe]
    rfl
  · have hper' : C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) = (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) :=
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
    have hXn : X ≤ (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) := by nlinarith
    have hmix := hmixX hXn
    unfold doublingDefect at hmix
    have h12 : C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) / L
        ≤ (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) / X := by
      rw [div_le_div_iff₀ hL0 hX0]
      nlinarith
    have hl2 : Real.log (max K c / c) ≤ C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) / L / 2 := by
      rw [div_div, le_div_iff₀ (by positivity)]
      linarith
    refine hmix.trans ((exp_chain hc h12 hl2).trans_eq ?_)
    congr 2
    field_simp

/-! ### 2. The inputs at the reference scale -/

/-- **Open input: the stiffness of the reference cells, for one gauge group.** Along every family of the group with
their history and every `Final` on it, a stiffness `h₀` and a physical size `L₀ > 0` such that at all large lattices
the cells of some side `R₀ ≥ 2` with `a · R₀ ≤ L₀` have stiffness at most `h₀`. Their running brings the coupling to
`bar` at the reference level, of spacing one; this is that running read on the cells of the bare lattice. -/
def ReferenceCellStiffnessAt (g : GaugeGroup) : Prop :=
  ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∃ h₀ L₀ : ℝ, 0 < L₀ ∧ ∀ᶠ x in o.fuse, ∃ R₀ : ℕ, 2 ≤ R₀ ∧ C.S.a x.1 * (R₀ : ℝ) ≤ L₀ ∧
        StiffAt g (C.beta x.1 x.2) R₀ h₀

/-- **Open input: from stiffness `h₀` to `θ` within a factor `M` of the side, for one gauge group**, at every coupling
and every side `R ≥ 2`. `M` depends on `h₀`, `θ` and the group, not on the coupling or the side. -/
def IteratesFrom (g : GaugeGroup) (h₀ θ M : ℝ) : Prop :=
  ∀ β : ℝ, 0 ≤ β → ∀ R : ℕ, 2 ≤ R → StiffAt g β R h₀ →
    ∃ R' : ℕ, R ≤ R' ∧ (R' : ℝ) ≤ M * R ∧ StiffAt g β R' θ

/-- **The iteration of `StiffnessIteration.lean` with constants gives it, at every rate `κ`**:
`M = e^{κ h₀ + E}`. -/
theorem iteratesFrom_of_iteration {g : GaugeGroup} {θ κ E h₀ : ℝ}
    (hI : StiffIterationAt g (fun _ => θ) κ (fun _ => E)) (hh₀ : 0 ≤ h₀) :
    IteratesFrom g h₀ θ (Real.exp (κ * h₀ + E)) := by
  intro β hβ R hR hst
  obtain ⟨R', hRR', hst', hlog⟩ := hI β hβ R hR h₀ hh₀ hst
  beta_reduce at hst' hlog
  have hR0 : (0 : ℝ) < (R : ℝ) := by
    have : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    linarith
  have hR'0 : (0 : ℝ) < (R' : ℝ) := lt_of_lt_of_le hR0 (by exact_mod_cast hRR')
  refine ⟨R', hRR', ?_, hst'⟩
  have h1 : (R' : ℝ) / R ≤ Real.exp (κ * h₀ + E) :=
    (Real.log_le_iff_le_exp (div_pos hR'0 hR0)).mp hlog
  rwa [div_le_iff₀ hR0] at h1

/-! ### 3. The door -/

/-- **The iteration started at the reference scale, for every simple group**: constants `θ`, `Y > 0`, `K` with the
decorrelation, from every stiffness an iteration to `θ` within a bounded factor of the side, and the stiffness of the
reference cells. -/
def ReferenceIterationByGroup : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∃ θ Y K : ℝ, 0 < Y ∧
    StiffDecorrelationAt g (fun _ => θ) (fun _ => Y) K ∧
    (∀ h₀ : ℝ, ∃ M : ℝ, 0 < M ∧ IteratesFrom g h₀ θ M) ∧
    ReferenceCellStiffnessAt g

/-- **The start from the reference cells.** The reference cells have stiffness `h₀`; within the factor `M` the
stiffness is `θ`; the decorrelation gives the scale `Y R'`, and `a · Y R' ≤ Y M L₀` along the family. No rate is
asked of the iteration. -/
theorem ownStart_of_reference (h : ReferenceIterationByGroup) : FamilyOwnStart := by
  refine ownStart_of_familyScale fun g hg C hm o S F => ?_
  obtain ⟨θ, Y, K, hY, hD, hI, hR⟩ := h g hg
  obtain ⟨h₀, L₀, hL₀, hev⟩ := hR C hm o S F
  obtain ⟨M, hM, hIt⟩ := hI h₀
  refine ⟨K, Y * M * L₀, by positivity, ?_⟩
  filter_upwards [hev] with x hx
  obtain ⟨R₀, hR₀, haR₀, hst⟩ := hx
  have hβ := TimeDefectRoute.beta_nonneg hm x.1 x.2
  obtain ⟨R', hRR', hR'M, hst'⟩ := hIt (C.beta x.1 x.2) hβ R₀ hR₀ hst
  have hR'2 : 2 ≤ R' := hR₀.trans hRR'
  have hR'0 : (0 : ℝ) < (R' : ℝ) := by
    have : (2 : ℝ) ≤ (R' : ℝ) := by exact_mod_cast hR'2
    linarith
  have ha0 : 0 < C.S.a x.1 := by
    have e := C.S.span_side x.1 x.2
    have hp : (0 : ℝ) < (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) := by exact_mod_cast (C.S.period x.2).pos
    have hn : (0 : ℝ) < (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) := by exact_mod_cast (C.side x.1 x.2).pos
    nlinarith
  refine ⟨Y * R', mul_pos hY hR'0, ?_, fun hXn => hD _ hβ R' hR'2 hst' _ hXn⟩
  have h1 : C.S.a x.1 * (R' : ℝ) ≤ M * L₀ := by
    calc C.S.a x.1 * (R' : ℝ) ≤ C.S.a x.1 * (M * R₀) := mul_le_mul_of_nonneg_left hR'M ha0.le
      _ = M * (C.S.a x.1 * R₀) := by ring
      _ ≤ M * L₀ := mul_le_mul_of_nonneg_left haR₀ hM.le
  calc C.S.a x.1 * (Y * R') = Y * (C.S.a x.1 * R') := by ring
    _ ≤ Y * (M * L₀) := mul_le_mul_of_nonneg_left h1 hY.le
    _ = Y * M * L₀ := by ring

/-- **The terminal from the iteration started at the reference scale.** -/
theorem jointExistenceWithGap_of_referenceIteration (h : ReferenceIterationByGroup) : JointExistenceWithGap :=
  jointExistenceWithGap_of_ownStart (ownStart_of_reference h)

end

end ReferenceStiffness

end YangMills
