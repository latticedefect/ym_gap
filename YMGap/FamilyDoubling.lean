import YMGap.ReferenceLevel
import YMGap.BlockPeriod
import YM.Price.Waits

/-!
# How their family relates its own volumes, on the reference level (2026-11-18)

Tom, 2026-11-18, on the tori of `DirectionalStart`'s chain: "you're not thinking or looking how to do this proeply";
then, of the first version of this file: "we have this"; "yes you should have read ths stuff"; "Yes, rewrite it".

## What was already here, and is used, not restated

* `ReferenceLevel.lean`: for every cutoff and volume the blocked Wilson theory at level 0 is one lattice theory at
  unit spacing (`History.levelLaw`, `History.exists_blocked`, `History.reference_weak`); its coupling is `bar` for
  every cutoff and every volume (**`History.reference_coupling`**, from `Selected.reaches`); the open statements on it
  are `ReferenceClusters`, `ReferenceGap` (uniform in the cutoff and the volume), `ReferenceBridge`, with
  `jointExistenceWithGap_of_reference`; line B goes on in `ReferenceCoupling` (`ReferenceGapAbove`) and `LevelRoute`.
* `periodZ_own_eq_level` (`BlockPeriod.lean`): the family's own torus at its own time period is the integral of the level-`m`
  density, at every level `m ≤ N` (their `History.partition_eq`).

## What this file adds

* **`beta_sub_le`**, **`family_beta_sub_le`**: two volumes at one cutoff have couplings within
  `2 Σ_{k<m} drift(k + 1)` at level `m ≤ N` (from `reference_coupling` at level 0 and `Selected.steps`): equal at the
  reference level, and at the bare level no closer than the accumulated drift.
* **`level0_shared`**: at level 0 they also share the path data (`Selected.path_shared`, not used before here).
* `page_double`, **`book_period_double`**, **`side_double`**: in their `book` (`YM/Price/Waits.lean`, periods
  `4(M + i + 1)`) doubling a period stays in the schedule, `period (M + 2i + 1) = 2 period i`, and the side doubles at
  every level. So the doubled cube is a torus of the family, at its own coupling.
* `nativeDefect C N p p'`, **`nativeDefect_eq_level0`**: the doubling defect between two family tori, each at its own
  coupling, is the doubling between the normalisations of `ReferenceLevel`'s reference theories at the two volumes,
  which share coupling and path (`periodZ_own_eq_level` (`BlockPeriod.lean`) at level 0, for both volumes).

## How it would connect, and what is open

The doubling between the family's own volumes is a statement about the reference theories of line B, at two
volumes; `ReferenceGap` asks clustering of the same theories uniformly in the volume. No implication between the two
is proved here. Two things stand between them and a door: the activities of the two reference densities are per
torus (`Rep.activities`), and nothing says they are one local functional; and `BoxDoor`'s chain from the start works
with one Wilson theory at one coupling, so a door from the native doubling would run the trace route at level 0, which
needs the positivity of the level law (fact F2 of PLAN, partly read). Nothing here bounds a defect.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.FamilyDoubling

open Finset MeasureTheory
open YM YM.RG YM.Lattice YM.Wilson

/-! ## The couplings of two volumes -/

section History

variable {G : Gauge} (A : History G)

/-- **The couplings of two volumes differ by at most twice the drift accumulated from the reference level.** -/
theorem beta_sub_le (h : A.Selected) (N p q : ℕ) :
    ∀ m, m ≤ N → |A.β N p m - A.β N q m| ≤ 2 * ∑ k ∈ range m, (A.levels.clock.params (k + 1)).drift := by
  intro m
  induction m with
  | zero =>
    intro _
    rw [A.reference_coupling h N p, A.reference_coupling h N q, sub_self, abs_zero]
    simp
  | succ m ih =>
    intro hm
    have hp := (h.steps N p m (by omega)).2
    have hq := (h.steps N q m (by omega)).2
    have hi := ih (by omega)
    rw [sum_range_succ]
    obtain ⟨hp1, hp2⟩ := abs_le.mp hp
    obtain ⟨hq1, hq2⟩ := abs_le.mp hq
    obtain ⟨hi1, hi2⟩ := abs_le.mp hi
    rw [abs_le]
    constructor <;> nlinarith

/-- **At the reference level two volumes share the coupling and the path data.** -/
theorem level0_shared (h : A.Selected) (N p q : ℕ) :
    (A.rep N p 0).beta = (A.rep N q 0).beta ∧ (A.rep N p 0).path = (A.rep N q 0).path :=
  ⟨(A.reference_coupling h N p).trans (A.reference_coupling h N q).symm, h.path_shared N p q 0 (Nat.zero_le N)⟩

end History

/-- **The bare couplings of two volumes of a family**, at the same cutoff. -/
theorem family_beta_sub_le {G : Gauge} {C : YM.Family G} (hm : C.Makes) (N p q : ℕ) :
    |C.beta N p - C.beta N q| ≤ 2 * ∑ k ∈ range N, (C.path.levels.clock.params (k + 1)).drift :=
  beta_sub_le C.path hm.wilson N p q N le_rfl

/-! ## Their periods double inside the schedule -/

/-- `page (M + (M + 2i + 1)) = 2 · page (M + i)`. -/
lemma page_double (M i : ℕ) :
    ((Supply.Program.page (M + (M + 2 * i + 1)) : ℕ+) : ℕ) = 2 * ((Supply.Program.page (M + i) : ℕ+) : ℕ) := by
  simp only [Supply.Program.page, PNat.mk_coe]
  ring

/-- **In their `book`, doubling a period stays in the schedule.** -/
theorem book_period_double {G : Gauge} {pS : Supply.Sheet G} {w : Supply.Rolls pS} {T : Supply.Protection w}
    {W : Supply.Delays T} (E : Supply.Program) (M : ℕ) (Y : Supply.Bar W) (i : ℕ) :
    (((E.book M Y).schedule.period (M + 2 * i + 1) : ℕ+) : ℕ) = 2 * (((E.book M Y).schedule.period i : ℕ+) : ℕ) :=
  page_double M i

/-- **The side doubles with the period**, at every level. -/
theorem side_double (S : Schedule) {i j : ℕ} (h : ((S.period j : ℕ+) : ℕ) = 2 * ((S.period i : ℕ+) : ℕ)) (m : ℕ) :
    ((S.side m j : ℕ+) : ℕ) = 2 * ((S.side m i : ℕ+) : ℕ) := by
  simp only [Schedule.side, PNat.mul_coe, h]
  ring

/-! ## The doubling between two family tori, on the reference level -/

/-- **The doubling defect between two tori of the family**, each at its own coupling. -/
def nativeDefect {G : Gauge} (C : YM.Family G) (N p p' : ℕ) : ℝ :=
  Real.log (partition G (C.side N p) (C.beta N p)) - Real.log (partition G (C.side N p') (C.beta N p')) / 16

/-- **It is the doubling between the reference theories of the two volumes** (`level0_shared`: one coupling, one
path), by `periodZ_own_eq_level` (`BlockPeriod.lean`) at level 0. -/
theorem nativeDefect_eq_level0 {G : Gauge} {C : YM.Family G} (hm : C.Makes) (N p p' : ℕ) :
    nativeDefect C N p p' =
      Real.log (∫ U, (C.path.rep N p 0).eval U ∂prior G (C.S.side 0 p))
        - Real.log (∫ U, (C.path.rep N p' 0).eval U ∂prior G (C.S.side 0 p')) / 16 := by
  have h1 := congrArg Complex.re (YangMills.periodZ_own_eq_level C hm N p 0 (Nat.zero_le N))
  have h2 := congrArg Complex.re (YangMills.periodZ_own_eq_level C hm N p' 0 (Nat.zero_le N))
  rw [SliceGaussLaw.periodZ_side, Complex.ofReal_re, Complex.ofReal_re] at h1 h2
  unfold nativeDefect
  rw [h1, h2]

end YangMills.FamilyDoubling
