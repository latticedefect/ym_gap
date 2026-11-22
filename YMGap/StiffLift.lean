import YMGap.StrongDefect

/-!
# The lift of P3: what small stiffness gives, and where it stops (2026-11-22)

Tom, 2026-11-22: "Yes, try the lift": from the lattice-scale P3 (`StrongDefect`) to P3 itself, small stiffness of
cells of side `m` giving the decay of the doubling defect on the scale `m`.

**The two regimes of the hypothesis.** `StiffAt g β m θ` bounds the cell stiffness `−(log Z_V)''(0)` of a constant
twist, over every boundary `V`, at zero twist. It can hold for two different reasons.
* **(I) The coupling is small.** At small `β` the stiffness is at most `β` (`StiffnessIteration.stiffAt_initial`).
  Below `SmallCoupling` the defect decays with no stiffness hypothesis (`StrongDefect`), so this regime is done
  (`StrongDefect.stiffDecorrelationAt_of_above`).
* **(II) The cell is disordered at weak coupling**: the side `m` is beyond the correlation length, the free energy of
  the cell no longer feels a twist, and `β` is large. This is the regime P3 is for, and the one the family lives in.

**At side 2 only regime (I) exists.** A cell of side 2 has no free links (`cellLinks_two`: a link with both ends
strictly inside the box `{0, 1, 2}⁴` would need two sites at offset 1 along its own axis). So the pinned law is the
point mass at the boundary (`pinnedLaw_empty`), the variance term vanishes, and the stiffness is `β` times the
contact (`cellStiff_dirac`). At the flat boundary, for a unit twist along `C`, the contact is `−tr(C²)/d`
(`Bg_flat_unitTwist`). So **`stiffAt_two_le`**: `StiffAt g β 2 θ` forces `β · (−tr(C²)/d) ≤ θ` for every `C` in the
Lie algebra with `‖C‖ ≤ 1`, and for `θ` small that is regime (I). **`decay_side_two`**: P3's conclusion holds at
side 2. **`stiffDecorrelationAt_of_above_three`**: P3 follows from its statement at sides `m ≥ 3` and couplings above
`SmallCoupling` alone.

**Where the lift stops.** Regime (II) is the whole content of P3, and nothing at strong coupling reaches it.
* The analytic tools of `StrongConfinement`, `InfiniteVolume` and `StrongDefect` expand in `e^{2β} − 1`. They need
  `β` small at the lattice scale, and regime (II) has `β` large.
* **The naive coarse variable fails** (reading, not Lean). Take the coarse variable to be the whole interior of the
  cell, and ask that its conditional law minorize Haar: density `e^{−βE}/Z ≥ 1 − ε` everywhere. With
  `Z ≥ e^{−β⟨E⟩_Haar}` (Jensen) this says `β (E(W) − ⟨E⟩_Haar) ≤ log 1/(1 − ε)` at every configuration `W`. The
  cell's energy varies by the order of its number of plaquettes, about `m⁴`. So this minorization holds only for
  `β ≲ ε/m⁴`, which is regime (I) again. The coarse variable has to be a reduced one, such as the holonomy of a loop
  through the middle of the cell. Its conditional law near Haar is a statement of confinement at the scale `m`, and
  it is open.
* **The O(3) mechanism does not carry over.** In O(3) a small stiffness lets one rotate the boundary of a cell at
  little cost, and the global rotation symmetry turns that into a resampling. Here a twist of a cell is not a change
  of its boundary: the change of variables `W_e ↦ exp(t α_e C) W_e` that would absorb a constant twist works only
  when `C` commutes with the links. So the bound at zero twist that `StiffAt` gives does not propagate along the
  twist either.

**What would be needed.** A single-scale theorem for gauge fields: small stiffness at side `m` makes the cell's
reduced variable near Haar, and that decorrelates on the scale `m`. Its O(3) form is the paper the submission ports.
No gauge form is known to this record. It is P3, unchanged, at sides `m ≥ 3` and couplings above `7·10⁻⁵`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.StiffLift

open MeasureTheory
open scoped Matrix.Norms.L2Operator
open YangMills.StiffnessIteration YangMills.PinnedStiffness YangMills.MixedWard YangMills.CommutatorBound
  YangMills.TwoSidedWard YangMills.CommutatorForm YangMills.FourthWard YangMills.TwistCalculus
  YangMills.StrongDefect YangMills.StiffnessDoor

variable {g : GaugeGroup}

/-! ## 1. A cell of side 2 has no free links -/

lemma not_interior_succ {N : ℕ} [NeZero N] (a : ZMod N) (h0 : 0 < a.val) (h2 : a.val < 2) :
    ¬ (0 < (a + 1).val ∧ (a + 1).val < 2) := by
  have ha : a.val = 1 := by omega
  have hN : 2 ≤ N := by
    have := ZMod.val_lt a
    omega
  have h1 : (1 : ZMod N).val = 1 := ZMod.val_one'' (by omega)
  rw [ZMod.val_add, ha, h1]
  rcases (show N = 2 ∨ 2 < N by omega) with h | h
  · subst h
    simp
  · rw [Nat.mod_eq_of_lt h]
    omega

/-- **A cell of side 2 has no free links**: both ends of a link strictly inside `{0, 1, 2}⁴` would be at offset 1
along the link's own axis. -/
lemma cellLinks_two {l : ℕ+} (x₀ : Site l) : cellLinks 2 x₀ = (∅ : Set (Site l × Axis)) := by
  ext e
  simp only [cellLinks, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro h1 h2
  have ha := h1 e.2
  have hb := h2 e.2
  have hx : ((e.1 + Pi.single e.2 1 : Site l)) e.2 - x₀ e.2 = (e.1 e.2 - x₀ e.2) + 1 := by
    simp only [Pi.add_apply, Pi.single_eq_same]
    ring
  rw [hx] at hb
  exact not_interior_succ _ ha.1 ha.2 hb

/-! ## 2. The stiffness of a cell of side 2 is the contact at its boundary -/

/-- With no free links the pinned law is the point mass at the boundary. -/
lemma pinnedLaw_empty {l : ℕ+} (haar : Measure g.image) [IsProbabilityMeasure haar] (V : Configuration g l)
    (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (hΛ : Λ = ∅) :
    pinnedLaw Λ haar V = Measure.dirac V := by
  have hpin : pin Λ V = fun _ => V := by
    funext U e
    simp [pin, hΛ]
  unfold pinnedLaw
  rw [hpin, Measure.map_const, measure_univ, one_smul]

lemma gibbsMean_dirac {l : ℕ+} (β : ℝ) (V : Configuration g l) (f : Configuration g l → ℝ) :
    StiffnessIteration.gibbsMean β (Measure.dirac V) f = f V := by
  unfold StiffnessIteration.gibbsMean
  rw [integral_dirac, integral_dirac]
  have : Real.exp (-β * wilsonEnergy V) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

/-- **With no free links the stiffness is `β` times the contact**: the variance of the current vanishes. -/
lemma cellStiff_dirac {l : ℕ+} (C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (β : ℝ) (V : Configuration g l)
    (u : Sp l) : cellStiff C β (Measure.dirac V) u u = β * Bg C V u u := by
  unfold cellStiff
  simp only [gibbsMean_dirac]
  ring

/-- **The contact at the flat configuration** of a twist at the base corners: `−Σ w² tr(C²)/d`. -/
lemma Bg_flat {l : ℕ+} (C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (w : Site l × Directions → ℝ) :
    Bg C (fun _ => (1 : g.image)) (baseSp w) (baseSp w)
      = -(∑ p : Site l × Directions, w p ^ 2) * tr6 (C * C) / ((g.n + 1 : ℕ) : ℝ) := by
  unfold Bg
  rw [neg_mul, neg_div, Finset.sum_mul, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [bl, baseSp, matsN, mats, q4]
  ring

/-- The cell of side 2 at the origin of the torus of side 2 contains every site. -/
lemma inBox_two (x : Site 2) : inBox 2 (0 : Site 2) x := by
  intro ν
  have := ZMod.val_lt (x ν - (0 : Site 2) ν)
  simpa using this

/-- **The contact of a unit twist at the flat boundary**: `−(Σ A²) tr(C²)/d`, on the torus of side 2. -/
lemma Bg_flat_unitTwist (C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (A : Directions → ℝ) :
    Bg C (fun _ => (1 : g.image)) (unitTwist 2 (0 : Site 2) A) (unitTwist 2 (0 : Site 2) A)
      = -(∑ d, A d ^ 2) * tr6 (C * C) / ((g.n + 1 : ℕ) : ℝ) := by
  unfold unitTwist
  rw [Bg_flat]
  congr 3
  simp only [inBox_two, if_true]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, card_site, nsmul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  push_cast
  ring

/-! ## 3. At side 2, small stiffness is small coupling -/

/-- **`StiffAt` at side 2 bounds the coupling**: for every `C` of the Lie algebra with `‖C‖ ≤ 1`,
`β · (−tr(C²)/d) ≤ θ`. -/
theorem stiffAt_two_le {β θ : ℝ} (h : StiffAt g β 2 θ) {C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ}
    (hC : C ∈ g.lieAlgebra) (hC1 : ‖C‖ ≤ 1) (d₀ : Directions) :
    β * (-tr6 (C * C) / ((g.n + 1 : ℕ) : ℝ)) ≤ θ := by
  classical
  haveI : @IsProbabilityMeasure g.image (inferInstance : MeasurableSpace g.image) g.core.probHaar :=
    inferInstanceAs (IsProbabilityMeasure g.core.probHaar)
  let A : Directions → ℝ := fun d => if d = d₀ then 1 else 0
  have hA : ∑ d, A d ^ 2 = 1 := by
    simp [A, ite_pow]
  have hs := h 2 (0 : Site 2) (fun _ => (1 : g.image)) C hC hC1 A hA.le
  rw [pinnedLaw_empty g.core.probHaar _ _ (cellLinks_two _), cellStiff_dirac, Bg_flat_unitTwist, hA] at hs
  convert hs using 1
  ring

/-- The coupling below which `SmallCoupling` holds: `β ≤ e^{−4}/504`. -/
def βs : ℝ := Real.exp (-4) / 504

lemma smallCoupling_of_le {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ βs) : SmallCoupling β := by
  unfold SmallCoupling
  have he : Real.exp (-4) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have h4 : |4 * β| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    unfold βs at h
    linarith
  have hb := Real.abs_exp_sub_one_le h4
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * β)] at hb
  have hb' : Real.exp (4 * β) - 1 ≤ 8 * β := by
    have := le_abs_self (Real.exp (4 * β) - 1)
    linarith
  unfold βs at h
  nlinarith

/-- **P3's conclusion at side 2.** If the Lie algebra has an element `C` with `‖C‖ ≤ 1` and contact
`κ = −tr(C²)/d > 0`, then for `θ ≤ κ βs`, at every `β ≥ 0`, `StiffAt g β 2 θ` gives `|D(n)| ≤ K₀ e^{−n}` on every
torus of side `n ≥ 2`. -/
theorem decay_side_two {C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ} (hC : C ∈ g.lieAlgebra) (hC1 : ‖C‖ ≤ 1)
    (hκ : 0 < -tr6 (C * C) / ((g.n + 1 : ℕ) : ℝ)) {θ : ℝ}
    (hθ : θ ≤ (-tr6 (C * C) / ((g.n + 1 : ℕ) : ℝ)) * βs) {β : ℝ} (hβ : 0 ≤ β) (h : StiffAt g β 2 θ)
    (n : ℕ+) (hn : 2 ≤ n.val) :
    |doublingDefect g n β| ≤ defectConst * Real.exp (-(n.val : ℝ)) := by
  have h1 := stiffAt_two_le h hC hC1 ⟨(0, 1), by decide⟩
  have hb : β ≤ βs := by
    by_contra hlt
    push Not at hlt
    have := mul_lt_mul_of_pos_left hlt hκ
    nlinarith
  exact doublingDefect_le_exp n hn hβ (smallCoupling_of_le hβ hb)

/-- **P3 is open only at sides `m ≥ 3` and couplings above `SmallCoupling`.** With `C`, `κ` and `θ ≤ κ βs` as in
`decay_side_two`, if cells of side `m ≥ 3` with stiffness `θ` give the decay at every coupling outside
`SmallCoupling`, with `Y ≥ 1`, then `StiffDecorrelationAt` holds at every coupling and every side, with the constant
`max K defectConst`. -/
theorem stiffDecorrelationAt_of_above_three {C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ}
    (hC : C ∈ g.lieAlgebra) (hC1 : ‖C‖ ≤ 1) (hκ : 0 < -tr6 (C * C) / ((g.n + 1 : ℕ) : ℝ)) {θ Y K : ℝ}
    (hθ : θ ≤ (-tr6 (C * C) / ((g.n + 1 : ℕ) : ℝ)) * βs) (hY : 1 ≤ Y)
    (h : ∀ β : ℝ, 0 ≤ β → ¬ SmallCoupling β → ∀ m : ℕ, 3 ≤ m → StiffAt g β m θ →
      ∀ n : YM.Lattice.Side, Y * m ≤ ((n : ℕ) : ℝ) →
        doublingDefect g n β ≤ K * Real.exp (-(((n : ℕ) : ℝ) / (Y * m)))) :
    StiffDecorrelationAt g (fun _ => θ) (fun _ => Y) (max K defectConst) := by
  refine stiffDecorrelationAt_of_above hY fun β hβ hs m hm hst n hn => ?_
  rcases (show m = 2 ∨ 3 ≤ m by omega) with rfl | hm3
  · exact absurd (smallCoupling_of_le hβ (by
      have h1 := stiffAt_two_le hst hC hC1 ⟨(0, 1), by decide⟩
      by_contra hlt
      push Not at hlt
      have := mul_lt_mul_of_pos_left hlt hκ
      nlinarith)) hs
  · exact h β hβ hs m hm3 hst n hn

end YangMills.StiffLift
