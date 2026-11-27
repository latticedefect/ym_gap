import YMGap.TrajectoryDoor

/-!
# The levels below the reference: each blocking extends the flip's base by a fixed amount of coupling (2026-11-26)

Tom, 2026-11-26: "you think of the cell growing but its coupling in the lattice"; "stop go back and build level form
instead of the pin twist".

## Where this comes from

* **The stiffness reads the lattice's coupling** (`DeepColour`). The cell stiffness of a base twist is the sum of its
  single deep-site stiffnesses plus a boundary layer (`DeepColour.cellStiff_deep_split`): a local quantity, a function of
  the coupling of the lattice the cell sits on, not of the cell's size. So the stiffness does not fall as the cell grows
  at a fixed coupling; it falls as the coupling falls, level by level.
* **Above the reference level the levels are theirs** (`TrajectoryDoor`). Their renormalisation group runs the coupling
  block by block from the cutoff to level `0`, where it is `bar` (`Selected.reaches`). The door
  `TrajectoryDoor.jointExistenceWithGapConnected_of_trajectory` asks the comparison along their levels
  (`TrajectoryCompressionAt`) and, for every family, **the base at `bar`**: `VitaliDoor.BaseRateAt g bar`, one decay
  `K e^{−r n}` for the own-period defect at every coupling in `[0, bar]`.
* **The flip's base** (`VitaliDoor.baseRateAt_flip_range`, from `WilsonFlip`): `BaseRateAt g b₁` for `18 tanh b₁ < 1`.

The levels missing are those between the flip's range and `bar`: below their reference, the Wilson theory blocked at a
fixed coupling. That is what this file builds.

## What is here

* **`LevelCompareAt g q R b₁ Cv a`** (open): at every coupling `β > b₁`, blocking by `q` compares the own-period defect
  on side `n` with the defect at the blocked coupling `R β ≥ 0` on a coarse side `n' ≥ n/q`, up to the vacuum
  correction `Cv φ^{−a n'}` of `CompressionDoor.corr`. (`CompressionDoor.CompressionCorrAt` for every side, the coarse
  side not necessarily `n/q` exactly.)
* **`CouplingDropAt R b₁ σ`** (open): at every coupling above the flip's range one level lowers the coupling by `σ`, or
  brings it into the range: `R β ≤ max(β − σ, b₁)`.
* **`baseRate_step`**: a level extends the base: `BaseRateAt g B₀` gives `BaseRateAt g (B₀ + σ)`, with the constant
  `K + Cv` and the rate `min(r, a log φ)/q`.
* **`baseRateAt_levels`**, **`baseRateAt_of_levels`**: from the flip, `k` levels give `BaseRateAt g (b₁ + kσ)`, so
  `BaseRateAt g B` for every `B`. **No rate is asked**: `bar` is one number per family, so finitely many levels reach
  it, and `BaseRateAt` takes its constants per family. (The rate it returns, of order `q^{−bar/σ}`, is tiny and
  positive.)
* **`FamilyLevels`**, **`familyTrajectory_of_levels`**, **`jointExistenceWithGapConnected_of_levels`**: their
  comparison above the reference, the comparison and the drop below it: the terminal at every simple connected group.
* **The stiffness reading.** `StiffLevelDropAt s R b₁ σ`: the level stiffness `s` (the coupling's reading, as in
  `DeepColour`) drops by `σ` per level until it reaches `s b₁`. **`couplingDrop_of_stiffDrop`**: if `s` is strictly
  increasing and `L`-Lipschitz, that is a coupling drop of `σ/L`. `FamilyStiffLevels`,
  **`jointExistenceWithGapConnected_of_stiffLevels`**: the door with the drop read on the stiffness.
* **Per range, and only the sign** (section 5; Tom, the same day: "Hold, keep going"). `LevelCompareOn`,
  `CouplingDropOn`: the two inputs asked only on `(b₁, B]`; `baseRate_step_on`, **`baseRateAt_upTo`**: they give
  `BaseRateAt g B`. **`couplingDropOn_of_lt`**: a continuous blocked coupling with `R β < β` on `[b₁, B]` drops by a
  fixed `σ > 0` there, its least drop on the compact interval. So the uniform drop comes free from the finiteness of
  `bar`: **`FamilyLevelsOn`** (constants per range; `familyLevelsOn_of_levels`: weaker than `FamilyLevels`),
  **`FamilyLevelsSign`** (the drop as a sign: blocking strictly lowers the coupling), **`FamilyStiffSign`** (the
  sign read on a strictly increasing stiffness: every level strictly lowers it), with doors
  **`jointExistenceWithGapConnected_of_levelsOn`**, **`_of_levelsSign`**, **`_of_stiffSign`**.

## What it does not

* **`LevelCompareAt` is the renormalisation group below their reference**: that the Wilson theory blocked by `q` at the
  blocked coupling carries at least the fine theory's defect, every coupling above the flip. Open, as
  `CompressionDoor.CompressionCorrAt` and `TrajectoryDoor.TrajectoryCompressionAt` are.
* **The drop is asymptotic freedom carried through the crossover, now only as a sign**: with `FamilyLevelsSign`,
  blocking strictly lowers the coupling at every coupling above the flip, continuously; nothing quantitative. At weak
  coupling the blocked coupling falls by about `slope_g · log q` per level (*physics, not Lean*); at strong coupling
  faster. No matching with the one-loop rate is asked, because the count of levels is finite for each family.
* **Not tried and ruled out**: reading the drop through their plaquette letter (`LatticeLetter.letter`) with a fixed
  factor per level. At weak coupling the letter is `1 − O(1/β)`, so one level changes it by a factor tending to `1`;
  a fixed factor would be false there, as the factor form of the rungs was. (`PlaquetteLevels`' levels of `E₈` count
  kinetic steps at one coupling, not blockings.)
* **`s` is not built from `cellStiff`.** `DeepColour` shows the cell stiffness is local; the function `s` of the
  coupling that it tends to, and its Lipschitz bound, are not constructed here.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.LevelsBelow

open MeasureTheory Filter
open YM YM.Lattice YangMills.CompressionDoor YangMills.ConnectedStart YangMills.VitaliDoor YangMills.TrajectoryDoor

variable {g : GaugeGroup}

/-! ## 1. One level below the reference -/

/-- **One level, the comparison** (open): at every coupling above the flip's range, blocking by `q` compares the
defect on side `n` with the defect at the blocked coupling on a coarse side `n' ≥ n/q`, up to the vacuum correction. -/
def LevelCompareAt (g : GaugeGroup) (q : ℕ) (R : ℝ → ℝ) (b₁ Cv a : ℝ) : Prop :=
  ∀ β : ℝ, b₁ < β → 0 ≤ R β ∧ ∀ n : Side, q ≤ n.val →
    ∃ n' : Side, (n.val : ℝ) ≤ q * n'.val ∧ P g β n ≤ P g (R β) n' + corr Cv a n'

/-- **One level, the drop** (open): above the flip's range a level lowers the coupling by `σ`, or into the range. -/
def CouplingDropAt (R : ℝ → ℝ) (b₁ σ : ℝ) : Prop :=
  ∀ β : ℝ, b₁ < β → R β ≤ max (β - σ) b₁

lemma baseRateAt_mono {B B' : ℝ} (h : BaseRateAt g B') (hB : B ≤ B') : BaseRateAt g B := by
  obtain ⟨K, r, hK, hr, N, hb⟩ := h
  exact ⟨K, r, hK, hr, N, fun β hβ hβB n hn => hb β hβ (hβB.trans hB) n hn⟩

lemma corr_eq_exp (Cv a : ℝ) (k : Side) :
    corr Cv a k = Cv * Real.exp (-(a * Real.log Real.goldenRatio * (k.val : ℝ))) := by
  unfold corr
  rw [Real.rpow_def_of_pos Real.goldenRatio_pos]
  congr 2
  ring

/-- **One level, the comparison, on the range `(b₁, B]`** (open): `LevelCompareAt` asked only up to `B`. -/
def LevelCompareOn (g : GaugeGroup) (q : ℕ) (R : ℝ → ℝ) (b₁ B Cv a : ℝ) : Prop :=
  ∀ β : ℝ, b₁ < β → β ≤ B → 0 ≤ R β ∧ ∀ n : Side, q ≤ n.val →
    ∃ n' : Side, (n.val : ℝ) ≤ q * n'.val ∧ P g β n ≤ P g (R β) n' + corr Cv a n'

/-- **One level, the drop, on the range `(b₁, B]`** (open). -/
def CouplingDropOn (R : ℝ → ℝ) (b₁ B σ : ℝ) : Prop :=
  ∀ β : ℝ, b₁ < β → β ≤ B → R β ≤ max (β - σ) b₁

/-- **A level extends the base by `σ`, within the range `B`.** -/
theorem baseRate_step_on {q : ℕ} (hq : 1 ≤ q) {R : ℝ → ℝ} {b₁ σ Cv a B₀ B : ℝ} (hb : b₁ ≤ B₀) (hCv : 0 ≤ Cv)
    (ha : 0 < a) (hC : LevelCompareOn g q R b₁ B Cv a) (hD : CouplingDropOn R b₁ B σ) (h0 : BaseRateAt g B₀) :
    BaseRateAt g (min (B₀ + σ) B) := by
  obtain ⟨K, r, hK, hr, N, hb0⟩ := h0
  have hs : 0 < a * Real.log Real.goldenRatio := mul_pos ha (Real.log_pos Real.one_lt_goldenRatio)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set s := a * Real.log Real.goldenRatio with hsdef
  set m := min r s with hm
  have hm0 : 0 < m := lt_min hr hs
  set r' := m / q with hr'
  have hr'0 : 0 < r' := div_pos hm0 hq0
  have hr'm : r' ≤ m := div_le_self hm0.le hq1
  refine ⟨K + Cv, r', by linarith, hr'0, max (q * N) q, fun β hβ hβB n hn => ?_⟩
  have hnq : q ≤ n.val := le_of_max_le_right hn
  have hnN : q * N ≤ n.val := le_of_max_le_left hn
  have hn0 : (0 : ℝ) ≤ (n.val : ℝ) := Nat.cast_nonneg _
  by_cases hβ0 : β ≤ B₀
  · have hNn : N ≤ n.val := le_trans (Nat.le_mul_of_pos_left N (by omega)) hnN
    have h1 := hb0 β hβ hβ0 n hNn
    have h2 : Real.exp (-(r * n.val)) ≤ Real.exp (-(r' * n.val)) := by
      apply Real.exp_le_exp.mpr
      have : r' * n.val ≤ r * n.val := mul_le_mul_of_nonneg_right (hr'm.trans (min_le_left r s)) hn0
      linarith
    calc P g β n ≤ K * Real.exp (-(r * n.val)) := h1
      _ ≤ K * Real.exp (-(r' * n.val)) := mul_le_mul_of_nonneg_left h2 hK.le
      _ ≤ (K + Cv) * Real.exp (-(r' * n.val)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  · rw [not_le] at hβ0
    have hβ1 : β ≤ B₀ + σ := hβB.trans (min_le_left _ _)
    have hβ2 : β ≤ B := hβB.trans (min_le_right _ _)
    have hβb : b₁ < β := lt_of_le_of_lt hb hβ0
    obtain ⟨hR0, hstep⟩ := hC β hβb hβ2
    obtain ⟨n', hnn', hP⟩ := hstep n hnq
    have hRB : R β ≤ B₀ := (hD β hβb hβ2).trans (max_le (by linarith) hb)
    have hN' : N ≤ n'.val := by
      have h1 : ((q * N : ℕ) : ℝ) ≤ (q : ℝ) * n'.val := by
        have := (show ((q * N : ℕ) : ℝ) ≤ (n.val : ℝ) by exact_mod_cast hnN)
        linarith
      push_cast at h1
      have h2 : (N : ℝ) ≤ n'.val := le_of_mul_le_mul_left h1 hq0
      exact_mod_cast h2
    have hbase := hb0 (R β) hR0 hRB n' hN'
    have hn' : r' * n.val ≤ m * n'.val := by
      rw [hr', div_mul_eq_mul_div, div_le_iff₀ hq0]
      have := mul_le_mul_of_nonneg_left hnn' hm0.le
      linarith
    have e1 : Real.exp (-(r * n'.val)) ≤ Real.exp (-(r' * n.val)) := by
      apply Real.exp_le_exp.mpr
      have : m * n'.val ≤ r * n'.val := mul_le_mul_of_nonneg_right (min_le_left r s) (Nat.cast_nonneg _)
      linarith
    have e2 : Real.exp (-(s * n'.val)) ≤ Real.exp (-(r' * n.val)) := by
      apply Real.exp_le_exp.mpr
      have : m * n'.val ≤ s * n'.val := mul_le_mul_of_nonneg_right (min_le_right r s) (Nat.cast_nonneg _)
      linarith
    rw [corr_eq_exp] at hP
    calc P g β n ≤ P g (R β) n' + Cv * Real.exp (-(s * n'.val)) := hP
      _ ≤ K * Real.exp (-(r * n'.val)) + Cv * Real.exp (-(s * n'.val)) := by linarith
      _ ≤ K * Real.exp (-(r' * n.val)) + Cv * Real.exp (-(r' * n.val)) :=
          add_le_add (mul_le_mul_of_nonneg_left e1 hK.le) (mul_le_mul_of_nonneg_left e2 hCv)
      _ = (K + Cv) * Real.exp (-(r' * n.val)) := by ring

/-- **A level extends the base by `σ`.** -/
theorem baseRate_step {q : ℕ} (hq : 1 ≤ q) {R : ℝ → ℝ} {b₁ σ Cv a B₀ : ℝ} (hb : b₁ ≤ B₀) (hCv : 0 ≤ Cv)
    (ha : 0 < a) (hC : LevelCompareAt g q R b₁ Cv a) (hD : CouplingDropAt R b₁ σ) (h0 : BaseRateAt g B₀) :
    BaseRateAt g (B₀ + σ) := by
  have h := baseRate_step_on (B := B₀ + σ) hq hb hCv ha (fun β h1 _ => hC β h1) (fun β h1 _ => hD β h1) h0
  rwa [min_self] at h

/-! ## 2. From the flip to every coupling -/

/-- **`k` levels from the flip**: `BaseRateAt g (b₁ + kσ)`. -/
theorem baseRateAt_levels {q : ℕ} (hq : 1 ≤ q) {R : ℝ → ℝ} {b₁ σ Cv a : ℝ} (hb0 : 0 ≤ b₁)
    (hb₁ : 18 * Real.tanh b₁ < 1) (hσ : 0 < σ) (hCv : 0 ≤ Cv) (ha : 0 < a) (hC : LevelCompareAt g q R b₁ Cv a)
    (hD : CouplingDropAt R b₁ σ) : ∀ k : ℕ, BaseRateAt g (b₁ + k * σ) := by
  intro k
  induction k with
  | zero => simpa using baseRateAt_flip_range (g := g) hb0 hb₁
  | succ k ih =>
    have hk : b₁ ≤ b₁ + (k : ℝ) * σ := by
      have : 0 ≤ (k : ℝ) * σ := mul_nonneg (Nat.cast_nonneg k) hσ.le
      linarith
    have h := baseRate_step hq hk hCv ha hC hD ih
    have e : b₁ + (k : ℝ) * σ + σ = b₁ + ((k + 1 : ℕ) : ℝ) * σ := by push_cast; ring
    rwa [e] at h

/-- **The levels reach every coupling**: `BaseRateAt g B` for every `B`. -/
theorem baseRateAt_of_levels {q : ℕ} (hq : 1 ≤ q) {R : ℝ → ℝ} {b₁ σ Cv a : ℝ} (hb0 : 0 ≤ b₁)
    (hb₁ : 18 * Real.tanh b₁ < 1) (hσ : 0 < σ) (hCv : 0 ≤ Cv) (ha : 0 < a) (hC : LevelCompareAt g q R b₁ Cv a)
    (hD : CouplingDropAt R b₁ σ) (B : ℝ) : BaseRateAt g B := by
  obtain ⟨k, hk⟩ := exists_nat_ge ((B - b₁) / σ)
  refine baseRateAt_mono (baseRateAt_levels hq hb0 hb₁ hσ hCv ha hC hD k) ?_
  rw [div_le_iff₀ hσ] at hk
  linarith

/-! ## 3. The door -/

/-- **The levels, above and below the reference, for every simple connected group** (open): their comparison along
their levels, and below their reference the comparison and the drop of one level. -/
def FamilyLevels : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g →
    ∃ (Cv a : ℝ) (q : ℕ) (R : ℝ → ℝ) (b₁ σ Cl al : ℝ), 0 ≤ Cv ∧ 0 < a ∧ TrajectoryCompressionAt g Cv a ∧
      1 ≤ q ∧ 0 ≤ b₁ ∧ 18 * Real.tanh b₁ < 1 ∧ 0 < σ ∧ 0 ≤ Cl ∧ 0 < al ∧
      LevelCompareAt g q R b₁ Cl al ∧ CouplingDropAt R b₁ σ

theorem familyTrajectory_of_levels (h : FamilyLevels) : FamilyTrajectory := by
  intro g hg hc
  obtain ⟨Cv, a, q, R, b₁, σ, Cl, al, hCv, ha, hT, hq, hb0, hb₁, hσ, hCl, hal, hC, hD⟩ := h g hg hc
  exact ⟨Cv, a, hCv, ha, hT, fun C _ => baseRateAt_of_levels hq hb0 hb₁ hσ hCl hal hC hD _⟩

/-- **The terminal at every simple connected group from the levels.** -/
theorem jointExistenceWithGapConnected_of_levels (h : FamilyLevels) : JointExistenceWithGapConnected :=
  jointExistenceWithGapConnected_of_trajectory (familyTrajectory_of_levels h)

/-! ## 4. The drop read on the stiffness -/

/-- **The level stiffness drops by `σ` per level** (open): the reading `s` of the coupling (`DeepColour`: the cell
stiffness is a function of the level's coupling) falls by `σ`, or to its value at the flip's edge. -/
def StiffLevelDropAt (s R : ℝ → ℝ) (b₁ σ : ℝ) : Prop :=
  ∀ β : ℝ, b₁ < β → s (R β) ≤ max (s β - σ) (s b₁)

/-- **A stiffness drop is a coupling drop**: for a strictly increasing, `L`-Lipschitz reading, a drop of `σ` in the
stiffness is a drop of `σ/L` in the coupling. -/
theorem couplingDrop_of_stiffDrop {s R : ℝ → ℝ} {b₁ σ L : ℝ} (hmono : StrictMono s) (hσ : 0 < σ) (hL : 0 < L)
    (hlip : ∀ β β' : ℝ, β' ≤ β → s β - s β' ≤ L * (β - β')) (hD : StiffLevelDropAt s R b₁ σ) :
    CouplingDropAt R b₁ (σ / L) := by
  intro β hβ
  by_contra hc
  rw [not_le, max_lt_iff] at hc
  obtain ⟨h1, h2⟩ := hc
  have hs1 : s b₁ < s (R β) := hmono h2
  have hd' : s (R β) ≤ s β - σ := by
    rcases le_max_iff.mp (hD β hβ) with h | h
    · exact h
    · exact absurd h (not_le.mpr hs1)
  by_cases hRβ : β ≤ R β
  · have := hmono.monotone hRβ
    linarith
  · rw [not_le] at hRβ
    have hl := hlip β (R β) hRβ.le
    have h3 : β - R β < σ / L := by linarith
    have h4 : L * (β - R β) < σ := by
      calc L * (β - R β) < L * (σ / L) := mul_lt_mul_of_pos_left h3 hL
        _ = σ := by field_simp
    linarith

/-- **The levels with the drop read on the stiffness** (open). -/
def FamilyStiffLevels : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g →
    ∃ (Cv a : ℝ) (q : ℕ) (R s : ℝ → ℝ) (b₁ σ L Cl al : ℝ), 0 ≤ Cv ∧ 0 < a ∧ TrajectoryCompressionAt g Cv a ∧
      1 ≤ q ∧ 0 ≤ b₁ ∧ 18 * Real.tanh b₁ < 1 ∧ 0 < σ ∧ 0 < L ∧ 0 ≤ Cl ∧ 0 < al ∧
      StrictMono s ∧ (∀ β β' : ℝ, β' ≤ β → s β - s β' ≤ L * (β - β')) ∧
      LevelCompareAt g q R b₁ Cl al ∧ StiffLevelDropAt s R b₁ σ

theorem familyLevels_of_stiff (h : FamilyStiffLevels) : FamilyLevels := by
  intro g hg hc
  obtain ⟨Cv, a, q, R, s, b₁, σ, L, Cl, al, hCv, ha, hT, hq, hb0, hb₁, hσ, hL, hCl, hal, hmono, hlip, hC, hD⟩ :=
    h g hg hc
  exact ⟨Cv, a, q, R, b₁, σ / L, Cl, al, hCv, ha, hT, hq, hb0, hb₁, div_pos hσ hL, hCl, hal, hC,
    couplingDrop_of_stiffDrop hmono hσ hL hlip hD⟩

/-- **The terminal at every simple connected group, with the level drop read on the stiffness.** -/
theorem jointExistenceWithGapConnected_of_stiffLevels (h : FamilyStiffLevels) : JointExistenceWithGapConnected :=
  jointExistenceWithGapConnected_of_levels (familyLevels_of_stiff h)

/-! ## 5. Each family's range only, and only the sign of the drop -/

/-- **The levels up to `B`**: the comparison and the drop on `(b₁, B]` give `BaseRateAt g B`. -/
theorem baseRateAt_upTo {q : ℕ} (hq : 1 ≤ q) {R : ℝ → ℝ} {b₁ σ Cv a B : ℝ} (hb0 : 0 ≤ b₁)
    (hb₁ : 18 * Real.tanh b₁ < 1) (hσ : 0 < σ) (hCv : 0 ≤ Cv) (ha : 0 < a) (hC : LevelCompareOn g q R b₁ B Cv a)
    (hD : CouplingDropOn R b₁ B σ) : BaseRateAt g B := by
  rcases le_or_gt B b₁ with hBb | hBb
  · exact baseRateAt_mono (baseRateAt_flip_range (g := g) hb0 hb₁) hBb
  · have key : ∀ k : ℕ, BaseRateAt g (min (b₁ + k * σ) B) := by
      intro k
      induction k with
      | zero =>
        have e : min (b₁ + ((0 : ℕ) : ℝ) * σ) B = b₁ := by
          rw [Nat.cast_zero, zero_mul, add_zero]
          exact min_eq_left hBb.le
        rw [e]
        exact baseRateAt_flip_range hb0 hb₁
      | succ k ih =>
        have hk : b₁ ≤ min (b₁ + (k : ℝ) * σ) B :=
          le_min (by have := mul_nonneg (Nat.cast_nonneg k) hσ.le; linarith) hBb.le
        refine baseRateAt_mono (baseRate_step_on hq hk hCv ha hC hD ih) ?_
        have e := min_add_add_right (b₁ + (k : ℝ) * σ) B σ
        refine le_min ?_ (min_le_right _ _)
        rw [← e]
        refine le_min ((min_le_left _ _).trans (le_of_eq ?_)) ((min_le_right _ _).trans (by linarith))
        push_cast
        ring
    obtain ⟨k, hk⟩ := exists_nat_ge ((B - b₁) / σ)
    have hkB : B ≤ b₁ + k * σ := by
      rw [div_le_iff₀ hσ] at hk
      linarith
    have h := key k
    rwa [min_eq_right hkB] at h

/-- **On a bounded range a strict drop is a uniform drop**: a continuous `R` with `R β < β` on `[b₁, B]` lowers the
coupling there by at least its least drop `σ > 0`, attained on the compact interval. -/
theorem couplingDropOn_of_lt {R : ℝ → ℝ} {b₁ B : ℝ} (hcont : ContinuousOn R (Set.Icc b₁ B))
    (hlt : ∀ β ∈ Set.Icc b₁ B, R β < β) : ∃ σ : ℝ, 0 < σ ∧ CouplingDropOn R b₁ B σ := by
  rcases lt_or_ge B b₁ with hB | hB
  · exact ⟨1, one_pos, fun β h1 h2 => absurd (lt_of_lt_of_le h1 h2) (not_lt.mpr hB.le)⟩
  · have hf : ContinuousOn (fun β => β - R β) (Set.Icc b₁ B) := continuousOn_id.sub hcont
    obtain ⟨β₀, hβ₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hB) hf
    refine ⟨β₀ - R β₀, by linarith [hlt β₀ hβ₀], fun β h1 h2 => ?_⟩
    have hle : β₀ - R β₀ ≤ β - R β := (isMinOn_iff.mp hmin) β ⟨h1.le, h2⟩
    exact le_max_of_le_left (by linarith)

/-- **The levels, per range** (open): their comparison above the reference, and below it, for every range `B`, a
comparison and a drop on `(b₁, B]` whose constants may depend on `B`. -/
def FamilyLevelsOn : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g →
    ∃ (Cv a b₁ : ℝ) (R : ℝ → ℝ), 0 ≤ Cv ∧ 0 < a ∧ TrajectoryCompressionAt g Cv a ∧ 0 ≤ b₁ ∧
      18 * Real.tanh b₁ < 1 ∧
      ∀ B : ℝ, ∃ (q : ℕ) (σ Cl al : ℝ), 1 ≤ q ∧ 0 < σ ∧ 0 ≤ Cl ∧ 0 < al ∧
        LevelCompareOn g q R b₁ B Cl al ∧ CouplingDropOn R b₁ B σ

theorem familyTrajectory_of_levelsOn (h : FamilyLevelsOn) : FamilyTrajectory := by
  intro g hg hc
  obtain ⟨Cv, a, b₁, R, hCv, ha, hT, hb0, hb₁, hB⟩ := h g hg hc
  refine ⟨Cv, a, hCv, ha, hT, fun C _ => ?_⟩
  obtain ⟨q, σ, Cl, al, hq, hσ, hCl, hal, hC, hD⟩ := hB C.path.levels.clock.bar
  exact baseRateAt_upTo hq hb0 hb₁ hσ hCl hal hC hD

/-- **The terminal at every simple connected group from the levels, per range.** -/
theorem jointExistenceWithGapConnected_of_levelsOn (h : FamilyLevelsOn) : JointExistenceWithGapConnected :=
  jointExistenceWithGapConnected_of_trajectory (familyTrajectory_of_levelsOn h)

/-- `FamilyLevels` asks more than `FamilyLevelsOn`. -/
theorem familyLevelsOn_of_levels (h : FamilyLevels) : FamilyLevelsOn := by
  intro g hg hc
  obtain ⟨Cv, a, q, R, b₁, σ, Cl, al, hCv, ha, hT, hq, hb0, hb₁, hσ, hCl, hal, hC, hD⟩ := h g hg hc
  exact ⟨Cv, a, b₁, R, hCv, ha, hT, hb0, hb₁, fun _ => ⟨q, σ, Cl, al, hq, hσ, hCl, hal,
    fun β h1 _ => hC β h1, fun β h1 _ => hD β h1⟩⟩

/-- **Only the sign of the drop** (open): above the flip's range blocking strictly lowers the coupling, and the
blocked coupling is continuous. With the comparison per range. -/
def FamilyLevelsSign : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g →
    ∃ (Cv a b₁ : ℝ) (R : ℝ → ℝ), 0 ≤ Cv ∧ 0 < a ∧ TrajectoryCompressionAt g Cv a ∧ 0 ≤ b₁ ∧
      18 * Real.tanh b₁ < 1 ∧ ContinuousOn R (Set.Ici b₁) ∧ (∀ β, b₁ ≤ β → R β < β) ∧
      ∀ B : ℝ, ∃ (q : ℕ) (Cl al : ℝ), 1 ≤ q ∧ 0 ≤ Cl ∧ 0 < al ∧ LevelCompareOn g q R b₁ B Cl al

theorem familyLevelsOn_of_sign (h : FamilyLevelsSign) : FamilyLevelsOn := by
  intro g hg hc
  obtain ⟨Cv, a, b₁, R, hCv, ha, hT, hb0, hb₁, hcont, hlt, hB⟩ := h g hg hc
  refine ⟨Cv, a, b₁, R, hCv, ha, hT, hb0, hb₁, fun B => ?_⟩
  obtain ⟨q, Cl, al, hq, hCl, hal, hC⟩ := hB B
  obtain ⟨σ, hσ, hD⟩ := couplingDropOn_of_lt (hcont.mono Set.Icc_subset_Ici_self) (fun β hβ => hlt β hβ.1)
  exact ⟨q, σ, Cl, al, hq, hσ, hCl, hal, hC, hD⟩

/-- **The terminal at every simple connected group from the sign of the drop.** -/
theorem jointExistenceWithGapConnected_of_levelsSign (h : FamilyLevelsSign) : JointExistenceWithGapConnected :=
  jointExistenceWithGapConnected_of_levelsOn (familyLevelsOn_of_sign h)

/-- **Read on the stiffness**: for a strictly increasing reading, a level that lowers the stiffness lowers the
coupling. -/
theorem lt_of_stiff_lt {s R : ℝ → ℝ} (hmono : StrictMono s) {β : ℝ} (h : s (R β) < s β) : R β < β :=
  hmono.lt_iff_lt.mp h

/-- **The sign read on the stiffness** (open): a strictly increasing reading `s` of the coupling that every level
strictly lowers above the flip's range. -/
def FamilyStiffSign : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g →
    ∃ (Cv a b₁ : ℝ) (R s : ℝ → ℝ), 0 ≤ Cv ∧ 0 < a ∧ TrajectoryCompressionAt g Cv a ∧ 0 ≤ b₁ ∧
      18 * Real.tanh b₁ < 1 ∧ ContinuousOn R (Set.Ici b₁) ∧ StrictMono s ∧ (∀ β, b₁ ≤ β → s (R β) < s β) ∧
      ∀ B : ℝ, ∃ (q : ℕ) (Cl al : ℝ), 1 ≤ q ∧ 0 ≤ Cl ∧ 0 < al ∧ LevelCompareOn g q R b₁ B Cl al

theorem familyLevelsSign_of_stiff (h : FamilyStiffSign) : FamilyLevelsSign := by
  intro g hg hc
  obtain ⟨Cv, a, b₁, R, s, hCv, ha, hT, hb0, hb₁, hcont, hmono, hs, hB⟩ := h g hg hc
  exact ⟨Cv, a, b₁, R, hCv, ha, hT, hb0, hb₁, hcont, fun β hβ => lt_of_stiff_lt hmono (hs β hβ), hB⟩

/-- **The terminal at every simple connected group from the stiffness falling at every level.** -/
theorem jointExistenceWithGapConnected_of_stiffSign (h : FamilyStiffSign) : JointExistenceWithGapConnected :=
  jointExistenceWithGapConnected_of_levelsSign (familyLevelsSign_of_stiff h)

end YangMills.LevelsBelow
