import YMGap.StiffnessDoor

/-!
# The mixing length against their running coupling: the start sits at the asymptotic-freedom exponent (2026-11-18)

Tom, 2026-11-18: "try it and attack family start"; "are you … reading the … dag we have a lot more to work with".

## Where it stands

`StiffnessDoor.lean` factors `BoxDoor.FamilyOwnStart` into two open statements with one mixing length `X(b)`:
`PinnedMixing X K` (at every coupling, the doubling defect of every cubic torus of side `n ≥ X(b)` is at most
`K e^{−n/X(b)}`, `b` the stiffness bound) and `MixingLength X` (along every family, `a · X(2β)` stays bounded). The
second is a statement about the family's couplings and spacings only, and their library pins those:

* `History.Selected.running` (`YM/RG/History.lean`): for every `ε > 0`, eventually in the level `m`, for all
  cutoffs `N ≥ m` and periods `p`, `|β(N, p, m) − hatBeta m| ≤ ε · scale m`;
* `Calendar.hatBeta m = bar + slope · scale m`, `scale m = log(1/a m)`, `slope = 11 C_A/(24π²)`
  (`YM/Gauge/Colors.lean`; `= 2b₀`, `YM/PertExtension/Running.lean`, `slope`).

So along a family `β = bar + slope · log(1/a) + o(log(1/a))`: the one-loop running of asymptotic freedom.

## What is here

* `eventually_cutoff_ge`, **`running_at_cutoff`**: along the order the cutoffs grow, and the family's own coupling
  runs: `|β(x) − hatBeta(N)| ≤ ε · scale N` at all large lattices. `a_eq_exp`, `scale_nonneg`: `a = e^{−scale}`.
* `expLength C₀ κ`: the mixing length `X(b) = C₀ e^{κb}`.
* **`bounded_below_exponent`**: if `2κ · slope < 1`, then at all large lattices `a · X(2β) ≤ C₀ e^{2κ·bar}`.
  **`unbounded_above_exponent`**, `not_bounded_above_exponent`: if `2κ · slope > 1`, then `a · X(2β)` exceeds
  every bound along the family. The exponent `κ* = 1/(2 · slope) = 12π²/(11 C_A)` is sharp: below it
  `MixingLength` holds for that family, above it it fails.
* **The door per gauge group.** `PinnedMixingAt g X K`, `MixingLengthAt g X`: the two statements of `StiffnessDoor`
  for one gauge group, the mixing length allowed to depend on it. `MixingByGroup`: for every simple group some
  `X, K` with both. **`ownStart_of_mixingByGroup`**, **`jointExistenceWithGap_of_mixingByGroup`**: it gives
  `FamilyOwnStart` and the terminal. `mixingByGroup_of_uniform`: `StiffnessDoor`'s pair implies it.
  `mixingLengthAt_exp`: `MixingLengthAt g (expLength C₀ κ)` whenever `2κ · slope_g < 1`.
* **One mixing length for all groups is too much.** `slope_le_of_uniform`: if `StiffnessDoor.MixingLength`
  holds for `C₀ e^{κb}`, then `2κ · slope_g ≤ 1` for every simple group that has a family. `slope_g` is
  proportional to the Casimir, which grows with the group (`N` for `SU(N)`), so with families for all `SU(N)` (their
  existence statement) the uniform pair forces `κ = 0` in the exponential form. `MixingByGroup` is the usable door.

## What it means for the start

The correlation length of the family in lattice units is `ξ/a`, and the family keeps physical lengths fixed, so
`ξ/a` grows like `1/a = e^{scale} ≈ e^{(β − bar)/slope}`. A mixing length is at least a correlation length (the
defect on a torus a few correlation lengths wide is not small: two dimensions, exactly, `scratch_own_start/`), so
`X(2β) ≳ e^{(β − bar)/slope}`, i.e. `κ ≥ κ*` *[physics, not Lean]*. `MixingLengthAt` asks `κ ≤ κ*`
(`not_bounded_above_exponent`), and below `κ*` it holds (`bounded_below_exponent`). So **the start lives exactly at
the asymptotic-freedom exponent**: `PinnedMixingAt` has to give decay on the scale of the true correlation length, up
to a factor that is `e^{o(β)}`, and whether such a factor is allowed is decided by the subleading running (the
`o(log(1/a))` of `running`), which their library does not pin. The O(3) paper's mixing length,
`C e^{(4π − η)b}`, is in the exponential form; its exponent against the O(3) running is the factor of about two
that `StiffnessDoor` records. For Yang–Mills the number to reach is `κ* = 12π²/(11 C_A)` in the stiffness variable
`b = 2β`.

## What it does not do

`PinnedMixingAt` is not proved for any `X`; nothing here bounds a partition function. The physical lower bound on the
mixing length is stated in words, not proved. `StiffnessDoor.lean` (another session's) is not changed.
-/

set_option autoImplicit false

namespace YangMills

namespace MixingExponent

open Filter StiffnessDoor

noncomputable section

variable {G : YM.Gauge}

/-! ## The family's coupling runs -/

/-- The cutoffs of an order grow: at all large lattices the cutoff is at least `M`. -/
lemma eventually_cutoff_ge (o : YM.Extraction.Order) (M : ℕ) : ∀ᶠ x in o.fuse, M ≤ x.1 := by
  rw [YM.Extraction.Order.fused, YM.Extraction.Order.late]
  exact Eventually.of_forall fun _ => o.mesh.cofinal.eventually (eventually_ge_atTop M)

/-- **The family's own coupling runs** (`History.Selected.running` at the cutoff): at all large lattices,
`|β − hatBeta(N)| ≤ ε · scale N`. -/
lemma running_at_cutoff {C : YM.Family G} (hm : C.Makes) (o : YM.Extraction.Order) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in o.fuse, |C.beta x.1 x.2 - C.path.levels.clock.hatBeta x.1| ≤ ε * C.S.scale x.1 := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hm.wilson.running ε hε)
  filter_upwards [eventually_cutoff_ge o M] with x hx
  exact hM x.1 hx x.1 x.2 le_rfl

lemma hatBeta_eq (C : YM.Family G) (m : ℕ) :
    C.path.levels.clock.hatBeta m = C.path.levels.clock.bar + G.slopeConstant * C.S.scale m := rfl

/-- The spacing is `e^{−scale}`. -/
lemma a_eq_exp (C : YM.Family G) (m : ℕ) : C.S.a m = Real.exp (-C.S.scale m) := by
  have h : C.S.scale m = Real.log ((C.S.a m)⁻¹) := rfl
  rw [h, Real.log_inv, neg_neg, Real.exp_log (C.S.a_pos m)]

lemma scale_nonneg (C : YM.Family G) (m : ℕ) : 0 ≤ C.S.scale m := by
  have h : C.S.scale m = Real.log ((C.S.a m)⁻¹) := rfl
  have h1 : C.S.a m ≤ 1 := (C.S.strictAnti.antitone (Nat.zero_le m)).trans_eq C.S.a_zero
  rw [h]
  exact Real.log_nonneg (one_le_inv₀ (C.S.a_pos m) |>.mpr h1)

/-- The scale grows along the order. -/
lemma eventually_scale_ge (C : YM.Family G) (o : YM.Extraction.Order) (T : ℝ) :
    ∀ᶠ x in o.fuse, T ≤ C.S.scale x.1 := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (C.S.divergent.eventually (eventually_ge_atTop T))
  filter_upwards [eventually_cutoff_ge o M] with x hx
  exact hM x.1 hx

/-! ## The exponential mixing length against the running -/

/-- The mixing length `X(b) = C₀ e^{κb}`. -/
def expLength (C₀ κ : ℝ) (b : ℝ) : ℝ := C₀ * Real.exp (κ * b)

lemma expLength_pos {C₀ : ℝ} (hC₀ : 0 < C₀) (κ b : ℝ) : 0 < expLength C₀ κ b :=
  mul_pos hC₀ (Real.exp_pos _)

/-- **Below the exponent**: if `2κ · slope < 1`, the spacing times the mixing length at the stiffness bound `2β`
stays at most `C₀ e^{2κ·bar}` along the family. -/
theorem bounded_below_exponent {C : YM.Family G} (hm : C.Makes) (o : YM.Extraction.Order) {C₀ κ : ℝ}
    (hC₀ : 0 < C₀) (hκ : 0 ≤ κ) (h : 2 * κ * G.slopeConstant < 1) :
    ∀ᶠ x in o.fuse, C.S.a x.1 * expLength C₀ κ (2 * C.beta x.1 x.2) ≤
      C₀ * Real.exp (2 * κ * C.path.levels.clock.bar) := by
  set ε : ℝ := (1 - 2 * κ * G.slopeConstant) / (2 * κ + 1) with hεdef
  have hden : 0 < 2 * κ + 1 := by linarith
  have hε : 0 < ε := div_pos (by linarith) hden
  have hκε : 2 * κ * ε ≤ 1 - 2 * κ * G.slopeConstant := by
    rw [hεdef, ← mul_div_assoc, div_le_iff₀ hden]
    nlinarith
  filter_upwards [running_at_cutoff hm o hε] with x hx
  have hs := scale_nonneg C x.1
  have hb : C.beta x.1 x.2 ≤ C.path.levels.clock.bar + G.slopeConstant * C.S.scale x.1 + ε * C.S.scale x.1 := by
    have := (abs_le.mp hx).2
    rw [hatBeta_eq] at this
    linarith
  rw [a_eq_exp, expLength, ← mul_assoc, mul_comm (Real.exp _) C₀, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₀.le
  have h1 : κ * (2 * C.beta x.1 x.2) ≤
      κ * (2 * (C.path.levels.clock.bar + G.slopeConstant * C.S.scale x.1 + ε * C.S.scale x.1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hκ
  have h2 : (2 * κ * G.slopeConstant + 2 * κ * ε - 1) * C.S.scale x.1 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hs
  nlinarith

/-- **Above the exponent**: if `2κ · slope > 1`, the spacing times the mixing length exceeds every bound along the
family. -/
theorem unbounded_above_exponent {C : YM.Family G} (hm : C.Makes) (o : YM.Extraction.Order) {C₀ κ : ℝ}
    (hC₀ : 0 < C₀) (hκ : 0 ≤ κ) (h : 1 < 2 * κ * G.slopeConstant) (L : ℝ) :
    ∀ᶠ x in o.fuse, L < C.S.a x.1 * expLength C₀ κ (2 * C.beta x.1 x.2) := by
  have hκpos : 0 < κ := by
    rcases hκ.lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at h; simp at h; linarith
  set ε : ℝ := (2 * κ * G.slopeConstant - 1) / (4 * κ) with hεdef
  have hε : 0 < ε := div_pos (by linarith) (by linarith)
  set δ : ℝ := (2 * κ * G.slopeConstant - 1) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hκε : 2 * κ * ε = 2 * δ - δ := by
    rw [hεdef, hδdef]; field_simp; ring
  set c₁ : ℝ := C₀ * Real.exp (2 * κ * C.path.levels.clock.bar) with hc₁
  have hc₁0 : 0 < c₁ := mul_pos hC₀ (Real.exp_pos _)
  filter_upwards [running_at_cutoff hm o hε, eventually_scale_ge C o (|L| / (c₁ * δ))] with x hx hT
  have hs := scale_nonneg C x.1
  have hb : C.path.levels.clock.bar + G.slopeConstant * C.S.scale x.1 - ε * C.S.scale x.1 ≤ C.beta x.1 x.2 := by
    have := (abs_le.mp hx).1
    rw [hatBeta_eq] at this
    linarith
  have hexp : 2 * κ * C.path.levels.clock.bar + δ * C.S.scale x.1 ≤ -C.S.scale x.1 + κ * (2 * C.beta x.1 x.2) := by
    have h1 : κ * (2 * (C.path.levels.clock.bar + G.slopeConstant * C.S.scale x.1 - ε * C.S.scale x.1)) ≤
        κ * (2 * C.beta x.1 x.2) := mul_le_mul_of_nonneg_left (by linarith) hκ
    have e : -C.S.scale x.1 + κ * (2 * (C.path.levels.clock.bar + G.slopeConstant * C.S.scale x.1 -
        ε * C.S.scale x.1)) = 2 * κ * C.path.levels.clock.bar + (2 * κ * G.slopeConstant - 1 - 2 * κ * ε) *
          C.S.scale x.1 := by ring
    have e2 : 2 * κ * G.slopeConstant - 1 - 2 * κ * ε = δ := by rw [hκε, hδdef]; ring
    rw [e2] at e
    linarith
  rw [a_eq_exp, expLength, ← mul_assoc, mul_comm (Real.exp _) C₀, mul_assoc, ← Real.exp_add]
  have hge : c₁ * (1 + δ * C.S.scale x.1) ≤ C₀ * Real.exp (-C.S.scale x.1 + κ * (2 * C.beta x.1 x.2)) := by
    rw [hc₁, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₀.le
    calc Real.exp (2 * κ * C.path.levels.clock.bar) * (1 + δ * C.S.scale x.1)
        ≤ Real.exp (2 * κ * C.path.levels.clock.bar) * Real.exp (δ * C.S.scale x.1) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (δ * C.S.scale x.1)])
            (Real.exp_pos _).le
      _ = Real.exp (2 * κ * C.path.levels.clock.bar + δ * C.S.scale x.1) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-C.S.scale x.1 + κ * (2 * C.beta x.1 x.2)) := Real.exp_le_exp.mpr hexp
  have hT' : |L| ≤ c₁ * δ * C.S.scale x.1 := by
    have := (div_le_iff₀ (mul_pos hc₁0 hδ)).mp hT
    linarith
  have hL : L ≤ |L| := le_abs_self L
  nlinarith

/-- Above the exponent no bound holds along the family. -/
theorem not_bounded_above_exponent {C : YM.Family G} (hm : C.Makes) (o : YM.Extraction.Order) {C₀ κ : ℝ}
    (hC₀ : 0 < C₀) (hκ : 0 ≤ κ) (h : 1 < 2 * κ * G.slopeConstant) (L : ℝ) :
    ¬ ∀ᶠ x in o.fuse, C.S.a x.1 * expLength C₀ κ (2 * C.beta x.1 x.2) ≤ L := by
  intro hle
  obtain ⟨x, h1, h2⟩ := (hle.and (unbounded_above_exponent hm o hC₀ hκ h L)).exists
  linarith

/-! ## The door per gauge group -/

/-- **The preliminary mixing for one gauge group** (`StiffnessDoor.PinnedMixing` with `g` fixed). -/
def PinnedMixingAt (g : GaugeGroup) (X : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ β b : ℝ, 0 ≤ β → StiffnessBound g β b →
    ∀ n : YM.Lattice.Side, X b ≤ ((n : ℕ) : ℝ) →
      doublingDefect g n β ≤ K * Real.exp (-(((n : ℕ) : ℝ) / X b))

/-- **The mixing length for one gauge group** (`StiffnessDoor.MixingLength` with `g` fixed). -/
def MixingLengthAt (g : GaugeGroup) (X : ℝ → ℝ) : Prop :=
  ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∃ L : ℝ, 0 < L ∧ ∀ᶠ x in o.fuse,
        0 < X (2 * C.beta x.1 x.2) ∧ C.S.a x.1 * X (2 * C.beta x.1 x.2) ≤ L

/-- **The door's input, group by group**: for every simple gauge group a mixing length and a constant with both. -/
def MixingByGroup : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∃ (X : ℝ → ℝ) (K : ℝ), PinnedMixingAt g X K ∧ MixingLengthAt g X

/-- `StiffnessDoor`'s pair, with one mixing length for all groups, implies it. -/
theorem mixingByGroup_of_uniform {X : ℝ → ℝ} {K : ℝ} (hM : PinnedMixing X K) (hL : MixingLength X) :
    MixingByGroup := fun g hg => ⟨X, K, fun β b hβ hb n hn => hM g hg β b hβ hb n hn,
    fun C hm o S F => hL g hg C hm o S F⟩

/-- **The start from the mixing, group by group** (the proof of `StiffnessDoor.ownStart_of_mixing`, with the mixing
length chosen after the group). -/
theorem ownStart_of_mixingByGroup (h : MixingByGroup) : FamilyOwnStart := by
  intro g hg C hm o S F c hc
  obtain ⟨X, K, hM, hLg⟩ := h g hg
  obtain ⟨L, hL0, hev⟩ := hLg C hm o S F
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
    have hmix := hM (C.beta x.1 x.2) (2 * C.beta x.1 x.2) hβ (stiffnessBound_two_beta g hβ)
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

/-- **The terminal from the mixing, group by group.** -/
theorem jointExistenceWithGap_of_mixingByGroup (h : MixingByGroup) : JointExistenceWithGap :=
  jointExistenceWithGap_of_ownStart (ownStart_of_mixingByGroup h)

/-- **Below the exponent the mixing length is a theorem, for each group**: `MixingLengthAt g (C₀ e^{κb})` whenever
`2κ · slope_g < 1`. -/
theorem mixingLengthAt_exp (g : GaugeGroup) {C₀ κ : ℝ} (hC₀ : 0 < C₀) (hκ : 0 ≤ κ)
    (h : 2 * κ * g.core.slopeConstant < 1) : MixingLengthAt g (expLength C₀ κ) := by
  intro C hm o S F
  refine ⟨C₀ * Real.exp (2 * κ * C.path.levels.clock.bar), mul_pos hC₀ (Real.exp_pos _), ?_⟩
  filter_upwards [bounded_below_exponent hm o hC₀ hκ h] with x hx
  exact ⟨expLength_pos hC₀ κ _, hx⟩

/-- **Above the exponent it fails, for each group with a family.** -/
theorem not_mixingLengthAt_exp (g : GaugeGroup) {C₀ κ : ℝ} (hC₀ : 0 < C₀) (hκ : 0 ≤ κ)
    (h : 1 < 2 * κ * g.core.slopeConstant) (C : YM.Family g.core) (hm : C.Makes) (o : YM.Extraction.Order)
    (S : YM.Table C.book) (F : YM.Spec.Final C o S) : ¬ MixingLengthAt g (expLength C₀ κ) := by
  intro hL
  obtain ⟨L, -, hev⟩ := hL C hm o S F
  exact not_bounded_above_exponent hm o hC₀ hκ h L (hev.mono fun _ hx => hx.2)

/-- **One mixing length for all groups is too much**: if `StiffnessDoor.MixingLength` holds for `C₀ e^{κb}`, then
`2κ · slope_g ≤ 1` for every simple group that has a family. -/
theorem slope_le_of_uniform {C₀ κ : ℝ} (hC₀ : 0 < C₀) (hκ : 0 ≤ κ) (hL : MixingLength (expLength C₀ κ))
    (g : GaugeGroup) (hg : g.IsSimple) (C : YM.Family g.core) (hm : C.Makes) (o : YM.Extraction.Order)
    (S : YM.Table C.book) (F : YM.Spec.Final C o S) : 2 * κ * g.core.slopeConstant ≤ 1 := by
  by_contra hlt
  obtain ⟨L, -, hev⟩ := hL g hg C hm o S F
  exact not_bounded_above_exponent hm o hC₀ hκ (lt_of_not_ge hlt) L (hev.mono fun _ hx => hx.2)

end

end MixingExponent

end YangMills
