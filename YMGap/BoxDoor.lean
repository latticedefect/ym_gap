import YMGap.TorusFactor
import YMGap.PeriodRate

/-!
# The door from a box start along changing blocks (2026-11-18)

Tom, 2026-11-18: "Yes, work on it" (the change of factor between blocks); "Yes, read it" (how their blocks grow);
"Yes, rewrite it" (the box recursion, so that its constant does not rise with the block). This file has what was
read of their blocks, as theorems, and the door from a box start to the terminal, on the rewritten recursion.

## Their blocks, read

Read: `YM/Price/Intent.lean` (`Sheet`, `Large`, `Rolls`, `Protection`, `Paid`), `YM/Price/Length.lean`
(`Bar.bill`, `Bar.enters`), `YM/Price/Waits.lean` (`Program`, `book`, `Wait.ready`), `YM/RG/History.lean`
(`Stage`, `Calendar`, `Calendar.Fits`, `Levels`), `YM/Lattice/Scale.lean` (`Schedule`, `Gentle`),
`YM/Source/Construction.lean` (`Family`), `YM/Extraction/Orders.lean` and `Inherited.lean` (`Order`, `fuse`).

* A block is the factor of the stage of its step (`Fits.sameFactor`). The stage `J` is monotone, moves by at most
  one a step, tends to infinity, and is at least 4; the factors are monotone in the stage. So the blocks are
  constant on the plateaus of `J` and never decrease.
* **Proved here** from `Fits.logCost`
  (`log(1 + paths + width⁻¹ + columns + relaxation + supportExponent) / log(block m) ≤ 1 / J(m+1)²`, the argument
  above 2): every block exceeds `2 ^ J²` (`two_pow_stage_lt_block`), so every block of every family exceeds 65,536
  (`block_gt`, `family_block_gt`) and the blocks are unbounded (`tendsto_block`, `family_tendsto_block`). No
  hypothesis on the family is used.
* From above their `Fits` has only `mesh` (`Schedule.Gentle`): `log(block m) / log(denominator m) → 0`. In the
  calendar their library builds (`Wait.ready`, from `Bar.enters`) it is `log(block i) ≤ scale(i) / J(i+1)` after
  the first plateau. `Rolls` relates consecutive factors by monotonicity only, and their theorems are stated for
  every `Rolls`.
* The filter `fuse` is: all large periods, then all large cutoffs, the cutoff's threshold depending on the period.
* **Proved here** from `Fits.mesh`: at every level a block is at most a constant times the product of the earlier
  blocks, `log(block m) ≤ scale m + B₀` (`log_block_le`; beyond some level it is `Gentle`, and the levels before it
  are finitely many). With `TorusFactor.reserveBudget_of_log_le`: **their own blocks keep the budget with a
  reserve** (`family_reserveBudget`), for every family. `side_eq_own_blocks`: their side is a start cube times
  their first `k` blocks, for every `k` up to the level.

## The door with their own blocks (Tom, 2026-11-18: "Yes, try it", to deriving the budget from their calendar)

* `FamilyOwnStart` (open): for every family with their history, every `Final` on it and every prefactor `c > 0`, a
  rate `Δ > 0` such that at all large lattices the side is `n₀ · block 0 ⋯ block (k − 1)` for some `k` and a start
  cube of side `n₀` with, at the family's coupling,

  `log Z(n₀) − log Z(2 n₀)/16 ≤ c e^{−Δ ℓ₀}`, `ℓ₀ = n₀ a` the physical size of the start cube.

  One cube and its double. No budget, no factor, no threshold, no bound on the size.
* `familyPeriodRate_of_ownStart`, **`jointExistenceWithGap_of_ownStart`**: the terminal from `FamilyOwnStart`
  alone. The steps: the start for the doubling gives the start for their first block (change of factor); their
  blocks keep the budget with a reserve `τ` whose start `τ₀` is a constant of the family; the chain keeps the rate
  and pays the reserve once, as a factor `e^{−τ₀}` in the start, which the prefactor `c` absorbs.

## The door with free blocks

* `FamilyBoxStart` (open): for every family with their history and every `Final` on it, a rate `Δ > 0` such that
  at all large lattices the side is `n₀ b₀ ⋯ b_{k−1}` for blocks that keep the budget, and the box defect per copy
  of the start cube, at the family's coupling, decays with its physical size `ℓ₀ = n₀ a`:

  `log Z(n₀) − log Z(b₀ n₀)/b₀⁴ ≤ θ(b₀) e^{−Δ ℓ₀}`, `θ(b) = 1/(2985984 b⁶)` (`theta_four`).

  There is no bound on the size of the start cube, and `k = 0` is allowed.
* `familyPeriodRate_of_boxStart`: it gives the own-period defect with the rate `Δ` (`PeriodRate.lean`).
* **`jointExistenceWithGap_of_boxStart`**: the terminal from `FamilyBoxStart` alone.

## What changed, and why (the first version, of the same day)

The first version asked the start cube to have physical size at most `log 16 / Δ`, with the threshold
`1/(64 b₀^{4 b₀})` and a budget letting the next block be at most about half the square of the present one. With
their blocks as the factors that does not fit their family: at a block the threshold is below `10^{−1,262,000}`;
their calendar does not give the budget; and the start cube's physical size is `period / (b₀ ⋯ b_{k−1})`, which
moves by a whole block between consecutive `k`, so no start cube of one fixed size exists at every period.

Now: the threshold is `1/(2985984 b₀⁶)`, about `4·10^{−36}` at `b₀ = 65537` (`family_theta_block_le`); the budget
is `432 b_{j+1}⁶ ≤ 27648^{b_j − 1}`, the next block at most exponential in the present one; the start is
stated with decay in the size of the start cube, so the size is free; and with a reserve the budget is a theorem
for their own blocks (`family_reserveBudget`), so `FamilyOwnStart` assumes none.

## What this is and is not

`FamilyOwnStart` fits their family: the shape is theirs at every level, and nothing but the start is assumed.

It is not known to hold:

1. **The start is open.** It is an inequality between two partition functions at the family's coupling. In a
   theory with a gap `m` the left side is about `(m ℓ₀)^{3/2} e^{−m ℓ₀}` (an estimate, not Lean), so the start asks
   for the gap at start cubes of enough correlation lengths for the prefactor. That is the content of the mass gap
   at one range of scales; nothing here proves it.
2. **The prefactor is a constant of the family, and small.** The proof uses `c = θ(b₀) e^{−τ₀}/2` with
   `θ(b₀) = 1/(2985984 b₀⁶)`, `b₀` their first block (above 65,536), and `τ₀ = log 432 + 6 (B₀ + 2)`, `B₀` the
   constant of `log_block_le` (at least `log b₀`). The power `b₀⁶` in `θ` comes from the growth of the cross-section
   in the one-direction law (`BoxWinding.lean`, "Why a power of `b` remains"); this proof does not remove it, and
   it is not shown that none can.
3. **The start cubes are on a ladder.** Their physical sizes are `period / (block 0 ⋯ block (k − 1))`, which move
   by a whole block from one `k` to the next. There is no start cube of one fixed size at every period; the decay in
   `ℓ₀` is what makes every rung usable.

At `k = 0` the start is the box defect of the family's own torus, which is at least the time defect of the other
session's `FamilyPeriodRate`; the recursion is what lets the start be asked at a smaller cube.

`FamilyBoxStart` keeps the factors free; its budget is then a hypothesis, mild (`432 b_{j+1}⁶ ≤ 27648^{b_j − 1}`)
and held by a constant block (`TorusFactor.budget_const`).

`WordLossContraction` is not reduced; these are thermal doors to the same terminal.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open Filter

/-! ### Their blocks -/

section TheirBlocks

variable {G : YM.Gauge}

/-- **Every block of every calendar of theirs exceeds `2 ^ J²`**, `J = J (m+1)` the stage of the step. -/
theorem two_pow_stage_lt_block (s : YM.RG.Levels G) (m : ℕ) :
    2 ^ (s.clock.J (m + 1)) ^ 2 < (s.clock.schedule.block m).val := by
  have h := s.fits.logCost m
  dsimp only at h
  have hb3 : (3 : ℝ) ≤ ((s.clock.schedule.block m).val : ℝ) := by
    exact_mod_cast s.clock.schedule.block_large m
  have hlogb : 0 < Real.log ((s.clock.schedule.block m).val : ℝ) := Real.log_pos (by linarith)
  have hJ4 : (4 : ℝ) ≤ ((s.clock.J (m + 1) : ℕ) : ℝ) := by exact_mod_cast s.clock.adm (m + 1)
  have hJ2 : (0 : ℝ) < ((s.clock.J (m + 1) : ℕ) : ℝ) ^ 2 := by positivity
  have harg : (2 : ℝ) < 1 + (s.clock.params (m + 1)).paths + (s.clock.params (m + 1)).width⁻¹
      + (s.clock.params (m + 1)).columns + (s.clock.params (m + 1)).clip.relaxation
      + (s.clock.params (m + 1)).supportExponent := by
    have h1 := (s.clock.params (m + 1)).paths_pos
    have h2 := inv_pos.mpr (s.clock.params (m + 1)).width_pos
    have h3 := (s.clock.params (m + 1)).columns_ge
    have h4 := (s.clock.params (m + 1)).clip.radius_pos
    have h5 := (s.clock.params (m + 1)).price_pos
    linarith
  have hlog2 := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) harg
  have h1 := (div_le_iff₀ hlogb).mp h
  have h5 : Real.log 2
      < (((s.clock.J (m + 1) : ℕ) : ℝ) ^ 2)⁻¹ * Real.log ((s.clock.schedule.block m).val : ℝ) :=
    hlog2.trans_le h1
  have h2 : ((s.clock.J (m + 1) : ℕ) : ℝ) ^ 2 * Real.log 2
      < Real.log ((s.clock.schedule.block m).val : ℝ) := by
    have h6 := mul_lt_mul_of_pos_left h5 hJ2
    rwa [← mul_assoc, mul_inv_cancel₀ hJ2.ne', one_mul] at h6
  have h3 : Real.log ((2 : ℝ) ^ (s.clock.J (m + 1)) ^ 2)
      < Real.log ((s.clock.schedule.block m).val : ℝ) := by
    rw [Real.log_pow]
    push_cast
    exact h2
  have h4 := (Real.log_lt_log_iff (by positivity) (by linarith)).mp h3
  exact_mod_cast h4

/-- **Every block of theirs exceeds 65,536.** -/
theorem block_gt (s : YM.RG.Levels G) (m : ℕ) : 65536 < (s.clock.schedule.block m).val := by
  have h := two_pow_stage_lt_block s m
  have hJ : 4 ≤ s.clock.J (m + 1) := s.clock.adm (m + 1)
  have h16 : 16 ≤ (s.clock.J (m + 1)) ^ 2 := by nlinarith
  calc 65536 = 2 ^ 16 := by norm_num
    _ ≤ 2 ^ (s.clock.J (m + 1)) ^ 2 := Nat.pow_le_pow_right (by norm_num) h16
    _ < _ := h

/-- **Their blocks are unbounded.** -/
theorem tendsto_block (s : YM.RG.Levels G) :
    Tendsto (fun m => (s.clock.schedule.block m).val) atTop atTop := by
  refine tendsto_atTop_mono (fun m => ?_) (s.fits.deep.comp (tendsto_add_atTop_nat 1))
  have h := two_pow_stage_lt_block s m
  have h1 : s.clock.J (m + 1) ≤ (s.clock.J (m + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h2 : (s.clock.J (m + 1)) ^ 2 < 2 ^ (s.clock.J (m + 1)) ^ 2 := Nat.lt_two_pow_self
  exact (h1.trans h2.le).trans h.le

/-- The same along a family: every block of its schedule exceeds 65,536. -/
theorem family_block_gt (C : YM.Family G) (m : ℕ) : 65536 < (C.S.block m).val :=
  block_gt C.path.levels m

/-- The same along a family: the blocks of its schedule are unbounded. -/
theorem family_tendsto_block (C : YM.Family G) :
    Tendsto (fun m => (C.S.block m).val) atTop atTop :=
  tendsto_block C.path.levels

/-- In four directions the threshold of the factor `b` is `1/(2985984 b⁶)`. -/
theorem theta_four (b : ℕ) : BoxWinding.theta 4 b = 1 / (2985984 * (b : ℝ) ^ 6) := by
  unfold BoxWinding.theta BoxWinding.Kd BoxWinding.kap
  have e : (16 * (12 : ℝ) ^ (4 - 1)) * (4 * 3 ^ (4 - 1) * (b : ℝ) ^ (2 * (4 - 1))) = 2985984 * (b : ℝ) ^ 6 := by
    norm_num
    ring
  rw [e]

/-- **The threshold falls with the factor.** -/
theorem theta_anti (d : ℕ) {b c : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c) :
    BoxWinding.theta d c ≤ BoxWinding.theta d b := by
  have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hbcR : (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast hbc
  have hK := BoxWinding.Kd_ge d
  have hkb := BoxWinding.kap_pos (by omega : 0 < b) d
  have hkc : BoxWinding.kap b d ≤ BoxWinding.kap c d := by
    unfold BoxWinding.kap
    have h1 := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ (b : ℝ)) hbcR (2 * (d - 1))
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  unfold BoxWinding.theta
  exact one_div_le_one_div_of_le (mul_pos (by linarith) hkb) (mul_le_mul_of_nonneg_left hkc (by linarith))

/-- **At a block of theirs the threshold of the box recursion is at most `θ(65537) = 1/(2985984 · 65537⁶)`**,
about `4·10^{−36}`. -/
theorem family_theta_block_le (C : YM.Family G) (m : ℕ) :
    BoxWinding.theta 4 (C.S.block m).val ≤ BoxWinding.theta 4 65537 :=
  theta_anti 4 (by norm_num) (family_block_gt C m)

/-! ### Their mesh condition, uniformly, and the reserve it gives -/

lemma log_block_nonneg (S : YM.Schedule) (m : ℕ) : 0 ≤ Real.log (((S.block m : ℕ+) : ℕ) : ℝ) :=
  Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num) (S.block_large m) : 1 ≤ ((S.block m : ℕ+) : ℕ)))

lemma scale_mono (S : YM.Schedule) : Monotone S.scale :=
  monotone_nat_of_le_succ fun m => by
    rw [S.scale_succ]
    linarith [log_block_nonneg S m]

lemma scale_nonneg (S : YM.Schedule) (m : ℕ) : 0 ≤ S.scale m := by
  have := scale_mono S (Nat.zero_le m)
  rwa [S.scale_zero] at this

/-- **Their mesh condition, at every level**: a block is at most a constant times the product of the earlier
blocks. `Gentle` says `log(block m) / scale m → 0`, `scale m` the logarithm of that product; so beyond some level
`log(block m) ≤ scale m`, and the levels before it are finitely many. -/
theorem log_block_le (S : YM.Schedule) (h : S.Gentle) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ m, Real.log (((S.block m : ℕ+) : ℕ) : ℝ) ≤ S.scale m + B₀ := by
  have hev : ∀ᶠ m : ℕ in atTop, Real.log (((S.block m : ℕ+) : ℕ) : ℝ) ≤ S.scale m := by
    filter_upwards [S.divergent.eventually (eventually_gt_atTop 0),
      h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with m hm h1
    have he : Real.log (((S.block m : ℕ+) : ℕ) : ℝ) / S.scale m < 1 := h1
    rw [div_lt_iff₀ hm, one_mul] at he
    exact he.le
  obtain ⟨M, hM⟩ := eventually_atTop.1 hev
  refine ⟨S.scale M, scale_nonneg S M, fun m => ?_⟩
  by_cases hm : M ≤ m
  · have h1 := hM m hm
    have h2 := scale_nonneg S M
    linarith
  · have h1 : S.scale (m + 1) ≤ S.scale M := scale_mono S (by omega)
    rw [S.scale_succ] at h1
    have h2 := scale_nonneg S m
    linarith

/-- The product of the first `k` blocks is their denominator at the level `k`. -/
lemma den_eq_W (S : YM.Schedule) (k : ℕ) :
    ((S.denominator k : ℕ+) : ℕ) = BlockRoute.W (fun j => ((S.block j : ℕ+) : ℕ)) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [YM.Schedule.denominator, PNat.mul_coe, ih, BlockRoute.W_succ]

/-- The logarithm of the product of the first `k` blocks is their `scale k`. -/
lemma log_W_blocks (S : YM.Schedule) (k : ℕ) :
    Real.log ((BlockRoute.W (fun j => ((S.block j : ℕ+) : ℕ)) k : ℕ) : ℝ) = S.scale k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hw : (0 : ℝ) < ((BlockRoute.W (fun j => ((S.block j : ℕ+) : ℕ)) k : ℕ) : ℝ) := by
      exact_mod_cast BlockRoute.W_pos (fun j => le_trans (by norm_num) (S.block_large j)) k
    have hb : (0 : ℝ) < (((S.block k : ℕ+) : ℕ) : ℝ) := by exact_mod_cast (S.block k).pos
    rw [BlockRoute.W_succ, S.scale_succ, ← ih]
    push_cast
    rw [Real.log_mul hw.ne' hb.ne']

/-- **Their side is a start cube times their first `k` blocks**, for every `k` up to the level: the start cube
has side `period · block k ⋯ block (N − 1)`. -/
theorem side_eq_own_blocks (S : YM.Schedule) {k N : ℕ} (hk : k ≤ N) (p : ℕ) :
    ((S.side N p : ℕ+) : ℕ)
      = BlockRoute.W (fun j => ((S.block j : ℕ+) : ℕ)) k * ((S.period p * S.steps k (N - k) : ℕ+) : ℕ) := by
  have hN : S.denominator N = S.denominator k * S.steps k (N - k) := by
    have := S.den_add k (N - k)
    rwa [Nat.add_sub_of_le hk] at this
  unfold YM.Schedule.side
  rw [hN, ← den_eq_W]
  simp only [PNat.mul_coe]
  ring

/-- **Their own blocks keep the budget with a reserve**, for every `Levels`, so for every family. From their mesh
condition (`log_block_le`) and `TorusFactor.reserveBudget_of_log_le`. The reserve starts at
`log(16 · 3^{d−1}) + 2(d − 1)(B₀ + 2)`, `B₀` the constant of `log_block_le`. -/
theorem family_reserveBudget (d : ℕ) (s : YM.RG.Levels G) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧
      TorusFactor.ReserveBudget d (fun j => ((s.clock.schedule.block j : ℕ+) : ℕ))
        (TorusFactor.reserve (Real.log (16 * 3 ^ (d - 1))) (((2 * (d - 1) : ℕ)) : ℝ) B₀
          (fun j => ((s.clock.schedule.block j : ℕ+) : ℕ))) := by
  obtain ⟨B₀, hB₀, hlog⟩ := log_block_le s.clock.schedule s.fits.mesh
  refine ⟨B₀, hB₀, TorusFactor.reserveBudget_of_log_le d
    (fun j => le_trans (by norm_num) (s.clock.schedule.block_large j)) hB₀ fun j => ?_⟩
  rw [log_W_blocks]
  exact hlog (j + 1)

end TheirBlocks

/-! ### The door -/

open YM YM.Spec
open MeasureTheory
open TimeDefectRoute ChessRoute BlockRoute TorusFactor
open scoped Topology

/-- **The box start along the family (open).** For every family with their history and every `Final` on it, a rate
`Δ > 0` such that at all large lattices `(N, p)` of the order: blocks `b 0, b 1, …` that keep the budget, a start
cube of side `n₀` with the family's side equal to `n₀ b₀ ⋯ b_{k−1}`, and the box defect per copy of the start cube
at the family's coupling at most `θ(b₀) e^{−Δ n₀ a_N}`, `n₀ a_N` its physical size. The blocks may be the family's
own; the size of the start cube is not bounded. -/
def FamilyBoxStart : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ᶠ x in o.fuse, ∃ (b : ℕ → ℕ) (k : ℕ) (n₀ n₁ : YM.Lattice.Side),
        TorusFactor.Budget 4 b ∧ (n₁ : ℕ) = b 0 * n₀ ∧
        ((C.side x.1 x.2 : ℕ+) : ℕ) = BlockRoute.W b k * n₀ ∧
        Real.log (YM.Wilson.partition g.core n₀ (C.beta x.1 x.2))
            - Real.log (YM.Wilson.partition g.core n₁ (C.beta x.1 x.2)) / (b 0 : ℝ) ^ 4
          ≤ BoxWinding.theta 4 (b 0) * Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ))))

/-- **The box start gives the own-period defect with a rate**: at all large lattices the time defect at the torus's
own period is at most `e^{−Δ · period}`. -/
theorem familyPeriodRate_of_boxStart (h : FamilyBoxStart) : FamilyPeriodRate := by
  intro g hg C hm o S F
  obtain ⟨Δ, hΔ, hev⟩ := h g hg C hm o S F
  refine ⟨Δ, hΔ, hev.mono fun x hx => ?_⟩
  obtain ⟨b, k, n₀, n₁, hB, h1, hn, h0⟩ := hx
  have ha := C.S.a_pos x.1
  have ht0 : 0 ≤ Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ)) :=
    mul_nonneg hΔ.le (mul_nonneg ha.le (Nat.cast_nonneg _))
  have hρ0 : 0 ≤ Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ)))) := (Real.exp_pos _).le
  have hρ1 : Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ)))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hd := wilson_block_defect g.core (C.beta x.1 x.2) (beta_nonneg hm x.1 x.2) hB h1 hρ0 hρ1 h0 k hn
  have hper : C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) = (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) :=
    C.S.span_side x.1 x.2
  have eside : (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) = (BlockRoute.W b k : ℝ) * ((n₀ : ℕ) : ℝ) := by
    rw [hn]; push_cast; ring
  have e : Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ)))) ^ (BlockRoute.W b k)
      = Real.exp (-(Δ * (((C.S.period x.2 : ℕ+) : ℕ) : ℝ))) := by
    rw [← Real.exp_nat_mul, ← hper, eside]
    congr 1
    ring
  have hfin : periodDefect C x
      ≤ Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ)))) ^ (BlockRoute.W b k) / 16 := hd
  rw [e] at hfin
  have hpos := Real.exp_pos (-(Δ * (((C.S.period x.2 : ℕ+) : ℕ) : ℝ)))
  linarith

/-- The box start gives the gap of the transfer spectra along the family, with gap `Δ/2`. -/
theorem familySliceGapInput_of_boxStart (h : FamilyBoxStart) : FamilySliceGapInput :=
  familySliceGapInput_of_periodRate (familyPeriodRate_of_boxStart h)

/-- The box start gives a vanishing time defect at the torus's own period. -/
theorem familyPeriodDefect_of_boxStart (h : FamilyBoxStart) : FamilyPeriodDefect :=
  familyPeriodDefect_of_periodRate (familyPeriodRate_of_boxStart h)

/-- **The terminal from the box start along changing blocks.** `FamilyBoxStart` is open. -/
theorem jointExistenceWithGap_of_boxStart (h : FamilyBoxStart) : JointExistenceWithGap :=
  jointExistenceWithGap_of_periodRate (familyPeriodRate_of_boxStart h)

/-! ### The door with their own blocks: no budget -/

/-- **The start along the family, with their own blocks (open).** For every family with their history and every
`Final` on it, and every prefactor `c > 0`, a rate `Δ > 0` such that at all large lattices `(N, p)` of the order
there are a number `k` of their coarsest blocks and a start cube of side `n₀`, with the family's side equal to
`n₀ · block 0 ⋯ block (k − 1)`, such that the cube and its double satisfy, at the family's coupling,

`log Z(n₀) − log Z(2 n₀)/16 ≤ c e^{−Δ n₀ a_N}`,

`n₀ a_N` the physical size of the start cube. No budget, no factor and no threshold appear: their calendar pays for
its own blocks (`family_reserveBudget`), and the prefactor absorbs the thresholds. The shape is available for every
`k ≤ N` (`side_eq_own_blocks`), and `k = 0` is allowed. -/
def FamilyOwnStart : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∀ c : ℝ, 0 < c → ∃ Δ : ℝ, 0 < Δ ∧
        ∀ᶠ x in o.fuse, ∃ (k : ℕ) (n₀ n₁ : YM.Lattice.Side),
          ((C.side x.1 x.2 : ℕ+) : ℕ) = BlockRoute.W (fun j => ((C.S.block j : ℕ+) : ℕ)) k * n₀ ∧
          (n₁ : ℕ) = 2 * n₀ ∧
          Real.log (YM.Wilson.partition g.core n₀ (C.beta x.1 x.2))
              - Real.log (YM.Wilson.partition g.core n₁ (C.beta x.1 x.2)) / 16
            ≤ c * Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ))))

/-- **The start with their own blocks gives the own-period defect with a rate.** The start for the doubling gives
the start for their first block by the change of factor; their blocks keep the budget with a reserve; the chain
runs through their first `k` blocks. -/
theorem familyPeriodRate_of_ownStart (h : FamilyOwnStart) : FamilyPeriodRate := by
  intro g hg C hm o S F
  obtain ⟨B₀, -, hRB⟩ := family_reserveBudget 4 C.path.levels
  generalize TorusFactor.reserve (Real.log (16 * 3 ^ (4 - 1))) (((2 * (4 - 1) : ℕ)) : ℝ) B₀
      (fun j => ((C.path.levels.clock.schedule.block j : ℕ+) : ℕ)) = τ at hRB
  have hb0 : 2 ≤ ((C.S.block 0 : ℕ+) : ℕ) := (hRB 0).1
  have hτ0 : 0 ≤ τ 0 := (hRB 0).2.1
  have hθ := BoxWinding.theta_pos 4 hb0
  have hE0 : 0 < Real.exp (-τ 0) := Real.exp_pos _
  have hE1 : Real.exp (-τ 0) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hc : 0 < BoxWinding.theta 4 ((C.S.block 0 : ℕ+) : ℕ) * Real.exp (-τ 0) / 2 := by positivity
  obtain ⟨Δ, hΔ, hev⟩ := h g hg C hm o S F _ hc
  refine ⟨Δ, hΔ, hev.mono fun x hx => ?_⟩
  obtain ⟨k, n₀, n₁, hn, h1, h0⟩ := hx
  have hβ := beta_nonneg hm x.1 x.2
  have ha := C.S.a_pos x.1
  have ht0 : 0 ≤ Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ)) :=
    mul_nonneg hΔ.le (mul_nonneg ha.le (Nat.cast_nonneg _))
  have hρ0 : 0 < Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ)))) := Real.exp_pos _
  have hρ1 : Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ)))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  -- the start, for the doubling
  have hnd2 : BoxWinding.nd 2 (TorusExtension.torusL g.core (C.beta x.1 x.2)) (fun _ => (n₀ : ℕ))
      ≤ BoxWinding.theta 4 ((C.S.block 0 : ℕ+) : ℕ) * Real.exp (-τ 0) / 2
        * Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ)))) := by
    rw [TorusWinding.nd_cube g.core _ (by norm_num : 0 < 2) h1]
    have e16 : (((2 : ℕ) : ℝ)) ^ 4 = 16 := by norm_num
    rw [e16]
    exact h0
  have h2 : Real.exp (-τ 0) * Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ)))) ≤ 1 := by nlinarith
  have h3 : BoxWinding.theta 4 ((C.S.block 0 : ℕ+) : ℕ) * Real.exp (-τ 0) / 2
        * Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ))))
      ≤ BoxWinding.theta 4 ((C.S.block 0 : ℕ+) : ℕ) := by
    nlinarith [mul_le_mul_of_nonneg_left h2 hθ.le]
  -- it is below the threshold of the doubling
  have hθ2 : BoxWinding.theta 4 ((C.S.block 0 : ℕ+) : ℕ) ≤ BoxWinding.theta 4 2 :=
    theta_anti 4 (by norm_num) hb0
  have hthr : BoxWinding.nd 2 (TorusExtension.torusL g.core (C.beta x.1 x.2)) (fun _ => (n₀ : ℕ))
      ≤ BoxWinding.theta (Fintype.card (Fin 4)) 2 := by
    rw [Fintype.card_fin]
    linarith
  -- the change of factor to their first block
  have hy : FactorChange.Pos (fun _ : Fin 4 => (n₀ : ℕ)) := fun _ => n₀.pos
  have hcf := torus_change_of_factor g.core (C.beta x.1 x.2) hβ (b := 2) le_rfl
    (c := ((C.S.block 0 : ℕ+) : ℕ)) (by omega) hy hthr
  have hstart : BoxWinding.nd ((C.S.block 0 : ℕ+) : ℕ) (TorusExtension.torusL g.core (C.beta x.1 x.2))
        (fun _ => (n₀ : ℕ))
      ≤ BoxWinding.theta 4 ((C.S.block 0 : ℕ+) : ℕ)
        * (Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ)))) * Real.exp (-τ 0)) := by
    have e : 2 * (BoxWinding.theta 4 ((C.S.block 0 : ℕ+) : ℕ) * Real.exp (-τ 0) / 2
          * Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ)))))
        = BoxWinding.theta 4 ((C.S.block 0 : ℕ+) : ℕ)
          * (Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ)))) * Real.exp (-τ 0)) := by ring
    linarith
  -- the chain through their first `k` blocks
  have hd := torus_block_defect g.core (C.beta x.1 x.2) hβ hRB hρ0.le hρ1 hstart k hn
  have hper : C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) = (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) :=
    C.S.span_side x.1 x.2
  have eside : (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ)
      = (BlockRoute.W (fun j => ((C.S.block j : ℕ+) : ℕ)) k : ℝ) * ((n₀ : ℕ) : ℝ) := by
    rw [hn]; push_cast; ring
  have e : Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ))))
        ^ (BlockRoute.W (fun j => ((C.S.block j : ℕ+) : ℕ)) k)
      = Real.exp (-(Δ * (((C.S.period x.2 : ℕ+) : ℕ) : ℝ))) := by
    rw [← Real.exp_nat_mul, ← hper, eside]
    congr 1
    ring
  have hfin : periodDefect C x
      ≤ Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ))))
        ^ (BlockRoute.W (fun j => ((C.S.block j : ℕ+) : ℕ)) k) / 16 := hd
  rw [e] at hfin
  have hpos := Real.exp_pos (-(Δ * (((C.S.period x.2 : ℕ+) : ℕ) : ℝ)))
  linarith

/-- **The terminal from the start with their own blocks.** `FamilyOwnStart` is open; it is the only hypothesis. -/
theorem jointExistenceWithGap_of_ownStart (h : FamilyOwnStart) : JointExistenceWithGap :=
  jointExistenceWithGap_of_periodRate (familyPeriodRate_of_ownStart h)

end YangMills
