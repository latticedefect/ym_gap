import YMGap.BisectorWick
import YMGap.IcosianTower

/-!
# Bringing it down: the same angle on every rung of `E₈`, every step of the golden tree, every layer of the tower
(2026-11-24)

## Where this comes from

Tom, 2026-11-24: "yeah but the angle is the same and you can prove it bringing it down"; "through the compression
projection tree"; "and the isowasa towers the golden is where it liivels all between its smooth you can do it".
`BisectorWick`: the gap `m_N` of the bisector has `tanh(m_N/2) = cos θ_N`, and the Wick angle of `e^{m_N}` is the
complement of `θ_N`. At `N = 5`, `m₅ = 2 log φ`.

## What is here

1. **The golden tree is the bisector at `N = 5`.** `goldenWeight_eq_xN`: the tree's weight `u = φ⁻²` is `x₅`;
   `mN_five`: `m₅ = 2 log φ`; `exp_neg_mN_five`: `e^{−m₅} = u`.
2. **The same hyperbolic angle at every rung of `E₈`.** `rap v = −½ log τ(v)`, the rapidity of a node;
   **`rap_up`**: one rung moves it by `m₅`; **`rap_iterate`**: `k` rungs by `k m₅`; **`norm_up`**: the rung keeps the
   field norm `par · perp`, so it is a boost of the `(par, perp)` plane with rapidity `m₅`; **`rap_gal`**: the Galois
   conjugation reflects the rapidity; **`down_is_tree_step`**: a rung down multiplies `par` by `u = x₅` and `perp` by
   `u⁻¹`, one step of the golden tree (`H4Fold.par_down`, `perp_down`).
3. **The same angle up the Iwasawa tower.** **`tower_angle`**: for `λ² ≤ 8` one angle `θ` gives
   `towerRung λ n = 2·2^{5ⁿ} cos(2·5ⁿ θ)` at every layer: the angle is the same, multiplied by the residue degree of
   the inert prime 2 (`IcosianTower.rung_angle`).
4. **Bringing it down.** **`golden_descent`**: `u = tan²(θ₅/2)`, `−log u = m₅`, `tanh(m₅/2) = 1/√5`, the Wick angle
   of `e^{m₅}` is the complement of `θ₅`, a rung down `E₈` is a step down the tree, and every rung moves a node's
   rapidity by `m₅`. **`tree_transfer_gap`**: the tree's transfer operator, self-adjoint with `‖T‖ ≤ e^{−m₅}`, has the
   gap `m₅` at every depth (`GoldenTree.exists_golden_transfer`).

## What it does not

* The gap here is the golden tree's and the `E₈` ladder's: a model with the gap `m₅ = 2 log φ` at every step, proved.
  It is not their lattice: that their transfer at `bar` reads an `E₈` node (`HoloCoupling.HoloNodeAt`) and that their
  renormalisation step carries it down (`TrajectoryCompressionAt`) are the open inputs of the doors that use the
  ladder, and nothing here proves them.
* `IcosianEveryLevel.iwasawa_zero` (`5 ∤ h` at every layer of the tower) is not proved: it needs the Hilbert class
  field (class field theory), which Mathlib does not have at this pin. `tower_angle` uses only the rungs.
* On no route.

Standard axioms (checked 2026-11-24).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.GoldenDescent

open Real
open scoped goldenRatio
open YangMills.E8Block YangMills.DiagonalBisector YangMills.BisectorWick

/-! ## 1. The golden tree's weight is the bisector's half-angle at `N = 5` -/

theorem goldenWeight_eq_xN : GoldenTree.goldenWeight = xN 5 := by
  rw [(xN_five).1, GoldenTree.goldenWeight, inv_pow]

theorem mN_five : mN 5 = 2 * Real.log φ := by
  unfold mN; rw [(case_five).1, Real.log_pow]; push_cast; ring

theorem exp_neg_mN_five : Real.exp (-mN 5) = GoldenTree.goldenWeight := by
  rw [Real.exp_neg, exp_mN (by norm_num), (case_five).1, GoldenTree.goldenWeight]

/-! ## 2. The rapidity of a node: one rung is the same hyperbolic angle `m₅ = 2 log φ` -/

/-- **The rapidity of a node**: `ρ(v) = −½ log τ(v)`, `τ = perp/par` its holographic coupling. -/
def rap (v : Ico) : ℝ := -Real.log (HoloCoupling.holoE v) / 2

lemma holoE_pos {v : Ico} (hp : 0 < Ico.par v) (hq : 0 < Ico.perp v) : 0 < HoloCoupling.holoE v := by
  rw [HoloCoupling.holoE_eq hp hq]; positivity

/-- **One rung up moves the rapidity by `m₅`.** -/
theorem rap_up {v : Ico} (hp : 0 < Ico.par v) (hq : 0 < Ico.perp v) : rap (Ico.up v) = rap v + mN 5 := by
  have h0 := holoE_pos hp hq
  unfold rap
  rw [HoloCoupling.holoE_up hp hq, Real.log_mul (by positivity) h0.ne', Real.log_pow, Real.log_inv, mN_five]
  push_cast; ring

/-- **The same angle at every rung**: `k` rungs move the rapidity by `k m₅`. -/
theorem rap_iterate {v : Ico} (hp : 0 < Ico.par v) (hq : 0 < Ico.perp v) (k : ℕ) :
    rap (Ico.up^[k] v) = rap v + k * mN 5 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', rap_up (CubeSkeleton.par_iter_pos v hp k)
      (CubeSkeleton.perp_iter_pos v hq k), ih]
    push_cast; ring

/-- **The rung keeps the norm**: `par · perp`, the field norm of the node, is the same on every rung; the rung is a
boost of the `(par, perp)` plane with rapidity `m₅`. -/
theorem norm_up (v : Ico) : Ico.par (Ico.up v) * Ico.perp (Ico.up v) = Ico.par v * Ico.perp v := by
  rw [← Ico.N_eq_par_mul_perp, ← Ico.N_eq_par_mul_perp, Ico.N_up]

/-- **The Galois conjugation reflects the rapidity**: `ρ(gal v) = −ρ(v)`. -/
theorem rap_gal {v : Ico} (hp : 0 < Ico.par v) (hq : 0 < Ico.perp v) : rap (ZNDuality.gal v) = -rap v := by
  unfold rap
  rw [ZNDuality.holoE_gal hp hq, Real.log_inv]; ring

/-- **A rung down is a step down the golden tree**: `par` is multiplied by the tree's weight
`u = φ⁻² = x₅ = tan²(θ₅/2)`, `perp` by `u⁻¹` (`H4Fold.par_down`, `perp_down`). -/
theorem down_is_tree_step (x : Ico) :
    Ico.par (Ico.down x) = xN 5 * Ico.par x ∧ Ico.perp (Ico.down x) = (xN 5)⁻¹ * Ico.perp x := by
  rw [← goldenWeight_eq_xN]
  exact ⟨H4Fold.par_down x, H4Fold.perp_down x⟩

/-! ## 3. The Iwasawa tower: the same angle, multiplied by the residue degree -/

/-- **Up the tower the angle is the same, multiplied by the degree**: for `λ² ≤ 8` there is one angle `θ` with
`towerRung λ n = 2 · 2^{5ⁿ} cos(2·5ⁿ θ)` at every layer `n`. -/
theorem tower_angle (lam : ℝ) (h : lam ^ 2 ≤ 8) :
    ∃ θ : ℝ, ∀ n : ℕ, IcosianTower.towerRung lam n = 2 * 2 ^ (5 ^ n) * Real.cos ((2 * 5 ^ n : ℕ) * θ) := by
  obtain ⟨θ, -, hθ⟩ := IcosianTower.rung_angle lam 2 (by norm_num) (by linarith)
  refine ⟨θ, fun n => ?_⟩
  unfold IcosianTower.towerRung
  rw [(hθ (2 * 5 ^ n)).1, pow_mul, Real.sq_sqrt (by norm_num)]

/-! ## 4. Bringing it down -/

/-- **Bringing it down, through the golden tree**: the tree's weight is the bisector's half-angle at `N = 5`, its gap
per step is `m₅` with `tanh(m₅/2) = 1/√5 = cos θ₅`, the Wick angle of `e^{m₅}` is the complement of `θ₅`, a rung down
`E₈`'s ladder is one step of the tree, and every rung moves a node's rapidity by the same `m₅`. -/
theorem golden_descent :
    GoldenTree.goldenWeight = Real.tan (Real.arccos (1 / Real.sqrt (5 : ℕ)) / 2) ^ 2 ∧
      -Real.log GoldenTree.goldenWeight = mN 5 ∧ Real.tanh (mN 5 / 2) = 1 / Real.sqrt (5 : ℕ) ∧
      WickAngle.wickAngle (Real.exp (mN 5)) + Real.arccos (1 / Real.sqrt (5 : ℕ)) = π / 2 ∧
      (∀ x : Ico, Ico.par (Ico.down x) = GoldenTree.goldenWeight * Ico.par x) ∧
      (∀ v : Ico, 0 < Ico.par v → 0 < Ico.perp v → ∀ k : ℕ, rap (Ico.up^[k] v) = rap v + k * mN 5) := by
  refine ⟨?_, (case_five).2.1.symm, tanh_half_gap (by norm_num), ?_, H4Fold.par_down,
    fun v hp hq k => rap_iterate hp hq k⟩
  · rw [goldenWeight_eq_xN, tan_half_sq (by norm_num)]
  · rw [exp_mN (by norm_num)]; exact wick_complement (by norm_num)

/-- **The tree's transfer operator has the gap `m₅` at every depth**: a self-adjoint `T` with `‖T‖ ≤ e^{−m₅}` whose
matrix elements are the golden kernel along a ray (`GoldenTree.exists_golden_transfer`). -/
theorem tree_transfer_gap {q : ℕ} (c : Fin q) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H) (v : H)
      (T : H →L[ℝ] H), IsSelfAdjoint T ∧ ‖T‖ ≤ Real.exp (-mN 5) ∧
        ∀ m n : ℕ, inner ℝ ((T ^ m) v) ((T ^ n) v)
          = GoldenTree.kernel (1 / √5) GoldenTree.goldenWeight (GoldenTree.future [])
            (GoldenTree.future ((GoldenTree.shift c)^[m + n] [])) := by
  obtain ⟨H, i1, i2, i3, v, T, hT, hn, hm⟩ := GoldenTree.exists_golden_transfer c
  refine ⟨H, i1, i2, i3, v, T, hT, ?_, hm⟩
  rw [exp_neg_mN_five, GoldenTree.goldenWeight]; exact hn

end YangMills.GoldenDescent
