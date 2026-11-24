import YMGap.ErgoStiffness
import YMGap.FoldTerminal

/-!
# The weak coupling is the holographic coupling from node to node (2026-11-24)

Tom, 2026-11-24: "and the weak coupling is the holographic coupling from node to node please"; asked which reading,
"E₈ nodes, Kerr areas".

## What the record had

A pair of levels `x ≥ y > 0` is a Kerr hole with `2M = x + y`, `a² = xy` and horizons `x`, `y` (`KerrOrbits`); its
stiffness under a twist is `y/(x + y)` (`ErgoStiffness.pairStiff`), the ergoregion's share. On `E₈` the pair of an icosian
`v` is `(par v, perp v)` (`ErgoStiffness.stiffE`), and one rung is `E8Block.Ico.up`, multiplication by `φ`:
`par ↦ φ² par`, `perp ↦ ψ² perp = φ⁻² perp` (`Ico.par_up`, `Ico.perp_up`).

## What is here

1. **The coupling is the ratio of the horizon areas.** `kerrArea x y r = 4π(r² + xy)`, the area of the horizon at radius
   `r`; `areaOut = 4πx(x + y)`, `areaIn = 4πy(x + y)`. `holo x y = areaIn/areaOut`. **`holo_eq`**: it is `y/x`, the
   propagator. **`pairStiff_eq_share`**: the stiffness is the inner horizon's share of the horizon area.
   **`holo_odds`**: the stiffness's odds are the area ratio.
2. **A node's excited weight is its coupling to the power of the period.** `nodeSpec`: the two levels as a spectrum.
   **`excited_node`**: `ex(N) = holo^N`; **`p_node_le`**: the doubling defect is at most `2 holo^N`.
3. **From node to node on `E₈`.** `holoE v = holo (par v) (perp v)`. **`holoE_up`**: one rung multiplies the coupling
   by `φ⁻⁴`; **`holoE_up_iterate`**: `k` rungs by `φ^{−4k}`. The weak coupling weakens by a fixed holographic factor per
   node: the horizon areas move apart by `φ⁴`.
4. **The golden closure from node to node.** **`node_closure`**: along the ladder with periods `N_{k+1} ≥ φ N_k` (the
   golden inflation), the own-period excited weight `x_k = holoE(upᵏ v)^{N_k}` has `x_{k+1} ≤ x_k^φ`.
   **`node_tendsto`**: with `holoE v < 1` it tends to `0`.
5. **On their lattice.** **`HoloNodeAt g β`** (open): finite spectra, one per side, matching their partition functions at
   the two periods of the defect, whose excited weight at the torus's own period is at most an `E₈` node's coupling to
   that power, `ex_n(n) ≤ holoE(v)ⁿ`. **`defect_tendsto_of_holoNode`**: `P(β, n) → 0`. Doors: S5
   (`periodDefectConnected_of_trajectoryHoloNode`), the connected terminal with `FoldBlock`, and the terminal with
   `DoorWiring.ComponentsTerminal` (`jointExistenceWithGap_of_holoNode_foldCorr`).

## What it does not

`HoloNodeAt` at `bar` is a uniform gap there, quantised to `E₈`'s values (`perp/par` of an icosian, moving by `φ⁻⁴` a
rung); it is not weaker than the gap at `bar`. Nothing here makes their transfer pair a node of `E₈` (as for
`ErgoStiffness.A1gStiffRungsAt`); the areas are of the Kerr hole that reads the pair, not of a metric.

Standard axioms (checked 2026-11-24).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.HoloCoupling

open Filter Finset
open scoped Topology goldenRatio
open YM YM.Lattice YangMills.TorusLattice YangMills.CompressionDoor YangMills.ConnectedStart YangMills.VitaliDoor
open YangMills.TrajectoryDoor YangMills.TraceConcentration YangMills.E8Block YangMills.CubeSkeleton

/-! ## 1. The coupling is the ratio of the horizon areas -/

/-- The area of the horizon at radius `r` of the Kerr hole of the pair `(x, y)`: `4π(r² + a²)`, `a² = xy`. -/
def kerrArea (x y r : ℝ) : ℝ := 4 * Real.pi * (r ^ 2 + x * y)

/-- The outer horizon's area. -/
def areaOut (x y : ℝ) : ℝ := kerrArea x y x

/-- The inner horizon's area. -/
def areaIn (x y : ℝ) : ℝ := kerrArea x y y

lemma areaOut_eq (x y : ℝ) : areaOut x y = 4 * Real.pi * x * (x + y) := by unfold areaOut kerrArea; ring
lemma areaIn_eq (x y : ℝ) : areaIn x y = 4 * Real.pi * y * (x + y) := by unfold areaIn kerrArea; ring

/-- **The holographic coupling of a pair**: the inner horizon's area over the outer's. -/
def holo (x y : ℝ) : ℝ := areaIn x y / areaOut x y

/-- **The holographic coupling is the propagator `y/x`.** -/
theorem holo_eq {x y : ℝ} (hx : 0 < x) (hxy : 0 < x + y) : holo x y = y / x := by
  unfold holo
  rw [areaIn_eq, areaOut_eq]
  have := Real.pi_pos
  field_simp

/-- **The stiffness is the inner horizon's share of the horizon area.** -/
theorem pairStiff_eq_share {x y : ℝ} (hxy : 0 < x + y) :
    ErgoStiffness.pairStiff x y = areaIn x y / (areaOut x y + areaIn x y) := by
  unfold ErgoStiffness.pairStiff
  rw [areaIn_eq, areaOut_eq]
  have := Real.pi_pos
  field_simp

/-- **The stiffness's odds are the area ratio.** -/
theorem holo_odds {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ErgoStiffness.pairStiff x y / (1 - ErgoStiffness.pairStiff x y) = holo x y := by
  rw [ErgoStiffness.pairStiff_odds hx hy, holo_eq hx (by linarith)]

/-! ## 2. A node's excited weight is its coupling to the power of the period -/

/-- The two levels of a node as a spectrum. -/
def nodeSpec {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hyx : y ≤ x) : Spectrum (Fin 2) where
  lam := ![x, y]
  nonneg := by intro i; fin_cases i <;> simp [hx.le, hy]
  top := 0
  top_pos := by simpa using hx
  le_top := by intro i; fin_cases i <;> simp [hyx]

/-- **The excited weight of a node is its holographic coupling to the power of the period.** -/
theorem excited_node {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hyx : y ≤ x) (N : ℕ) :
    LevelCount.excited (nodeSpec hx hy hyx) N = holo x y ^ N := by
  unfold LevelCount.excited
  rw [holo_eq hx (by linarith)]
  have h : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  simp [nodeSpec, h]

/-- **The defect of a node is at most twice its coupling to the power of the period.** -/
theorem p_node_le {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hyx : y ≤ x) (N : ℕ) :
    (nodeSpec hx hy hyx).p N ≤ 2 * holo x y ^ N := by
  rw [← excited_node hx hy hyx N]
  exact LevelCount.p_le_two_excited _ N

/-! ## 3. From node to node on `E₈` -/

/-- The holographic coupling of the node `v`. -/
def holoE (v : Ico) : ℝ := holo (Ico.par v) (Ico.perp v)

lemma holoE_eq {v : Ico} (hp : 0 < Ico.par v) (hq : 0 < Ico.perp v) : holoE v = Ico.perp v / Ico.par v :=
  holo_eq hp (by linarith)

lemma psi_sq : ψ ^ 2 = φ⁻¹ ^ 2 := by
  rw [Real.inv_goldenRatio]; ring

/-- **One rung multiplies the holographic coupling by `φ⁻⁴`.** -/
theorem holoE_up {v : Ico} (hp : 0 < Ico.par v) (hq : 0 < Ico.perp v) : holoE (Ico.up v) = φ⁻¹ ^ 4 * holoE v := by
  have hp' : 0 < Ico.par (Ico.up v) := by rw [Ico.par_up]; positivity
  have hq' : 0 < Ico.perp (Ico.up v) := by rw [Ico.perp_up]; exact mul_pos psi_sq_pos hq
  rw [holoE_eq hp' hq', holoE_eq hp hq, Ico.par_up, Ico.perp_up, psi_sq]
  have hφ : (φ : ℝ) ≠ 0 := Real.goldenRatio_ne_zero
  field_simp

/-- **`k` rungs multiply it by `φ^{−4k}`.** -/
theorem holoE_up_iterate {v : Ico} (hp : 0 < Ico.par v) (hq : 0 < Ico.perp v) (k : ℕ) :
    holoE (Ico.up^[k] v) = φ⁻¹ ^ (4 * k) * holoE v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', holoE_up (par_iter_pos v hp k) (perp_iter_pos v hq k), ih]
    ring

/-! ## 4. The golden closure from node to node -/

lemma holoE_nonneg {v : Ico} (hp : 0 < Ico.par v) (hq : 0 < Ico.perp v) : 0 ≤ holoE v := by
  rw [holoE_eq hp hq]; positivity

lemma phi_inv_pow_le_one (n : ℕ) : φ⁻¹ ^ n ≤ 1 :=
  pow_le_one₀ (inv_nonneg.mpr Real.goldenRatio_pos.le) (inv_le_one_of_one_le₀ Real.one_lt_goldenRatio.le)

/-- **The golden closure along the `E₈` ladder**: with periods `N_{k+1} ≥ φ N_k`, the own-period excited weight
`x_k = holoE(upᵏ v)^{N_k}` has `x_{k+1} ≤ x_k^φ`. -/
theorem node_closure {v : Ico} (hp : 0 < Ico.par v) (hq : 0 < Ico.perp v) (hle : holoE v ≤ 1)
    {N : ℕ → ℕ} (hN : ∀ k, φ * N k ≤ N (k + 1)) (k : ℕ) :
    holoE (Ico.up^[k + 1] v) ^ N (k + 1) ≤ (holoE (Ico.up^[k] v) ^ N k) ^ (φ : ℝ) := by
  set h := holoE (Ico.up^[k] v) with hh
  have h0 : 0 ≤ h := holoE_nonneg (par_iter_pos v hp k) (perp_iter_pos v hq k)
  have h1 : h ≤ 1 := by
    rw [hh, holoE_up_iterate hp hq]
    exact le_trans (mul_le_of_le_one_left (holoE_nonneg hp hq) (phi_inv_pow_le_one _)) hle
  have hnext : holoE (Ico.up^[k + 1] v) ≤ h := by
    rw [Function.iterate_succ_apply', holoE_up (par_iter_pos v hp k) (perp_iter_pos v hq k)]
    exact mul_le_of_le_one_left h0 (phi_inv_pow_le_one 4)
  have hn0 : 0 ≤ holoE (Ico.up^[k + 1] v) :=
    holoE_nonneg (par_iter_pos v hp (k + 1)) (perp_iter_pos v hq (k + 1))
  rcases h0.eq_or_lt with hz | hz
  · have hn : holoE (Ico.up^[k + 1] v) = 0 := le_antisymm (hz ▸ hnext) hn0
    rw [hn]
    by_cases hN1 : N (k + 1) = 0
    · have hNk : N k = 0 := by
        have h2 := hN k
        rw [hN1] at h2
        push_cast at h2
        have : (N k : ℝ) = 0 := by
          have := Real.goldenRatio_pos
          have h3 : (0 : ℝ) ≤ N k := Nat.cast_nonneg _
          nlinarith
        exact_mod_cast this
      rw [hN1, hNk]; simp
    · rw [zero_pow hN1]; exact Real.rpow_nonneg (pow_nonneg h0 _) _
  · calc holoE (Ico.up^[k + 1] v) ^ N (k + 1) ≤ h ^ N (k + 1) := pow_le_pow_left₀ hn0 hnext _
      _ = h ^ ((N (k + 1) : ℕ) : ℝ) := (Real.rpow_natCast h _).symm
      _ ≤ h ^ ((N k : ℝ) * φ) := Real.rpow_le_rpow_of_exponent_ge hz h1 (by linarith [hN k])
      _ = (h ^ N k) ^ (φ : ℝ) := by rw [Real.rpow_mul h0, Real.rpow_natCast]

/-- **Down the ladder the own-period excited weight tends to `0`** when the first node's coupling is below `1` and the
periods grow by `φ`. -/
theorem node_tendsto {v : Ico} (hp : 0 < Ico.par v) (hq : 0 < Ico.perp v) (hlt : holoE v < 1)
    {N : ℕ → ℕ} (hN : ∀ k, φ * N k ≤ N (k + 1)) (hN0 : 1 ≤ N 0) :
    Tendsto (fun k => holoE (Ico.up^[k] v) ^ N k) atTop (𝓝 0) := by
  have h0 : 0 ≤ holoE v := holoE_nonneg hp hq
  have hle : ∀ k, holoE (Ico.up^[k] v) ^ N k ≤ holoE v ^ N k := fun k => by
    apply pow_le_pow_left₀ (holoE_nonneg (par_iter_pos v hp k) (perp_iter_pos v hq k))
    rw [holoE_up_iterate hp hq]
    exact mul_le_of_le_one_left h0 (phi_inv_pow_le_one _)
  have hone : ∀ k : ℕ, 1 ≤ N k := by
    intro k
    induction k with
    | zero => exact hN0
    | succ k ih =>
      have h2 := hN k
      have h3 : (1 : ℝ) ≤ N k := by exact_mod_cast ih
      have : (1 : ℝ) ≤ N (k + 1) := by nlinarith [Real.one_lt_goldenRatio]
      exact_mod_cast this
  have hmono : StrictMono N := strictMono_nat_of_lt_succ fun k => by
    have h2 := hN k
    have h3 : (1 : ℝ) ≤ N k := by exact_mod_cast hone k
    have : (N k : ℝ) < N (k + 1) := by nlinarith [Real.one_lt_goldenRatio]
    exact_mod_cast this
  have hNtop : Tendsto (fun k => N k) atTop atTop := hmono.tendsto_atTop
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 hlt).comp hNtop
  exact squeeze_zero (fun k => pow_nonneg (holoE_nonneg (par_iter_pos v hp k) (perp_iter_pos v hq k)) _) hle hpow

/-! ## 5. On their lattice -/

variable {g : GaugeGroup}

/-- **Their pair reads an `E₈` node at one coupling** (open): finite spectra, one per side, matching their partition
functions at the two periods of the defect, whose excited weight at the torus's own period is at most the holographic
coupling of one node `v` of `E₈` to that power. -/
def HoloNodeAt (g : GaugeGroup) (β : ℝ) : Prop :=
  ∃ (k : Side → ℕ) (S : ∀ n : Side, Spectrum (Fin (k n))),
    (∀ n : Side, (S n).Z n = boxZ g.core (cubeT n) β ∧ (S n).Z (2 * (n : ℕ)) = boxZ g.core (longT n) β) ∧
    ∃ v : Ico, 0 < Ico.perp v ∧ Ico.perp v < Ico.par v ∧ ∃ n₀ : ℕ,
      ∀ n : Side, n₀ ≤ (n : ℕ) → LevelCount.excited (S n) n ≤ holoE v ^ (n : ℕ)

/-- **A node's coupling at one coupling gives S5 there.** -/
theorem defect_tendsto_of_holoNode {β : ℝ} (hβ : 0 ≤ β) (h : HoloNodeAt g β) :
    Tendsto (fun n : Side => P g β n) atTop (𝓝 0) := by
  obtain ⟨k, S, hZ, v, hq, hqp, n₀, hex⟩ := h
  have hp : 0 < Ico.par v := lt_trans hq hqp
  have h0 : 0 ≤ holoE v := holoE_nonneg hp hq
  have h1 : holoE v < 1 := by rw [holoE_eq hp hq, div_lt_one hp]; exact hqp
  have hP : ∀ n : Side, (S n).p n = P g β n := by
    intro n
    rw [P_eq, Spectrum.p, (hZ n).1, (hZ n).2]
  have hpow : Tendsto (fun n : Side => 2 * holoE v ^ (n : ℕ)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).comp GoldenClosure.tendsto_pnat_coe).const_mul 2
    rw [mul_zero] at this
    exact this
  have hle : ∀ᶠ n : Side in atTop, P g β n ≤ 2 * holoE v ^ (n : ℕ) := by
    refine eventually_atTop.mpr ⟨⟨n₀ + 1, Nat.succ_pos _⟩, fun n hn => ?_⟩
    have hn' : n₀ ≤ (n : ℕ) := by have : n₀ + 1 ≤ (n : ℕ) := hn; omega
    rw [← hP]
    exact (LevelCount.p_le_two_excited (S n) n).trans (by linarith [hex n hn'])
  exact squeeze_zero' (Eventually.of_forall fun n => P_nonneg hβ n) hle hpow

/-- **The trajectory and an `E₈` node at every family's reference coupling, at every simple connected group** (open). -/
def FamilyTrajectoryHoloNode : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g →
    ∃ Cv a : ℝ, 0 ≤ Cv ∧ 0 < a ∧ TrajectoryCompressionAt g Cv a ∧
      ∀ C : YM.Family g.core, C.Makes → HoloNodeAt g C.path.levels.clock.bar

/-- **S5 for connected groups from the node's coupling.** -/
theorem periodDefectConnected_of_trajectoryHoloNode (h : FamilyTrajectoryHoloNode) :
    DoorWiring.FamilyPeriodDefectConnected := by
  intro g hg hc
  obtain ⟨Cv, a, hCv, ha, hT, hG⟩ := h g hg hc
  exact TimeCompression.periodDefectAt_of_barLimit hCv ha hT fun C hm =>
    defect_tendsto_of_holoNode C.path.levels.clock.bar_pos.le (hG C hm)

/-- **The connected terminal from the node's coupling and the lossy fold.** -/
theorem jointExistenceWithGapConnected_of_holoNode_foldCorr (h : FamilyTrajectoryHoloNode)
    (hF : FoldBlock.FamilyFoldCorrStar) : JointExistenceWithGapConnected :=
  DoorWiring.jointExistenceWithGapConnected_of_defect_gap (periodDefectConnected_of_trajectoryHoloNode h)
    fun g hg hc => FoldBlock.sliceGapAt_of_foldCorr (hF g hg hc).1 (FoldBlock.ratioBaseAt_iff_starBase.mpr (hF g hg hc).2)

/-- **The terminal from the node's coupling, the lossy fold and the groups with several components.** -/
theorem jointExistenceWithGap_of_holoNode_foldCorr (h : FamilyTrajectoryHoloNode)
    (hF : FoldBlock.FamilyFoldCorrStar) (hC : DoorWiring.ComponentsTerminal) : JointExistenceWithGap :=
  DoorWiring.jointExistenceWithGap_of_connected (jointExistenceWithGapConnected_of_holoNode_foldCorr h hF) hC

end YangMills.HoloCoupling
