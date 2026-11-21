import YMGap.CubeA1g

/-!
# The A₁g rung carried along the levels of the family (2026-11-20)

## Where this comes from

The open step S6 of `CubeSkeleton` is `A1gRungAt C o` (`CubeA1g`). Tom, 2026-11-20: "deploy an opus on
a1gRung_connected", candidate (d): can the rung be carried from one lattice of the family to the next? At a single
lattice the rung holds with some rate (their kernel is strictly positive; `OpeningSize`, row A4‴ of `PLAN.md`, with
`CubeA1gFull.rung_of_defect`), so if the rate can be carried, the start is free.

## How the family is indexed, and what that means for a carry

A lattice of the family is `x = (N, p)`: cutoff `N` (spacing `a N = 1/denominator N`, `YM/Lattice/Scale.lean`) and
volume `p` (physical side `period p`); `side N p = period p · denominator N`. A cutoff step `N → N + 1` multiplies the
side by the block `block N` (odd, at least three) at fixed physical volume; a volume step `p → p + 1` changes the
physical side at a fixed cutoff. Their filter `o.fuse` is `Order.late`: for all large volumes, for all cutoffs past a
threshold that may depend on the volume. So a carry has to reach a whole quadrant `N ≥ N₀`, `p ≥ p₀`, and one carry
direction alone does not: from the lattice `(N₀, p₀)` the cutoff steps reach the column `p = p₀` only, and the volume
steps the row `N = N₀` only. Both are needed, and the start is then one lattice.

## What is here

* `RungAt C x n`: the inequality of `A1gRungAt` at one lattice `x` with rate `n` (some period `N > 0`);
  `a1gRungAt_iff`: `A1gRungAt C o ↔ ∃ n > 0, ∀ᶠ x in o.fuse, RungAt C x n` (definitional).
* **`rungAt_mono`**: a rung at rate `n` is a rung at every rate `0 ≤ n' ≤ n`.
* `CutoffCarry C η m`, `VolumeCarry C δ m`: a rung at rate `0 < n ≤ m` at `(N, p)` gives a rung at rate `(1 − η N) n`
  at `(N + 1, p)`, respectively `(1 − δ p) n` at `(N, p + 1)`.
* **`rungAt_carry`**: from one lattice `(N₀, p₀)` with rate `n₀ ≤ m`, and losses `0 ≤ η, δ < 1` whose partial products
  from `N₀`, `p₀` stay above `c, c' > 0`, the rung holds with the one rate `c c' n₀` on the whole quadrant.
* **`a1gRungAt_of_carry`**: the same gives `A1gRungAt C o` (every order).

## What it is

A proved sufficient condition: the pointwise rung at one lattice (proved, `OpeningSize`) plus the two carries, with
the cap `m = n₀`. It is **not weaker than `A1gRungAt` as logic**: a carry is asked at every rate up to the cap at every
lattice, and `A1gRungAt` (one uniform rate, which may sit far below each lattice's best rate) does not give it. What it
moves: the start becomes free, and the open content becomes the relative loss of the rate per step, a comparison of
the A₁g partition functions of two consecutive lattices. No such comparison is in their library or ours:
`History.partition_eq` (used in `BlockPeriod.periodZ_own_eq_level`, `FamilyDoubling.nativeDefect_eq_level0`) is for
the untwisted cubic torus at its own period, while the rung needs the tori glued through a cube move (`twistZ`) and
the period `2N`. The start being free is a weak gain: the pointwise rate is `−log(1 − e^{−2β·#links})` per step, so the
carries have to preserve a rate that is exponentially small in the volume of the start lattice, up to the factor
`c c'`; they are a uniformity statement of the same strength as the rung itself.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.CubeSkeleton

open Filter YangMills.CubeTransfer
open YM YM.Lattice YM.Slice
open YangMills.GoldenCubeGap YangMills.H4Fold YangMills.BraidTime
open scoped goldenRatio

/-- **The A₁g rung at one lattice `x` with rate `n`**: some period `N > 0` with
`(ZA(N)² − ZA(2N)) ZA(N)² < 2 φ^{−n a N} ZA(2N)²`. -/
def RungAt {g : GaugeGroup} (C : YM.Family g.core) (x : ℕ × ℕ) (n : ℝ) : Prop :=
  ∃ N : ℕ, 0 < N ∧
    ((ZA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) N).re ^ 2
        - (ZA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) (2 * N)).re)
      * (ZA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) N).re ^ 2
      < 2 * rungFactor (n * C.S.a x.1) ^ N
        * (ZA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) (2 * N)).re ^ 2

/-- `A1gRungAt` is a uniform rate of `RungAt` along the order (definitional). -/
theorem a1gRungAt_iff {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order) :
    A1gRungAt C o ↔ ∃ n : ℝ, 0 < n ∧ ∀ᶠ x in o.fuse, RungAt C x n := Iff.rfl

/-- **A rung at rate `n` is a rung at every smaller rate.** -/
theorem rungAt_mono {g : GaugeGroup} (C : YM.Family g.core) {x : ℕ × ℕ} {n n' : ℝ} (h : RungAt C x n)
    (hle : n' ≤ n) : RungAt C x n' := by
  obtain ⟨N, hN, hF⟩ := h
  refine ⟨N, hN, lt_of_lt_of_le hF ?_⟩
  have ha := C.S.a_pos x.1
  have hφ := log_φ_pos
  have hρ : rungFactor (n * C.S.a x.1) ≤ rungFactor (n' * C.S.a x.1) := by
    unfold rungFactor
    apply Real.exp_le_exp.mpr
    have : n' * C.S.a x.1 * Real.log φ ≤ n * C.S.a x.1 * Real.log φ := by
      apply mul_le_mul_of_nonneg_right _ hφ.le
      exact mul_le_mul_of_nonneg_right hle ha.le
    linarith
  have hpow := pow_le_pow_left₀ (rungFactor_pos _).le hρ N
  have hs := sq_nonneg (ZA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) (2 * N)).re
  nlinarith

/-- **The carry along the cutoffs, below a cap `m`**: a rung at rate `0 < n ≤ m` at `(N, p)` gives a rung at rate
`(1 − η N) n` at `(N + 1, p)`. -/
def CutoffCarry {g : GaugeGroup} (C : YM.Family g.core) (η : ℕ → ℝ) (m : ℝ) : Prop :=
  ∀ N p : ℕ, ∀ n : ℝ, 0 < n → n ≤ m → RungAt C (N, p) n → RungAt C (N + 1, p) ((1 - η N) * n)

/-- **The carry along the volumes, below a cap `m`**: a rung at rate `0 < n ≤ m` at `(N, p)` gives a rung at rate
`(1 − δ p) n` at `(N, p + 1)`. -/
def VolumeCarry {g : GaugeGroup} (C : YM.Family g.core) (δ : ℕ → ℝ) (m : ℝ) : Prop :=
  ∀ N p : ℕ, ∀ n : ℝ, 0 < n → n ≤ m → RungAt C (N, p) n → RungAt C (N, p + 1) ((1 - δ p) * n)

lemma prod_loss_pos (η : ℕ → ℝ) (h1 : ∀ k, η k < 1) (s K : ℕ) :
    0 < ∏ k ∈ Finset.range K, (1 - η (s + k)) :=
  Finset.prod_pos fun k _ => by linarith [h1 (s + k)]

lemma prod_loss_le_one (η : ℕ → ℝ) (h0 : ∀ k, 0 ≤ η k) (h1 : ∀ k, η k < 1) (s K : ℕ) :
    ∏ k ∈ Finset.range K, (1 - η (s + k)) ≤ 1 :=
  Finset.prod_le_one (fun k _ => by linarith [h1 (s + k)]) fun k _ => by linarith [h0 (s + k)]

/-- One direction of the chain: along the cutoffs from `N₀`, the rate after `K` steps is the partial product times
`n₀`. -/
lemma rungAt_cutoff_chain {g : GaugeGroup} (C : YM.Family g.core) {η : ℕ → ℝ} {m n₀ : ℝ} (hn₀ : 0 < n₀)
    (hm : n₀ ≤ m) (h0 : ∀ k, 0 ≤ η k) (h1 : ∀ k, η k < 1) (hc : CutoffCarry C η m) {N₀ p : ℕ}
    (hs : RungAt C (N₀, p) n₀) (K : ℕ) :
    RungAt C (N₀ + K, p) ((∏ k ∈ Finset.range K, (1 - η (N₀ + k))) * n₀) := by
  induction K with
  | zero => simpa using hs
  | succ K ih =>
    have hP := prod_loss_pos η h1 N₀ K
    have hP1 := prod_loss_le_one η h0 h1 N₀ K
    have h := hc (N₀ + K) p _ (mul_pos hP hn₀) (by nlinarith) ih
    rw [Finset.prod_range_succ, show N₀ + (K + 1) = N₀ + K + 1 by omega]
    convert h using 1
    ring

/-- The other direction: along the volumes from `p₀`, at a fixed cutoff. -/
lemma rungAt_volume_chain {g : GaugeGroup} (C : YM.Family g.core) {δ : ℕ → ℝ} {m r : ℝ} (hr : 0 < r)
    (hm : r ≤ m) (h0 : ∀ k, 0 ≤ δ k) (h1 : ∀ k, δ k < 1) (hv : VolumeCarry C δ m) {N p₀ : ℕ}
    (hs : RungAt C (N, p₀) r) (K : ℕ) :
    RungAt C (N, p₀ + K) ((∏ k ∈ Finset.range K, (1 - δ (p₀ + k))) * r) := by
  induction K with
  | zero => simpa using hs
  | succ K ih =>
    have hP := prod_loss_pos δ h1 p₀ K
    have hP1 := prod_loss_le_one δ h0 h1 p₀ K
    have h := hv N (p₀ + K) _ (mul_pos hP hr) (by nlinarith) ih
    rw [Finset.prod_range_succ, show p₀ + (K + 1) = p₀ + K + 1 by omega]
    convert h using 1
    ring

/-- **The rung on the quadrant from one lattice and the two carries**, with the one rate `c c' n₀`. -/
theorem rungAt_carry {g : GaugeGroup} (C : YM.Family g.core) {N₀ p₀ : ℕ} {n₀ : ℝ} (hn₀ : 0 < n₀)
    (hs : RungAt C (N₀, p₀) n₀) {η δ : ℕ → ℝ} (hη0 : ∀ k, 0 ≤ η k) (hη1 : ∀ k, η k < 1)
    (hδ0 : ∀ k, 0 ≤ δ k) (hδ1 : ∀ k, δ k < 1) {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (hηP : ∀ K, c ≤ ∏ k ∈ Finset.range K, (1 - η (N₀ + k)))
    (hδP : ∀ K, c' ≤ ∏ k ∈ Finset.range K, (1 - δ (p₀ + k)))
    (hcut : CutoffCarry C η n₀) (hvol : VolumeCarry C δ n₀) :
    ∀ x : ℕ × ℕ, N₀ ≤ x.1 → p₀ ≤ x.2 → RungAt C x (c' * (c * n₀)) := by
  rintro ⟨N, p⟩ hN hp
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hN
  obtain ⟨K', rfl⟩ := Nat.exists_eq_add_of_le hp
  have h1 := rungAt_cutoff_chain C hn₀ le_rfl hη0 hη1 hcut hs K
  set P := ∏ k ∈ Finset.range K, (1 - η (N₀ + k))
  have hP := prod_loss_pos η hη1 N₀ K
  have hP1 := prod_loss_le_one η hη0 hη1 N₀ K
  have h2 := rungAt_volume_chain C (mul_pos hP hn₀) (by nlinarith) hδ0 hδ1 hvol h1 K'
  set P' := ∏ k ∈ Finset.range K', (1 - δ (p₀ + k))
  refine rungAt_mono C h2 ?_
  have := hηP K
  have := hδP K'
  have hcn : c * n₀ ≤ P * n₀ := mul_le_mul_of_nonneg_right (hηP K) hn₀.le
  have : c' * (c * n₀) ≤ P' * (c * n₀) := mul_le_mul_of_nonneg_right (hδP K') (by positivity)
  have : P' * (c * n₀) ≤ P' * (P * n₀) :=
    mul_le_mul_of_nonneg_left hcn (prod_loss_pos δ hδ1 p₀ K').le
  linarith

/-- **`A1gRungAt` from one lattice and the two carries** (every order). A sufficient condition; see the header for
why it is not weaker than `A1gRungAt`. -/
theorem a1gRungAt_of_carry {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order) {N₀ p₀ : ℕ}
    {n₀ : ℝ} (hn₀ : 0 < n₀) (hs : RungAt C (N₀, p₀) n₀) {η δ : ℕ → ℝ} (hη0 : ∀ k, 0 ≤ η k) (hη1 : ∀ k, η k < 1)
    (hδ0 : ∀ k, 0 ≤ δ k) (hδ1 : ∀ k, δ k < 1) {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (hηP : ∀ K, c ≤ ∏ k ∈ Finset.range K, (1 - η (N₀ + k)))
    (hδP : ∀ K, c' ≤ ∏ k ∈ Finset.range K, (1 - δ (p₀ + k)))
    (hcut : CutoffCarry C η n₀) (hvol : VolumeCarry C δ n₀) : A1gRungAt C o := by
  refine ⟨c' * (c * n₀), by positivity, ?_⟩
  have hq := rungAt_carry C hn₀ hs hη0 hη1 hδ0 hδ1 hc hc' hηP hδP hcut hvol
  refine (YM.Extraction.Order.fused o (fun x => RungAt C x (c' * (c * n₀)))).mpr ?_
  unfold YM.Extraction.Order.late
  exact (o.per.cofinal.eventually (eventually_ge_atTop p₀)).mono fun k hk =>
    (o.mesh.cofinal.eventually (eventually_ge_atTop N₀)).mono fun j hj => hq (o.mesh j, o.per k) hj hk

end YangMills.CubeSkeleton
