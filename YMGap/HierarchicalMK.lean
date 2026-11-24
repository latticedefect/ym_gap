import YMGap.TorusTwoD

/-!
# The hierarchical model: the time defect of `SO(3) ⊕ 1₄` under an exact Migdal–Kadanoff flow, stage one (2026-11-23)

Tom, 2026-11-23: "Yes, aim there" (the one input left at `SO(3) × ℤ/2`, `SO3Defect.SOTimeMixing`); "Yes, start it".

## Where it stood

* `SO3Defect.SOTimeMixing X K` (open): at every coupling, on every torus of side `n ≥ X(2β)`, the time defect of
  `SO(3) ⊕ 1₄` is at most `K e^{−n/X(2β)}`. With `MixingLengthAt gauge₂ X` and the `ℤ/2` cycle sums (proved,
  `CycleDoor.cycleInput₂`) it gives the terminal at `SO(3) × ℤ/2`.
* `TorusTwoD`: in two dimensions the torus is closed. `Z(A) = Σ a_j^A`, the time defect falls like `q^{L²}`
  (`Weights.P_le`), and the decimation that glues four plaquettes into one is exact (`compress`, `P_compress`).
* `CompressionDoor`: the four-dimensional statement `CompressionAt` is open. `BondMoving`: a two-sided bond-moving
  sandwich cannot give it.
* `scratch_so3`: under the Migdal–Kadanoff step (bond moving `w ↦ w⁴`, then decimation `a_j ↦ a_j⁴`) their
  `SO(3) ⊕ 1₄` weight `e^{−(4β/7) sin²θ}` (`SO3Lift.price_ad`) reaches the flip's base from every coupling in
  `4.56 β + O(1)` steps.

## The model

On the hierarchical (diamond) lattice both halves of the Migdal–Kadanoff step are exact, by construction. A level is a
two-dimensional torus whose weight is the running one: after `k` steps the weight is `F.iter W k`, and a coarse torus of
side `L` is a fine torus of side `2ᵏ L`. On their `ℤ⁴` the same flow is the Migdal–Kadanoff approximation. Here bond
moving is a map `Flow.bm` on `TorusTwoD.Weights` (for SU(2) and `SO(3) ⊕ 1₄`, the pointwise fourth power of the class
function, renormalised). The decimation is `TorusTwoD`'s exact `compress`.

## What is here

* `Flow`, `Flow.step` (bond moving, then the exact decimation), `Flow.iter`, `Flow.hierP` (the time defect at level
  `k`, coarse side `L`).
* **`hierP_succ`: exact compression.** The next level at side `L` has the defect of the bond-moved weight at side `2L`:
  `CompressionAt` with equality, the blocked coupling being bond moving.
* `step_q`: decimation raises the excited weight of the bond-moved weight to the fourth power. **`hierP_id`**: with no
  bond moving the hierarchical defect is the 2D torus's at the fine side, `TorusTwoD.P_compressN`.
* **`hierP_le_of_base`**: once the flow's excited weight is below `q_b`, the defect at the coarse side `L` is at most
  `2 q_b^{L² − 1} s₁`.
* `DescentCount F w q_b c d` (stage two's input, open): from the weight `w β` at coupling `β`, `⌈cβ + d⌉` steps bring
  the excited weight below `q_b`. `SBounded F w S c d` (open): at the descent step the excited sum `s₁` is at most `S`.
* **`hier_mixing`: the hierarchical `SOTimeMixing`.** With both, at every coupling, on the coarse torus of side `L` at
  level `k₀(β) = ⌈cβ + d⌉`, the defect is at most `2 S q_b^{L² − 1}`, uniformly in `β`. The fine side is `n = 2^{k₀} L`, so
  the scale is `X(β) = 2^{⌈cβ + d⌉}`. **`hier_mixing_exp`**: the same in the form `(2S/q_b) e^{−Δ n/X}`,
  `Δ = −log q_b`, `SOTimeMixing`'s shape.

## What it says

* **In two dimensions the base is automatic.** Every weight with `q < 1` decays (`P_le`). What the descent buys is
  uniformity. At weak coupling `q` is near `1` and `q^{L²}` is slow; after `k₀(β)` steps the excited weight is below a
  fixed `q_b` and the rate in `n/X(β)` no longer depends on `β`. That uniformity is what `SOTimeMixing` asks.
* **The scale is the count.** `X(β) = 2^{k₀(β)}`, and the laboratory's `k₀ = 4.56 β + O(1)` gives `e^{3.16β}`, within 3% of
  asymptotic freedom.

## What it does not give

* `DescentCount` and `SBounded` for the explicit bond moving `w ↦ w⁴`. That is stage two: the marginal flow at weak
  coupling, where the excited weight falls only through subleading terms. It is not proved here.
* Their lattice. The step from this model to `ℤ⁴` is `CompressionAt`, open.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.HierarchicalMK

open TorusTwoD

/-- **A Migdal–Kadanoff flow**: a bond-moving map on the weights. -/
structure Flow where
  bm : Weights → Weights

namespace Flow

/-- One step: bond moving, then the exact decimation. -/
def step (F : Flow) (W : Weights) : Weights := (F.bm W).compress

/-- `k` steps. -/
def iter (F : Flow) (W : Weights) : ℕ → Weights
  | 0 => W
  | k + 1 => F.step (iter F W k)

/-- **The hierarchical time defect** at level `k`, coarse side `L` (fine side `2ᵏ L`). -/
def hierP (F : Flow) (W : Weights) (k L : ℕ) : ℝ := (F.iter W k).P L

variable (F : Flow)

theorem iter_succ (W : Weights) (k : ℕ) : F.iter W (k + 1) = F.step (F.iter W k) := rfl

/-- **Exact compression**: the next level at side `L` has the defect of the bond-moved weight at side `2L`. -/
theorem hierP_succ (W : Weights) (k L : ℕ) : F.hierP W (k + 1) L = (F.bm (F.iter W k)).P (2 * L) := by
  unfold hierP
  rw [iter_succ]
  exact (F.bm (F.iter W k)).P_compress L

/-- Decimation raises the bond-moved weight's excited bound to the fourth power. -/
theorem step_q (W : Weights) : (F.step W).q = (F.bm W).q ^ 4 := rfl

/-- The flow with no bond moving. -/
def plain : Flow := ⟨id⟩

theorem plain_iter (W : Weights) (k : ℕ) : plain.iter W k = W.compressN k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iter_succ, ih]
    rfl

/-- **With no bond moving the hierarchical defect is the 2D torus's at the fine side.** -/
theorem hierP_id (W : Weights) (k L : ℕ) : plain.hierP W k L = W.P (2 ^ k * L) := by
  unfold hierP
  rw [plain_iter, Weights.P_compressN]

/-- **At the base**: once the excited weight is below `q_b`, the defect falls in the coarse area. -/
theorem hierP_le_of_base (W : Weights) (k : ℕ) {qb : ℝ} (hq : (F.iter W k).q ≤ qb) {L : ℕ} (hL : 1 ≤ L) :
    F.hierP W k L ≤ 2 * (qb ^ (L * L - 1) * (F.iter W k).s 1) := by
  unfold hierP
  have h := (F.iter W k).P_le hL
  have hp : (F.iter W k).q ^ (L * L - 1) ≤ qb ^ (L * L - 1) :=
    pow_le_pow_left₀ (F.iter W k).q_nonneg hq _
  have hs := (F.iter W k).s_nonneg 1
  calc (F.iter W k).P L ≤ 2 * ((F.iter W k).q ^ (L * L - 1) * (F.iter W k).s 1) := h
    _ ≤ 2 * (qb ^ (L * L - 1) * (F.iter W k).s 1) := by gcongr

/-- The number of steps at coupling `β`: `⌈cβ + d⌉`. -/
def steps (c d β : ℝ) : ℕ := ⌈c * β + d⌉₊

/-- **The descent count** (stage two's input, open): from the weight at coupling `β`, `⌈cβ + d⌉` steps bring the
excited weight below `q_b`. -/
def DescentCount (w : ℝ → Weights) (qb c d : ℝ) : Prop :=
  ∀ β, 0 ≤ β → (F.iter (w β) (steps c d β)).q ≤ qb

/-- **The excited sums are bounded at the descent step** (open): at level `⌈cβ + d⌉` the sum `s₁` is at most `S`. -/
def SBounded (w : ℝ → Weights) (S c d : ℝ) : Prop :=
  ∀ β, 0 ≤ β → (F.iter (w β) (steps c d β)).s 1 ≤ S

/-- **The hierarchical `SOTimeMixing`**: at every coupling, on the coarse torus of side `L` at level `⌈cβ + d⌉`, the
defect is at most `2 S q_b^{L² − 1}`, uniformly in `β`. -/
theorem hier_mixing {w : ℝ → Weights} {qb c d S : ℝ} (hD : F.DescentCount w qb c d) (hS : F.SBounded w S c d)
    (hqb : 0 ≤ qb) {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : 1 ≤ L) :
    F.hierP (w β) (steps c d β) L ≤ 2 * (qb ^ (L * L - 1) * S) := by
  have h := F.hierP_le_of_base (w β) (steps c d β) (hD β hβ) hL
  have hp : 0 ≤ qb ^ (L * L - 1) := pow_nonneg hqb _
  calc F.hierP (w β) (steps c d β) L ≤ 2 * (qb ^ (L * L - 1) * (F.iter (w β) (steps c d β)).s 1) := h
    _ ≤ 2 * (qb ^ (L * L - 1) * S) := by gcongr; exact hS β hβ

/-- **The same in `SOTimeMixing`'s shape**: `(2S/q_b) e^{−Δ L}`, `Δ = −log q_b`, with `L = n/X(β)` the side in units of
the scale `X(β) = 2^{⌈cβ + d⌉}`. -/
theorem hier_mixing_exp {w : ℝ → Weights} {qb c d S : ℝ} (hD : F.DescentCount w qb c d) (hS : F.SBounded w S c d)
    (hqb0 : 0 < qb) (hqb1 : qb ≤ 1) (hS0 : 0 ≤ S) {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : 1 ≤ L) :
    F.hierP (w β) (steps c d β) L ≤ 2 * S / qb * Real.exp (-(-Real.log qb * L)) := by
  have h := F.hier_mixing hD hS hqb0.le hβ hL
  have hle : L - 1 ≤ L * L - 1 := by
    have : L ≤ L * L := Nat.le_mul_self L
    omega
  have hp : qb ^ (L * L - 1) ≤ qb ^ (L - 1) := pow_le_pow_of_le_one hqb0.le hqb1 hle
  have hexp : Real.exp (-(-Real.log qb * L)) = qb ^ L := by
    rw [neg_mul, neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hqb0]
  have hsplit : qb ^ L = qb ^ (L - 1) * qb := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hexp, hsplit]
  calc F.hierP (w β) (steps c d β) L ≤ 2 * (qb ^ (L * L - 1) * S) := h
    _ ≤ 2 * (qb ^ (L - 1) * S) := by gcongr
    _ = 2 * S / qb * (qb ^ (L - 1) * qb) := by field_simp

end Flow

end YangMills.HierarchicalMK
