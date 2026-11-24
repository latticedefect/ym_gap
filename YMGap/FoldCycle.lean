import YMGap.H4Fold
import YMGap.HalfStepClock
import YMGap.VortexPlane
import YMGap.FoldTrajectory

/-!
# The perfect cycle and the defect: the half-step opens no gap, the fold opens `ϕ` per fold (2026-11-24)

Tom, 2026-11-24: "without a defect the compresion expansion cycle is perfect e.g. there is no compression someonwher a
defect its like eneryg hitting a releativistic brick wall and the mass field appears"; "its like a cyclic hamiltonian";
"we missed the whole fucking point a few commits ago when we were modeling the e8, e sereise to prove this"; "Yes,
build it".

## What was missed

`scratch_fold` (2026-11-23, commit `a4f10d5`) found, on `E₈`'s 240 nodes: the half-step `1 + i` opens no gap (a
similarity); the golden fold `E₈ → H₄` does, `ϕ` per fold in length (`ϕ = 1/φ`); and the theta defect at each
level's own period does not fold away. It was written up as "the lattice with no field on it" and left. It is the
mechanism: the cycle with no defect is perfect and creates no mass; the defect breaks it and the mass appears. On
`E₈` the rate is `log φ` per fold, and `φ` is Zamolodchikov's `m₂/m₁` (`VortexPlane.e8Mass_one`): the Ising field
theory in a magnetic field, the exactly solved case of a perfect (conformal) cycle broken by one defect.

## What is here

1. **The perfect cycle** (`hs`, the half-step `(a, b) ↦ (a − b, a + b)` on each pair of coordinates of `ℝ⁸`,
   `HalfStepClock.halfStep_eq` on each pair: `hs_halfStep`). **`hs_similarity`**: `hsᵀ hs = 2`, so
   **`hs_iter_sq`**: `|hsᵏ v|² = 2ᵏ |v|²` for every `v`; **`hs_no_gap`**: every ratio of square lengths is kept by
   every power, so no direction is suppressed relative to another: no gap, no mass. **`hs_pow_eight`**: `hs⁸ = 16`,
   the cycle closes exactly after eight half-steps, a pure scale with no rotation left over.
2. **The defect** (`nf = fold/2`, `H4Fold.fold` normalised). `bv a`, `tv c`: the fold's eigenvectors
   (`H4Fold.fold_eigen`) on the block `(u, u)` (the `H₄` slice) and on the twin `(w, −w)`. **`decomp`**: every
   vector is `bv a + tv c`, with `a = bc v`, `c = tc v` in closed form. `nf_bv`, `nf_tv`: `±1` on the block, `±ϕ` on
   the twin. **`nf_pow`**: `nfᵏ (bv a + tv c) = bv (sᵏ a) + ϕᵏ tv (sᵏ c)`. **`fold_gap`**: for every `v`,
   `|nfᵏ v|² = |P v|² + (ϕ²)ᵏ |Q v|²` (`P v = bv (bc v)`, `Q v = tv (tc v)`, orthogonal, `bv_tv`): the slice is
   kept whole and the twin shrinks by `ϕ²` per fold. **`nf_not_similarity`**: the fold is not a similarity: this is
   the defect. **`gap_eq`**: the gap `1 − ϕ` is `ϕ²`.
3. **The mass.** **`rate_eq`**: `ϕᵏ = e^{−k log φ}`, a mass of `log φ` per fold; **`rate_zamolodchikov`**:
   `e^{log φ} = m₂/m₁` of Zamolodchikov's `E₈` masses.
4. **On their transfer spectra: the perfect cycle carries a gap exactly** (`sliceRatio_of_cycle`): if the
   level-`m` partition function at period `M` is `c^M` times the level-`(m + 1)` one at period `bM` (an exact
   blocking up to a vacuum energy `log c`), a ratio `e^{−δ}` of the level-`m` spectra gives `e^{−δ/b}` at level
   `m + 1`, for every spectral representation. **`PerfectCycleAt g`** (open): that, along their trajectory.
   **`ratioCompressionAt_of_perfectCycle`**: it gives R10ᶠ's `FoldTrajectory.RatioCompressionAt`.
5. **The door** (R10ᶠ split as the cycle and the defect). `FamilyPerfectCycle`: at every simple connected group
   `PerfectCycleAt` and `RatioBaseAt` (the gap at `bar`, the defect's). **`familyFoldTrajectory_of_perfectCycle`**,
   **`jointExistenceWithGapConnected_of_perfectCycle`** (with `TrajectoryDoor.FamilyTrajectoryLocal` for S5).

## What it says, and what it does not

R10ᶠ asks two things, and they are the two halves of the mechanism. `RatioCompressionAt` is the cycle: a perfect
cycle carries the gap exactly and creates none (section 4; on `E₈`, section 1). `RatioBaseAt` is the defect: the gap
has to be opened somewhere, and on `E₈` it is the fold that opens it (section 2).

Not here. `PerfectCycleAt` is an exact blocking; for the Wilson action blocking is not exact (`BondMoving`: the
blocked weight is not of Wilson's form), so on their lattice it is open and not expected as an equality.
`RatioCompressionAt` asks only its inequality form. Nothing here maps the fold onto their blocking: the fold acts on
the vectors of `E₈`, their compression on gauge fields. The equality `φ = m₂/m₁` is of numbers; no map between the
fold and the Ising field theory is built. The fold's kept block is four-dimensional (the `H₄` slice), a degenerate
top, so it is not a `TraceConcentration.Spectrum` with a gap below a single top.

Standard axioms (checked 2026-11-24).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.FoldCycle

open Matrix Filter
open scoped goldenRatio Topology
open YM YM.Lattice YangMills.TimeDefectRoute YangMills.ConnectedStart YangMills.PeriodRateConnected
open YangMills.SliceGaussLaw YangMills.TraceConcentration
open YangMills.H4Fold (fold fold_eigen ϕ ϕ_mul_φ ϕ_sq)

/-! ## 1. The perfect cycle: the half-step -/

/-- **The half-step `1 + i` on each pair of coordinates of `ℝ⁸`**: `(a, b) ↦ (a − b, a + b)`. -/
def hs : Matrix (Fin 8) (Fin 8) ℝ :=
  !![1, -1, 0, 0, 0, 0, 0, 0;
     1, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, -1, 0, 0, 0, 0;
     0, 0, 1, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, -1, 0, 0;
     0, 0, 0, 0, 1, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, -1;
     0, 0, 0, 0, 0, 0, 1, 1]

lemma hs_mulVec (v : Fin 8 → ℝ) :
    hs *ᵥ v = ![v 0 - v 1, v 0 + v 1, v 2 - v 3, v 2 + v 3, v 4 - v 5, v 4 + v 5, v 6 - v 7, v 6 + v 7] := by
  funext i; fin_cases i <;> simp [hs, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] <;> ring

/-- Two quadruples of integers as a vector of `ℝ⁸`. -/
def emb (x y : HalfBlock.Q4) : Fin 8 → ℝ :=
  ![x.1, x.2.1, x.2.2.1, x.2.2.2, y.1, y.2.1, y.2.2.1, y.2.2.2]

/-- **`hs` is the record's half-step on each quadruple** (`HalfStepClock.halfStep_eq`). -/
theorem hs_halfStep (x y : HalfBlock.Q4) :
    hs *ᵥ emb x y = emb (HalfBlock.mul HalfStepClock.alpha x) (HalfBlock.mul HalfStepClock.alpha y) := by
  rw [HalfStepClock.halfStep_eq, HalfStepClock.halfStep_eq, hs_mulVec]
  funext i; fin_cases i <;> simp [emb]

/-- **The half-step is a similarity**: `hsᵀ hs = 2`. -/
theorem hs_similarity : hsᵀ * hs = (2 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hs, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num

lemma hs_sq_dot (v : Fin 8 → ℝ) : (hs *ᵥ v) ⬝ᵥ (hs *ᵥ v) = 2 * (v ⬝ᵥ v) := by
  rw [hs_mulVec]
  simp [dotProduct, Fin.sum_univ_eight]
  ring

/-- **Every power of the half-step scales every square length by the same `2ᵏ`.** -/
theorem hs_iter_sq (k : ℕ) (v : Fin 8 → ℝ) : (hs ^ k *ᵥ v) ⬝ᵥ (hs ^ k *ᵥ v) = 2 ^ k * (v ⬝ᵥ v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, hs_sq_dot, ih]
    ring

/-- **The perfect cycle has no gap**: every power of the half-step keeps every ratio of square lengths. -/
theorem hs_no_gap (k : ℕ) (v w : Fin 8 → ℝ) :
    (hs ^ k *ᵥ v) ⬝ᵥ (hs ^ k *ᵥ v) * (w ⬝ᵥ w) = (v ⬝ᵥ v) * ((hs ^ k *ᵥ w) ⬝ᵥ (hs ^ k *ᵥ w)) := by
  rw [hs_iter_sq, hs_iter_sq]
  ring

lemma hs_sq : hs * hs = !![0, -2, 0, 0, 0, 0, 0, 0;
     2, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, -2, 0, 0, 0, 0;
     0, 0, 2, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, -2, 0, 0;
     0, 0, 0, 0, 2, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, -2;
     0, 0, 0, 0, 0, 0, 2, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hs, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num

lemma hs_four : hs ^ 4 = (-4 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
  rw [show hs ^ 4 = (hs * hs) * (hs * hs) by simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc],
    hs_sq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num

/-- **The cycle closes**: eight half-steps are the scalar `16`, with no rotation left over. -/
theorem hs_pow_eight : hs ^ 8 = (16 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
  rw [show hs ^ 8 = hs ^ 4 * hs ^ 4 by rw [← pow_add], hs_four, smul_mul_smul_comm, Matrix.one_mul]
  norm_num

/-! ## 2. The defect: the fold -/

/-- **The fold, normalised**: `fold/2`, eigenvalues `±1` on the `H₄` slice and `±ϕ` on the twin. -/
def nf : Matrix (Fin 8) (Fin 8) ℝ := (1 / 2 : ℝ) • fold

/-- The fold's eigenvectors on the block `(u, u)` (`fold_eigen`, eigenvalues `2, 2, 2, −2`). -/
def bv (a : Fin 4 → ℝ) : Fin 8 → ℝ :=
  a 0 • ![1, 0, 0, 0, 1, 0, 0, 0] + a 1 • ![0, 1, 1, 0, 0, 1, 1, 0] + a 2 • ![0, 0, 0, 1, 0, 0, 0, 1] +
    a 3 • ![0, 1, -1, 0, 0, 1, -1, 0]

/-- The fold's eigenvectors on the twin `(w, −w)` (`fold_eigen`, eigenvalues `2ϕ, 2ϕ, 2ϕ, −2ϕ`). -/
def tv (c : Fin 4 → ℝ) : Fin 8 → ℝ :=
  c 0 • ![1, 0, 0, 0, -1, 0, 0, 0] + c 1 • ![0, 1, 0, 0, 0, -1, 0, 0] + c 2 • ![0, 0, 1, 1, 0, 0, -1, -1] +
    c 3 • ![0, 0, 1, -1, 0, 0, -1, 1]

/-- The signs of the eigenvalues: `1, 1, 1, −1` in each block. -/
def sg : Fin 4 → ℝ := ![1, 1, 1, -1]

/-- The block coordinates of a vector. -/
def bc (v : Fin 8 → ℝ) : Fin 4 → ℝ :=
  ![(v 0 + v 4) / 2, ((v 1 + v 5) + (v 2 + v 6)) / 4, (v 3 + v 7) / 2, ((v 1 + v 5) - (v 2 + v 6)) / 4]

/-- The twin coordinates of a vector. -/
def tc (v : Fin 8 → ℝ) : Fin 4 → ℝ :=
  ![(v 0 - v 4) / 2, (v 1 - v 5) / 2, ((v 2 - v 6) + (v 3 - v 7)) / 4, ((v 2 - v 6) - (v 3 - v 7)) / 4]

/-- **Every vector is its slice part plus its twin part.** -/
theorem decomp (v : Fin 8 → ℝ) : v = bv (bc v) + tv (tc v) := by
  funext i; fin_cases i <;> simp [bv, tv, bc, tc] <;> ring

lemma nf_bv (a : Fin 4 → ℝ) : nf *ᵥ bv a = bv (fun i => sg i * a i) := by
  obtain ⟨e0, e1, e2, e3, -, -, -, -⟩ := fold_eigen
  simp only [nf, bv, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, e0, e1, e2, e3]
  funext i; fin_cases i <;> simp [sg]

lemma nf_tv (c : Fin 4 → ℝ) : nf *ᵥ tv c = ϕ • tv (fun i => sg i * c i) := by
  obtain ⟨-, -, -, -, e4, e5, e6, e7⟩ := fold_eigen
  simp only [nf, tv, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, e4, e5, e6, e7]
  funext i; fin_cases i <;> simp [sg] <;> ring

lemma tv_smul (r : ℝ) (c : Fin 4 → ℝ) : r • tv c = tv (fun i => r * c i) := by
  funext i; fin_cases i <;> simp [tv] <;> ring

/-- **The iterated fold**: the slice part is kept up to signs, the twin part shrinks by `ϕ` per fold. -/
theorem nf_pow (k : ℕ) (a c : Fin 4 → ℝ) :
    nf ^ k *ᵥ (bv a + tv c) = bv (fun i => sg i ^ k * a i) + ϕ ^ k • tv (fun i => sg i ^ k * c i) := by
  induction k generalizing a c with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, Matrix.mulVec_add, nf_bv, nf_tv, tv_smul, ih]
    funext i; fin_cases i <;> simp [bv, tv, pow_succ] <;> ring

lemma bv_dot (a : Fin 4 → ℝ) : bv a ⬝ᵥ bv a = 2 * a 0 ^ 2 + 4 * a 1 ^ 2 + 2 * a 2 ^ 2 + 4 * a 3 ^ 2 := by
  simp [bv, dotProduct, Fin.sum_univ_eight]; ring

lemma tv_dot (c : Fin 4 → ℝ) : tv c ⬝ᵥ tv c = 2 * c 0 ^ 2 + 2 * c 1 ^ 2 + 4 * c 2 ^ 2 + 4 * c 3 ^ 2 := by
  simp [tv, dotProduct, Fin.sum_univ_eight]; ring

/-- **The slice and the twin are orthogonal.** -/
theorem bv_tv (a c : Fin 4 → ℝ) : bv a ⬝ᵥ tv c = 0 := by
  simp [bv, tv, dotProduct, Fin.sum_univ_eight]; ring

lemma sg_sq_pow (k : ℕ) (i : Fin 4) (x : ℝ) : (sg i ^ k * x) ^ 2 = x ^ 2 := by
  have h : sg i ^ 2 = 1 := by fin_cases i <;> simp [sg]
  rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, h, one_pow, one_mul]

/-- **The fold's gap, for every vector**: `|nfᵏ v|² = |P v|² + (ϕ²)ᵏ |Q v|²`. The `H₄` slice is kept whole and the
twin shrinks by `ϕ²` in square length per fold. -/
theorem fold_gap (k : ℕ) (v : Fin 8 → ℝ) :
    (nf ^ k *ᵥ v) ⬝ᵥ (nf ^ k *ᵥ v) =
      bv (bc v) ⬝ᵥ bv (bc v) + (ϕ ^ 2) ^ k * (tv (tc v) ⬝ᵥ tv (tc v)) := by
  conv_lhs => rw [decomp v]
  rw [nf_pow]
  set a := bc v
  set c := tc v
  have h1 := bv_tv (fun i => sg i ^ k * a i) (fun i => sg i ^ k * c i)
  have h2 := bv_tv (fun i => sg i ^ k * c i) (fun i => sg i ^ k * a i)
  rw [dotProduct_comm] at h2
  simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [bv_dot, tv_dot, bv_dot, tv_dot, bv_tv, dotProduct_comm (tv _) (bv _), bv_tv]
  simp only [sg_sq_pow]
  rw [← pow_mul, mul_comm 2 k, pow_mul]
  ring

/-- **The fold is not a similarity**: it keeps the slice and shrinks the twin. This is the defect. -/
theorem nf_not_similarity : ¬ ∃ r : ℝ, ∀ v : Fin 8 → ℝ, (nf *ᵥ v) ⬝ᵥ (nf *ᵥ v) = r * (v ⬝ᵥ v) := by
  rintro ⟨r, hr⟩
  have hb := hr (bv ![1, 0, 0, 0])
  have ht := hr (tv ![1, 0, 0, 0])
  have hb' := fold_gap 1 (bv ![1, 0, 0, 0])
  have ht' := fold_gap 1 (tv ![1, 0, 0, 0])
  rw [pow_one] at hb' ht'
  have eb : bc (bv ![1, 0, 0, 0]) = ![1, 0, 0, 0] := by funext i; fin_cases i <;> simp [bc, bv]
  have et : tc (bv ![1, 0, 0, 0]) = 0 := by funext i; fin_cases i <;> simp [tc, bv]
  have eb2 : bc (tv ![1, 0, 0, 0]) = 0 := by funext i; fin_cases i <;> simp [bc, tv]
  have et2 : tc (tv ![1, 0, 0, 0]) = ![1, 0, 0, 0] := by funext i; fin_cases i <;> simp [tc, tv]
  rw [eb, et] at hb'
  rw [eb2, et2] at ht'
  rw [hb', bv_dot, tv_dot] at hb
  rw [ht', bv_dot, tv_dot] at ht
  have hϕ : ϕ ^ 2 ≠ 1 := by
    rw [ϕ_sq]
    have : 0 < ϕ := by
      have := Real.one_lt_goldenRatio
      unfold ϕ; linarith
    linarith
  simp at hb ht
  apply hϕ
  nlinarith [hb, ht]

/-- **The gap is `ϕ²`**: `1 − ϕ = ϕ²`. -/
theorem gap_eq : 1 - ϕ = ϕ ^ 2 := ϕ_sq.symm

/-! ## 3. The mass: `log φ` per fold, Zamolodchikov's `m₂/m₁` -/

lemma ϕ_eq_inv : ϕ = φ⁻¹ := eq_inv_of_mul_eq_one_left ϕ_mul_φ

/-- **A mass of `log φ` per fold**: `ϕᵏ = e^{−k log φ}`. -/
theorem rate_eq (k : ℕ) : ϕ ^ k = Real.exp (-(k * Real.log φ)) := by
  rw [ϕ_eq_inv, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (Real.goldenRatio_pos.le),
    Real.rpow_def_of_pos Real.goldenRatio_pos]
  ring_nf

/-- **The rate is Zamolodchikov's**: `e^{log φ} = m₂/m₁` of the `E₈` masses (`VortexPlane.e8Mass_one`). -/
theorem rate_zamolodchikov : Real.exp (Real.log φ) = VortexPlane.e8Mass 1 / VortexPlane.e8Mass 0 := by
  rw [Real.exp_log Real.goldenRatio_pos, VortexPlane.e8Mass_one]
  simp [VortexPlane.e8Mass]

/-! ## 4. On their transfer spectra: the perfect cycle carries a gap exactly -/

/-- **A perfect cycle carries a ratio of the spectra exactly**: if the coarse partition function at period `M` is
`c^M` times the fine one at period `bM`, a ratio `e^{−δ}` of the coarse spectra gives `e^{−δ/b}` of the fine. -/
theorem sliceRatio_of_cycle {G : YM.Gauge} {β β' : ℝ} {n n' : Side} {b : ℕ} (hb : 0 < b) {c : ℝ} (hc : 0 < c)
    (hZ : ∀ M : ℕ, 0 < M → (periodZ (G := G) (n := n) YM.timeAxis β M).re =
      c ^ M * (periodZ (G := G) (n := n') YM.timeAxis β' (b * M)).re)
    {δ : ℝ} (h : SliceRatio G β n (Real.exp (-δ))) : SliceRatio G β' n' (Real.exp (-(δ / b))) := by
  intro d S hS
  let S' : ∀ j, Spectrum (Fin (d j)) := fun j =>
    { lam := fun i => c * (S j).lam i ^ b
      nonneg := fun i => mul_nonneg hc.le (pow_nonneg ((S j).nonneg i) b)
      top := (S j).top
      top_pos := mul_pos hc (pow_pos (S j).top_pos b)
      le_top := fun i => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ((S j).nonneg i) ((S j).le_top i) b) hc.le }
  have hZ' : ∀ j M, (S' j).Z M = c ^ M * (S j).Z (b * M) := by
    intro j M
    simp only [Spectrum.Z, S', mul_pow, ← pow_mul, Finset.mul_sum]
  have hS' : ∀ M, 0 < M → Tendsto (fun j => (S' j).Z M) atTop
      (𝓝 (periodZ (G := G) (n := n) YM.timeAxis β M).re) := by
    intro M hM
    rw [hZ M hM]
    simp only [hZ']
    exact (hS (b * M) (Nat.mul_pos hb hM)).const_mul _
  filter_upwards [h d S' hS'] with j hj i hi
  have hij := hj i hi
  have htop : 0 < (S j).lam (S j).top := (S j).top_pos
  simp only [S'] at hij
  rw [mul_div_mul_left _ _ hc.ne', ← div_pow] at hij
  have hx : 0 ≤ (S j).lam i / (S j).lam (S j).top := div_nonneg ((S j).nonneg i) htop.le
  have hy : 0 ≤ Real.exp (-(δ / b)) := (Real.exp_pos _).le
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hyb : Real.exp (-(δ / b)) ^ b = Real.exp (-δ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  rw [← hyb] at hij
  exact (pow_le_pow_iff_left₀ hx hy hb.ne').mp hij

variable {g : GaugeGroup}

/-- **The perfect cycle along their trajectory** (open): along every family of `g` at kernel penalty one, beyond some
period, at every cutoff `N`, period `p` and level `m < N`, the level-`m` partition function at period `M` is `c^M`
times the level-`(m + 1)` one at period `b_m M`: one block of their schedule is an exact blocking up to a vacuum
energy. Not expected as an equality for the Wilson action. -/
def PerfectCycleAt (g : GaugeGroup) : Prop :=
  ∀ C : YM.Family g.core, C.Makes → C.path.levels.clock.kernel.penalty = 1 → ∃ P₁ : ℕ,
    ∀ N p m : ℕ, P₁ ≤ (C.S.period p).val → m < N → ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, 0 < M →
      (periodZ (G := g.core) (n := C.S.side m p) YM.timeAxis (C.path.β N p m) M).re =
        c ^ M * (periodZ (G := g.core) (n := C.S.side (m + 1) p) YM.timeAxis (C.path.β N p (m + 1))
          (((C.S.block m : ℕ+) : ℕ) * M)).re

/-- **The perfect cycle is R10ᶠ's compression.** -/
theorem ratioCompressionAt_of_perfectCycle (h : PerfectCycleAt g) : FoldTrajectory.RatioCompressionAt g := by
  intro C hm hpen
  obtain ⟨P₁, hP⟩ := h C hm hpen
  refine ⟨P₁, fun N p m hp hmN δ _ hS => ?_⟩
  obtain ⟨c, hc, hZ⟩ := hP N p m hp hmN
  exact sliceRatio_of_cycle (C.S.block m).pos hc hZ hS

/-! ## 5. The door: R10ᶠ as the cycle and the defect -/

/-- **The cycle and the defect at every simple connected group** (open): the perfect cycle along their trajectory,
and the gap at `bar`. -/
def FamilyPerfectCycle : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g → PerfectCycleAt g ∧ FoldTrajectory.RatioBaseAt g

theorem familyFoldTrajectory_of_perfectCycle (h : FamilyPerfectCycle) : FoldTrajectory.FamilyFoldTrajectory :=
  fun g hg hc => ⟨ratioCompressionAt_of_perfectCycle (h g hg hc).1, (h g hg hc).2⟩

/-- **The connected terminal from the cycle and the defect**, with S5 from `TrajectoryDoor`. -/
theorem jointExistenceWithGapConnected_of_perfectCycle (h : FamilyPerfectCycle)
    (hD : TrajectoryDoor.FamilyTrajectoryLocal) : JointExistenceWithGapConnected :=
  FoldTrajectory.jointExistenceWithGapConnected_of_fold_defect (familyFoldTrajectory_of_perfectCycle h) hD

end YangMills.FoldCycle
