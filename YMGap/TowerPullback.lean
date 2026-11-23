import YMGap.LossContraction
import YMGap.LatticeClasses

/-!
# The tower's pullback as the contraction of words (2026-11-23)

Tom, 2026-11-23: "we have the light cones and the pull back which is wordcontraction"; "Yes, state it"; "that's the
gap", "its not pure intertwin because of compression", "yes use the norm-matching born rule".

## Where it stood

* **On the tower** (rh-lean `RH.TowerTouch`, read-only).
  * Every page is a half-step family at `q` with the bound of Ramanujan. Matter is the part of a field with
    mass-weighted sum zero.
  * The averaged half-step `P = T_q/(q + 1)` moves matter by at most `2√q/(q + 1) = 1/cosh(touch)`
    (`tower_contraction`).
  * The degeneracy maps carry matter of one layer into the next (`pullback_massZero`).
  * Here a page is `HalfStepFamily`, its bound `HalfStepFamily.Ramanujan`, its contraction `kappa = 4q/(q + 1)²`.
* **On their limit** (`LossContraction`). `WordLossContraction` is the open statement.
  `mixedLossContraction_of_off_ground` gives it from a contraction of their semigroup off the ground space.
* **Nothing joined the two.** PLAN Γ3(4) names the missing piece: "a map from the Yang–Mills states off the vacuum to
  a space where a gapped operator of this kind acts and dominates their transfer operator".

## The statement (open): the Born rule matched against the tower, as a bound

`PagePullback V h P`, a pullback of one page `P` into a chamber `V` at the time step `h`, is a real-linear map `J`
from the fields of the page to `V.H`. On matter it is
* isometric: `‖J u‖² = Σ m u²`;
* off the ground space;
* dominated by the lazy half-step `L = (1 + P)/2`: `‖e^{−hH} J u‖² ≤ Σ m (L u)²`.

So one step of their semigroup shrinks the pulled-back word at least as much as one lazy half-step of the page shrinks
the field. With `=` it is the Born rule `C(2t) = ‖e^{−tH}z‖²` read on the tower.

`TowerPullbackAt V h` is a sequence of Ramanujan pages, with contractions at most `κ₀ < 1`, and a pullback of each,
whose images of matter are dense off the ground space. `FamilyTowerPullback` asks for one at some step `h > 0` along
every family their construction returns.

**Not an intertwining, because of compression.** Suppose `e^{−hH} J = J L` held exactly on finite pages with dense
images. The images would be invariant subspaces of finite dimension, and `H` off the vacuum would have pure point
spectrum, which a theory with particles on `ℝ³` does not have. The norm form asks nothing about invariance: the
compression of an operator with continuous spectrum to finite subspaces has point spectrum approximating it.

**Why the lazy half-step and not `P`.** Their step `e^{−hH}` is positive and injective. `P` has negative eigenvalues
on matter, and a zero Hecke eigenvalue would make `P u = 0`; the Born rule would then force `e^{−hH} J u = 0`, so
`J u = 0`, against the isometry. `L` is positive on matter, with eigenvalues in `[(1 − √κ)/2, (1 + √κ)/2]`, never
zero.

## The theorems (proved)

* `step_matter`, `lazy_matter`: the half-steps keep matter (Ward and Eichler).
  `step_sq_le`: `Σ m (P u)² ≤ κ Σ m u²` (Ramanujan).
* `lazy_sq_le`: `Σ m (L u)² ≤ ((1 + √κ)/2)² Σ m u²`. `lazy_sq_ge`: `((1 − √κ)/2)² Σ m u² ≤ Σ m (L u)²`. Both by
  Cauchy–Schwarz for the masses.
* `PagePullback.E_le`: `‖e^{−hH} J u‖ ≤ ((1 + √κ)/2) ‖J u‖` on matter.
* **`TowerPullbackAt.offGround_contract`**: `‖e^{−hH} v‖ ≤ ((1 + √κ₀)/2) ‖v‖` off the ground space, by density and
  continuity.
* **`mixedLossContraction_of_towerPullback`**: the loss of every word contracts by `((1 + √κ₀)/2)²` at the step `2h`.
* **`wordLossContraction_of_towerPullback`**: `FamilyTowerPullback → WordLossContraction`;
  `jointExistenceWithGap_of_towerPullback`: the terminal.
* **`PagePullback.ofContract`**, the converse on a page: if their step contracts off the ground space by
  `(1 − √κ)/2`, every isometry off the ground space is a pullback of the page.

## What it is: the gap

The step `h` is free, so the pullback asks the gap and no more.
* It gives the gap at rate at least `−log((1 + √κ₀)/2)/h`.
* Conversely, a gap `m` gives `‖e^{−hH}‖ ≤ (1 − √κ)/2` off the ground space once `h ≥ −log((1 − √κ)/2)/m`. At that
  step every isometry is a pullback (`ofContract`). What remains is to choose isometries of pages of unbounded
  dimension whose images are dense, and the tower's class numbers grow. That choice is not made in Lean here.

The tower fixes a rate per step and no scale. Tied to their lattice step, `h = a`, the pullback is false at weak
coupling: `‖e^{−aH}‖` off the ground space is `e^{−a m} → 1`, while the tower's rate stays at most `(1 + √κ₀)/2 < 1`.
This is R8ʰ's finding again: a count needs a second scale, and pure Yang–Mills has none.

## What is not proved

That any such `J` exists for their chamber, at any `h`. That is the gap.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TowerPullback

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary
open Function Set MeasureTheory Filter
open scoped Topology NNReal InnerProductSpace

/-! ## 1. The page: matter and the averaged half-step -/

section page

variable {ι : Type*} [Fintype ι] (P : HalfStepFamily ι)

/-- **Matter on a page**: the fields with mass-weighted sum zero (photon-free). -/
def Matter (u : ι → ℝ) : Prop := ∑ i, P.mass i * u i = 0

/-- **The averaged half-step** `P u = T_q u / (q + 1)`: each class averaged over its `q + 1` half-steps. -/
def step (u : ι → ℝ) : ι → ℝ := fun i => (∑ j, (P.count i j : ℝ) * u j) / ((P.q : ℝ) + 1)

/-- The square norm of a field for the masses. -/
def massNormSq (u : ι → ℝ) : ℝ := ∑ i, P.mass i * u i ^ 2

/-- **The half-step keeps matter** (Ward and Eichler): `Σ m (P u) = Σ m u`. -/
theorem step_matter (u : ι → ℝ) (hu : Matter P u) : Matter P (step P u) := by
  unfold Matter step at *
  have hq : (P.q : ℝ) + 1 ≠ 0 := by positivity
  have key : ∑ i, P.mass i * ∑ j, (P.count i j : ℝ) * u j = ((P.q : ℝ) + 1) * ∑ j, P.mass j * u j := by
    calc ∑ i, P.mass i * ∑ j, (P.count i j : ℝ) * u j
        = ∑ i, ∑ j, P.mass i * (P.count i j : ℝ) * u j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i, ∑ j, P.mass j * (P.count j i : ℝ) * u j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [P.balance i j]
      _ = ∑ j, ∑ i, P.mass j * (P.count j i : ℝ) * u j := Finset.sum_comm
      _ = ∑ j, P.mass j * u j * ∑ i, (P.count j i : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ j, P.mass j * u j * ((P.q : ℝ) + 1) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hw : (∑ i, (P.count j i : ℝ)) = (P.q : ℝ) + 1 := by exact_mod_cast P.ward j
          rw [hw]
      _ = ((P.q : ℝ) + 1) * ∑ j, P.mass j * u j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  have e : ∑ i, P.mass i * ((∑ j, (P.count i j : ℝ) * u j) / ((P.q : ℝ) + 1))
      = (∑ i, P.mass i * ∑ j, (P.count i j : ℝ) * u j) / ((P.q : ℝ) + 1) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, key, hu, mul_zero, zero_div]

/-- **Ramanujan on the averaged half-step**: on matter, `Σ m (P u)² ≤ κ Σ m u²`, `κ = 4q/(q + 1)²`. -/
theorem step_sq_le (hR : P.Ramanujan) (u : ι → ℝ) (hu : Matter P u) :
    massNormSq P (step P u) ≤ P.kappa * massNormSq P u := by
  unfold massNormSq step HalfStepFamily.kappa
  have hq : (0 : ℝ) < ((P.q : ℝ) + 1) ^ 2 := by positivity
  have h := hR u hu
  have e : ∑ i, P.mass i * ((∑ j, (P.count i j : ℝ) * u j) / ((P.q : ℝ) + 1)) ^ 2
      = (∑ i, P.mass i * (∑ j, (P.count i j : ℝ) * u j) ^ 2) / ((P.q : ℝ) + 1) ^ 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [div_pow]; ring
  rw [e, div_le_iff₀ hq]
  have e2 : 4 * (P.q : ℝ) / ((P.q : ℝ) + 1) ^ 2 * (∑ i, P.mass i * u i ^ 2) * ((P.q : ℝ) + 1) ^ 2
      = 4 * (P.q : ℝ) * ∑ i, P.mass i * u i ^ 2 := by
    field_simp
  rw [e2]
  exact h

lemma kappa_nonneg : 0 ≤ P.kappa := by
  unfold HalfStepFamily.kappa
  positivity

/-- **The lazy half-step** `L u = (u + P u)/2`: stay, or take one averaged half-step, with equal chance. Unlike `P`
it is positive on matter, with eigenvalues in `[(1 − √κ)/2, (1 + √κ)/2]`, never zero. -/
def lazy (u : ι → ℝ) : ι → ℝ := fun i => (u i + step P u i) / 2

theorem lazy_matter (u : ι → ℝ) (hu : Matter P u) : Matter P (lazy P u) := by
  have hs := step_matter P u hu
  unfold Matter lazy at *
  have e : ∑ i, P.mass i * ((u i + step P u i) / 2)
      = ((∑ i, P.mass i * u i) + ∑ i, P.mass i * step P u i) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, hu, hs]
  norm_num

lemma massNormSq_nonneg (u : ι → ℝ) : 0 ≤ massNormSq P u :=
  Finset.sum_nonneg fun i _ => mul_nonneg (P.mass_pos i).le (sq_nonneg _)

/-- **The lazy half-step contracts matter by `(1 + √κ)/2`**: `Σ m (L u)² ≤ ((1 + √κ)/2)² Σ m u²`, from Ramanujan and
the Cauchy–Schwarz inequality for the masses. -/
theorem lazy_sq_le (hR : P.Ramanujan) (u : ι → ℝ) (hu : Matter P u) :
    massNormSq P (lazy P u) ≤ ((1 + Real.sqrt P.kappa) / 2) ^ 2 * massNormSq P u := by
  have hL : massNormSq P (lazy P u) = (massNormSq P u + 2 * (∑ i, P.mass i * (u i * step P u i))
      + massNormSq P (step P u)) / 4 := by
    unfold massNormSq lazy
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  set a := massNormSq P u
  set b := massNormSq P (step P u)
  have ha : 0 ≤ a := massNormSq_nonneg P u
  have hb : 0 ≤ b := massNormSq_nonneg P (step P u)
  have hba : b ≤ P.kappa * a := step_sq_le P hR u hu
  set c := ∑ i, P.mass i * (u i * step P u i)
  -- Cauchy–Schwarz for the masses
  have hcs : c ^ 2 ≤ a * b := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (P.mass i) * u i)
      (fun i => Real.sqrt (P.mass i) * step P u i)
    have e1 : ∑ i, (Real.sqrt (P.mass i) * u i) * (Real.sqrt (P.mass i) * step P u i) = c := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_mul_mul_comm, Real.mul_self_sqrt (P.mass_pos i).le]
    have e2 : ∑ i, (Real.sqrt (P.mass i) * u i) ^ 2 = a := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt (P.mass_pos i).le]
    have e3 : ∑ i, (Real.sqrt (P.mass i) * step P u i) ^ 2 = b := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt (P.mass_pos i).le]
    rw [e1, e2, e3] at h
    exact h
  -- `c ≤ √a √b ≤ √κ a` and `b ≤ κ a`
  have hk0 := kappa_nonneg P
  have hsk := Real.sqrt_nonneg P.kappa
  have hsk2 : Real.sqrt P.kappa ^ 2 = P.kappa := Real.sq_sqrt hk0
  have hc : c ≤ Real.sqrt P.kappa * a := by
    have h1 : c ^ 2 ≤ (Real.sqrt P.kappa * a) ^ 2 := by
      rw [mul_pow, hsk2]
      nlinarith [hcs, mul_le_mul_of_nonneg_left hba ha]
    have h2 : 0 ≤ Real.sqrt P.kappa * a := mul_nonneg hsk ha
    exact abs_le_of_sq_le_sq' h1 h2 |>.2
  rw [hL]
  have : (a + 2 * c + b) / 4 ≤ (a + 2 * (Real.sqrt P.kappa * a) + P.kappa * a) / 4 := by linarith
  calc (a + 2 * c + b) / 4 ≤ (a + 2 * (Real.sqrt P.kappa * a) + P.kappa * a) / 4 := this
    _ = ((1 + Real.sqrt P.kappa) / 2) ^ 2 * a := by linear_combination (-a / 4) * hsk2

lemma kappa_le_one : P.kappa ≤ 1 := by
  unfold HalfStepFamily.kappa
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg ((P.q : ℝ) - 1)]

/-- **The lazy half-step never shrinks matter below `(1 − √κ)/2`**: `((1 − √κ)/2)² Σ m u² ≤ Σ m (L u)²`. -/
theorem lazy_sq_ge (hR : P.Ramanujan) (u : ι → ℝ) (hu : Matter P u) :
    ((1 - Real.sqrt P.kappa) / 2) ^ 2 * massNormSq P u ≤ massNormSq P (lazy P u) := by
  have hL : massNormSq P (lazy P u) = (massNormSq P u + 2 * (∑ i, P.mass i * (u i * step P u i))
      + massNormSq P (step P u)) / 4 := by
    unfold massNormSq lazy
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hcs : (∑ i, P.mass i * (u i * step P u i)) ^ 2 ≤ massNormSq P u * massNormSq P (step P u) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (P.mass i) * u i)
      (fun i => Real.sqrt (P.mass i) * step P u i)
    have e1 : ∑ i, (Real.sqrt (P.mass i) * u i) * (Real.sqrt (P.mass i) * step P u i)
        = ∑ i, P.mass i * (u i * step P u i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_mul_mul_comm, Real.mul_self_sqrt (P.mass_pos i).le]
    have e2 : ∑ i, (Real.sqrt (P.mass i) * u i) ^ 2 = massNormSq P u := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt (P.mass_pos i).le]
    have e3 : ∑ i, (Real.sqrt (P.mass i) * step P u i) ^ 2 = massNormSq P (step P u) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt (P.mass_pos i).le]
    rw [e1, e2, e3] at h
    exact h
  have hba := step_sq_le P hR u hu
  rw [hL]
  set a := massNormSq P u
  set b := massNormSq P (step P u)
  set c := ∑ i, P.mass i * (u i * step P u i)
  have ha : 0 ≤ a := massNormSq_nonneg P u
  have hb : 0 ≤ b := massNormSq_nonneg P (step P u)
  set x := Real.sqrt a
  set y := Real.sqrt b
  set k := Real.sqrt P.kappa
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hk1 : k ≤ 1 := by
    have := kappa_le_one P
    exact Real.sqrt_le_one.mpr this
  have hax : a = x ^ 2 := (Real.sq_sqrt ha).symm
  have hby : b = y ^ 2 := (Real.sq_sqrt hb).symm
  have hkk : P.kappa = k ^ 2 := (Real.sq_sqrt (kappa_nonneg P)).symm
  -- `y ≤ k x`
  have hyk : y ≤ k * x := by
    have h1 : y ^ 2 ≤ (k * x) ^ 2 := by rw [← hby, mul_pow, ← hkk, ← hax]; exact hba
    exact (pow_le_pow_iff_left₀ hy (mul_nonneg hk hx) two_ne_zero).mp h1
  -- `c ≥ −x y`
  have hc : -(x * y) ≤ c := by
    have h1 : c ^ 2 ≤ (x * y) ^ 2 := by rw [mul_pow, ← hax, ← hby]; exact hcs
    exact (abs_le_of_sq_le_sq' h1 (mul_nonneg hx hy)).1
  rw [hax, hby]
  have hxy : (1 - k) * x ≤ x - y := by nlinarith
  have hxy0 : 0 ≤ (1 - k) * x := mul_nonneg (by linarith) hx
  have hsq : ((1 - k) * x) ^ 2 ≤ (x - y) ^ 2 := pow_le_pow_left₀ hxy0 hxy 2
  nlinarith [hsq, hc]

end page

/-! ## 2. The pullback of a page into a chamber, and of the tower -/

section chamber

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book}

/-- **A pullback of one page into the chamber at the time step `h`** (a structure; its existence is the open
content). A real-linear map from the fields of the page, isometric on matter, landing off the ground space, under
which one step `e^{−hH}` shrinks the pulled-back word at least as much as one lazy half-step of the page shrinks the
field: the Born rule `C(2t) = ‖e^{−tH}z‖²` matched against the tower, as a bound. -/
structure PagePullback (V : YM.OS.Chamber S YM.timeAxis) (h : ℝ≥0) {ι : Type*} [Fintype ι]
    (P : HalfStepFamily ι) where
  J : (ι → ℝ) →ₗ[ℝ] V.H
  isometry : ∀ u, Matter P u → ‖J u‖ ^ 2 = massNormSq P u
  offGround : ∀ u, Matter P u → V.flow.orth (J u) = 0
  dominated : ∀ u, Matter P u → ‖V.flow.E h (J u)‖ ^ 2 ≤ massNormSq P (lazy P u)

/-- **One step of their semigroup contracts a pulled-back word by `(1 + √κ)/2`.** -/
theorem PagePullback.E_le {V : YM.OS.Chamber S YM.timeAxis} {h : ℝ≥0} {ι : Type*} [Fintype ι]
    {P : HalfStepFamily ι} (B : PagePullback V h P) (hR : P.Ramanujan) (u : ι → ℝ) (hu : Matter P u) :
    ‖V.flow.E h (B.J u)‖ ≤ (1 + Real.sqrt P.kappa) / 2 * ‖B.J u‖ := by
  have h1 := B.dominated u hu
  have h2 := lazy_sq_le P hR u hu
  rw [← B.isometry u hu] at h2
  have hsq : ‖V.flow.E h (B.J u)‖ ^ 2 ≤ ((1 + Real.sqrt P.kappa) / 2 * ‖B.J u‖) ^ 2 := by
    rw [mul_pow]
    exact h1.trans h2
  have hpos : 0 ≤ (1 + Real.sqrt P.kappa) / 2 * ‖B.J u‖ := by positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hpos two_ne_zero).mp hsq

/-- **Below the lazy floor, every isometry off the ground space is a pullback.** If their step contracts every
vector off the ground space by `(1 − √κ)/2`, any real-linear map isometric on matter and landing off the ground space
is a pullback of the page: the domination is automatic. So at a large enough step `h` a gap gives pullbacks page by
page, and the pullback asks the gap and no more (`TowerPullbackAt` adds the density of the images). -/
def PagePullback.ofContract {V : YM.OS.Chamber S YM.timeAxis} {h : ℝ≥0} {ι : Type*} [Fintype ι]
    {P : HalfStepFamily ι} (hR : P.Ramanujan) (J : (ι → ℝ) →ₗ[ℝ] V.H)
    (hiso : ∀ u, Matter P u → ‖J u‖ ^ 2 = massNormSq P u)
    (hoff : ∀ u, Matter P u → V.flow.orth (J u) = 0)
    (hc : ∀ v : V.H, V.flow.orth v = 0 → ‖V.flow.E h v‖ ≤ (1 - Real.sqrt P.kappa) / 2 * ‖v‖) :
    PagePullback V h P where
  J := J
  isometry := hiso
  offGround := hoff
  dominated u hu := by
    have hk1 : Real.sqrt P.kappa ≤ 1 := Real.sqrt_le_one.mpr (kappa_le_one P)
    have h0 : 0 ≤ (1 - Real.sqrt P.kappa) / 2 := by linarith
    have h1 := hc (J u) (hoff u hu)
    have h2 : ‖V.flow.E h (J u)‖ ^ 2 ≤ ((1 - Real.sqrt P.kappa) / 2 * ‖J u‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow, hiso u hu] at h2
    exact h2.trans (lazy_sq_ge P hR u hu)

/-- The tower's rate on their chamber: `(1 + √κ₀)/2`. -/
def rate (κ₀ : ℝ) : ℝ := (1 + Real.sqrt κ₀) / 2

lemma rate_pos (κ₀ : ℝ) : 0 < rate κ₀ := by unfold rate; positivity

lemma rate_lt_one {κ₀ : ℝ} (h : κ₀ < 1) : rate κ₀ < 1 := by
  unfold rate
  have : Real.sqrt κ₀ < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using h)
  linarith

/-- **A pullback of the tower into the chamber at the time step `h`** (a structure; open). Pages `P n` with the
bound of Ramanujan and contractions at most `κ₀ < 1`, a pullback of each, and the images of matter dense in the
vectors off the ground space. -/
structure TowerPullbackAt (V : YM.OS.Chamber S YM.timeAxis) (h : ℝ≥0) where
  ι : ℕ → Type
  fin : ∀ n, Fintype (ι n)
  page : ∀ n, @HalfStepFamily (ι n) (fin n)
  ramanujan : ∀ n, @HalfStepFamily.Ramanujan (ι n) (fin n) (page n)
  κ₀ : ℝ
  κ₀_pos : 0 < κ₀
  κ₀_lt : κ₀ < 1
  kappa_le : ∀ n, @HalfStepFamily.kappa (ι n) (fin n) (page n) ≤ κ₀
  pull : ∀ n, @PagePullback G C S V h (ι n) (fin n) (page n)
  dense : ∀ v : V.H, V.flow.orth v = 0 → ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (u : ι n → ℝ), @Matter (ι n) (fin n) (page n) u ∧ ‖v - (pull n).J u‖ < ε

/-- **The tower's contraction, carried off the ground space of their chamber**: `‖e^{−hH} v‖ ≤ ((1 + √κ₀)/2) ‖v‖`
for every `v` with no ground part. -/
theorem TowerPullbackAt.offGround_contract {V : YM.OS.Chamber S YM.timeAxis} {h : ℝ≥0} (T : TowerPullbackAt V h)
    (v : V.H) (hv : V.flow.orth v = 0) : ‖V.flow.E h v‖ ≤ rate T.κ₀ * ‖v‖ := by
  have hs0 : 0 ≤ rate T.κ₀ := (rate_pos _).le
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  set ε := δ / 3 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨n, u, hu, hclose⟩ := T.dense v hv ε hε0
  letI := T.fin n
  set w := (T.pull n).J u
  have hw : ‖V.flow.E h w‖ ≤ rate T.κ₀ * ‖w‖ := by
    have h1 := (T.pull n).E_le (T.ramanujan n) u hu
    have h2 : (1 + Real.sqrt (T.page n).kappa) / 2 ≤ rate T.κ₀ := by
      unfold rate
      have := Real.sqrt_le_sqrt (T.kappa_le n)
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  have hdiff : ‖V.flow.E h (v - w)‖ ≤ ‖v - w‖ := norm_flow_le h (v - w)
  have hsplit : ‖V.flow.E h v‖ ≤ ‖V.flow.E h (v - w)‖ + ‖V.flow.E h w‖ := by
    have e : V.flow.E h v = V.flow.E h (v - w) + V.flow.E h w := by
      rw [← map_add, sub_add_cancel]
    rw [e]
    exact norm_add_le _ _
  have hwv : ‖w‖ ≤ ‖v‖ + ε := by
    have h3 : ‖w - v‖ = ‖v - w‖ := norm_sub_rev w v
    have h4 := norm_sub_norm_le w v
    linarith
  have hr1 : rate T.κ₀ ≤ 1 := (rate_lt_one T.κ₀_lt).le
  have hk : rate T.κ₀ * ‖w‖ ≤ rate T.κ₀ * ‖v‖ + ε := by
    have := mul_le_mul_of_nonneg_left hwv hs0
    nlinarith
  linarith

end chamber

/-! ## 3. At their families: the tower's pullback gives the contraction of words -/

section main

variable {g : GaugeGroup} {C : Family g.core} {p : Extraction.Order} {S : Table C.book}
variable (F : Final C p S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)

/-- **The tower's pullback gives the contraction of the loss of every word**, at the step `2h`, by
`((1 + √κ₀)/2)²`. -/
theorem mixedLossContraction_of_towerPullback {h : ℝ≥0} (T : TowerPullbackAt F.α.room h) :
    (hierarchy F Q).MixedLossContraction starTag (2 * (h : ℝ)) (rate T.κ₀ ^ 2) :=
  mixedLossContraction_of_off_ground F Q (rate_lt_one T.κ₀_lt).le fun v hv => T.offGround_contract v hv

end main

/-- **The tower's pullback along every family** (open): at every simple group and every family their construction
returns, a time step `h > 0` and a pullback of the tower into the chamber of the family's limit. -/
def FamilyTowerPullback : Prop :=
  ∀ (g : GaugeGroup), g.IsSimple → ∀ (C : YM.Family g.core) (o : Extraction.Order) (S : Table C.book)
    (F : Final C o S), ∃ h : ℝ≥0, 0 < h ∧ Nonempty (TowerPullbackAt F.α.room h)

/-- **The pullback is the contraction of words**: `FamilyTowerPullback → WordLossContraction`. -/
theorem wordLossContraction_of_towerPullback (hT : FamilyTowerPullback) : WordLossContraction := by
  intro g hg C o S F Q
  obtain ⟨h, hh, ⟨T⟩⟩ := hT g hg C o S F
  have h1 : rate T.κ₀ ^ 2 < 1 := by
    have := rate_lt_one T.κ₀_lt
    have := rate_pos T.κ₀
    nlinarith
  exact ⟨2 * (h : ℝ), rate T.κ₀ ^ 2, by positivity, pow_pos (rate_pos _) 2, h1,
    mixedLossContraction_of_towerPullback F Q T⟩

/-- **The terminal from the tower's pullback.** -/
theorem jointExistenceWithGap_of_towerPullback (hT : FamilyTowerPullback) : JointExistenceWithGap :=
  jointExistenceWithGap_of_lossContraction (wordLossContraction_of_towerPullback hT)

end YangMills.TowerPullback
