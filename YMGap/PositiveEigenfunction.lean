import Mathlib
import YMGap.SliceTensor

/-!
# A positive kernel with a Doeblin floor has a positive continuous eigenfunction (2026-11-17)

Let `S` be a compact space with a probability measure `ν`, `d` a positive continuous function, and `k` a continuous
kernel with `c · d(x) d(y) ≤ k(x, y) ≤ d(x) d(y)` for some `0 < c ≤ 1`. Then the integral operator
`(T g)(x) = ∫ k(x, y) g(y) dν(y)` has a positive continuous eigenfunction with a positive eigenvalue. This is
Jentzsch's theorem in the case where the kernel has a Doeblin floor; the proof is by power iteration and uses no
spectral theory and no fixed-point theorem beyond the completeness of `C(S)`.

## The proof

Let `w₀ = d`, `w_{j+1} = T w_j`, and `s_j = ∫ d w_j`. Suppose `m w_j ≤ w_{j+1} ≤ M w_j` pointwise. Then
`u = w_{j+1} − m w_j ≥ 0`, so `T u ≥ c d ∫ d u`, and `d s_j ≥ w_{j+1}`; with `L = s_{j+1}/s_j` this gives
`w_{j+2} ≥ ((1 − c) m + c L) w_{j+1}`, and in the same way `w_{j+2} ≤ ((1 − c) M + c L) w_{j+1}`. So the bounds on
the ratio of successive iterates can be updated with their difference multiplied by `1 − c`
(`invariant`, `hi_sub_lo`). The normalised iterates `w_j / s_j` are then a Cauchy sequence in the supremum norm,
with a geometric rate (`abs_nw_sub_le`, `dist_nw_le`), and their limit is the eigenfunction.

## What is here

* `Doeblin k d c`: the hypothesis.
* `op`, `opC`: the integral operator on `C(S)`, as a function and as a bounded operator; `pair`: `g ↦ ∫ d g`.
* `op_ge`, `op_le`: `c d(x) ∫ d g ≤ (T g)(x) ≤ d(x) ∫ d g` for `g ≥ 0`.
* `invariant`, `hi_sub_lo`: the contracting bounds on the ratio of successive iterates.
* **`exists_pos_eigenfunction`**: there are a continuous `Ω` and `λ > 0` with `Ω > 0` everywhere and
  `∫ k(x, y) Ω(y) dν(y) = λ Ω(x)` for every `x`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.PositiveEigenfunction

open MeasureTheory Filter Topology
open YangMills.SliceTensor (integrable_compact continuous_integral_param)

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [FirstCountableTopology S]
  [LocallyCompactSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
  (ν : Measure S) [IsProbabilityMeasure ν] (k : C(S × S, ℝ)) (d : C(S, ℝ)) (c : ℝ)

/-- A kernel between `c · d⊗d` and `d⊗d`, with `d` positive and `0 < c ≤ 1`. -/
structure Doeblin : Prop where
  d_pos : ∀ x, 0 < d x
  c_pos : 0 < c
  c_le : c ≤ 1
  lower : ∀ x y, c * (d x * d y) ≤ k (x, y)
  upper : ∀ x y, k (x, y) ≤ d x * d y

/-! ## The operator and the pairing -/

lemma continuous_fiber (g : C(S, ℝ)) (x : S) : Continuous fun y : S => k (x, y) * g y :=
  (Continuous.comp (g := fun p : S × S => k p) (f := fun y : S => (x, y)) k.continuous
    (by fun_prop)).mul g.continuous

/-- The integral operator of the kernel on continuous functions. -/
def op (g : C(S, ℝ)) : C(S, ℝ) :=
  ⟨fun x => ∫ y, k (x, y) * g y ∂ν,
    continuous_integral_param ν (Φ := fun p : S × S => k p * g p.2)
      (k.continuous.mul (g.continuous.comp continuous_snd))⟩

lemma op_apply (g : C(S, ℝ)) (x : S) : op ν k g x = ∫ y, k (x, y) * g y ∂ν := rfl

/-- The operator as a linear map. -/
def opL : C(S, ℝ) →ₗ[ℝ] C(S, ℝ) where
  toFun := op ν k
  map_add' g g' := by
    ext x
    show ∫ y, k (x, y) * (g + g') y ∂ν = ∫ y, k (x, y) * g y ∂ν + ∫ y, k (x, y) * g' y ∂ν
    rw [← integral_add (integrable_compact ν (continuous_fiber k g x))
      (integrable_compact ν (continuous_fiber k g' x))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    show k (x, y) * (g y + g' y) = k (x, y) * g y + k (x, y) * g' y
    ring
  map_smul' r g := by
    ext x
    show ∫ y, k (x, y) * (r • g) y ∂ν = r * ∫ y, k (x, y) * g y ∂ν
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    show k (x, y) * (r * g y) = r * (k (x, y) * g y)
    ring

lemma opL_apply (g : C(S, ℝ)) : opL ν k g = op ν k g := rfl

lemma norm_op_le (g : C(S, ℝ)) : ‖opL ν k g‖ ≤ ‖k‖ * ‖g‖ := by
  rw [ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  intro x
  have h := norm_integral_le_of_norm_le_const (μ := ν) (f := fun y => k (x, y) * g y)
    (C := ‖k‖ * ‖g‖) (Filter.Eventually.of_forall fun y => by
      rw [norm_mul]
      exact mul_le_mul (k.norm_coe_le_norm _) (g.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
  rw [probReal_univ, mul_one] at h
  exact h

/-- The operator as a bounded operator on `C(S)` with the supremum norm. -/
def opC : C(S, ℝ) →L[ℝ] C(S, ℝ) := (opL ν k).mkContinuous ‖k‖ (norm_op_le ν k)

lemma opC_apply (g : C(S, ℝ)) : opC ν k g = op ν k g := rfl

lemma integrable_pair (g : C(S, ℝ)) : Integrable (fun y : S => d y * g y) ν :=
  integrable_compact ν (d.continuous.mul g.continuous)

/-- The pairing with `d` as a linear map. -/
def pairL : C(S, ℝ) →ₗ[ℝ] ℝ where
  toFun g := ∫ y, d y * g y ∂ν
  map_add' g g' := by
    show ∫ y, d y * (g + g') y ∂ν = ∫ y, d y * g y ∂ν + ∫ y, d y * g' y ∂ν
    rw [← integral_add (integrable_pair ν d g) (integrable_pair ν d g')]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    show d y * (g y + g' y) = d y * g y + d y * g' y
    ring
  map_smul' r g := by
    show ∫ y, d y * (r • g) y ∂ν = r * ∫ y, d y * g y ∂ν
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    show d y * (r * g y) = r * (d y * g y)
    ring

lemma norm_pairL_le (g : C(S, ℝ)) : ‖pairL ν d g‖ ≤ ‖d‖ * ‖g‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := ν) (f := fun y => d y * g y)
    (C := ‖d‖ * ‖g‖) (Filter.Eventually.of_forall fun y => by
      rw [norm_mul]
      exact mul_le_mul (d.norm_coe_le_norm _) (g.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
  rw [probReal_univ, mul_one] at h
  exact h

/-- **The pairing with `d`**: `g ↦ ∫ d g`, as a bounded functional. -/
def pair : C(S, ℝ) →L[ℝ] ℝ := (pairL ν d).mkContinuous ‖d‖ (norm_pairL_le ν d)

lemma pair_apply (g : C(S, ℝ)) : pair ν d g = ∫ y, d y * g y ∂ν := rfl

/-- A positive continuous function on a compact space has a positive integral against a probability measure. -/
lemma integral_pos_of_pos {g : S → ℝ} (hg : Continuous g) (hpos : ∀ x, 0 < g x) :
    0 < ∫ x, g x ∂ν := by
  haveI : Nonempty S := ν.nonempty_of_neZero
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hg.continuousOn
  have h1 : ∀ x, g x₀ ≤ g x := fun x => hx₀ (Set.mem_univ x)
  have h2 := integral_mono (integrable_const (g x₀)) (integrable_compact ν hg) h1
  rw [integral_const] at h2
  simp only [probReal_univ, one_smul] at h2
  exact lt_of_lt_of_le (hpos x₀) h2

variable {k d c}

lemma pair_pos (hd : ∀ x, 0 < d x) {g : C(S, ℝ)} (hg : ∀ y, 0 < g y) : 0 < pair ν d g :=
  integral_pos_of_pos ν (d.continuous.mul g.continuous) fun y => mul_pos (hd y) (hg y)

lemma pair_nonneg (hd : ∀ x, 0 < d x) {g : C(S, ℝ)} (hg : ∀ y, 0 ≤ g y) : 0 ≤ pair ν d g :=
  integral_nonneg fun y => mul_nonneg (hd y).le (hg y)

lemma pair_mono (hd : ∀ x, 0 < d x) {g g' : C(S, ℝ)} (h : ∀ y, g y ≤ g' y) :
    pair ν d g ≤ pair ν d g' :=
  integral_mono (integrable_pair ν d g)
    (integrable_pair ν d g')
    fun y => mul_le_mul_of_nonneg_left (h y) (hd y).le

/-- The floor of the operator on nonnegative functions. -/
lemma op_ge (h : Doeblin k d c) {g : C(S, ℝ)} (hg : ∀ y, 0 ≤ g y) (x : S) :
    c * d x * pair ν d g ≤ op ν k g x := by
  rw [pair_apply, op_apply, ← integral_const_mul]
  refine integral_mono ((integrable_pair ν d g).const_mul _)
    (integrable_compact ν (continuous_fiber k g x)) fun y => ?_
  show c * d x * (d y * g y) ≤ k (x, y) * g y
  have h1 := mul_le_mul_of_nonneg_right (h.lower x y) (hg y)
  linarith

/-- The ceiling of the operator on nonnegative functions. -/
lemma op_le (h : Doeblin k d c) {g : C(S, ℝ)} (hg : ∀ y, 0 ≤ g y) (x : S) :
    op ν k g x ≤ d x * pair ν d g := by
  rw [pair_apply, op_apply, ← integral_const_mul]
  refine integral_mono (integrable_compact ν (continuous_fiber k g x))
    ((integrable_pair ν d g).const_mul _) fun y => ?_
  show k (x, y) * g y ≤ d x * (d y * g y)
  have h1 := mul_le_mul_of_nonneg_right (h.upper x y) (hg y)
  linarith

/-! ## The iterates and the bounds on their ratio -/

variable (k d c)

/-- The iterates of the operator on `d`. -/
def w (j : ℕ) : C(S, ℝ) := (opL ν k)^[j] d

lemma w_zero : w ν k d 0 = d := rfl

lemma w_succ (j : ℕ) : w ν k d (j + 1) = opL ν k (w ν k d j) :=
  Function.iterate_succ_apply' _ _ _

/-- The pairing of the iterates with `d`. -/
def s (j : ℕ) : ℝ := pair ν d (w ν k d j)

/-- The ratio of successive pairings. -/
def L (j : ℕ) : ℝ := s ν k d (j + 1) / s ν k d j

/-- The lower bound on the ratio of successive iterates. -/
def lo : ℕ → ℝ
  | 0 => c * s ν k d 0
  | j + 1 => (1 - c) * lo j + c * L ν k d j

/-- The upper bound on the ratio of successive iterates. -/
def hi : ℕ → ℝ
  | 0 => s ν k d 0
  | j + 1 => (1 - c) * hi j + c * L ν k d j

lemma lo_succ (j : ℕ) : lo ν k d c (j + 1) = (1 - c) * lo ν k d c j + c * L ν k d j := rfl

lemma hi_succ (j : ℕ) : hi ν k d c (j + 1) = (1 - c) * hi ν k d c j + c * L ν k d j := rfl

/-- **The two bounds approach each other geometrically.** -/
lemma hi_sub_lo (j : ℕ) : hi ν k d c j - lo ν k d c j = (1 - c) ^ (j + 1) * s ν k d 0 := by
  induction j with
  | zero =>
    show s ν k d 0 - c * s ν k d 0 = _
    ring
  | succ j ih =>
    rw [hi_succ, lo_succ, pow_succ]
    have : (1 - c) * hi ν k d c j + c * L ν k d j - ((1 - c) * lo ν k d c j + c * L ν k d j) =
        (1 - c) * (hi ν k d c j - lo ν k d c j) := by ring
    rw [this, ih]
    ring

variable {k d c}

lemma w_pos (h : Doeblin k d c) (j : ℕ) : ∀ x, 0 < w ν k d j x := by
  induction j with
  | zero => exact h.d_pos
  | succ j ih =>
    intro x
    rw [w_succ]
    exact lt_of_lt_of_le (mul_pos (mul_pos h.c_pos (h.d_pos x)) (pair_pos ν h.d_pos ih))
      (op_ge ν h (fun y => (ih y).le) x)

lemma s_pos (h : Doeblin k d c) (j : ℕ) : 0 < s ν k d j := pair_pos ν h.d_pos (w_pos ν h j)

/-- The next iterate is below `d` times the pairing. -/
lemma w_succ_le (h : Doeblin k d c) (j : ℕ) (x : S) : w ν k d (j + 1) x ≤ d x * s ν k d j := by
  rw [w_succ]
  exact op_le ν h (fun y => (w_pos ν h j y).le) x

/-- The next iterate is above `c d` times the pairing. -/
lemma w_succ_ge (h : Doeblin k d c) (j : ℕ) (x : S) : c * d x * s ν k d j ≤ w ν k d (j + 1) x := by
  rw [w_succ]
  exact op_ge ν h (fun y => (w_pos ν h j y).le) x

/-- **The ratio of successive iterates lies between `lo j` and `hi j`.** -/
lemma invariant (h : Doeblin k d c) (j : ℕ) :
    ∀ x, lo ν k d c j * w ν k d j x ≤ w ν k d (j + 1) x ∧
      w ν k d (j + 1) x ≤ hi ν k d c j * w ν k d j x := by
  induction j with
  | zero =>
    intro x
    have h1 := w_succ_ge ν h 0 x
    have h2 := w_succ_le ν h 0 x
    rw [w_zero] at *
    constructor
    · show c * s ν k d 0 * d x ≤ _
      linarith
    · show _ ≤ s ν k d 0 * d x
      linarith
  | succ j ih =>
    intro x
    have hsj := s_pos ν h j
    have hW := w_pos ν h (j + 1) x
    have hup := w_succ_le ν h j x
    -- the part of the next iterate above the lower bound
    have hu : ∀ y, 0 ≤ (w ν k d (j + 1) - lo ν k d c j • w ν k d j) y := fun y => by
      show 0 ≤ w ν k d (j + 1) y - lo ν k d c j * w ν k d j y
      linarith [(ih y).1]
    have hopu : op ν k (w ν k d (j + 1) - lo ν k d c j • w ν k d j) x =
        w ν k d (j + 2) x - lo ν k d c j * w ν k d (j + 1) x := by
      rw [← opL_apply, map_sub, map_smul, ← w_succ, ← w_succ]
      rfl
    have hpu : pair ν d (w ν k d (j + 1) - lo ν k d c j • w ν k d j) =
        s ν k d (j + 1) - lo ν k d c j * s ν k d j := by
      rw [map_sub, map_smul]
      rfl
    -- the part of the next iterate below the upper bound
    have hv : ∀ y, 0 ≤ (hi ν k d c j • w ν k d j - w ν k d (j + 1)) y := fun y => by
      show 0 ≤ hi ν k d c j * w ν k d j y - w ν k d (j + 1) y
      linarith [(ih y).2]
    have hopv : op ν k (hi ν k d c j • w ν k d j - w ν k d (j + 1)) x =
        hi ν k d c j * w ν k d (j + 1) x - w ν k d (j + 2) x := by
      rw [← opL_apply, map_sub, map_smul, ← w_succ, ← w_succ]
      rfl
    have hpv : pair ν d (hi ν k d c j • w ν k d j - w ν k d (j + 1)) =
        hi ν k d c j * s ν k d j - s ν k d (j + 1) := by
      rw [map_sub, map_smul]
      rfl
    have e1 : s ν k d (j + 1) = L ν k d j * s ν k d j := by
      unfold L
      field_simp
    have hLlo : 0 ≤ L ν k d j - lo ν k d c j := by
      have h1 := pair_nonneg ν h.d_pos hu
      rw [hpu, e1] at h1
      have h2 : 0 ≤ (L ν k d j - lo ν k d c j) * s ν k d j := by linarith
      exact nonneg_of_mul_nonneg_left h2 hsj
    have hhiL : 0 ≤ hi ν k d c j - L ν k d j := by
      have h1 := pair_nonneg ν h.d_pos hv
      rw [hpv, e1] at h1
      have h2 : 0 ≤ (hi ν k d c j - L ν k d j) * s ν k d j := by linarith
      exact nonneg_of_mul_nonneg_left h2 hsj
    constructor
    · have h1 := op_ge ν h hu x
      rw [hopu, hpu, e1] at h1
      have h3 := mul_le_mul_of_nonneg_left hup hLlo
      have h4 := mul_le_mul_of_nonneg_left h3 h.c_pos.le
      rw [lo_succ]
      have e2 : c * d x * (L ν k d j * s ν k d j - lo ν k d c j * s ν k d j) =
          c * ((L ν k d j - lo ν k d c j) * (d x * s ν k d j)) := by ring
      have e3 : ((1 - c) * lo ν k d c j + c * L ν k d j) * w ν k d (j + 1) x =
          lo ν k d c j * w ν k d (j + 1) x +
            c * ((L ν k d j - lo ν k d c j) * w ν k d (j + 1) x) := by ring
      rw [e2] at h1
      rw [e3]
      linarith
    · have h1 := op_ge ν h hv x
      rw [hopv, hpv, e1] at h1
      have h3 := mul_le_mul_of_nonneg_left hup hhiL
      have h4 := mul_le_mul_of_nonneg_left h3 h.c_pos.le
      rw [hi_succ]
      have e2 : c * d x * (hi ν k d c j * s ν k d j - L ν k d j * s ν k d j) =
          c * ((hi ν k d c j - L ν k d j) * (d x * s ν k d j)) := by ring
      have e3 : ((1 - c) * hi ν k d c j + c * L ν k d j) * w ν k d (j + 1) x =
          hi ν k d c j * w ν k d (j + 1) x -
            c * ((hi ν k d c j - L ν k d j) * w ν k d (j + 1) x) := by ring
      rw [e2] at h1
      rw [e3]
      linarith

/-! ## The normalised iterates converge -/

/-- The bounds on the ratio hold for the pairings as well. -/
lemma s_bounds (h : Doeblin k d c) (j : ℕ) :
    lo ν k d c j * s ν k d j ≤ s ν k d (j + 1) ∧ s ν k d (j + 1) ≤ hi ν k d c j * s ν k d j := by
  have inv := invariant ν h j
  constructor
  · have h1 := pair_mono ν h.d_pos (g := lo ν k d c j • w ν k d j) (g' := w ν k d (j + 1))
      fun y => (inv y).1
    rw [map_smul] at h1
    exact h1
  · have h1 := pair_mono ν h.d_pos (g := w ν k d (j + 1)) (g' := hi ν k d c j • w ν k d j)
      fun y => (inv y).2
    rw [map_smul] at h1
    exact h1

lemma s_succ_ge (h : Doeblin k d c) (j : ℕ) : c * s ν k d 0 * s ν k d j ≤ s ν k d (j + 1) := by
  have h1 := pair_mono ν h.d_pos (g := (c * s ν k d j) • d) (g' := w ν k d (j + 1)) fun y => by
    show c * s ν k d j * d y ≤ w ν k d (j + 1) y
    linarith [w_succ_ge ν h j y]
  rw [map_smul] at h1
  have e : (c * s ν k d j) • pair ν d d = c * s ν k d 0 * s ν k d j := by
    show c * s ν k d j * s ν k d 0 = _
    ring
  rw [e] at h1
  exact h1

/-- The iterates are bounded by their pairings, uniformly in the step. -/
lemma w_le (h : Doeblin k d c) (j : ℕ) (x : S) :
    w ν k d j x * (c * s ν k d 0) ≤ ‖d‖ * s ν k d j := by
  have hdx : d x ≤ ‖d‖ := (le_abs_self _).trans (d.norm_coe_le_norm x)
  have hs0 := s_pos ν h 0
  cases j with
  | zero =>
    rw [w_zero]
    nlinarith [mul_le_mul_of_nonneg_right hdx hs0.le,
      mul_nonneg (mul_nonneg (h.d_pos x).le hs0.le) (sub_nonneg.mpr h.c_le)]
  | succ j =>
    have a1 : w ν k d (j + 1) x ≤ ‖d‖ * s ν k d j :=
      (w_succ_le ν h j x).trans (mul_le_mul_of_nonneg_right hdx (s_pos ν h j).le)
    have a2 := mul_le_mul_of_nonneg_right a1 (mul_nonneg h.c_pos.le hs0.le)
    have a3 := mul_le_mul_of_nonneg_left (s_succ_ge ν h j) (norm_nonneg d)
    nlinarith

variable (k d)

/-- The normalised iterates: `w_j / ∫ d w_j`. -/
def nw (j : ℕ) : C(S, ℝ) := (s ν k d j)⁻¹ • w ν k d j

variable {k d}

/-- **The normalised iterates move by a geometric amount.** -/
lemma abs_nw_sub_le (h : Doeblin k d c) (j : ℕ) (x : S) :
    |nw ν k d (j + 1) x - nw ν k d j x| ≤
      (1 - c) * s ν k d 0 * ‖d‖ / (c * s ν k d 0) ^ 2 * (1 - c) ^ j := by
  have hσ := s_pos ν h j
  have hσ' := s_pos ν h (j + 1)
  have hs0 := s_pos ν h 0
  have hW := w_pos ν h j x
  have hq : 0 < c * s ν k d 0 := mul_pos h.c_pos hs0
  have inv := invariant ν h j x
  have sb := s_bounds ν h j
  have hΔ := hi_sub_lo ν k d c j
  have hΔ0 : 0 ≤ hi ν k d c j - lo ν k d c j := by
    rw [hΔ]
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr h.c_le) _) hs0.le
  -- the numerator
  have hnum : |w ν k d (j + 1) x * s ν k d j - w ν k d j x * s ν k d (j + 1)| ≤
      (hi ν k d c j - lo ν k d c j) * (w ν k d j x * s ν k d j) := by
    rw [abs_le]
    constructor
    · have a := mul_le_mul_of_nonneg_right inv.1 hσ.le
      have b := mul_le_mul_of_nonneg_left sb.2 hW.le
      nlinarith
    · have a := mul_le_mul_of_nonneg_right inv.2 hσ.le
      have b := mul_le_mul_of_nonneg_left sb.1 hW.le
      nlinarith
  have hWq := w_le ν h j x
  have hσq := s_succ_ge ν h j
  have key : w ν k d j x * (c * s ν k d 0) ^ 2 ≤ ‖d‖ * s ν k d (j + 1) := by
    have a := mul_le_mul_of_nonneg_right hWq hq.le
    have b := mul_le_mul_of_nonneg_left hσq (norm_nonneg d)
    nlinarith
  have key1 : w ν k d j x ≤ ‖d‖ / (c * s ν k d 0) ^ 2 * s ν k d (j + 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hq 2)]
    exact key
  have key2 : w ν k d j x * s ν k d j ≤
      ‖d‖ / (c * s ν k d 0) ^ 2 * (s ν k d (j + 1) * s ν k d j) := by
    have := mul_le_mul_of_nonneg_right key1 hσ.le
    linarith
  have e : (s ν k d (j + 1))⁻¹ * w ν k d (j + 1) x - (s ν k d j)⁻¹ * w ν k d j x =
      (w ν k d (j + 1) x * s ν k d j - w ν k d j x * s ν k d (j + 1)) /
        (s ν k d (j + 1) * s ν k d j) := by
    field_simp
  show |(s ν k d (j + 1))⁻¹ * w ν k d (j + 1) x - (s ν k d j)⁻¹ * w ν k d j x| ≤ _
  rw [e, abs_div, abs_of_pos (mul_pos hσ' hσ), div_le_iff₀ (mul_pos hσ' hσ)]
  calc |w ν k d (j + 1) x * s ν k d j - w ν k d j x * s ν k d (j + 1)|
      ≤ (hi ν k d c j - lo ν k d c j) * (w ν k d j x * s ν k d j) := hnum
    _ ≤ (hi ν k d c j - lo ν k d c j) *
          (‖d‖ / (c * s ν k d 0) ^ 2 * (s ν k d (j + 1) * s ν k d j)) :=
        mul_le_mul_of_nonneg_left key2 hΔ0
    _ = (1 - c) * s ν k d 0 * ‖d‖ / (c * s ν k d 0) ^ 2 * (1 - c) ^ j *
          (s ν k d (j + 1) * s ν k d j) := by
        rw [hΔ]
        ring

lemma dist_nw_le (h : Doeblin k d c) (j : ℕ) :
    dist (nw ν k d j) (nw ν k d (j + 1)) ≤
      (1 - c) * s ν k d 0 * ‖d‖ / (c * s ν k d 0) ^ 2 * (1 - c) ^ j := by
  have hs0 := s_pos ν h 0
  have hC : 0 ≤ (1 - c) * s ν k d 0 * ‖d‖ / (c * s ν k d 0) ^ 2 * (1 - c) ^ j :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr h.c_le) hs0.le) (norm_nonneg d))
      (sq_nonneg _)) (pow_nonneg (sub_nonneg.mpr h.c_le) _)
  rw [dist_eq_norm, ContinuousMap.norm_le _ hC]
  intro x
  rw [Real.norm_eq_abs]
  show |nw ν k d j x - nw ν k d (j + 1) x| ≤ _
  rw [abs_sub_comm]
  exact abs_nw_sub_le ν h j x

/-- **A positive kernel with a Doeblin floor has a positive continuous eigenfunction.** -/
theorem exists_pos_eigenfunction (h : Doeblin k d c) :
    ∃ (Ω : C(S, ℝ)) (lam : ℝ), 0 < lam ∧ (∀ x, 0 < Ω x) ∧
      ∀ x, ∫ y, k (x, y) * Ω y ∂ν = lam * Ω x := by
  have hr : 1 - c < 1 := by linarith [h.c_pos]
  have hcauchy : CauchySeq (nw ν k d) := cauchySeq_of_le_geometric (1 - c) _ hr (dist_nw_le ν h)
  obtain ⟨Ω, hΩ⟩ := cauchySeq_tendsto_of_complete hcauchy
  -- the pairing of the limit is one
  have hp1 : ∀ j, pair ν d (nw ν k d j) = 1 := fun j => by
    show pair ν d ((s ν k d j)⁻¹ • w ν k d j) = 1
    rw [map_smul]
    exact inv_mul_cancel₀ (s_pos ν h j).ne'
  have hpΩ : pair ν d Ω = 1 := by
    have t := ((pair ν d).continuous.tendsto Ω).comp hΩ
    exact tendsto_nhds_unique t (tendsto_const_nhds.congr fun j => (hp1 j).symm)
  -- the limit is nonnegative
  have heval : ∀ x, Tendsto (fun j => nw ν k d j x) atTop (𝓝 (Ω x)) := fun x =>
    ((continuous_eval_const x).tendsto Ω).comp hΩ
  have hΩ0 : ∀ x, 0 ≤ Ω x := fun x =>
    ge_of_tendsto' (heval x) fun j => (mul_pos (inv_pos.mpr (s_pos ν h j)) (w_pos ν h j x)).le
  -- the operator on the normalised iterates
  have hop : ∀ j, opC ν k (nw ν k d j) = L ν k d j • nw ν k d (j + 1) := fun j => by
    show opL ν k ((s ν k d j)⁻¹ • w ν k d j) = L ν k d j • ((s ν k d (j + 1))⁻¹ • w ν k d (j + 1))
    rw [map_smul, ← w_succ, smul_smul]
    congr 1
    unfold L
    have h1 := (s_pos ν h j).ne'
    have h2 := (s_pos ν h (j + 1)).ne'
    field_simp
  have hL : ∀ j, L ν k d j = pair ν d (opC ν k (nw ν k d j)) := fun j => by
    rw [hop, map_smul, hp1]
    simp
  have hLt : Tendsto (L ν k d) atTop (𝓝 (pair ν d (opC ν k Ω))) := by
    have t := (((pair ν d).continuous.comp (opC ν k).continuous).tendsto Ω).comp hΩ
    exact t.congr fun j => (hL j).symm
  have hshift : Tendsto (fun j => nw ν k d (j + 1)) atTop (𝓝 Ω) :=
    hΩ.comp (tendsto_add_atTop_nat 1)
  have h1 : Tendsto (fun j => L ν k d j • nw ν k d (j + 1)) atTop
      (𝓝 (pair ν d (opC ν k Ω) • Ω)) := hLt.smul hshift
  have h2 : Tendsto (fun j => opC ν k (nw ν k d j)) atTop (𝓝 (opC ν k Ω)) :=
    ((opC ν k).continuous.tendsto Ω).comp hΩ
  have heq : opC ν k Ω = pair ν d (opC ν k Ω) • Ω :=
    tendsto_nhds_unique h2 (h1.congr fun j => (hop j).symm)
  -- positivity
  have hopΩ : ∀ x, c * d x ≤ op ν k Ω x := fun x => by
    have h3 := op_ge ν h hΩ0 x
    rw [hpΩ, mul_one] at h3
    exact h3
  have hoppos : ∀ x, 0 < op ν k Ω x := fun x =>
    lt_of_lt_of_le (mul_pos h.c_pos (h.d_pos x)) (hopΩ x)
  have hlam : 0 < pair ν d (opC ν k Ω) := pair_pos ν h.d_pos (g := opC ν k Ω) hoppos
  have hval : ∀ x, op ν k Ω x = pair ν d (opC ν k Ω) * Ω x := fun x =>
    congrArg (fun f : C(S, ℝ) => f x) heq
  refine ⟨Ω, pair ν d (opC ν k Ω), hlam, fun x => ?_, fun x => hval x⟩
  have h4 := hoppos x
  rw [hval x] at h4
  refine lt_of_le_of_ne (hΩ0 x) fun h0 => ?_
  rw [← h0, mul_zero] at h4
  exact lt_irrefl _ h4

end YangMills.PositiveEigenfunction
