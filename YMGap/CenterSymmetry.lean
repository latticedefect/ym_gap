import YMGap.Translation

/-!
# The centre symmetry of the lattice law: a twist on one sheet (2026-11-15)

If the gauge group contains a scalar matrix `z = ω · 1`, multiply by `z` every link in the direction `a` that starts
on the hyperplane `x_a = t₀`. Those links form one sheet of the lattice, a three-dimensional slice. Every plaquette
meets the sheet in two links of opposite orientation or in none, so the Wilson energy does not change; the product
of left-invariant measures does not change either. So the lattice law is invariant, at every coupling and on every
lattice. This is an exact Ward identity of the Wilson measure. It is not a gauge transformation: a loop that
crosses the sheet with net crossing number `n` is multiplied by `ωⁿ`.

## What is here

* `IsScalar z ω`: the group element `z` is the scalar matrix `ω · 1`; such a `z` commutes with the whole group.
* `centerTwist z a t₀`: the twist of a configuration on the sheet.
* `plaquette_centerTwist`, **`wilsonEnergy_centerTwist`**: the Wilson energy is invariant.
* `measurePreserving_centerTwist`, **`integral_wilsonLaw_centerTwist`**: expectations under `wilsonLaw` are
  invariant under the twist, for every real `β`, for a probability `haar` invariant under left multiplication.
* `crossing a t₀ γ`: the net number of times a path crosses the sheet.
* **`wilsonLoop_centerTwist`**: the Wilson loop along `γ` is multiplied by `ω ^ crossing a t₀ γ`.
* **`integral_wilsonLoop_eq_zero_of_crossing`**: if `ω ^ crossing a t₀ γ ≠ 1`, the Wilson loop along `γ` has
  expectation zero, at every `β`.
* `polyakovLine x a`: the straight closed path that winds once around the torus in the direction `a`;
  `isLoop_polyakovLine`, `crossing_polyakovLine`: it is a loop and it crosses the sheet through `x` once.
* **`integral_polyakovLine_eq_zero`**: for `ω ≠ 1` the Polyakov loop has expectation zero at every `β`, on every
  lattice.

## What it is and is not

In a time direction the twist commutes with the time translations and with the reflection, so it acts on the
reflection inner product: the space of states of a spatial torus splits into sectors labelled by the powers of `ω`
(the electric flux sectors), and the trace of the transfer operator with the twist inserted is the partition
function with twisted boundary conditions. Those statements are not formalised here. Nothing here bounds a
Wilson loop that does not wind: the area law is a statement about how fast the twisted and untwisted partition
functions approach each other, and that is open.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory
open scoped BigOperators

variable {g : GaugeGroup} {l : ℕ+}

/-! ## Scalar elements of the group -/

/-- The group element `z` is the scalar matrix `ω · 1`. -/
def IsScalar (z : g.image) (ω : ℂ) : Prop :=
  z.val.val = ω • (1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)

namespace IsScalar

variable {z w : g.image} {ω ω' : ℂ}

/-- A scalar element commutes with every element of the group. -/
lemma central (hz : IsScalar z ω) (h : g.image) : z * h = h * z := by
  apply Subtype.ext
  apply Subtype.ext
  show z.val.val * h.val.val = h.val.val * z.val.val
  rw [hz, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

lemma commute (hz : IsScalar z ω) (h : g.image) : Commute z h := hz.central h

lemma one : IsScalar (1 : g.image) 1 := by
  show ((1 : g.image).val.val) = (1 : ℂ) • (1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)
  rw [one_smul]
  rfl

lemma mul (hz : IsScalar z ω) (hw : IsScalar w ω') : IsScalar (z * w) (ω * ω') := by
  show z.val.val * w.val.val = (ω * ω') • (1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)
  rw [hz, hw, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]

lemma ne_zero (hz : IsScalar z ω) : ω ≠ 0 := by
  intro h0
  have h1 : (z⁻¹ * z).val.val = (z⁻¹).val.val * z.val.val := rfl
  rw [inv_mul_cancel, hz, h0, zero_smul, Matrix.mul_zero] at h1
  exact one_ne_zero (α := Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) h1

lemma inv (hz : IsScalar z ω) : IsScalar z⁻¹ ω⁻¹ := by
  have h1 : (z⁻¹ * z).val.val = (z⁻¹).val.val * z.val.val := rfl
  rw [inv_mul_cancel, hz, Matrix.mul_smul, Matrix.mul_one] at h1
  have h2 : (1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) = ω • (z⁻¹).val.val := h1
  show (z⁻¹).val.val = ω⁻¹ • (1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)
  rw [h2, smul_smul, inv_mul_cancel₀ hz.ne_zero, one_smul]

lemma zpow (hz : IsScalar z ω) (n : ℤ) : IsScalar (z ^ n) (ω ^ n) := by
  induction n using Int.induction_on with
  | zero => simpa using (one : IsScalar (1 : g.image) 1)
  | succ k ih =>
    rw [zpow_add_one, zpow_add_one₀ hz.ne_zero]
    exact ih.mul hz
  | pred k ih =>
    rw [zpow_sub_one, zpow_sub_one₀ hz.ne_zero]
    exact ih.mul hz.inv

/-- The trace of a scalar element times `h` is the scalar times the trace of `h`. -/
lemma trace_mul (hz : IsScalar z ω) (h : g.image) : (z * h).val.val.trace = ω * h.val.val.trace := by
  have h1 : (z * h).val.val = z.val.val * h.val.val := rfl
  rw [h1, hz, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]

end IsScalar

/-! ## The twist on a sheet -/

/-- **The twist on the sheet** `x_a = t₀`: every link in the direction `a` that starts on the sheet is multiplied
by `z`. -/
def centerTwist (z : g.image) (a : Axis) (t₀ : ZMod l.val) (U : Configuration g l) : Configuration g l :=
  fun e => if e.2 = a ∧ e.1 a = t₀ then z * U e else U e

lemma central_cancel₁ {z : g.image} (hz : ∀ h : g.image, z * h = h * z) (A B C D : g.image) :
    (z * A) * (B * ((z * C)⁻¹ * D⁻¹)) = A * (B * (C⁻¹ * D⁻¹)) := by
  calc (z * A) * (B * ((z * C)⁻¹ * D⁻¹)) = z * (A * B * C⁻¹) * z⁻¹ * D⁻¹ := by group
    _ = (A * B * C⁻¹) * z * z⁻¹ * D⁻¹ := by rw [hz (A * B * C⁻¹)]
    _ = A * (B * (C⁻¹ * D⁻¹)) := by group

lemma central_cancel₂ {z : g.image} (hz : ∀ h : g.image, z * h = h * z) (A B C D : g.image) :
    A * ((z * B) * (C⁻¹ * (z * D)⁻¹)) = A * (B * (C⁻¹ * D⁻¹)) := by
  calc A * ((z * B) * (C⁻¹ * (z * D)⁻¹)) = A * (z * (B * C⁻¹ * D⁻¹) * z⁻¹) := by group
    _ = A * ((B * C⁻¹ * D⁻¹) * z * z⁻¹) := by rw [hz (B * C⁻¹ * D⁻¹)]
    _ = A * (B * (C⁻¹ * D⁻¹)) := by group

/-- A plaquette in two different directions does not change under the twist. -/
lemma plaquette_centerTwist {z : g.image} (hz : ∀ h : g.image, z * h = h * z) (a : Axis) (t₀ : ZMod l.val)
    (U : Configuration g l) (x : Site l) {i j : Axis} (hij : i ≠ j) :
    plaquette (centerTwist z a t₀ U) x i j = plaquette U x i j := by
  unfold plaquette centerTwist
  by_cases hi : i = a
  · have hj : j ≠ a := fun h => hij (hi.trans h.symm)
    have h3 : (x + (Pi.single j (1 : ZMod l.val) : Site l)) a = x a := by
      rw [Pi.add_apply, Pi.single_apply, if_neg (Ne.symm hj), add_zero]
    by_cases hx : x a = t₀
    · simp only [hi, hj, hx, h3, and_self, false_and, if_true, if_false]
      exact central_cancel₁ hz _ _ _ _
    · simp only [hi, hj, hx, h3, and_false, false_and, if_false]
  · by_cases hj : j = a
    · have h2 : (x + (Pi.single i (1 : ZMod l.val) : Site l)) a = x a := by
        rw [Pi.add_apply, Pi.single_apply, if_neg (Ne.symm hi), add_zero]
      by_cases hx : x a = t₀
      · simp only [hi, hj, hx, h2, and_self, false_and, if_true, if_false]
        exact central_cancel₂ hz _ _ _ _
      · simp only [hi, hj, hx, h2, and_false, false_and, if_false]
    · simp only [hi, hj, false_and, if_false]

/-- **The Wilson energy is invariant under the twist.** -/
theorem wilsonEnergy_centerTwist {z : g.image} (hz : ∀ h : g.image, z * h = h * z) (a : Axis)
    (t₀ : ZMod l.val) (U : Configuration g l) :
    wilsonEnergy (centerTwist z a t₀ U) = wilsonEnergy U := by
  unfold wilsonEnergy
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [plaquette_centerTwist hz a t₀ U p.1 (ne_of_lt p.2.property)]

/-- The twist preserves the product of left-invariant measures. -/
theorem measurePreserving_centerTwist (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] (z : g.image) (a : Axis) (t₀ : ZMod l.val) :
    MeasurePreserving (centerTwist (l := l) z a t₀) (Measure.pi fun _ : Site l × Axis => haar)
      (Measure.pi fun _ : Site l × Axis => haar) := by
  have h := measurePreserving_pi (fun _ : Site l × Axis => haar) (fun _ : Site l × Axis => haar)
    (f := fun e : Site l × Axis => if e.2 = a ∧ e.1 a = t₀ then (fun u : g.image => z * u) else id)
    (fun e => by
      split_ifs
      · exact measurePreserving_mul_left haar z
      · exact MeasurePreserving.id _)
  have hfun : centerTwist (l := l) z a t₀
      = fun (U : Configuration g l) (e : Site l × Axis) =>
        (if e.2 = a ∧ e.1 a = t₀ then (fun u : g.image => z * u) else id) (U e) := by
    funext U e
    unfold centerTwist
    split_ifs <;> rfl
  rw [hfun]
  exact h

/-- **Expectations under the lattice law are invariant under the twist**, at every coupling. -/
theorem integral_wilsonLaw_centerTwist (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] {z : g.image} (hz : ∀ h : g.image, z * h = h * z) (a : Axis) (t₀ : ZMod l.val)
    (H : Configuration g l → ℂ) (hH : Measurable H) :
    ∫ U : Configuration g l, H (centerTwist z a t₀ U) ∂wilsonLaw g l β haar
      = ∫ U : Configuration g l, H U ∂wilsonLaw g l β haar :=
  integral_wilsonLaw_comp β haar (centerTwist z a t₀) (measurePreserving_centerTwist haar z a t₀)
    (wilsonEnergy_centerTwist hz a t₀) H hH

/-! ## Loops crossing the sheet -/

/-- The signed crossing of the sheet `x_a = t₀` by one step: `+1` forward, `−1` backward, `0` if the step does not
run along a link of the sheet. -/
def stepCrossing (a : Axis) (t₀ : ZMod l.val) (s : Step l) : ℤ :=
  if s.axis = a ∧ s.site a = t₀ then (if s.forward then 1 else -1) else 0

/-- **The net crossing number** of the sheet by a path. -/
def crossing (a : Axis) (t₀ : ZMod l.val) (γ : List (Step l)) : ℤ := (γ.map (stepCrossing a t₀)).sum

@[simp] lemma crossing_nil (a : Axis) (t₀ : ZMod l.val) : crossing a t₀ ([] : List (Step l)) = 0 := rfl

@[simp] lemma crossing_cons (a : Axis) (t₀ : ZMod l.val) (s : Step l) (γ : List (Step l)) :
    crossing a t₀ (s :: γ) = stepCrossing a t₀ s + crossing a t₀ γ := by
  simp [crossing]

lemma transport_centerTwist {z : g.image} (hz : ∀ h : g.image, z * h = h * z) (a : Axis) (t₀ : ZMod l.val)
    (U : Configuration g l) (s : Step l) :
    s.transport (centerTwist z a t₀ U) = z ^ (stepCrossing a t₀ s) * s.transport U := by
  unfold Step.transport centerTwist stepCrossing Step.link
  by_cases hc : s.axis = a ∧ s.site a = t₀
  · by_cases hf : s.forward
    · simp only [hc, hf, and_self, if_true, zpow_one]
    · simp only [hc, hf, and_self, if_true, Bool.false_eq_true, if_false, zpow_neg, zpow_one, mul_inv_rev]
      have h1 : ∀ u : g.image, u⁻¹ * z⁻¹ = z⁻¹ * u⁻¹ := fun u => by
        rw [← mul_inv_rev, ← mul_inv_rev, hz]
      exact h1 _
  · simp only [hc, if_false, zpow_zero, one_mul]

/-- **The holonomy along a path is multiplied by `z` to the net crossing number.** -/
theorem holonomy_centerTwist {z : g.image} (hz : ∀ h : g.image, z * h = h * z) (a : Axis) (t₀ : ZMod l.val)
    (U : Configuration g l) :
    ∀ γ : List (Step l), holonomy (centerTwist z a t₀ U) γ = z ^ (crossing a t₀ γ) * holonomy U γ
  | [] => by simp [holonomy]
  | s :: γ => by
      have hcomm : Commute (z ^ (crossing a t₀ γ)) (s.transport U) :=
        (show Commute z (s.transport U) from hz _).zpow_left _
      simp only [holonomy, crossing_cons]
      rw [transport_centerTwist hz, holonomy_centerTwist hz a t₀ U γ, zpow_add]
      calc z ^ stepCrossing a t₀ s * s.transport U * (z ^ crossing a t₀ γ * holonomy U γ)
          = z ^ stepCrossing a t₀ s * (s.transport U * z ^ crossing a t₀ γ) * holonomy U γ := by group
        _ = z ^ stepCrossing a t₀ s * (z ^ crossing a t₀ γ * s.transport U) * holonomy U γ := by
            rw [hcomm.eq]
        _ = z ^ stepCrossing a t₀ s * z ^ crossing a t₀ γ * (s.transport U * holonomy U γ) := by group

/-- **The Wilson loop along a path is multiplied by `ω` to the net crossing number.** -/
theorem wilsonLoop_centerTwist {z : g.image} {ω : ℂ} (hz : IsScalar z ω) (a : Axis) (t₀ : ZMod l.val)
    (U : Configuration g l) (γ : List (Step l)) :
    wilsonLoop (centerTwist z a t₀ U) γ = ω ^ (crossing a t₀ γ) * wilsonLoop U γ := by
  unfold wilsonLoop
  rw [holonomy_centerTwist hz.central, (hz.zpow _).trace_mul, mul_div_assoc]

/-- The expectation of a Wilson loop is its own multiple by `ω` to the net crossing number. -/
theorem integral_wilsonLoop_eq_zpow_mul (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] {z : g.image} {ω : ℂ} (hz : IsScalar z ω) (a : Axis) (t₀ : ZMod l.val)
    (γ : List (Step l)) :
    ∫ U : Configuration g l, wilsonLoop U γ ∂wilsonLaw g l β haar
      = ω ^ (crossing a t₀ γ) * ∫ U : Configuration g l, wilsonLoop U γ ∂wilsonLaw g l β haar := by
  have h := integral_wilsonLaw_centerTwist β haar hz.central a t₀ (fun U => wilsonLoop U γ)
    (continuous_wilsonLoop γ).measurable
  simp only [wilsonLoop_centerTwist hz] at h
  rw [integral_const_mul] at h
  exact h.symm

/-- **A Wilson loop whose net crossing number is not trivial for `ω` has expectation zero**, at every coupling. -/
theorem integral_wilsonLoop_eq_zero_of_crossing (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] {z : g.image} {ω : ℂ} (hz : IsScalar z ω) (a : Axis) (t₀ : ZMod l.val)
    (γ : List (Step l)) (hω : ω ^ (crossing a t₀ γ) ≠ 1) :
    ∫ U : Configuration g l, wilsonLoop U γ ∂wilsonLaw g l β haar = 0 := by
  have h := integral_wilsonLoop_eq_zpow_mul β haar hz a t₀ γ
  have h1 : (1 - ω ^ (crossing a t₀ γ)) * ∫ U : Configuration g l, wilsonLoop U γ ∂wilsonLaw g l β haar = 0 := by
    rw [sub_mul, one_mul, ← h, sub_self]
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact absurd (sub_eq_zero.mp h2).symm hω
  · exact h2

/-! ## The Polyakov loop -/

/-- The step of the straight line through `x` in the direction `a`, at height `k`. -/
def polyakovStep (x : Site l) (a : Axis) (k : ℕ) : Step l :=
  ⟨x + Pi.single a (k : ZMod l.val), a, true⟩

/-- **The Polyakov line**: the straight path from `x` in the direction `a` that winds once around the torus. -/
def polyakovLine (x : Site l) (a : Axis) : List (Step l) := (List.range l.val).map (polyakovStep x a)

lemma isPath_polyakov_range' (x : Site l) (a : Axis) :
    ∀ (n m : ℕ), IsPath (x + Pi.single a (m : ZMod l.val)) ((List.range' m n).map (polyakovStep x a))
      (x + Pi.single a ((m + n : ℕ) : ZMod l.val))
  | 0, m => by simp [IsPath]
  | n + 1, m => by
      rw [List.range'_succ, List.map_cons]
      refine ⟨?_, ?_⟩
      · simp [polyakovStep, Step.src]
      · have h := isPath_polyakov_range' x a n (m + 1)
        have e1 : (polyakovStep x a m).tgt = x + Pi.single a ((m + 1 : ℕ) : ZMod l.val) := by
          simp only [polyakovStep, Step.tgt, if_true, Nat.cast_add, Nat.cast_one, Pi.single_add]
          abel
        have e2 : m + 1 + n = m + (n + 1) := by omega
        rw [e1, ← e2]
        exact h

/-- The Polyakov line is a loop. -/
lemma isLoop_polyakovLine (x : Site l) (a : Axis) : IsLoop (polyakovLine x a) := by
  refine ⟨x, ?_⟩
  have h := isPath_polyakov_range' x a l.val 0
  simp only [Nat.cast_zero, Pi.single_zero, add_zero, zero_add, ZMod.natCast_self] at h
  unfold polyakovLine
  rw [List.range_eq_range']
  exact h

/-- The Polyakov line through `x` crosses the sheet through `x` once. -/
lemma crossing_polyakovLine (x : Site l) (a : Axis) : crossing a (x a) (polyakovLine x a) = 1 := by
  haveI : NeZero l.val := ⟨l.pos.ne'⟩
  have hstep : ∀ k ∈ List.range l.val,
      stepCrossing a (x a) (polyakovStep x a k) = if k = 0 then (1 : ℤ) else 0 := by
    intro k hk
    have hk' : k < l.val := List.mem_range.mp hk
    have hsite : (x + (Pi.single a (k : ZMod l.val) : Site l)) a = x a + (k : ZMod l.val) := by
      rw [Pi.add_apply, Pi.single_eq_same]
    have hiff : (x a + (k : ZMod l.val) = x a) ↔ k = 0 := by
      rw [add_eq_left, ZMod.natCast_eq_zero_iff]
      constructor
      · intro hdvd
        exact Nat.eq_zero_of_dvd_of_lt hdvd hk'
      · rintro rfl
        exact dvd_zero _
    unfold stepCrossing polyakovStep
    simp only [true_and, if_true]
    rw [hsite]
    by_cases hk0 : k = 0
    · rw [if_pos (hiff.mpr hk0), if_pos hk0]
    · rw [if_neg (fun h => hk0 (hiff.mp h)), if_neg hk0]
  unfold crossing polyakovLine
  rw [List.map_map, List.map_congr_left (fun k hk => by simpa using hstep k hk)]
  obtain ⟨n, hn⟩ : ∃ n, l.val = n + 1 := Nat.exists_eq_succ_of_ne_zero l.pos.ne'
  rw [hn, List.range_eq_range', List.range'_succ, List.map_cons, List.sum_cons, if_pos rfl]
  have hzero : ((List.range' (0 + 1) n).map fun k : ℕ => if k = 0 then (1 : ℤ) else 0).sum = 0 := by
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
    have hk1 : 1 ≤ k := by
      have := (List.mem_range'_1.mp hk).1
      omega
    rw [if_neg (by omega)]
  rw [hzero, add_zero]

/-- **The Polyakov loop has expectation zero at every coupling**, if the gauge group contains a scalar matrix
`ω · 1` with `ω ≠ 1`. -/
theorem integral_polyakovLine_eq_zero (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] {z : g.image} {ω : ℂ} (hz : IsScalar z ω) (hω : ω ≠ 1) (x : Site l) (a : Axis) :
    ∫ U : Configuration g l, wilsonLoop U (polyakovLine x a) ∂wilsonLaw g l β haar = 0 := by
  refine integral_wilsonLoop_eq_zero_of_crossing β haar hz a (x a) (polyakovLine x a) ?_
  rw [crossing_polyakovLine, zpow_one]
  exact hω

end YangMills
