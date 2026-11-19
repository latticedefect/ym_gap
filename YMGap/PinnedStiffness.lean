import YMGap.TwistedTrace

/-!
# The stiffness of a pinned cell of the lattice law, and its starting bound (2026-11-17)

Tom, 2026-11-17, on the block start: "you're not looking at their openAI side"; then, on writing the Yang–Mills
stiffness of a pinned cell: "Yes, write it".

## Where this comes from

OpenAI's O(3) paper gets the start of its doubling criterion with no renormalisation group
(`openai-math/preprints/The-canonical-massive-continuum-limit-of-the-two-dimensional-O3-model-October-4-2026/`
`build/sections/preliminary.tex`, Prop. "Preliminary mixing and rectangular doubling"). Its first object is the
stiffness of a pinned square: the response of the square, with its boundary spins fixed, to a slowly varying
rotation; it is the mean of the second derivative of the action less the variance of the current, and it starts at
most the bond strength, `H_Q ≤ b`. The stiffness iteration then drives it down, by a Ward identity for rotations
about axes that do not commute.

In a gauge theory a rotation of the links that is a gauge transformation costs nothing. What costs is a twist of
the plaquettes: on the plaquette `p` the holonomy is multiplied by a group element `τ p`. `TwistedTrace.lean` has
this for the powers of a scalar element (the twist of 't Hooft); here `τ p` is any element of the gauge group.
A twist of the pinned links of a cell is a twist of the plaquettes that contain them.

## What is here

* `rtr h`: the normalised real trace of a group element. `twistEnergy τ U = Σ_p (1 − rtr (τ p · plaquette))`:
  the Wilson energy with the twist `τ` on the plaquettes; `twistEnergy_one`: with no twist it is `wilsonEnergy`;
  `twistEnergy_scalar`: for the powers of a scalar element it is `twistedEnergy` of `TwistedTrace.lean`.
* `cellZ β ν τ`: the partition function of the twisted energy against a measure `ν` on the configurations.
  `pin Λ V`: the configuration whose links in `Λ` are free and whose other links are pinned at `V`; `pinnedLaw`:
  the product measure on the free links. `cellZ_torus_scalar`: with every link free and a scalar twist it is
  `twistedPartition`.
* **`stiffness β ν τ = 2 log Z(1) − log Z(τ) − log Z(τ⁻¹)`**: the second difference of the free energy in the
  twist. For a twist `exp(t a)` it is `t²` times the second derivative at `t = 0`, to leading order: the
  finite-twist form of the stiffness.
* `fieldEnergy τ = Σ_p (1 − rtr (τ p))`: the Wilson energy of the twist field itself.
* **`rtr_second_diff`**: for two elements of the group, the second difference in `τ` of `1 − rtr (τ h)` is at most
  `2 (1 − rtr τ)`. (With `B = 1 − τ`, `K = 1 − h`: twice the real part of `tr(B* B K)` is `tr((BK)* (BK)) ≥ 0`.)
  **`twistEnergy_second_diff`**: so the second difference of the twisted energy is at most twice the energy of the
  twist field, at every configuration.
* **`stiffness_le`**: for `β ≥ 0` and any probability measure `ν`, `stiffness β ν τ ≤ 2 β · fieldEnergy τ`.
  **`pinned_stiffness_le`**: in particular for every pinned cell, whatever the pins. This is the counterpart of
  `H_Q ≤ b`: the stiffness starts at most the coupling times the energy of the twist, which for a small twist
  `exp(t a)` is of order `β t² |a|²` on each twisted plaquette.

## The Ward identities, from what the record already has

Tom, 2026-11-17, on taking the Ward identity for twists next: "yes we should already have that". It is there:
`TwistedTrace.lean` (a twist of the links by a central element adds its coboundary to the twist of the action;
the partition function depends on the twist only modulo coboundaries) and `WilsonLoop.lean` (the gauge covariance
of the holonomy). They are joined to the pinned cell here, in finite form.

* **`twistEnergy_linkTwist`**, **`cellZ_pinned_coboundary`** (the central part): multiplying the twist of the
  plaquettes by a central element to the coboundary of a twist of free links does not change the partition
  function of the pinned cell, whatever the twist already there and whatever the pins.
  **`stiffness_pinned_coboundary`**, **`stiffness_pinned_coboundary_one`**: the stiffness depends on the twist only
  modulo such coboundaries, and such a coboundary has no stiffness.
* **`twistEnergy_gaugeAct`**, **`cellZ_pinned_gauge`** (the part that does not commute): a gauge transformation of
  the pins conjugates the twist, at the base point of each plaquette. **`cellZ_pinned_gauge_one`**: the free energy
  of a pinned cell depends on the pins only through their gauge class. **`stiffness_pinned_gauge`**: the stiffness
  is covariant. Where the twist and the transformation commute nothing changes; where they do not, the twist
  moves in its conjugacy class.

## What is not here

* The stiffness iteration: that the stiffness decreases with the size of the cell. In the O(3) paper the decrease
  is the second-order consequence of the Ward identity for rotations that do not commute (the factor `½` there is
  the gain). Its ingredients in finite form are the two identities above; the gain itself is not derived here.
* The infinitesimal form (the stiffness as a quadratic form on the Lie algebra). For a twist of a free link by an
  element that is not central the plaquettes are multiplied by elements that depend on the configuration, so it is
  not a twist of the plaquettes by fixed elements; only its gauge part is treated above.
* A lower bound on the stiffness, and any passage from a small stiffness to decorrelation or to the doubling
  bound. `FamilyBlockStart` is not reduced by this file, and no door uses it (since: by
  `dag/graph.jsonl` eighteen of its theorems, among them `pinned_stiffness_le`, `stiffness_le` and `cellZ_pos`, are
  used by the doors `StiffnessIteration.jointExistenceWithGap_of_iterationByGroup`,
  `MixingExponent.jointExistenceWithGap_of_mixingByGroup` and `StiffnessDoor.jointExistenceWithGap_of_pinnedMixing`).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

namespace PinnedStiffness

open MeasureTheory
open scoped BigOperators Matrix ComplexOrder

/-! ### Two unitary matrices -/

/-- The trace of `B* B` has nonnegative real part. -/
lemma trace_conjTranspose_mul_self_re_nonneg {m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ) :
    0 ≤ ((Bᴴ * B).trace).re :=
  (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self B).trace_nonneg).1

/-- **The second difference of `Re tr(T H)` in a unitary twist `T`.** For unitary `T`, `H`:
`Re tr(T H) + Re tr(T* H) − 2 Re tr H ≥ −(2m − 2 Re tr T)`. -/
lemma unitary_second_diff {m : ℕ} (T H : Matrix (Fin m) (Fin m) ℂ) (hT : Tᴴ * T = 1) (hH : H * Hᴴ = 1) :
    0 ≤ 2 * (m : ℝ) - 2 * T.trace.re - 2 * H.trace.re + (T * H).trace.re + (Tᴴ * H).trace.re := by
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin m) (Fin m) ℂ, B = 1 - T := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Matrix (Fin m) (Fin m) ℂ, K = 1 - H := ⟨_, rfl⟩
  have hKK : K + Kᴴ = K * Kᴴ := by
    simp only [hK, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, sub_mul, mul_sub, one_mul, mul_one, hH]
    abel
  have hBB : Bᴴ * B = 1 + 1 - T - Tᴴ := by
    simp only [hB, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, sub_mul, mul_sub, one_mul, mul_one, hT]
    abel
  have hconj : star ((Bᴴ * B * K).trace) = (Bᴴ * B * Kᴴ).trace := by
    rw [← Matrix.trace_conjTranspose]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.trace_mul_comm]
  have hsum : (Bᴴ * B * K).trace + star ((Bᴴ * B * K).trace) = ((B * K)ᴴ * (B * K)).trace := by
    rw [hconj, ← Matrix.trace_add, ← Matrix.mul_add, hKK, Matrix.conjTranspose_mul]
    have e : Bᴴ * B * (K * Kᴴ) = (Bᴴ * B * K) * Kᴴ := by simp only [Matrix.mul_assoc]
    rw [e, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hre : 2 * (Bᴴ * B * K).trace.re = (((B * K)ᴴ * (B * K)).trace).re := by
    rw [← hsum, Complex.add_re, Complex.star_def, Complex.conj_re]
    ring
  have hnn : 0 ≤ (Bᴴ * B * K).trace.re := by
    have := trace_conjTranspose_mul_self_re_nonneg (B * K)
    linarith
  have hexp : (Bᴴ * B * K).trace
      = 2 * (m : ℂ) - T.trace - Tᴴ.trace - 2 * H.trace + (T * H).trace + (Tᴴ * H).trace := by
    rw [hBB, hK]
    simp only [sub_mul, mul_sub, add_mul, one_mul, mul_one, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_one, Fintype.card_fin]
    ring
  have hTc : Tᴴ.trace.re = T.trace.re := by
    rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  rw [hexp] at hnn
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.natCast_re, Complex.natCast_im, zero_mul, mul_zero, sub_zero, hTc] at hnn
  linarith

lemma two_exp_half_le (A B : ℝ) : 2 * Real.exp ((A + B) / 2) ≤ Real.exp A + Real.exp B := by
  have h1 : Real.exp A = Real.exp (A / 2) * Real.exp (A / 2) := by rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp B = Real.exp (B / 2) * Real.exp (B / 2) := by rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp ((A + B) / 2) = Real.exp (A / 2) * Real.exp (B / 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [h1, h2, h3]
  nlinarith [sq_nonneg (Real.exp (A / 2) - Real.exp (B / 2))]

variable {g : GaugeGroup} {l : ℕ+}

/-! ### The twisted energy -/

/-- The normalised real trace of an element of the gauge group. -/
def rtr (h : g.image) : ℝ := (h.val.val.trace).re / ((g.n + 1 : ℕ) : ℝ)

lemma abs_rtr_le_one (h : g.image) : |rtr h| ≤ 1 := by
  unfold rtr
  have hN : (0 : ℝ) < ((g.n + 1 : ℕ) : ℝ) := by positivity
  rw [abs_div, abs_of_pos hN, div_le_one hN]
  exact (Complex.abs_re_le_norm _).trans (norm_trace_le h)

lemma rtr_one : rtr (1 : g.image) = 1 := by
  unfold rtr
  have hN : ((g.n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h1 : (1 : g.image).val.val = (1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) := rfl
  rw [h1, Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]
  exact div_self hN

lemma continuous_rtr : Continuous (rtr : g.image → ℝ) := by
  unfold rtr
  exact (Complex.continuous_re.comp
    (continuous_subtype_val.comp continuous_subtype_val).matrix_trace).div_const _

/-- **The second difference in the twist.** For `τ`, `h` in the gauge group, the second difference of
`1 − rtr (τ h)` in `τ` is at most `2 (1 − rtr τ)`. -/
theorem rtr_second_diff (τ h : g.image) :
    (1 - rtr (τ * h)) + (1 - rtr (τ⁻¹ * h)) - 2 * (1 - rtr h) ≤ 2 * (1 - rtr τ) := by
  have hN : (0 : ℝ) < ((g.n + 1 : ℕ) : ℝ) := by positivity
  have hT : (τ.val.val)ᴴ * τ.val.val = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp τ.val.2
  have hH : h.val.val * (h.val.val)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp h.val.2
  have key := unitary_second_diff τ.val.val h.val.val hT hH
  have e1 : (τ * h).val.val = τ.val.val * h.val.val := rfl
  have e2 : (τ⁻¹ * h).val.val = (τ.val.val)ᴴ * h.val.val := rfl
  unfold rtr
  rw [e1, e2]
  have h' : (1 - (τ.val.val * h.val.val).trace.re / ((g.n + 1 : ℕ) : ℝ))
      + (1 - ((τ.val.val)ᴴ * h.val.val).trace.re / ((g.n + 1 : ℕ) : ℝ))
      - 2 * (1 - h.val.val.trace.re / ((g.n + 1 : ℕ) : ℝ))
      - 2 * (1 - τ.val.val.trace.re / ((g.n + 1 : ℕ) : ℝ))
      = -((2 * ((g.n + 1 : ℕ) : ℝ) - 2 * τ.val.val.trace.re - 2 * h.val.val.trace.re
          + (τ.val.val * h.val.val).trace.re + ((τ.val.val)ᴴ * h.val.val).trace.re)
          / ((g.n + 1 : ℕ) : ℝ)) := by
    field_simp
    ring
  have h'' := div_nonneg key hN.le
  linarith

/-- **The twisted energy**: on the plaquette `p` the holonomy is multiplied by the group element `τ p`. -/
def twistEnergy (τ : Site l × Directions → g.image) (U : Configuration g l) : ℝ :=
  ∑ p : Site l × Directions, (1 - rtr (τ p * plaquette U p.1 p.2.val.1 p.2.val.2))

/-- With no twist the twisted energy is the Wilson energy. -/
lemma twistEnergy_one (U : Configuration g l) :
    twistEnergy (fun _ => (1 : g.image)) U = wilsonEnergy U := by
  unfold twistEnergy wilsonEnergy rtr
  simp

/-- For the powers of a scalar element the twisted energy is that of `TwistedTrace.lean`. -/
lemma twistEnergy_scalar {z : g.image} {ω : ℂ} (hz : IsScalar z ω) (n : Site l × Directions → ℤ)
    (U : Configuration g l) : twistEnergy (fun p => z ^ n p) U = twistedEnergy ω n U := by
  unfold twistEnergy twistedEnergy rtr
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [(hz.zpow (n p)).trace_mul, wilsonLoop_square]
  have hN : ((g.n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  congr 1
  rw [← mul_div_assoc, show ((g.n + 1 : ℕ) : ℂ) = (((g.n + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
    Complex.div_ofReal_re]

/-- The Wilson energy of the twist field itself. -/
def fieldEnergy (τ : Site l × Directions → g.image) : ℝ :=
  ∑ p : Site l × Directions, (1 - rtr (τ p))

lemma fieldEnergy_nonneg (τ : Site l × Directions → g.image) : 0 ≤ fieldEnergy τ :=
  Finset.sum_nonneg fun p _ => by have := abs_le.mp (abs_rtr_le_one (τ p)); linarith

lemma twistEnergy_nonneg (τ : Site l × Directions → g.image) (U : Configuration g l) :
    0 ≤ twistEnergy τ U :=
  Finset.sum_nonneg fun p _ => by
    have := abs_le.mp (abs_rtr_le_one (τ p * plaquette U p.1 p.2.val.1 p.2.val.2)); linarith

lemma twistEnergy_le (τ : Site l × Directions → g.image) (U : Configuration g l) :
    twistEnergy τ U ≤ 2 * (Fintype.card (Site l × Directions) : ℝ) := by
  unfold twistEnergy
  calc ∑ p : Site l × Directions, (1 - rtr (τ p * plaquette U p.1 p.2.val.1 p.2.val.2))
      ≤ ∑ _p : Site l × Directions, (2 : ℝ) := Finset.sum_le_sum fun p _ => by
        have := abs_le.mp (abs_rtr_le_one (τ p * plaquette U p.1 p.2.val.1 p.2.val.2)); linarith
    _ = 2 * (Fintype.card (Site l × Directions) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

lemma continuous_plaquette (x : Site l) (i j : Axis) :
    Continuous fun U : Configuration g l => plaquette U x i j := by
  unfold plaquette
  exact (continuous_apply _).mul ((continuous_apply _).mul
    ((continuous_apply _).inv.mul (continuous_apply _).inv))

lemma continuous_twistEnergy (τ : Site l × Directions → g.image) :
    Continuous fun U : Configuration g l => twistEnergy τ U :=
  continuous_finsetSum _ fun _ _ =>
    continuous_const.sub (continuous_rtr.comp (continuous_const.mul (continuous_plaquette _ _ _)))

/-- **The second difference of the twisted energy is at most twice the energy of the twist field**, at every
configuration. -/
theorem twistEnergy_second_diff (τ : Site l × Directions → g.image) (U : Configuration g l) :
    twistEnergy τ U + twistEnergy (fun p => (τ p)⁻¹) U - 2 * wilsonEnergy U ≤ 2 * fieldEnergy τ := by
  rw [← twistEnergy_one]
  unfold twistEnergy fieldEnergy
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have h := rtr_second_diff (τ p) (plaquette U p.1 p.2.val.1 p.2.val.2)
  rw [one_mul]
  exact h

/-! ### The twisted partition function and the stiffness -/

/-- **The partition function of the twisted energy** against a measure on the configurations. -/
def cellZ (β : ℝ) (ν : Measure (Configuration g l)) (τ : Site l × Directions → g.image) : ℝ :=
  ∫ U, Real.exp (-β * twistEnergy τ U) ∂ν

lemma integrable_weight (β : ℝ) (ν : Measure (Configuration g l)) [IsFiniteMeasure ν]
    (τ : Site l × Directions → g.image) :
    Integrable (fun U : Configuration g l => Real.exp (-β * twistEnergy τ U)) ν := by
  have hc : Continuous fun U : Configuration g l => Real.exp (-β * twistEnergy τ U) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_twistEnergy τ))
  refine Integrable.of_bound hc.aestronglyMeasurable
    (Real.exp (|β| * (2 * (Fintype.card (Site l × Directions) : ℝ)))) (ae_of_all _ fun U => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  calc -β * twistEnergy τ U ≤ |β| * twistEnergy τ U :=
        mul_le_mul_of_nonneg_right (neg_le_abs β) (twistEnergy_nonneg τ U)
    _ ≤ |β| * (2 * (Fintype.card (Site l × Directions) : ℝ)) :=
        mul_le_mul_of_nonneg_left (twistEnergy_le τ U) (abs_nonneg β)

lemma cellZ_pos (β : ℝ) (ν : Measure (Configuration g l)) [IsProbabilityMeasure ν]
    (τ : Site l × Directions → g.image) : 0 < cellZ β ν τ :=
  integral_exp_pos (integrable_weight β ν τ)

/-- **The stiffness of a twist**: the second difference of the free energy,
`2 log Z(1) − log Z(τ) − log Z(τ⁻¹)`. -/
def stiffness (β : ℝ) (ν : Measure (Configuration g l)) (τ : Site l × Directions → g.image) : ℝ :=
  2 * Real.log (cellZ β ν fun _ => 1) - Real.log (cellZ β ν τ) - Real.log (cellZ β ν fun p => (τ p)⁻¹)

/-- No twist has no stiffness. -/
lemma stiffness_one (β : ℝ) (ν : Measure (Configuration g l)) :
    stiffness β ν (fun _ => (1 : g.image)) = 0 := by
  unfold stiffness
  simp only [inv_one]
  ring

/-- The stiffness of a twist and of its inverse are the same. -/
lemma stiffness_inv (β : ℝ) (ν : Measure (Configuration g l)) (τ : Site l × Directions → g.image) :
    stiffness β ν (fun p => (τ p)⁻¹) = stiffness β ν τ := by
  unfold stiffness
  simp only [inv_inv]
  ring

/-- **The stiffness starts at most the coupling times the energy of the twist.** For `β ≥ 0` and any probability
measure on the configurations: `stiffness β ν τ ≤ 2 β · fieldEnergy τ`. The counterpart of `H_Q ≤ b`. -/
theorem stiffness_le {β : ℝ} (hβ : 0 ≤ β) (ν : Measure (Configuration g l)) [IsProbabilityMeasure ν]
    (τ : Site l × Directions → g.image) : stiffness β ν τ ≤ 2 * β * fieldEnergy τ := by
  have hZ1 := cellZ_pos β ν (fun _ => (1 : g.image))
  have hZt := cellZ_pos β ν τ
  have hZi := cellZ_pos β ν (fun p => (τ p)⁻¹)
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = (Real.log (cellZ β ν fun p => (τ p)⁻¹) - Real.log (cellZ β ν τ)) / 2 :=
    ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 2 * fieldEnergy τ := ⟨_, rfl⟩
  -- pointwise
  have hpt : ∀ U : Configuration g l,
      2 * Real.exp (-(β * q) / 2) * Real.exp (-β * twistEnergy (fun _ => (1 : g.image)) U)
        ≤ Real.exp σ * Real.exp (-β * twistEnergy τ U)
          + Real.exp (-σ) * Real.exp (-β * twistEnergy (fun p => (τ p)⁻¹) U) := by
    intro U
    have h2 := twistEnergy_second_diff τ U
    rw [← twistEnergy_one, ← hq] at h2
    have h3 := two_exp_half_le (σ + -β * twistEnergy τ U) (-σ + -β * twistEnergy (fun p => (τ p)⁻¹) U)
    rw [Real.exp_add, Real.exp_add] at h3
    refine le_trans ?_ h3
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    nlinarith
  -- integrate
  have hint : 2 * Real.exp (-(β * q) / 2) * cellZ β ν (fun _ => (1 : g.image))
      ≤ Real.exp σ * cellZ β ν τ + Real.exp (-σ) * cellZ β ν (fun p => (τ p)⁻¹) := by
    unfold cellZ
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_weight β ν τ).const_mul _)
        ((integrable_weight β ν fun p => (τ p)⁻¹).const_mul _)]
    exact integral_mono ((integrable_weight β ν _).const_mul _)
      (((integrable_weight β ν τ).const_mul _).add ((integrable_weight β ν fun p => (τ p)⁻¹).const_mul _))
      hpt
  -- the choice of σ balances the two terms
  have e1 : Real.exp σ * cellZ β ν τ
      = Real.exp ((Real.log (cellZ β ν τ) + Real.log (cellZ β ν fun p => (τ p)⁻¹)) / 2) := by
    calc Real.exp σ * cellZ β ν τ = Real.exp σ * Real.exp (Real.log (cellZ β ν τ)) := by
          rw [Real.exp_log hZt]
      _ = Real.exp (σ + Real.log (cellZ β ν τ)) := (Real.exp_add _ _).symm
      _ = _ := by
          congr 1
          rw [hσ]
          ring
  have e2 : Real.exp (-σ) * cellZ β ν (fun p => (τ p)⁻¹)
      = Real.exp ((Real.log (cellZ β ν τ) + Real.log (cellZ β ν fun p => (τ p)⁻¹)) / 2) := by
    calc Real.exp (-σ) * cellZ β ν (fun p => (τ p)⁻¹)
        = Real.exp (-σ) * Real.exp (Real.log (cellZ β ν fun p => (τ p)⁻¹)) := by
          rw [Real.exp_log hZi]
      _ = Real.exp (-σ + Real.log (cellZ β ν fun p => (τ p)⁻¹)) := (Real.exp_add _ _).symm
      _ = _ := by
          congr 1
          rw [hσ]
          ring
  have e3 : 2 * Real.exp (-(β * q) / 2) * cellZ β ν (fun _ => (1 : g.image))
      = 2 * Real.exp (-(β * q) / 2 + Real.log (cellZ β ν fun _ => (1 : g.image))) := by
    rw [Real.exp_add, Real.exp_log hZ1]
    ring
  rw [e1, e2, e3] at hint
  have hle : -(β * q) / 2 + Real.log (cellZ β ν fun _ => (1 : g.image))
      ≤ (Real.log (cellZ β ν τ) + Real.log (cellZ β ν fun p => (τ p)⁻¹)) / 2 := by
    apply Real.exp_le_exp.mp
    linarith
  unfold stiffness
  rw [hq] at hle
  linarith

/-! ### The two Ward identities, at one configuration -/

/-- A twist of the links by the powers of a central element multiplies each plaquette by its coboundary. -/
lemma plaquette_linkTwist {z : g.image} (hz : ∀ h : g.image, z * h = h * z) (k : Site l × Axis → ℤ)
    (U : Configuration g l) (p : Site l × Directions) :
    plaquette (linkTwist z k U) p.1 p.2.val.1 p.2.val.2
      = z ^ plaqCoboundary k p * plaquette U p.1 p.2.val.1 p.2.val.2 := by
  rw [← holonomy_square, ← holonomy_square, holonomy_linkTwist hz]
  rfl

/-- **Twisting the links by a central element adds its coboundary to the twist of the plaquettes**, whatever the
twist already there (`twistedEnergy_linkTwist` of `TwistedTrace.lean`, with a twist by group elements in place). -/
theorem twistEnergy_linkTwist {z : g.image} (hz : ∀ h : g.image, z * h = h * z)
    (τ : Site l × Directions → g.image) (k : Site l × Axis → ℤ) (U : Configuration g l) :
    twistEnergy τ (linkTwist z k U) = twistEnergy (fun p => τ p * z ^ plaqCoboundary k p) U := by
  unfold twistEnergy
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [plaquette_linkTwist hz, ← mul_assoc]

/-- A gauge transformation conjugates each plaquette by its value at the base point. -/
lemma plaquette_gaugeAct (t : Site l → g.image) (U : Configuration g l) (x : Site l) (i j : Axis) :
    plaquette (gaugeAct t U) x i j = t x * plaquette U x i j * (t x)⁻¹ := by
  rw [← holonomy_square, ← holonomy_square]
  exact holonomy_gaugeAct t U _ x x (isPath_square x i j)

lemma rtr_conj (a h : g.image) : rtr (a * h * a⁻¹) = rtr h := by
  unfold rtr
  rw [trace_conj]

/-- **A gauge transformation conjugates the twist.** The twisted energy at the transformed configuration is the
energy with each twist conjugated by the transformation at the base point of its plaquette. Where the twist and
the transformation do not commute, the twist changes. -/
theorem twistEnergy_gaugeAct (τ : Site l × Directions → g.image) (t : Site l → g.image)
    (U : Configuration g l) :
    twistEnergy τ (gaugeAct t U) = twistEnergy (fun p => (t p.1)⁻¹ * τ p * t p.1) U := by
  unfold twistEnergy
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [plaquette_gaugeAct]
  have e : τ p * (t p.1 * plaquette U p.1 p.2.val.1 p.2.val.2 * (t p.1)⁻¹)
      = t p.1 * ((t p.1)⁻¹ * τ p * t p.1 * plaquette U p.1 p.2.val.1 p.2.val.2) * (t p.1)⁻¹ := by group
  rw [e, rtr_conj]

/-- A gauge transformation keeps the product of a measure invariant on both sides. -/
theorem measurePreserving_gaugeAct (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant] (t : Site l → g.image) :
    MeasurePreserving (gaugeAct (l := l) t) (Measure.pi fun _ : Site l × Axis => haar)
      (Measure.pi fun _ : Site l × Axis => haar) := by
  have hone : ∀ a b : g.image, MeasurePreserving (fun u : g.image => a * u * b) haar haar := fun a b =>
    (measurePreserving_mul_right haar b).comp (measurePreserving_mul_left haar a)
  have hpi := measurePreserving_pi (fun _ : Site l × Axis => haar) (fun _ : Site l × Axis => haar)
    (f := fun (e : Site l × Axis) (u : g.image) => t e.1 * u * (t (e.1 + Pi.single e.2 1))⁻¹)
    (fun e => hone (t e.1) ((t (e.1 + Pi.single e.2 1))⁻¹))
  have hfun : gaugeAct (l := l) t
      = fun (U : Configuration g l) (e : Site l × Axis) => t e.1 * U e * (t (e.1 + Pi.single e.2 1))⁻¹ := rfl
  rw [hfun]
  exact hpi

/-! ### Pinned cells -/

section pinned

variable (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)]

/-- **A pinned cell**: the links in `Λ` are free, the others are pinned at `V`. -/
def pin (V U : Configuration g l) : Configuration g l := fun e => if e ∈ Λ then U e else V e

lemma measurable_pin (V : Configuration g l) : Measurable (pin Λ V) := by
  refine measurable_pi_iff.mpr fun e => ?_
  by_cases he : e ∈ Λ
  · simpa [pin, he] using measurable_pi_apply e
  · simp [pin, he]

/-- **The law of the free links of a pinned cell**: the product measure on the free links, the others pinned. -/
def pinnedLaw (haar : Measure g.image) (V : Configuration g l) : Measure (Configuration g l) :=
  (Measure.pi fun _ : Site l × Axis => haar).map (pin Λ V)

instance (haar : Measure g.image) [IsProbabilityMeasure haar] (V : Configuration g l) :
    IsProbabilityMeasure (pinnedLaw Λ haar V) :=
  Measure.isProbabilityMeasure_map (measurable_pin Λ V).aemeasurable

/-- The partition function of a pinned cell with a twist, as an integral over the links. -/
theorem cellZ_pinned (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] (V : Configuration g l)
    (τ : Site l × Directions → g.image) :
    cellZ β (pinnedLaw Λ haar V) τ
      = ∫ U, Real.exp (-β * twistEnergy τ (pin Λ V U)) ∂(Measure.pi fun _ : Site l × Axis => haar) := by
  unfold cellZ pinnedLaw
  exact integral_map (measurable_pin Λ V).aemeasurable
    (Real.continuous_exp.comp (continuous_const.mul (continuous_twistEnergy τ))).aestronglyMeasurable

/-- **The stiffness of a pinned cell starts at most the coupling times the energy of the twist**, whatever the
pins and whichever links are free. -/
theorem pinned_stiffness_le {β : ℝ} (hβ : 0 ≤ β) (haar : Measure g.image) [IsProbabilityMeasure haar]
    (V : Configuration g l) (τ : Site l × Directions → g.image) :
    stiffness β (pinnedLaw Λ haar V) τ ≤ 2 * β * fieldEnergy τ :=
  stiffness_le hβ _ τ

/-! ### The Ward identities of a pinned cell -/

lemma pin_linkTwist (z : g.image) {k : Site l × Axis → ℤ} (hk : ∀ e, e ∉ Λ → k e = 0)
    (V U : Configuration g l) : pin Λ V (linkTwist z k U) = linkTwist z k (pin Λ V U) := by
  funext e
  unfold pin linkTwist
  by_cases he : e ∈ Λ
  · simp [he]
  · simp [he, hk e he]

lemma pin_gaugeAct (t : Site l → g.image) (V U : Configuration g l) :
    pin Λ (gaugeAct t V) (gaugeAct t U) = gaugeAct t (pin Λ V U) := by
  funext e
  unfold pin gaugeAct
  by_cases he : e ∈ Λ <;> simp [he]

/-- **Ward, the central part: the coboundary of a twist of free links costs nothing.** For a left-invariant
measure on the group, a central `z`, and `k` supported on the free links: multiplying the twist of the plaquettes
by `z` to the coboundary of `k` does not change the partition function of the pinned cell, whatever the twist
already there and whatever the pins. -/
theorem cellZ_pinned_coboundary (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] {z : g.image} (hz : ∀ h : g.image, z * h = h * z) (V : Configuration g l)
    (τ : Site l × Directions → g.image) {k : Site l × Axis → ℤ} (hk : ∀ e, e ∉ Λ → k e = 0) :
    cellZ β (pinnedLaw Λ haar V) (fun p => τ p * z ^ plaqCoboundary k p)
      = cellZ β (pinnedLaw Λ haar V) τ := by
  rw [cellZ_pinned, cellZ_pinned]
  have hT := measurePreserving_linkTwist (l := l) haar z k
  have hmeas : Measurable fun W : Configuration g l => Real.exp (-β * twistEnergy τ (pin Λ V W)) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_twistEnergy τ))).measurable.comp
      (measurable_pin Λ V)
  have hmap := integral_map (μ := Measure.pi fun _ : Site l × Axis => haar) hT.measurable.aemeasurable
    hmeas.aestronglyMeasurable
  rw [hT.map_eq] at hmap
  rw [hmap]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  show Real.exp (-β * twistEnergy (fun p => τ p * z ^ plaqCoboundary k p) (pin Λ V U))
    = Real.exp (-β * twistEnergy τ (pin Λ V (linkTwist z k U)))
  rw [pin_linkTwist Λ z hk, twistEnergy_linkTwist hz]

/-- **Ward, the part that does not commute: a gauge transformation of the pins conjugates the twist.** For a
measure invariant on both sides: the partition function of the cell with the pins transformed by `t` and the
twist `τ` is that with the original pins and the twist conjugated by `t` at the base point of each plaquette. -/
theorem cellZ_pinned_gauge (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant] (t : Site l → g.image) (V : Configuration g l)
    (τ : Site l × Directions → g.image) :
    cellZ β (pinnedLaw Λ haar (gaugeAct t V)) τ
      = cellZ β (pinnedLaw Λ haar V) (fun p => (t p.1)⁻¹ * τ p * t p.1) := by
  rw [cellZ_pinned, cellZ_pinned]
  have hT := measurePreserving_gaugeAct (l := l) haar t
  have hmeas : Measurable fun W : Configuration g l =>
      Real.exp (-β * twistEnergy τ (pin Λ (gaugeAct t V) W)) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_twistEnergy τ))).measurable.comp
      (measurable_pin Λ _)
  have hmap := integral_map (μ := Measure.pi fun _ : Site l × Axis => haar) hT.measurable.aemeasurable
    hmeas.aestronglyMeasurable
  rw [hT.map_eq] at hmap
  rw [hmap]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  show Real.exp (-β * twistEnergy τ (pin Λ (gaugeAct t V) (gaugeAct t U)))
    = Real.exp (-β * twistEnergy (fun p => (t p.1)⁻¹ * τ p * t p.1) (pin Λ V U))
  rw [pin_gaugeAct, twistEnergy_gaugeAct]

/-- **The free energy of a pinned cell depends on the pins only through their gauge class.** -/
theorem cellZ_pinned_gauge_one (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant] (t : Site l → g.image) (V : Configuration g l) :
    cellZ β (pinnedLaw Λ haar (gaugeAct t V)) (fun _ => (1 : g.image))
      = cellZ β (pinnedLaw Λ haar V) (fun _ => (1 : g.image)) := by
  rw [cellZ_pinned_gauge]
  congr 1
  funext p
  group

/-- **The stiffness is covariant**: at the transformed pins the stiffness of a twist is the stiffness, at the
original pins, of the conjugated twist. -/
theorem stiffness_pinned_gauge (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant] (t : Site l → g.image) (V : Configuration g l)
    (τ : Site l × Directions → g.image) :
    stiffness β (pinnedLaw Λ haar (gaugeAct t V)) τ
      = stiffness β (pinnedLaw Λ haar V) (fun p => (t p.1)⁻¹ * τ p * t p.1) := by
  have e3 : cellZ β (pinnedLaw Λ haar (gaugeAct t V)) (fun p => (τ p)⁻¹)
      = cellZ β (pinnedLaw Λ haar V) (fun p => ((t p.1)⁻¹ * τ p * t p.1)⁻¹) := by
    rw [cellZ_pinned_gauge]
    congr 1
    funext p
    group
  unfold stiffness
  rw [cellZ_pinned_gauge_one, cellZ_pinned_gauge Λ β haar t V τ, e3]

/-- **The stiffness depends on the twist only modulo the coboundaries of central twists of free links.** -/
theorem stiffness_pinned_coboundary (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] {z : g.image} (hz : ∀ h : g.image, z * h = h * z) (V : Configuration g l)
    (τ : Site l × Directions → g.image) {k : Site l × Axis → ℤ} (hk : ∀ e, e ∉ Λ → k e = 0) :
    stiffness β (pinnedLaw Λ haar V) (fun p => τ p * z ^ plaqCoboundary k p)
      = stiffness β (pinnedLaw Λ haar V) τ := by
  have hzi : ∀ h : g.image, z⁻¹ * h = h * z⁻¹ := fun h => by
    simpa using zpow_central hz (-1) h
  have e3 : cellZ β (pinnedLaw Λ haar V) (fun p => (τ p * z ^ plaqCoboundary k p)⁻¹)
      = cellZ β (pinnedLaw Λ haar V) (fun p => (τ p)⁻¹) := by
    have e : (fun p : Site l × Directions => (τ p * z ^ plaqCoboundary k p)⁻¹)
        = fun p => (τ p)⁻¹ * z⁻¹ ^ plaqCoboundary k p := by
      funext p
      rw [mul_inv_rev, ← inv_zpow, zpow_central hzi]
    rw [e]
    exact cellZ_pinned_coboundary Λ β haar hzi V (fun p => (τ p)⁻¹) hk
  unfold stiffness
  rw [cellZ_pinned_coboundary Λ β haar hz V τ hk, e3]

/-- **The coboundary of a central twist of free links has no stiffness.** -/
theorem stiffness_pinned_coboundary_one (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] {z : g.image} (hz : ∀ h : g.image, z * h = h * z) (V : Configuration g l)
    {k : Site l × Axis → ℤ} (hk : ∀ e, e ∉ Λ → k e = 0) :
    stiffness β (pinnedLaw Λ haar V) (fun p => z ^ plaqCoboundary k p) = 0 := by
  have h := stiffness_pinned_coboundary Λ β haar hz V (fun _ => (1 : g.image)) hk
  simp only [one_mul] at h
  rw [h, stiffness_one]

end pinned

/-- With every link free and a scalar twist, the partition function is the twisted partition function of
`TwistedTrace.lean`. -/
theorem cellZ_torus_scalar (β : ℝ) (haar : Measure g.image) {z : g.image} {ω : ℂ} (hz : IsScalar z ω)
    (n : Site l × Directions → ℤ) :
    cellZ (l := l) β (Measure.pi fun _ : Site l × Axis => haar) (fun p => z ^ n p)
      = twistedPartition β haar ω n := by
  unfold cellZ twistedPartition
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  show Real.exp (-β * twistEnergy (fun p => z ^ n p) U) = Real.exp (-β * twistedEnergy ω n U)
  rw [twistEnergy_scalar hz]

end PinnedStiffness

end YangMills
