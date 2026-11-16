import YMGap.SecondDifference

/-!
# The gap inequality alone gives the mass gap of the selected phase (2026-11-15)

Tom: "why don't you look for ways to close this for me and explore ways to reduce"; "Yes, promote it".

The open statement of this project was `OneScaleInequality` (`YMGap/TheirTheorem.lean`), which is the gap inequality
together with uniqueness of the vacuum of the mixed theory (`oneScaleInequality_iff_gap_and_vacuum`,
`YMGap/SecondDifference.lean`). The vacuum statement was used for one thing: to identify the selected phase with the
mixed state (`phasesAgree_of_uniqueHeat`), because the lattice measures see only the mixed state. This file removes
it: the terminal follows from the gap inequality alone. This was item A2 of `PLAN.md`.

## The argument

The submission's phases are the characters of an algebra of operators on the ground space `D` of the mixed theory
(`YM/Phase/Mixture.lean`): the correlation of a word in the phase `ξ` is the value of the character `ξ` on the
compression to `D` of the word's slab operator (`Selection.Certificate.chosen`). Slab operators compose
(`Spread.concatenate`) and an empty slab of length `t` is the heat semigroup (`Spread.blank`), so the compression of
"reflected word, time `t`, word" is `P_D A* e^{−tH} A P_D`, with `A` the slab operator of the word. The gap
inequality makes `e^{−tH}` converge to `P_D` at an exponential rate on every vector
(`contracts_off_ground_of_gapAbove`, iterated here). So that compression differs from the product
`(P_D A* P_D)(P_D A P_D)` of the two compressions by an operator of norm at most a constant times `e^{−Δt}`. A
character is multiplicative, and a continuous character is bounded by a multiple of the operator norm
(`Out.values`). Hence in every phase the reflected two-point function of a word converges to a product at the rate
`Δ`. For the selected phase that is `Hierarchy.DiagonalDecay`, which gives its mass gap
(`Hierarchy.hasMassGap_of_diagonalDecay`, `YMGap/EuclideanGap.lean`).

## What is here

* `E_orth`, `orth_E`, `norm_E_nsmul_off_ground`, `norm_E_off_ground_le_exp`, **`norm_E_sub_orth_le`**: if one step
  `e^{−ℓH}` contracts everything orthogonal to the ground space by `w < 1`, then
  `‖e^{−tH} y − P_D y‖ ≤ 2 w⁻¹ e^{−Δt} ‖y‖` for every vector and every time, with `Δ = −log w / ℓ`.
* `place_sandwich`, **`atom_sandwich_sub_le`**: the compression of "word, time `t`, word" minus the product of the
  two compressions is at most `‖A‖ ‖B‖ · 2 w⁻¹ e^{−Δt}` in operator norm.
* `character_bound`, `character_sub_mul_le`: a continuous character of a star subalgebra of operators is bounded by
  a multiple of the operator norm. Stated for an abstract Hilbert space, as their `Mixture.lean` does for its
  instances; on the chamber's own types the instance search times out.
* **`diagonalDecay_of_off_ground`**: contraction off the ground space of the mixed theory gives `DiagonalDecay` of
  the selected phase. No uniqueness of the vacuum of the mixed theory is used.
* **`hasMassGap_of_gapAbove`**: `GapAbove F.α.room ℓ κ` with `κ < 1` gives a mass gap of the selected phase.
* **`jointExistenceWithGap_of_gap`**: `OneScaleGap → JointExistenceWithGap`, on their `YangMills.constructed`.

## What is not here

* A proof of the gap inequality. `OneScaleGap` was the open statement of `YMGap/Challenge.lean` until
  `YMGap/WordDecay.lean` weakened it to `MixedWordDecay` (the same evening).
* A sharp rate. The mass gap obtained is `−log (max (√κ) (1/2)) / ℓ`.
* A converse. The gap inequality of the mixed theory gives the decay in every phase; the terminal uses it in the
  selected one only.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary
open Function Set MeasureTheory Filter
open scoped Topology NNReal InnerProductSpace Matrix.Norms.Frobenius ComplexConjugate

/-! ### Decay off the ground space -/

section chamber

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book} {V : YM.OS.Chamber S YM.timeAxis}

lemma E_orth (t : ℝ≥0) (y : V.H) : V.flow.E t (V.flow.orth y) = V.flow.orth y :=
  (V.flow.fixed _).1 (V.flow.ground.starProjection_apply_mem y) t

lemma orth_E (t : ℝ≥0) (y : V.H) : V.flow.orth (V.flow.E t y) = V.flow.orth y := by
  have h1 := V.flow.emerges (V.flow.E t y)
  have h2 : Tendsto (fun s : ℝ≥0 => V.flow.E s (V.flow.E t y)) atTop (𝓝 (V.flow.orth y)) := by
    have h3 : (fun s : ℝ≥0 => V.flow.E s (V.flow.E t y)) = fun s => V.flow.E (s + t) y := by
      funext s
      rw [V.flow.time, ContinuousLinearMap.comp_apply]
    rw [h3]
    exact (V.flow.emerges y).comp (tendsto_atTop_mono (fun s : ℝ≥0 => (le_self_add : s ≤ s + t)) tendsto_id)
  exact tendsto_nhds_unique h1 h2

lemma orth_orth (y : V.H) : V.flow.orth (V.flow.orth y) = V.flow.orth y :=
  V.flow.ground.starProjection_eq_self_iff.mpr (V.flow.ground.starProjection_apply_mem y)

/-- `k` steps contract by `wᵏ` off the ground space. -/
lemma norm_E_nsmul_off_ground {ℓ : ℝ≥0} {w : ℝ} (hw : 0 ≤ w)
    (hc : ∀ v : V.H, V.flow.orth v = 0 → ‖V.flow.E ℓ v‖ ≤ w * ‖v‖) (k : ℕ) (v : V.H)
    (hv : V.flow.orth v = 0) : ‖V.flow.E (k • ℓ) v‖ ≤ w ^ k * ‖v‖ := by
  induction k generalizing v with
  | zero => simp [V.flow.eZero]
  | succ k ih =>
    rw [succ_nsmul, V.flow.time, ContinuousLinearMap.comp_apply]
    have h1 := ih (V.flow.E ℓ v) (by rw [orth_E]; exact hv)
    calc ‖V.flow.E (k • ℓ) (V.flow.E ℓ v)‖ ≤ w ^ k * ‖V.flow.E ℓ v‖ := h1
      _ ≤ w ^ k * (w * ‖v‖) := mul_le_mul_of_nonneg_left (hc v hv) (pow_nonneg hw k)
      _ = w ^ (k + 1) * ‖v‖ := by ring

/-- Exponential decay at every time, off the ground space. (The proof of `norm_E_le_exp`.) -/
theorem norm_E_off_ground_le_exp {ℓ : ℝ≥0} {w : ℝ}
    (hc : ∀ v : V.H, V.flow.orth v = 0 → ‖V.flow.E ℓ v‖ ≤ w * ‖v‖) (hℓ : 0 < ℓ) (hw0 : 0 < w)
    (hw1 : w < 1) (t : ℝ≥0) (u : V.H) (hu : V.flow.orth u = 0) :
    ‖V.flow.E t u‖ ≤ w⁻¹ * Real.exp (-(-Real.log w / ℓ) * t) * ‖u‖ := by
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊(t : ℝ) / (ℓ : ℝ)⌋₊ := ⟨_, rfl⟩
  have hkle : (k : ℝ) ≤ (t : ℝ) / ℓ := by rw [hk]; exact Nat.floor_le (by positivity)
  have hklt : (t : ℝ) / ℓ < k + 1 := by rw [hk]; exact Nat.lt_floor_add_one _
  have hcoe : ((k • ℓ : ℝ≥0) : ℝ) = k * ℓ := by simp [nsmul_eq_mul]
  have hkt : k • ℓ ≤ t := by
    rw [← NNReal.coe_le_coe, hcoe]
    calc (k : ℝ) * ℓ ≤ ((t : ℝ) / ℓ) * ℓ := mul_le_mul_of_nonneg_right hkle hℓ'.le
      _ = t := by field_simp
  have h1 : ‖V.flow.E t u‖ ≤ ‖V.flow.E (k • ℓ) u‖ := by
    have hsplit : V.flow.E t u = V.flow.E (t - k • ℓ) (V.flow.E (k • ℓ) u) := by
      rw [← ContinuousLinearMap.comp_apply, ← V.flow.time, tsub_add_cancel_of_le hkt]
    rw [hsplit]
    exact ((V.flow.E _).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (V.flow.shrinks _))
  have h2 := norm_E_nsmul_off_ground hw0.le hc k u hu
  have hlog : Real.log w < 0 := Real.log_neg hw0 hw1
  have h3 : w ^ k ≤ w⁻¹ * Real.exp (-(-Real.log w / ℓ) * t) := by
    have e1 : w ^ k = Real.exp (k * Real.log w) := by rw [Real.exp_nat_mul, Real.exp_log hw0]
    have e2 : w⁻¹ * Real.exp (-(-Real.log w / ℓ) * t) = Real.exp (((t : ℝ) / ℓ - 1) * Real.log w) := by
      rw [← Real.exp_log (inv_pos.mpr hw0), Real.log_inv, ← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [e1, e2, Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_right (by linarith) hlog.le
  calc ‖V.flow.E t u‖ ≤ ‖V.flow.E (k • ℓ) u‖ := h1
    _ ≤ w ^ k * ‖u‖ := h2
    _ ≤ w⁻¹ * Real.exp (-(-Real.log w / ℓ) * t) * ‖u‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg u)

/-- **The heat semigroup converges to the ground projection at the rate of the gap**, on every vector. -/
theorem norm_E_sub_orth_le {ℓ : ℝ≥0} {w : ℝ}
    (hc : ∀ v : V.H, V.flow.orth v = 0 → ‖V.flow.E ℓ v‖ ≤ w * ‖v‖) (hℓ : 0 < ℓ) (hw0 : 0 < w)
    (hw1 : w < 1) (t : ℝ≥0) (y : V.H) :
    ‖V.flow.E t y - V.flow.orth y‖ ≤ 2 * (w⁻¹ * Real.exp (-(-Real.log w / ℓ) * t)) * ‖y‖ := by
  have hv : V.flow.orth (y - V.flow.orth y) = 0 := by rw [map_sub, orth_orth, sub_self]
  have he : V.flow.E t y - V.flow.orth y = V.flow.E t (y - V.flow.orth y) := by rw [map_sub, E_orth]
  have hn : ‖y - V.flow.orth y‖ ≤ 2 * ‖y‖ := by
    have h1 : ‖V.flow.orth y‖ ≤ ‖y‖ := V.flow.ground.norm_starProjection_apply_le y
    calc ‖y - V.flow.orth y‖ ≤ ‖y‖ + ‖V.flow.orth y‖ := norm_sub_le _ _
      _ ≤ 2 * ‖y‖ := by linarith
  have hpos : 0 ≤ w⁻¹ * Real.exp (-(-Real.log w / ℓ) * t) := by positivity
  rw [he]
  calc ‖V.flow.E t (y - V.flow.orth y)‖
      ≤ w⁻¹ * Real.exp (-(-Real.log w / ℓ) * t) * ‖y - V.flow.orth y‖ :=
        norm_E_off_ground_le_exp hc hℓ hw0 hw1 t _ hv
    _ ≤ w⁻¹ * Real.exp (-(-Real.log w / ℓ) * t) * (2 * ‖y‖) := mul_le_mul_of_nonneg_left hn hpos
    _ = 2 * (w⁻¹ * Real.exp (-(-Real.log w / ℓ) * t)) * ‖y‖ := by ring

/-! ### A word, the heat semigroup, a word: the compression to the ground space -/

variable (P : YM.OS.Spread V)

/-- Three slabs: a word, a stretch of vacuum of length `t`, a word. -/
lemma place_sandwich {d e t : ℝ≥0} {u v : C.book.Word} (hu : YM.OS.Slab YM.timeAxis d u)
    (hv : YM.OS.Slab YM.timeAxis e v) (ht : 0 < t) :
    P.place (d + (t + e)) (YM.OS.linked YM.timeAxis d u (YM.OS.linked YM.timeAxis t [] v))
      = (P.place d u).comp ((V.flow.E t).comp (P.place e v)) := by
  rw [P.concatenate hu (YM.OS.connects (YM.OS.vacuum_width ht) hv),
    P.concatenate (YM.OS.vacuum_width ht) hv, P.blank ht]

/-- **The compression of "word, time `t`, word" minus the product of the two compressions is small at the rate of
the gap.** -/
theorem atom_sandwich_sub_le {ℓ : ℝ≥0} {w : ℝ}
    (hc : ∀ v : V.H, V.flow.orth v = 0 → ‖V.flow.E ℓ v‖ ≤ w * ‖v‖) (hℓ : 0 < ℓ) (hw0 : 0 < w)
    (hw1 : w < 1) {d e t : ℝ≥0} {u v : C.book.Word} (hu : YM.OS.Slab YM.timeAxis d u)
    (hv : YM.OS.Slab YM.timeAxis e v) (ht : 0 < t) :
    ‖P.atom (YM.OS.linked YM.timeAxis d u (YM.OS.linked YM.timeAxis t [] v)) (d + (t + e))
        - P.atom u d * P.atom v e‖
      ≤ ‖P.place d u‖ * ‖P.place e v‖ * (2 * (w⁻¹ * Real.exp (-(-Real.log w / ℓ) * t))) := by
  have hpos : 0 ≤ w⁻¹ * Real.exp (-(-Real.log w / ℓ) * t) := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have hx : (P.atom (YM.OS.linked YM.timeAxis d u (YM.OS.linked YM.timeAxis t [] v)) (d + (t + e))
        - P.atom u d * P.atom v e) x
      = V.D.orthogonalProjectionOnto (P.place d u
          (V.flow.E t (P.place e v (x : V.H)) - V.flow.orth (P.place e v (x : V.H)))) := by
    simp only [YM.OS.Spread.atom, sub_apply, mul_apply_eq_comp,
      ContinuousLinearMap.comp_apply, place_sandwich P hu hv ht, Submodule.subtypeL_apply, map_sub,
      Submodule.starProjection_apply]
  rw [hx]
  have h1 := norm_E_sub_orth_le hc hℓ hw0 hw1 t (P.place e v (x : V.H))
  have h2 : ‖P.place e v (x : V.H)‖ ≤ ‖P.place e v‖ * ‖x‖ := (P.place e v).le_opNorm _
  calc ‖V.D.orthogonalProjectionOnto (P.place d u
          (V.flow.E t (P.place e v (x : V.H)) - V.flow.orth (P.place e v (x : V.H))))‖
      ≤ ‖P.place d u (V.flow.E t (P.place e v (x : V.H)) - V.flow.orth (P.place e v (x : V.H)))‖ :=
        (V.D.orthogonalProjectionOnto.le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _) V.D.orthogonalProjectionOnto_norm_le)
    _ ≤ ‖P.place d u‖ * ‖V.flow.E t (P.place e v (x : V.H)) - V.flow.orth (P.place e v (x : V.H))‖ :=
        (P.place d u).le_opNorm _
    _ ≤ ‖P.place d u‖ * (2 * (w⁻¹ * Real.exp (-(-Real.log w / ℓ) * t)) * (‖P.place e v‖ * ‖x‖)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
          (norm_nonneg _)
    _ = ‖P.place d u‖ * ‖P.place e v‖ * (2 * (w⁻¹ * Real.exp (-(-Real.log w / ℓ) * t))) * ‖x‖ := by ring

end chamber

/-! ### A continuous character of an algebra of operators is bounded -/

section character

variable (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-- A continuous linear character of a subalgebra of operators is bounded by a multiple of the operator norm.
Stated for an abstract Hilbert space, as their `Mixture.lean` does for its instances. -/
theorem character_bound (A : StarSubalgebra ℂ (X →L[ℂ] X)) (χ : A →⋆ₐ[ℂ] ℂ) (hχ : Continuous χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q : A, ‖χ q‖ ≤ K * ‖(q : X →L[ℂ] X)‖ := by
  have h0 : Tendsto χ (𝓝 0) (𝓝 0) := by
    have h := hχ.tendsto 0
    rwa [map_zero] at h
  rw [nhds_subtype_eq_comap] at h0
  have hball : {z : ℂ | ‖z‖ < 1} ∈ 𝓝 (0 : ℂ) := by
    have h := Metric.ball_mem_nhds (0 : ℂ) one_pos
    have e : Metric.ball (0 : ℂ) 1 = {z : ℂ | ‖z‖ < 1} := by
      ext z
      simp [Metric.mem_ball, dist_zero_right]
    rwa [e] at h
  obtain ⟨U, hU, hsub⟩ := Filter.mem_comap.mp (h0 hball)
  obtain ⟨δ, hδ, hδU⟩ := (Metric.mem_nhds_iff (α := X →L[ℂ] X)).mp hU
  have hsmall : ∀ q : A, ‖(q : X →L[ℂ] X)‖ < δ → ‖χ q‖ < 1 := by
    intro q hq
    have hmem : (q : X →L[ℂ] X) ∈ U := by
      apply hδU
      rw [Metric.mem_ball]
      have e : dist (q : X →L[ℂ] X) ((0 : A) : X →L[ℂ] X) = ‖(q : X →L[ℂ] X)‖ := by
        rw [ZeroMemClass.coe_zero]
        exact dist_zero_right (q : X →L[ℂ] X)
      rw [e]
      exact hq
    exact hsub hmem
  refine ⟨2 / δ, by positivity, fun q => ?_⟩
  by_cases hq0 : (q : X →L[ℂ] X) = 0
  · have hq : q = 0 := Subtype.ext hq0
    have hz : χ q = 0 := by rw [hq, map_zero]
    rw [hz, norm_zero]
    positivity
  · have hn : 0 < ‖(q : X →L[ℂ] X)‖ := norm_pos_iff.mpr hq0
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = δ / (2 * ‖(q : X →L[ℂ] X)‖) := ⟨_, rfl⟩
    have hrpos : 0 < r := by rw [hr]; positivity
    have hsc : ‖(((r : ℂ) • q : A) : X →L[ℂ] X)‖ < δ := by
      rw [SetLike.val_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos, hr]
      have e : δ / (2 * ‖(q : X →L[ℂ] X)‖) * ‖(q : X →L[ℂ] X)‖ = δ / 2 := by
        field_simp
      rw [e]
      linarith
    have h1 := hsmall _ hsc
    have hs : χ ((r : ℂ) • q) = (r : ℂ) • χ q := χ.toAlgHom.toLinearMap.map_smul (r : ℂ) q
    rw [hs, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos] at h1
    have h2 : ‖χ q‖ < 1 / r := by
      rw [lt_div_iff₀ hrpos, mul_comm]
      exact h1
    have e2 : 1 / r = 2 / δ * ‖(q : X →L[ℂ] X)‖ := by
      rw [hr]
      field_simp
    rw [e2] at h2
    exact h2.le

/-- The defect of multiplicativity of the operators, seen by the character. -/
theorem character_sub_mul_le (A : StarSubalgebra ℂ (X →L[ℂ] X)) (χ : A →⋆ₐ[ℂ] ℂ) (hχ : Continuous χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b c : A,
      ‖χ a - χ b * χ c‖ ≤ K * ‖(a : X →L[ℂ] X) - (b : X →L[ℂ] X) * (c : X →L[ℂ] X)‖ := by
  obtain ⟨K, hK0, hK⟩ := character_bound X A χ hχ
  refine ⟨K, hK0, fun a b c => ?_⟩
  have h := hK (a - b * c)
  rwa [map_sub, map_mul, AddSubgroupClass.coe_sub, MulMemClass.coe_mul] at h

end character

/-! ### Every phase clusters at the rate of the gap of the mixed theory -/

section main

variable {g : GaugeGroup} {C : Family g.core} {p : Extraction.Order} {S : Table C.book}
variable (F : Final C p S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)

lemma slot_congr {V : YM.OS.Chamber S YM.timeAxis} (P : YM.OS.Spread V) {w₁ w₂ : C.book.Word}
    (h : w₁ = w₂) (d : ℝ≥0) (h₁ : YM.OS.Slab YM.timeAxis d w₁) (h₂ : YM.OS.Slab YM.timeAxis d w₂) :
    P.slot w₁ d h₁ = P.slot w₂ d h₂ := by
  subst h
  rfl

/-- **Contraction off the ground space of the mixed theory gives diagonal decay in the selected phase.** No
uniqueness of the vacuum of the mixed theory is used: the correlation of a phase is the value of its character on
the compression to the ground space, the character is multiplicative and bounded, and the compression of "word,
time `t`, word" differs from the product of the compressions by a term of the size of the gap. -/
theorem diagonalDecay_of_off_ground {ℓ : ℝ≥0} {w : ℝ}
    (hc : ∀ v : F.α.room.H, F.α.room.flow.orth v = 0 → ‖F.α.room.flow.E ℓ v‖ ≤ w * ‖v‖)
    (hℓ : 0 < ℓ) (hw0 : 0 < w) (hw1 : w < 1) :
    (hierarchy F Q).DiagonalDecay starTag (-Real.log w / ℓ) := by
  classical
  intro n a x hx
  obtain ⟨ξ, hξ⟩ : ∃ ξ : F.α.space.X, ξ = (hierarchy F Q).selected := ⟨_, rfl⟩
  have hsT : (F.α.ensemble ξ).Symmetric := (F.phase.phase.states ξ).laws.toSymmetric
  have hrT : (F.α.ensemble ξ).respects S := fun d => (F.phase.phase.retains ξ d).ge
  -- a slab containing the word
  have hh : ∀ᶠ t : ℝ≥0 in atTop, ∀ i ∈ (futureWord a x hx).val, i.1 YM.timeAxis < (t : ℝ) := by
    have hu i (hi : i ∈ (futureWord a x hx).val) : ∀ᶠ t : ℝ≥0 in atTop, i.1 YM.timeAxis < (t : ℝ) :=
      (NNReal.tendsto_coe_atTop.mpr (tendsto_id (x := (atTop : Filter ℝ≥0)))).eventually
        (eventually_gt_atTop _)
    simpa using (eventually_all_finset (futureWord a x hx).val.toFinset).mpr
      (fun i hi => hu i (by simpa using hi))
  obtain ⟨c, hcb, hc0⟩ := (hh.and (eventually_gt_atTop 0)).exists
  have hSb : YM.OS.Slab YM.timeAxis c (futureWord a x hx).val := ⟨hc0, (futureWord a x hx).property, hcb⟩
  have hSu := YM.OS.mirrorsSlab hSb
  -- the character of the phase is bounded
  obtain ⟨Cξ, hCξ0, hCξ⟩ := character_sub_mul_le ↥F.α.room.D F.α.unselected.algebra
    (F.α.space.character ξ) (F.phase.phase.decomposition.values ξ)
  refine ⟨Cξ * (‖F.α.unselected.place c (YM.OS.opposite YM.timeAxis c (futureWord a x hx).val)‖
      * ‖F.α.unselected.place c (futureWord a x hx).val‖ * (2 * w⁻¹)), 1,
    F.α.space.character ξ (F.α.unselected.slot _ c hSu)
      * F.α.space.character ξ (F.α.unselected.slot _ c hSb), fun t ht1 ht0 => ?_⟩
  have htpos : (0 : ℝ≥0) < ⟨t, ht0⟩ := by
    rw [← NNReal.coe_pos]
    exact lt_of_lt_of_le one_pos ht1
  have hSw := YM.OS.connects hSu
    (YM.OS.connects (YM.OS.vacuum_width (L := C.book) (a := YM.timeAxis) htpos) hSb)
  have hd : YM.Word.distinct (YM.Word.reflect (futureWord a x hx).val YM.timeAxis
      ++ (YM.OS.travel (futureWord a x hx) ⟨t, ht0⟩).val) :=
    YM.Word.twoSides (futureWord a x hx).property (YM.OS.travel (futureWord a x hx) ⟨t, ht0⟩).property
  have hE : YM.Word.carry (YM.Word.reflect (futureWord a x hx).val YM.timeAxis
        ++ (YM.OS.travel (futureWord a x hx) ⟨t, ht0⟩).val) (((c : ℝ≥0) : ℝ) • YM.basis YM.timeAxis)
      = YM.OS.linked YM.timeAxis c (YM.OS.opposite YM.timeAxis c (futureWord a x hx).val)
          (YM.OS.linked YM.timeAxis ⟨t, ht0⟩ [] (futureWord a x hx).val) := by
    simp [YM.OS.linked, YM.OS.opposite, YM.OS.raised, YM.OS.travel, YM.Word.carry]
  have hval : (hierarchy F Q).correlation (some (hierarchy F Q).selected)
        (Fin.append (fun i => starTag (a i.rev)) a)
        (WithLp.toLp 2 (Fin.append (Hierarchy.reflected x) fun j => x j + Hierarchy.timeShift t))
      = F.α.space.character ξ (F.α.unselected.slot _ _ hSw) := by
    rw [← hξ]
    have h1 := gram_travel_eq_useAt hsT hrT a x hx t ht0
    have h2 := F.phase.phase.chosen ξ _ hd _ _ (hE ▸ hSw)
    rw [slot_congr F.α.unselected hE _ (hE ▸ hSw) hSw] at h2
    exact (show _ = (F.α.ensemble ξ).gram YM.timeAxis (futureWord a x hx).val
      (YM.OS.travel (futureWord a x hx) ⟨t, ht0⟩).val from h1.symm).trans h2
  rw [hval]
  have hrem : ‖F.α.unselected.atom (YM.OS.linked YM.timeAxis c
          (YM.OS.opposite YM.timeAxis c (futureWord a x hx).val)
          (YM.OS.linked YM.timeAxis ⟨t, ht0⟩ [] (futureWord a x hx).val)) (c + (⟨t, ht0⟩ + c))
        - F.α.unselected.atom (YM.OS.opposite YM.timeAxis c (futureWord a x hx).val) c
          * F.α.unselected.atom (futureWord a x hx).val c‖
      ≤ ‖F.α.unselected.place c (YM.OS.opposite YM.timeAxis c (futureWord a x hx).val)‖
        * ‖F.α.unselected.place c (futureWord a x hx).val‖
        * (2 * (w⁻¹ * Real.exp (-(-Real.log w / ℓ) * t))) :=
    atom_sandwich_sub_le F.α.unselected hc hℓ hw0 hw1 hSu hSb htpos
  calc ‖F.α.space.character ξ (F.α.unselected.slot _ _ hSw)
          - F.α.space.character ξ (F.α.unselected.slot _ c hSu)
            * F.α.space.character ξ (F.α.unselected.slot _ c hSb)‖
      ≤ Cξ * ‖F.α.unselected.atom (YM.OS.linked YM.timeAxis c
            (YM.OS.opposite YM.timeAxis c (futureWord a x hx).val)
            (YM.OS.linked YM.timeAxis ⟨t, ht0⟩ [] (futureWord a x hx).val)) (c + (⟨t, ht0⟩ + c))
          - F.α.unselected.atom (YM.OS.opposite YM.timeAxis c (futureWord a x hx).val) c
            * F.α.unselected.atom (futureWord a x hx).val c‖ := hCξ _ _ _
    _ ≤ Cξ * (‖F.α.unselected.place c (YM.OS.opposite YM.timeAxis c (futureWord a x hx).val)‖
        * ‖F.α.unselected.place c (futureWord a x hx).val‖
        * (2 * (w⁻¹ * Real.exp (-(-Real.log w / ℓ) * t)))) := mul_le_mul_of_nonneg_left hrem hCξ0
    _ = Cξ * (‖F.α.unselected.place c (YM.OS.opposite YM.timeAxis c (futureWord a x hx).val)‖
        * ‖F.α.unselected.place c (futureWord a x hx).val‖ * (2 * w⁻¹))
        * Real.exp (-(-Real.log w / ℓ) * t) := by ring

/-- **The gap inequality of the mixed theory gives the mass gap of the selected phase**, with no hypothesis on
the vacuum of the mixed theory. -/
theorem hasMassGap_of_gapAbove {order : ℕ → ℕ} (hT : (hierarchy F Q).Properties order) {ℓ : ℝ≥0} {κ : ℝ}
    (hℓ : 0 < ℓ) (hκ1 : κ < 1) (hg : GapAbove F.α.room ℓ κ) :
    ∃ Δ : ℝ, (hierarchy F Q).theory.HasMassGap Δ := by
  have hw0 : (0 : ℝ) < max (Real.sqrt κ) (1 / 2) := lt_max_of_lt_right (by norm_num)
  have hw1 : max (Real.sqrt κ) (1 / 2) < 1 :=
    max_lt ((Real.sqrt_lt' one_pos).mpr (by simpa using hκ1)) (by norm_num)
  have hc : ∀ v : F.α.room.H, F.α.room.flow.orth v = 0 →
      ‖F.α.room.flow.E ℓ v‖ ≤ max (Real.sqrt κ) (1 / 2) * ‖v‖ := by
    intro v hv
    have h := contracts_off_ground_of_gapAbove hℓ hg v hv
    have h1 : ‖F.α.room.flow.E ℓ v‖ ≤ Real.sqrt κ * ‖v‖ := by
      have h2 := Real.sqrt_le_sqrt h
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul' κ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h2
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  exact ⟨_, Hierarchy.hasMassGap_of_diagonalDecay hT (hierarchy_euclideanVectorsWith F Q)
    (div_pos (neg_pos.mpr (Real.log_neg hw0 hw1)) (by exact_mod_cast hℓ))
    (diagonalDecay_of_off_ground F Q hc hℓ hw0 hw1)⟩

end main

/-- **The terminal from the gap inequality alone.** The submission's theorem and `OneScaleGap` (the lattice gap
inequality: reflected two-point pairs only, no expectation value, no statement about the vacuum) give the
existence statement with the mass gap. `VacuumUnique` is not used. -/
theorem jointExistenceWithGap_of_gap (h : OneScaleGap) : JointExistenceWithGap := by
  intro g hg
  obtain ⟨C, -, -, hreg, orders⟩ := YangMills.constructed.{0, 0} g hg 1 zero_lt_one
  refine ⟨wilsonFamily C, hreg, fun p hp => ?_⟩
  obtain ⟨q, S, F, L, Q, M, X, core, -⟩ := orders ⟨.full, ⟨p, hp⟩⟩
  obtain ⟨ℓ, κ, hℓ, hκ0, hκ1, hc⟩ := h g hg C _ S F
  obtain ⟨Δ, hΔ⟩ := hasMassGap_of_gapAbove F Q core hℓ hκ1 (gapAbove_of_lattice F hc)
  exact ⟨q.per, q.per.monotone, hierarchy F Q, core, Δ, hΔ⟩

end YangMills
