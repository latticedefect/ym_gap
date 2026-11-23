import YMGap.LogConvexGap
import YMGap.PhaseGap

/-!
# The window door: Gram bounds on windows of time give the mass gap (2026-11-23)

Tom, 2026-11-23: "Port it" (the log-convex converter of `ym-2026-11`, Tom Blackburn and Seth Schultz;
`YMGap/LogConvexGap.lean`).

## What the converter does

For a symmetric semigroup `T(t)` on a real inner-product space, a vector `w` with
`⟨w, T(t) w⟩ ≤ K e^{−(Δ−δ)t}` for `t` in windows `[T₁, 2T₁]` of arbitrarily large `T₁` (every `δ > 0`, the constant
`K` depending on `w` and `δ`) has `‖T(t) w‖ ≤ e^{−Δt} ‖w‖` at every `t ≥ 0`. The vectors with that bound form a
closed subspace (`YMCentre.LogConvexGap.gapSubmodule`). So bounds on windows for a generating set give the
contraction on the closure of its span. Different vectors may use disjoint windows; nothing is uniform in time.

## What is here

* `realT S`: the submission's semigroup (`YM.OS.Semigroup`, complex Hilbert space, time in `ℝ≥0`) on the real
  structure, `t ↦ E(max t 0)`; `realT_zero`, `realT_add`, `realT_self` (symmetry from `Semigroup.swing`).
* **`offGround_of_windows`**: for a set `G` whose real span is dense in the vectors with no ground component
  (`orth v = 0`), bounds on windows for every `ψ ∈ G` give `‖E(t) v‖ ≤ e^{−Δt} ‖v‖` off the ground space at every
  `t`. No uniqueness of the vacuum is used: the ground space of the mixed theory may be large.
* **`hasMassGap_of_windows`**: on the room of a `Final`, through `diagonalDecay_of_off_ground` (`PhaseGap`), the
  mass gap of the selected phase, with no hypothesis on the vacuum of the mixed theory.
* **`WindowGapInput`** (open) and **`jointExistenceWithGap_of_windowGap`**: the terminal.
* **Linked in** (Tom: "Yes, link it"): off the ground space stays off it (`orth_E_eq_zero`); a contraction at one
  time `ℓ` iterates (`norm_E_nsmul_le`) to decay at every time, `‖E(t) v‖ ≤ w⁻¹ e^{−Δt} ‖v‖` with
  `Δ = −log w / ℓ` (`norm_E_le_exp`), which gives the windows (`windows_of_contraction`). So
  **`windowGapInput_of_oneScaleGap`**: R1's `OneScaleGap` implies `WindowGapInput`.

## How strong the input is

It is the gap, in its weakest form: equivalent to the contraction off the ground space, as `ym-2026-11` notes for
its own schedule. What it removes is uniformity in time: a lattice or continuum estimate only has to hold on
windows of time going to infinity, eventually, with its own constant per vector.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.WindowGap

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary
open Filter Set
open scoped NNReal

/-! ## 1. The submission's semigroup on the real structure -/

section Real

variable {H : YM.Hilbert} {a : YM.Axis} (S : YM.OS.Semigroup H a)

/-- The semigroup on the real structure of the Hilbert space, extended to negative times by `E 0`. -/
def realT (t : ℝ) : H →L[ℝ] H := (S.E (Real.toNNReal t)).restrictScalars ℝ

lemma realT_zero : realT S 0 = ContinuousLinearMap.id ℝ H := by
  ext v; simp [realT, S.eZero]

lemma realT_add (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    realT S (s + t) = (realT S s).comp (realT S t) := by
  ext v
  simp [realT, Real.toNNReal_add hs ht, S.time]

lemma realT_self (t : ℝ) (x y : H) (_ht : 0 ≤ t) :
    @inner ℝ H (InnerProductSpace.complexToReal.toInner) (realT S t x) y =
      @inner ℝ H (InnerProductSpace.complexToReal.toInner) x (realT S t y) := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ]
  simp only [realT, ContinuousLinearMap.coe_restrictScalars']
  rw [S.swing]

/-- **Bounds on windows for a generating set give the contraction off the ground space.** -/
theorem offGround_of_windows (G : Set H) {Δ : ℝ}
    (hdense : ∀ v : H, S.orth v = 0 → v ∈ closure (Submodule.span ℝ G : Set H))
    (hwin : ∀ ψ ∈ G, ∀ δ > 0, ∃ K : ℝ, ∀ T₀ : ℝ, ∃ T₁ ≥ T₀, ∀ t ∈ Icc T₁ (2 * T₁),
      (inner ℂ ψ (S.E (Real.toNNReal t) ψ)).re ≤ K * Real.exp (-((Δ - δ) * t))) :
    ∀ (t : ℝ≥0) (v : H), S.orth v = 0 → ‖S.E t v‖ ≤ Real.exp (-Δ * t) * ‖v‖ := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  intro t v hv
  have hwin' : ∀ ψ ∈ G, ∀ δ > 0, ∃ K : ℝ, ∀ T₀ : ℝ, ∃ T₁ ≥ T₀, ∀ t ∈ Icc T₁ (2 * T₁),
      inner ℝ ψ (realT S t ψ) ≤ K * Real.exp (-((Δ - δ) * t)) := by
    intro ψ hψ δ hδ
    obtain ⟨K, hK⟩ := hwin ψ hψ δ hδ
    refine ⟨K, fun T₀ => ?_⟩
    obtain ⟨T₁, hT₁, h⟩ := hK T₀
    refine ⟨T₁, hT₁, fun t ht => ?_⟩
    rw [real_inner_eq_re_inner ℂ]
    exact h t ht
  have hspan : Submodule.span ℝ G ≤
      YMCentre.LogConvexGap.gapSubmodule (realT S) (realT_zero S) (realT_add S) (realT_self S) Δ :=
    Submodule.span_le.mpr fun g hg =>
      YMCentre.LogConvexGap.semigroup_single_of_windows (realT S) (realT_zero S) (realT_add S) (realT_self S) g
        (hwin' g hg)
  have hsub : (Submodule.span ℝ G : Set H) ⊆ {w | ‖realT S t w‖ ≤ Real.exp (-Δ * t) * ‖w‖} :=
    fun w hw => hspan hw t t.2
  have hclosed : IsClosed {w : H | ‖realT S t w‖ ≤ Real.exp (-Δ * t) * ‖w‖} :=
    isClosed_le (continuous_norm.comp (realT S t).continuous) (continuous_const.mul continuous_norm)
  have h := closure_minimal hsub hclosed (hdense v hv)
  simpa [realT] using h

/-! ### A contraction at one time gives decay at every time -/

/-- **Off the ground space stays off the ground space**: `E(t)` is symmetric and fixes the ground space. -/
lemma orth_E_eq_zero (t : ℝ≥0) {v : H} (hv : S.orth v = 0) : S.orth (S.E t v) = 0 := by
  rw [Submodule.starProjection_apply_eq_zero_iff] at hv ⊢
  intro u hu
  rw [← S.swing, (S.fixed u).mp hu t]
  exact hv u hu

/-- The contraction at one time `ℓ`, iterated: `‖E(nℓ) v‖ ≤ wⁿ ‖v‖` off the ground space. -/
lemma norm_E_nsmul_le {ℓ : ℝ≥0} {w : ℝ} (hw : 0 ≤ w)
    (hc : ∀ v : H, S.orth v = 0 → ‖S.E ℓ v‖ ≤ w * ‖v‖) (n : ℕ) {v : H} (hv : S.orth v = 0) :
    ‖S.E (n • ℓ) v‖ ≤ w ^ n * ‖v‖ := by
  induction n with
  | zero => simp [S.eZero]
  | succ n ih =>
    rw [succ_nsmul', S.time, ContinuousLinearMap.comp_apply]
    calc ‖S.E ℓ (S.E (n • ℓ) v)‖ ≤ w * ‖S.E (n • ℓ) v‖ := hc _ (orth_E_eq_zero S _ hv)
      _ ≤ w * (w ^ n * ‖v‖) := mul_le_mul_of_nonneg_left ih hw
      _ = w ^ (n + 1) * ‖v‖ := by ring

/-- **Decay at every time from a contraction at one time**: with `Δ = −log w / ℓ`,
`‖E(t) v‖ ≤ w⁻¹ e^{−Δt} ‖v‖` off the ground space. -/
lemma norm_E_le_exp {ℓ : ℝ≥0} (hℓ : 0 < ℓ) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (hc : ∀ v : H, S.orth v = 0 → ‖S.E ℓ v‖ ≤ w * ‖v‖) (t : ℝ≥0) {v : H} (hv : S.orth v = 0) :
    ‖S.E t v‖ ≤ w⁻¹ * Real.exp (-(-Real.log w / ℓ) * t) * ‖v‖ := by
  have hℓr : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hlog : Real.log w < 0 := Real.log_neg hw0 hw1
  set n := ⌊(t : ℝ) / ℓ⌋₊ with hn
  have hnle : (n : ℝ) * ℓ ≤ t := by
    have h1 : (n : ℝ) ≤ (t : ℝ) / ℓ := Nat.floor_le (div_nonneg t.2 hℓr.le)
    rwa [le_div_iff₀ hℓr] at h1
  have hlt : (t : ℝ) / ℓ < n + 1 := by rw [hn]; exact Nat.lt_floor_add_one _
  have hmono : ‖S.E t v‖ ≤ ‖S.E (n • ℓ) v‖ := by
    refine S.norm_decrease v ?_
    show n • ℓ ≤ t
    rw [← NNReal.coe_le_coe, NNReal.coe_nsmul, nsmul_eq_mul]
    exact hnle
  have hpow : w ^ n ≤ w⁻¹ * Real.exp (-(-Real.log w / ℓ) * t) := by
    have e1 : w ^ n = Real.exp (n * Real.log w) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hw0 n)]
    have e2 : w⁻¹ = Real.exp (-Real.log w) := by rw [Real.exp_neg, Real.exp_log hw0]
    rw [e1, e2, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have e : -Real.log w + -(-Real.log w / ℓ) * t = ((t : ℝ) / ℓ - 1) * Real.log w := by
      field_simp; ring
    rw [e]
    have : ((t : ℝ) / ℓ - 1) ≤ n := by linarith
    nlinarith
  calc ‖S.E t v‖ ≤ ‖S.E (n • ℓ) v‖ := hmono
    _ ≤ w ^ n * ‖v‖ := norm_E_nsmul_le S hw0.le hc n hv
    _ ≤ w⁻¹ * Real.exp (-(-Real.log w / ℓ) * t) * ‖v‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)

/-- **A contraction at one time gives the window bounds**, on the set of all vectors off the ground space, at the
rate `−log w / ℓ`. -/
theorem windows_of_contraction {ℓ : ℝ≥0} (hℓ : 0 < ℓ) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (hc : ∀ v : H, S.orth v = 0 → ‖S.E ℓ v‖ ≤ w * ‖v‖) :
    ∀ ψ ∈ {v : H | S.orth v = 0}, ∀ δ > 0, ∃ K : ℝ, ∀ T₀ : ℝ, ∃ T₁ ≥ T₀, ∀ t ∈ Icc T₁ (2 * T₁),
      (inner ℂ ψ (S.E (Real.toNNReal t) ψ)).re ≤ K * Real.exp (-((-Real.log w / ℓ - δ) * t)) := by
  intro ψ hψ δ hδ
  refine ⟨w⁻¹ * ‖ψ‖ ^ 2, fun T₀ => ⟨max T₀ 0, le_max_left _ _, fun t ht => ?_⟩⟩
  have ht0 : 0 ≤ t := (le_max_right _ _).trans ht.1
  have hE := norm_E_le_exp S hℓ hw0 hw1 hc (Real.toNNReal t) hψ
  rw [Real.coe_toNNReal t ht0] at hE
  have hexp : Real.exp (-(-Real.log w / ℓ) * t) ≤ Real.exp (-((-Real.log w / ℓ - δ) * t)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hwinv : 0 ≤ w⁻¹ := inv_nonneg.mpr hw0.le
  calc (inner ℂ ψ (S.E (Real.toNNReal t) ψ)).re ≤ ‖inner ℂ ψ (S.E (Real.toNNReal t) ψ)‖ := Complex.re_le_norm _
    _ ≤ ‖ψ‖ * ‖S.E (Real.toNNReal t) ψ‖ := norm_inner_le_norm _ _
    _ ≤ ‖ψ‖ * (w⁻¹ * Real.exp (-(-Real.log w / ℓ) * t) * ‖ψ‖) :=
        mul_le_mul_of_nonneg_left hE (norm_nonneg _)
    _ = w⁻¹ * ‖ψ‖ ^ 2 * Real.exp (-(-Real.log w / ℓ) * t) := by ring
    _ ≤ w⁻¹ * ‖ψ‖ ^ 2 * Real.exp (-((-Real.log w / ℓ - δ) * t)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

end Real

/-! ## 2. The mass gap and the terminal -/

section Main

variable {g : GaugeGroup} {C : Family g.core} {p : Extraction.Order} {S : Table C.book}
variable (F : Final C p S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)

/-- **Bounds on windows give the mass gap of the selected phase**, on the room of a `Final`, with no hypothesis on
the vacuum of the mixed theory. -/
theorem hasMassGap_of_windows {order : ℕ → ℕ} (hT : (hierarchy F Q).Properties order) (G : Set F.α.room.H)
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hdense : ∀ v : F.α.room.H, F.α.room.flow.orth v = 0 → v ∈ closure (Submodule.span ℝ G : Set F.α.room.H))
    (hwin : ∀ ψ ∈ G, ∀ δ > 0, ∃ K : ℝ, ∀ T₀ : ℝ, ∃ T₁ ≥ T₀, ∀ t ∈ Icc T₁ (2 * T₁),
      (inner ℂ ψ (F.α.room.flow.E (Real.toNNReal t) ψ)).re ≤ K * Real.exp (-((Δ - δ) * t))) :
    ∃ Δ' : ℝ, (hierarchy F Q).theory.HasMassGap Δ' := by
  have hw0 : 0 < Real.exp (-Δ) := Real.exp_pos _
  have hw1 : Real.exp (-Δ) < 1 := by
    have := Real.exp_lt_exp.mpr (show -Δ < 0 by linarith)
    rwa [Real.exp_zero] at this
  have hc : ∀ v : F.α.room.H, F.α.room.flow.orth v = 0 →
      ‖F.α.room.flow.E 1 v‖ ≤ Real.exp (-Δ) * ‖v‖ := by
    intro v hv
    have h := offGround_of_windows F.α.room.flow G hdense hwin 1 v hv
    simpa using h
  exact ⟨_, Hierarchy.hasMassGap_of_diagonalDecay hT (hierarchy_euclideanVectorsWith F Q)
    (div_pos (neg_pos.mpr (Real.log_neg hw0 hw1)) (by exact_mod_cast one_pos))
    (diagonalDecay_of_off_ground F Q hc one_pos hw0 hw1)⟩

end Main

/-- **The window input** (open): for every family carrying their construction and every `Final` on it, a set of
vectors of the room whose real span is dense off the ground space, and a rate `Δ > 0`, such that each vector has
Gram bounds `⟨ψ, E(t) ψ⟩ ≤ K e^{−(Δ−δ)t}` on windows of time going to infinity, for every `δ > 0`. -/
def WindowGapInput : Prop :=
  ∀ (g : GaugeGroup), g.IsSimple → ∀ (C : YM.Family g.core) (o : Extraction.Order) (S : Table C.book)
    (F : Final C o S), ∃ (G : Set F.α.room.H) (Δ : ℝ), 0 < Δ ∧
      (∀ v : F.α.room.H, F.α.room.flow.orth v = 0 → v ∈ closure (Submodule.span ℝ G : Set F.α.room.H)) ∧
      ∀ ψ ∈ G, ∀ δ > 0, ∃ K : ℝ, ∀ T₀ : ℝ, ∃ T₁ ≥ T₀, ∀ t ∈ Icc T₁ (2 * T₁),
        (inner ℂ ψ (F.α.room.flow.E (Real.toNNReal t) ψ)).re ≤ K * Real.exp (-((Δ - δ) * t))

/-- **The terminal from bounds on windows.** -/
theorem jointExistenceWithGap_of_windowGap (h : WindowGapInput) : JointExistenceWithGap := by
  intro g hg
  obtain ⟨C, -, -, hreg, orders⟩ := YangMills.constructed.{0, 0} g hg 1 zero_lt_one
  refine ⟨wilsonFamily C, hreg, fun p hp => ?_⟩
  obtain ⟨q, S, F, L, Q, M, X, core, -⟩ := orders ⟨.full, ⟨p, hp⟩⟩
  obtain ⟨G, Δ, hΔ, hdense, hwin⟩ := h g hg C _ S F
  obtain ⟨Δ', hΔ'⟩ := hasMassGap_of_windows F Q core G hΔ hdense hwin
  exact ⟨q.per, q.per.monotone, hierarchy F Q, core, Δ', hΔ'⟩

/-! ## 3. The one-scale gap gives the window input -/

/-- **`OneScaleGap` implies `WindowGapInput`**: the lattice gap inequality gives a contraction of the room's
semigroup off the ground space at one time (`gapAbove_of_lattice`, `contracts_off_ground_of_gapAbove`); iterated,
it is decay at every time (`norm_E_le_exp`), which is more than the windows ask (`windows_of_contraction`), on the
set of all vectors off the ground space. So the window input is weaker than R1's one-scale gap inequality. -/
theorem windowGapInput_of_oneScaleGap (h : OneScaleGap) : WindowGapInput := by
  intro g hg C o S F
  obtain ⟨ℓ, κ, hℓ, hκ0, hκ1, hlat⟩ := h g hg C o S F
  have hga := gapAbove_of_lattice F hlat
  set w := max (Real.sqrt κ) (1 / 2) with hw
  have hw0 : (0 : ℝ) < w := lt_max_of_lt_right (by norm_num)
  have hw1 : w < 1 := max_lt ((Real.sqrt_lt' one_pos).mpr (by simpa using hκ1)) (by norm_num)
  have hc : ∀ v : F.α.room.H, F.α.room.flow.orth v = 0 → ‖F.α.room.flow.E ℓ v‖ ≤ w * ‖v‖ := by
    intro v hv
    have h1 := contracts_off_ground_of_gapAbove hℓ hga v hv
    have h2 : ‖F.α.room.flow.E ℓ v‖ ≤ Real.sqrt κ * ‖v‖ := by
      have h3 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul' κ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h3
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  refine ⟨{v | F.α.room.flow.orth v = 0}, -Real.log w / ℓ,
    div_pos (neg_pos.mpr (Real.log_neg hw0 hw1)) (by exact_mod_cast hℓ), fun v hv => ?_,
    windows_of_contraction F.α.room.flow hℓ hw0 hw1 hc⟩
  exact subset_closure (Submodule.subset_span hv)

end YangMills.WindowGap
