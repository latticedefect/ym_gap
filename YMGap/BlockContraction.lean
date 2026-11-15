import YMGap.ConstructedPhases

/-!
# One inequality at one block scale (2026-11-15)

The open statement was uniform exponential clustering of the lattice family: a bound for all insertions, all shapes,
all separations, uniform in the lattice spacing and the volume. This file replaces it by one inequality at one
scale, for the submission's construction, and proves that the old statement implies the new one.

## The inequality

Block the theory in Euclidean time by a length `ℓ`: integrate out everything between two time slices a distance
`ℓ` apart. What is left is one step of the blocked transfer operator, `e^{−ℓH}`, on the Osterwalder–Schrader space
of the mixed table (their `Chamber.flow.E ℓ`). The inequality is

  `‖e^{−ℓH} u‖ ≤ w · ‖u‖` for every `u` orthogonal to the vacuum, with one `ℓ > 0` and one `w < 1`

(`ContractsAt V ℓ w`). In correlations, for a finite combination `Ψ` of words in the future half-space and its
reflection `θΨ`: `S(θΨ · τ_{2ℓ} Ψ) − |S(Ψ)|² ≤ w² · (S(θΨ · Ψ) − |S(Ψ)|²)` (`contractsAt_of_stems`).

Blocking in time is exact, which is why the statement is about the transfer operator. An effective plaquette
weight in all four directions (the Migdal–Kadanoff picture of the thesis) is not an exact description of the
family's correlations, so no statement about it is made here.

## What is here

* `ContractsAt`, `offVacuum`, `norm_E_nsmul_le`, **`norm_E_le_exp`**: one step of contraction gives
  `‖e^{−tH} u‖ ≤ w⁻¹ e^{−Δt} ‖u‖` for all `t`, with `Δ = −log w / ℓ`.
* `norm_inner_E_sub_le`: `⟪v, e^{−tH} v⟫` converges to `|⟪Ω, v⟫|²` at the rate `Δ`, for every `v`.
* `uniqueHeat_of_contractsAt`: the vacuum is unique.
* `contractsAt_of_stems`: it suffices to check the inequality on finite combinations of words.
* **`hasMassGap_of_contractsAt`**: for a hierarchy of the construction, the mass gap `−log w / ℓ`.
* `ConstructedBlockContraction`, **`jointExistenceWithGap_of_blockContraction`**: the terminal from the one-scale
  inequality.
* `decaying`, `norm_E_sq_le`, **`norm_E_le_of_eventually`**: decay of `‖e^{−tH} u‖` at the rate `Δ` for large `t`
  is decay at the rate `Δ` from time zero with constant one (the semigroup is self-adjoint).
* `dense_span_ordered_plants`, `contractsAt_of_decaying`, **`contractsAt_of_timeClusters`**,
  **`constructedBlockContraction_of_uniform`**: clustering of the mixed state at the rate `Δ` gives
  `ContractsAt V ℓ e^{−Δℓ}` for every `ℓ`, so `ConstructedUniformClustering` implies `ConstructedBlockContraction`.

So the one-scale inequality is implied by uniform clustering and implies the mass gap, with the same rate:
`w = e^{−Δℓ}` gives back `−log w / ℓ = Δ`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary
open Function Set MeasureTheory Filter
open scoped Topology NNReal InnerProductSpace Matrix.Norms.Frobenius ComplexConjugate

/-! ### One step of contraction in a chamber -/

section chamber

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book} {V : YM.OS.Chamber S YM.timeAxis}

/-- **The one-scale inequality.** One step of the transfer operator blocked to Euclidean time `ℓ` contracts every
vector orthogonal to the vacuum by the factor `w`. -/
def ContractsAt (V : YM.OS.Chamber S YM.timeAxis) (ℓ : ℝ≥0) (w : ℝ) : Prop :=
  ∀ u : V.H, inner ℂ V.omega u = 0 → ‖V.flow.E ℓ u‖ ≤ w * ‖u‖

lemma ContractsAt.mono {ℓ : ℝ≥0} {w w' : ℝ} (h : ContractsAt V ℓ w) (hw : w ≤ w') : ContractsAt V ℓ w' :=
  fun u hu => (h u hu).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg u))

lemma E_omega (t : ℝ≥0) : V.flow.E t V.omega = V.omega := (V.flow.fixed _).1 V.omega0.2 t

lemma inner_omega_E (t : ℝ≥0) (u : V.H) : inner ℂ V.omega (V.flow.E t u) = inner ℂ V.omega u := by
  rw [← V.flow.swing, E_omega]

lemma inner_omega_omega (hb : S.Basic) : inner ℂ V.omega V.omega = (1 : ℂ) := by
  have hnorm : ‖V.omega‖ = 1 := YM.OS.nil_norm V.GNS hb
  rw [inner_self_eq_norm_sq_to_K, hnorm]
  simp

/-- The component of a vector orthogonal to the vacuum. -/
def offVacuum (V : YM.OS.Chamber S YM.timeAxis) (v : V.H) : V.H := v - inner ℂ V.omega v • V.omega

lemma inner_omega_offVacuum (hb : S.Basic) (v : V.H) : inner ℂ V.omega (offVacuum V v) = 0 := by
  rw [offVacuum, inner_sub_right, inner_smul_right, inner_omega_omega hb, mul_one, sub_self]

lemma offVacuum_of_orth {u : V.H} (hu : inner ℂ V.omega u = 0) : offVacuum V u = u := by
  simp [offVacuum, hu]

lemma continuous_offVacuum : Continuous fun z : V.H => offVacuum V z :=
  continuous_id.sub ((continuous_const.inner continuous_id).smul continuous_const)

lemma E_offVacuum (t : ℝ≥0) (v : V.H) : V.flow.E t (offVacuum V v) = offVacuum V (V.flow.E t v) := by
  unfold offVacuum
  rw [map_sub, map_smul, E_omega, inner_omega_E]

/-- `⟪v, e^{−tH} v'⟫ − ⟪v, Ω⟫⟪Ω, v'⟫` is the same form on the components orthogonal to the vacuum. -/
lemma inner_offVacuum_E (hb : S.Basic) (t : ℝ≥0) (v v' : V.H) :
    inner ℂ (offVacuum V v) (V.flow.E t (offVacuum V v'))
      = inner ℂ v (V.flow.E t v') - conj (inner ℂ V.omega v) * inner ℂ V.omega v' := by
  have h3 := inner_omega_omega (V := V) hb
  have hvω : inner ℂ v V.omega = conj (inner ℂ V.omega v) := (inner_conj_symm v V.omega).symm
  rw [E_offVacuum]
  unfold offVacuum
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, inner_omega_E, h3, hvω]
  ring

/-- `k` steps contract by `wᵏ`. -/
lemma norm_E_nsmul_le {ℓ : ℝ≥0} {w : ℝ} (hc : ContractsAt V ℓ w) (hw : 0 ≤ w) (k : ℕ) (u : V.H)
    (hu : inner ℂ V.omega u = 0) : ‖V.flow.E (k • ℓ) u‖ ≤ w ^ k * ‖u‖ := by
  induction k generalizing u with
  | zero => simp [V.flow.eZero]
  | succ k ih =>
    rw [succ_nsmul, V.flow.time, ContinuousLinearMap.comp_apply]
    have h1 := ih (V.flow.E ℓ u) (by rw [inner_omega_E]; exact hu)
    calc ‖V.flow.E (k • ℓ) (V.flow.E ℓ u)‖ ≤ w ^ k * ‖V.flow.E ℓ u‖ := h1
      _ ≤ w ^ k * (w * ‖u‖) := mul_le_mul_of_nonneg_left (hc u hu) (pow_nonneg hw k)
      _ = w ^ (k + 1) * ‖u‖ := by ring

/-- **One step of contraction gives exponential decay at every time**, at the rate `−log w / ℓ`. -/
theorem norm_E_le_exp {ℓ : ℝ≥0} {w : ℝ} (hc : ContractsAt V ℓ w) (hℓ : 0 < ℓ) (hw0 : 0 < w) (hw1 : w < 1)
    (t : ℝ≥0) (u : V.H) (hu : inner ℂ V.omega u = 0) :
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
  have h2 := norm_E_nsmul_le hc hw0.le k u hu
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

/-- **`⟪v, e^{−tH} v⟫` converges to `|⟪Ω, v⟫|²` at the rate `−log w / ℓ`**, for every vector. -/
theorem norm_inner_E_sub_le (hb : S.Basic) {ℓ : ℝ≥0} {w : ℝ} (hc : ContractsAt V ℓ w) (hℓ : 0 < ℓ)
    (hw0 : 0 < w) (hw1 : w < 1) (v : V.H) (t : ℝ≥0) :
    ‖inner ℂ v (V.flow.E t v) - conj (inner ℂ V.omega v) * inner ℂ V.omega v‖
      ≤ (w⁻¹ * ‖offVacuum V v‖ ^ 2) * Real.exp (-(-Real.log w / ℓ) * t) := by
  rw [← inner_offVacuum_E hb t v v]
  have h1 := norm_E_le_exp hc hℓ hw0 hw1 t (offVacuum V v) (inner_omega_offVacuum hb v)
  calc ‖inner ℂ (offVacuum V v) (V.flow.E t (offVacuum V v))‖
      ≤ ‖offVacuum V v‖ * ‖V.flow.E t (offVacuum V v)‖ := norm_inner_le_norm _ _
    _ ≤ ‖offVacuum V v‖ * (w⁻¹ * Real.exp (-(-Real.log w / ℓ) * t) * ‖offVacuum V v‖) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = (w⁻¹ * ‖offVacuum V v‖ ^ 2) * Real.exp (-(-Real.log w / ℓ) * t) := by ring

/-- **The one-scale inequality makes the vacuum unique.** -/
theorem uniqueHeat_of_contractsAt (hb : S.Basic) {ℓ : ℝ≥0} {w : ℝ} (hc : ContractsAt V ℓ w) (hw1 : w < 1) :
    V.UniqueHeat := by
  intro v
  refine ⟨inner ℂ V.omega v.val, Subtype.ext ?_⟩
  have hfix : V.flow.E ℓ (offVacuum V v.val) = offVacuum V v.val := by
    rw [E_offVacuum, (V.flow.fixed _).1 v.2 ℓ]
  have h := hc _ (inner_omega_offVacuum hb v.val)
  rw [hfix] at h
  have h0 : ‖offVacuum V v.val‖ = 0 := by
    by_contra hne
    have hpos := lt_of_le_of_ne (norm_nonneg (offVacuum V v.val)) (Ne.symm hne)
    nlinarith [mul_pos (sub_pos.mpr hw1) hpos]
  exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm

/-- **It suffices to check the inequality on finite combinations of words.** With `v` a finite combination of
vectors of words, `‖e^{−ℓH} (v − ⟪Ω, v⟫Ω)‖² = ⟪v, e^{−2ℓH} v⟫ − |⟪Ω, v⟫|²` and
`‖v − ⟪Ω, v⟫Ω‖² = ⟪v, v⟫ − |⟪Ω, v⟫|²` are finite sums of correlations of the table. -/
theorem contractsAt_of_stems {ℓ : ℝ≥0} {w : ℝ}
    (h : ∀ c : YM.OS.Future C.book YM.timeAxis →₀ ℂ,
      ‖V.flow.E ℓ (offVacuum V (V.GNS.stems c))‖ ≤ w * ‖offVacuum V (V.GNS.stems c)‖) :
    ContractsAt V ℓ w := by
  intro u hu
  have hclosed : IsClosed {z : V.H | ‖V.flow.E ℓ (offVacuum V z)‖ ≤ w * ‖offVacuum V z‖} :=
    isClosed_le ((V.flow.E ℓ).continuous.comp continuous_offVacuum).norm
      (continuous_const.mul continuous_offVacuum.norm)
  have hall := V.GNS.whole.induction_on
    (p := fun z => ‖V.flow.E ℓ (offVacuum V z)‖ ≤ w * ‖offVacuum V z‖) u hclosed h
  rwa [offVacuum_of_orth hu] at hall

/-! ### From eventual decay to the one-scale inequality -/

lemma offVacuum_zero : offVacuum V (0 : V.H) = 0 := by simp [offVacuum]

lemma offVacuum_add (a b : V.H) : offVacuum V (a + b) = offVacuum V a + offVacuum V b := by
  simp only [offVacuum, inner_add_right, add_smul]
  abel

lemma offVacuum_smul (c : ℂ) (a : V.H) : offVacuum V (c • a) = c • offVacuum V a := by
  simp only [offVacuum, inner_smul_right, smul_sub, mul_smul]

/-- The vectors on whose component orthogonal to the vacuum `e^{−tH}` decays, for large `t`, at the rate `Δ`.
A subspace, by the triangle inequality. -/
def decaying (V : YM.OS.Chamber S YM.timeAxis) (Δ : ℝ) : Submodule ℂ V.H where
  carrier := {z | ∃ K t₀ : ℝ, ∀ t : ℝ≥0, t₀ ≤ (t : ℝ) →
    ‖V.flow.E t (offVacuum V z)‖ ≤ K * Real.exp (-Δ * (t : ℝ))}
  zero_mem' := ⟨0, 0, fun t _ => by simp [offVacuum_zero]⟩
  add_mem' := by
    rintro a b ⟨K₁, t₁, h₁⟩ ⟨K₂, t₂, h₂⟩
    refine ⟨K₁ + K₂, max t₁ t₂, fun t ht => ?_⟩
    rw [offVacuum_add, map_add, add_mul]
    exact (norm_add_le _ _).trans
      (add_le_add (h₁ t ((le_max_left _ _).trans ht)) (h₂ t ((le_max_right _ _).trans ht)))
  smul_mem' := by
    rintro c a ⟨K, t₀, h⟩
    refine ⟨‖c‖ * K, t₀, fun t ht => ?_⟩
    rw [offVacuum_smul, map_smul, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h t ht) (norm_nonneg c)

/-- `‖e^{−sH} u‖² ≤ ‖u‖ · ‖e^{−2sH} u‖`: the semigroup is self-adjoint. -/
lemma norm_E_sq_le (s : ℝ≥0) (u : V.H) : ‖V.flow.E s u‖ ^ 2 ≤ ‖u‖ * ‖V.flow.E (s + s) u‖ := by
  have h1 : inner ℂ (V.flow.E s u) (V.flow.E s u) = inner ℂ u (V.flow.E (s + s) u) := by
    rw [V.flow.swing, V.flow.time]
    rfl
  have h2 : ‖V.flow.E s u‖ ^ 2 = ‖inner ℂ u (V.flow.E (s + s) u)‖ := by
    rw [← h1, inner_self_eq_norm_sq_to_K]
    simp
  rw [h2]
  exact norm_inner_le_norm _ _

/-- **Decay at the rate `Δ` for large times is decay at the rate `Δ` from time zero, with constant one.** From
`‖e^{−sH} u‖² ≤ ‖u‖ · ‖e^{−2sH} u‖`: the normalised norm `φ(t) = ‖e^{−tH} u‖ / ‖u‖` satisfies
`φ(t)^{2ᵏ} ≤ φ(2ᵏ t)`, and if `φ(t) > e^{−Δt}` the left side outgrows the bound at `2ᵏ t`. -/
theorem norm_E_le_of_eventually {Δ K t₀ : ℝ} {u : V.H}
    (h : ∀ t : ℝ≥0, t₀ ≤ (t : ℝ) → ‖V.flow.E t u‖ ≤ K * Real.exp (-Δ * (t : ℝ))) (t : ℝ≥0) :
    ‖V.flow.E t u‖ ≤ Real.exp (-Δ * (t : ℝ)) * ‖u‖ := by
  rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hupos
  · have hu : u = 0 := norm_eq_zero.mp hu0.symm
    simp [hu]
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | htpos
  · simp [V.flow.eZero]
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ≥0 → ℝ, ∀ s, φ s = ‖V.flow.E s u‖ / ‖u‖ := ⟨_, fun _ => rfl⟩
  have hφ0 : ∀ s, 0 ≤ φ s := fun s => by rw [hφ]; exact div_nonneg (norm_nonneg _) hupos.le
  have hφsq : ∀ s, φ s ^ 2 ≤ φ (s + s) := by
    intro s
    have hN := norm_E_sq_le s u
    rw [hφ, hφ, div_pow, div_le_div_iff₀ (pow_pos hupos 2) hupos]
    nlinarith [mul_le_mul_of_nonneg_right hN hupos.le]
  have hpow : ∀ k : ℕ, φ t ^ (2 ^ k) ≤ φ ((2 ^ k) • t) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : (2 ^ (k + 1)) • t = (2 ^ k) • t + (2 ^ k) • t := by rw [pow_succ, mul_two, add_nsmul]
      calc φ t ^ (2 ^ (k + 1)) = (φ t ^ (2 ^ k)) ^ 2 := by rw [pow_succ, pow_mul]
        _ ≤ φ ((2 ^ k) • t) ^ 2 := pow_le_pow_left₀ (pow_nonneg (hφ0 t) _) ih 2
        _ ≤ φ ((2 ^ k) • t + (2 ^ k) • t) := hφsq _
        _ = φ ((2 ^ (k + 1)) • t) := by rw [e]
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = φ t * Real.exp (Δ * (t : ℝ)) := ⟨_, rfl⟩
  have hcancel : Real.exp (-Δ * (t : ℝ)) * Real.exp (Δ * (t : ℝ)) = 1 := by
    rw [← Real.exp_add]
    simp
  have hr1 : 1 < r := by
    have h1 : Real.exp (-Δ * (t : ℝ)) < φ t := by
      rw [hφ, lt_div_iff₀ hupos]
      exact hcon
    calc 1 = Real.exp (-Δ * (t : ℝ)) * Real.exp (Δ * (t : ℝ)) := hcancel.symm
      _ < φ t * Real.exp (Δ * (t : ℝ)) := mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
      _ = r := hr.symm
  have htwo : Tendsto (fun k : ℕ => 2 ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℕ) < 2)
  have htend : Tendsto (fun k : ℕ => r ^ (2 ^ k)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hr1).comp htwo
  have htime : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ) * (t : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp htwo).atTop_mul_const (by exact_mod_cast htpos)
  obtain ⟨k, hk1, hk2⟩ := ((htend.eventually (eventually_gt_atTop (K / ‖u‖))).and
    (htime.eventually (eventually_ge_atTop t₀))).exists
  have hcoe : (((2 ^ k) • t : ℝ≥0) : ℝ) = ((2 ^ k : ℕ) : ℝ) * (t : ℝ) := by simp [nsmul_eq_mul]
  have hdec := h ((2 ^ k) • t) (by rw [hcoe]; exact hk2)
  rw [hcoe] at hdec
  have hle : φ t ^ (2 ^ k) ≤ K / ‖u‖ * Real.exp (-Δ * (((2 ^ k : ℕ) : ℝ) * (t : ℝ))) := by
    calc φ t ^ (2 ^ k) ≤ φ ((2 ^ k) • t) := hpow k
      _ = ‖V.flow.E ((2 ^ k) • t) u‖ / ‖u‖ := hφ _
      _ ≤ (K * Real.exp (-Δ * (((2 ^ k : ℕ) : ℝ) * (t : ℝ)))) / ‖u‖ :=
          div_le_div_of_nonneg_right hdec hupos.le
      _ = K / ‖u‖ * Real.exp (-Δ * (((2 ^ k : ℕ) : ℝ) * (t : ℝ))) := by ring
  have heq : φ t ^ (2 ^ k) = r ^ (2 ^ k) * Real.exp (-Δ * (((2 ^ k : ℕ) : ℝ) * (t : ℝ))) := by
    have e1 : φ t = r * Real.exp (-Δ * (t : ℝ)) := by
      rw [hr, mul_assoc, mul_comm (Real.exp (Δ * (t : ℝ))), hcancel, mul_one]
    have e2 : Real.exp (-Δ * (((2 ^ k : ℕ) : ℝ) * (t : ℝ))) = Real.exp (-Δ * (t : ℝ)) ^ (2 ^ k) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [e2, ← mul_pow, ← e1]
  rw [heq] at hle
  exact absurd hk1 (not_lt.mpr (le_of_mul_le_mul_right hle (Real.exp_pos _)))

/-- The vectors of words at strictly increasing positive times span a dense subspace. -/
lemma dense_span_ordered_plants (hs : S.Symmetric) (hp : S.Smooth) :
    Dense ((Submodule.span ℂ {v : V.H | ∃ (n : ℕ) (a : Fin n → S.Tag) (x : Fin n → Spacetime)
      (hx : Hierarchy.FutureOrdered x), v = V.GNS.plant (futureWord a x hx)} : Submodule ℂ V.H)
        : Set V.H) := by
  have hle : Submodule.span ℂ (Set.range V.GNS.plant)
      ≤ (Submodule.span ℂ {v : V.H | ∃ (n : ℕ) (a : Fin n → S.Tag) (x : Fin n → Spacetime)
          (hx : Hierarchy.FutureOrdered x), v = V.GNS.plant (futureWord a x hx)}).topologicalClosure := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨b, rfl⟩
    refine YM.EveryPhase.plant_mem_of_ordered (S := S) hs hp (fun _ => le_rfl)
      (Submodule.isClosed_topologicalClosure _) (fun n a x hx hmono => ?_) b
    refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
    exact ⟨n, a, x.ofLp, ⟨fun i => hx.2 i, hmono⟩, rfl⟩
  intro z
  have hz := (V.GNS.dense.mono hle) z
  rwa [Submodule.topologicalClosure_coe, closure_closure] at hz

/-- **If `e^{−tH}` decays at the rate `Δ` for large times on the words at strictly increasing positive times, the
one-scale inequality holds at every scale `ℓ`, with `w = e^{−Δℓ}`.** -/
theorem contractsAt_of_decaying (hs : S.Symmetric) (hp : S.Smooth) {Δ : ℝ}
    (h : ∀ (n : ℕ) (a : Fin n → S.Tag) (x : Fin n → Spacetime) (hx : Hierarchy.FutureOrdered x),
      V.GNS.plant (futureWord a x hx) ∈ decaying V Δ) (ℓ : ℝ≥0) :
    ContractsAt V ℓ (Real.exp (-Δ * (ℓ : ℝ))) := by
  have hspan : Submodule.span ℂ {v : V.H | ∃ (n : ℕ) (a : Fin n → S.Tag) (x : Fin n → Spacetime)
      (hx : Hierarchy.FutureOrdered x), v = V.GNS.plant (futureWord a x hx)} ≤ decaying V Δ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨n, a, x, hx, rfl⟩
    exact h n a x hx
  have hclosed : IsClosed {z : V.H | ‖V.flow.E ℓ (offVacuum V z)‖
      ≤ Real.exp (-Δ * (ℓ : ℝ)) * ‖offVacuum V z‖} :=
    isClosed_le ((V.flow.E ℓ).continuous.comp continuous_offVacuum).norm
      (continuous_const.mul continuous_offVacuum.norm)
  intro u hu
  have hmem := closure_minimal (fun z hz => by
    obtain ⟨K, t₀, hK⟩ := hspan hz
    exact norm_E_le_of_eventually hK ℓ) hclosed (dense_span_ordered_plants hs hp u)
  have hmem' : ‖V.flow.E ℓ (offVacuum V u)‖ ≤ Real.exp (-Δ * (ℓ : ℝ)) * ‖offVacuum V u‖ := hmem
  rwa [offVacuum_of_orth hu] at hmem'

end chamber

/-! ### The mass gap of a hierarchy of the construction -/

section main

variable {g : GaugeGroup} {C : Family g.core} {p : Extraction.Order} {S : Table C.book}
variable (F : Final C p S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)

/-- The one-scale inequality in the mixed theory gives the diagonal decay of the selected phase. -/
theorem diagonalDecay_of_contractsAt {ℓ : ℝ≥0} {w : ℝ} (hc : ContractsAt F.α.room ℓ w) (hℓ : 0 < ℓ)
    (hw0 : 0 < w) (hw1 : w < 1) : (hierarchy F Q).DiagonalDecay starTag (-Real.log w / ℓ) := by
  intro n a x hx
  have hb := F.room.kernel.laws
  have hs := hb.toSymmetric
  have hr : S.respects S := fun _ => le_rfl
  have hph := phasesAgree_of_uniqueHeat F Q (uniqueHeat_of_contractsAt hb hc hw1)
  refine ⟨w⁻¹ * ‖offVacuum F.α.room (F.α.room.GNS.plant (futureWord a x hx))‖ ^ 2, 0,
    conj (inner ℂ F.α.room.omega (F.α.room.GNS.plant (futureWord a x hx)))
      * inner ℂ F.α.room.omega (F.α.room.GNS.plant (futureWord a x hx)), fun t _ ht0 => ?_⟩
  rw [hph (hierarchy F Q).selected _ _ ((Hierarchy.mem_separated_iff _).mpr (hx.injective_append ht0))]
  have hval : (hierarchy F Q).correlation none (Fin.append (fun i => starTag (a i.rev)) a)
      (WithLp.toLp 2 (Fin.append (Hierarchy.reflected x) fun j => x j + Hierarchy.timeShift t))
      = inner ℂ (F.α.room.GNS.plant (futureWord a x hx))
          (F.α.room.flow.E ⟨t, ht0⟩ (F.α.room.GNS.plant (futureWord a x hx))) := by
    rw [← F.α.room.atBirth, F.α.room.GNS.measure]
    exact (gram_travel_eq_useAt hs hr a x hx t ht0).symm
  rw [hval]
  exact norm_inner_E_sub_le hb hc hℓ hw0 hw1 _ ⟨t, ht0⟩

/-- **The one-scale inequality gives the mass gap** `−log w / ℓ`, for a hierarchy of the construction. -/
theorem hasMassGap_of_contractsAt {order : ℕ → ℕ} (hT : (hierarchy F Q).Properties order) {ℓ : ℝ≥0}
    {w : ℝ} (hc : ContractsAt F.α.room ℓ w) (hℓ : 0 < ℓ) (hw0 : 0 < w) (hw1 : w < 1) :
    (hierarchy F Q).theory.HasMassGap (-Real.log w / ℓ) :=
  Hierarchy.hasMassGap_of_diagonalDecay hT (hierarchy_euclideanVectorsWith F Q)
    (div_pos (neg_pos.mpr (Real.log_neg hw0 hw1)) (by exact_mod_cast hℓ))
    (diagonalDecay_of_contractsAt F Q hc hℓ hw0 hw1)

/-- **Clustering of the mixed state gives the one-scale inequality at every scale**, with `w = e^{−Δℓ}`. -/
theorem contractsAt_of_timeClusters {Δ : ℝ} (hcl : (hierarchy F Q).TimeClustersAt none Δ) (ℓ : ℝ≥0) :
    ContractsAt F.α.room ℓ (Real.exp (-Δ * (ℓ : ℝ))) := by
  have hb := F.room.kernel.laws
  refine contractsAt_of_decaying hb.toSymmetric F.room.kernel.smooth (fun n a x hx => ?_) ℓ
  obtain ⟨K, t₀, hK⟩ := heat_plant_bound F Q hcl a x hx
  refine ⟨Real.sqrt (max K 0), t₀ / 2, fun t ht => ?_⟩
  have hcoe : ((t + t : ℝ≥0) : ℝ) = (t : ℝ) + t := NNReal.coe_add t t
  have h2 := hK (t + t) (by rw [hcoe]; linarith)
  rw [← inner_offVacuum_E hb (t + t), hcoe] at h2
  have h1 : inner ℂ (offVacuum F.α.room (F.α.room.GNS.plant (futureWord a x hx)))
      (F.α.room.flow.E (t + t) (offVacuum F.α.room (F.α.room.GNS.plant (futureWord a x hx))))
      = ((‖F.α.room.flow.E t (offVacuum F.α.room (F.α.room.GNS.plant (futureWord a x hx)))‖ : ℝ) : ℂ) ^ 2 := by
    rw [F.α.room.flow.time, ContinuousLinearMap.comp_apply, ← F.α.room.flow.swing,
      inner_self_eq_norm_sq_to_K]
    rfl
  rw [h1] at h2
  have hn : ‖(((‖F.α.room.flow.E t (offVacuum F.α.room (F.α.room.GNS.plant (futureWord a x hx)))‖ : ℝ)
      : ℂ)) ^ 2‖ = ‖F.α.room.flow.E t (offVacuum F.α.room (F.α.room.GNS.plant (futureWord a x hx)))‖ ^ 2 := by
    simp
  rw [hn] at h2
  have he : Real.exp (-Δ * ((t : ℝ) + t)) = Real.exp (-Δ * (t : ℝ)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  calc ‖F.α.room.flow.E t (offVacuum F.α.room (F.α.room.GNS.plant (futureWord a x hx)))‖ ^ 2
      ≤ K * Real.exp (-Δ * ((t : ℝ) + t)) := h2
    _ ≤ max K 0 * Real.exp (-Δ * ((t : ℝ) + t)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ = (Real.sqrt (max K 0) * Real.exp (-Δ * (t : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_max_right _ _), he]

end main

/-! ### The terminal from the one-scale inequality -/

/-- **The one-scale inequality for the submission's construction (physics; open).** The submission's existence
theorem, in the form its construction gives it, with one addition: in the Osterwalder–Schrader space of the mixed
table, one step of the transfer operator blocked to some Euclidean time `ℓ > 0` contracts everything orthogonal to
the vacuum by some `w < 1`. -/
def ConstructedBlockContraction : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∃ C : Family g.core, WilsonRegularity (wilsonFamily C) ∧
    ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
      ∃ (o : Extraction.Order) (S : Table C.book) (F : Final C o S)
        (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin),
        (hierarchy F Q).Properties (p ∘ q) ∧
          ∃ (ℓ : ℝ≥0) (w : ℝ), 0 < ℓ ∧ w < 1 ∧ ContractsAt F.α.room ℓ w

/-- **The terminal from the one-scale inequality.** -/
theorem jointExistenceWithGap_of_blockContraction (h : ConstructedBlockContraction) :
    JointExistenceWithGap := by
  intro g hg
  obtain ⟨C, hreg, horders⟩ := h g hg
  refine ⟨wilsonFamily C, hreg, fun p hp => ?_⟩
  obtain ⟨q, hq, o, S, F, Q, hT, ℓ, w, hℓ, hw1, hc⟩ := horders p hp
  have hc' : ContractsAt F.α.room ℓ (max w (1 / 2)) := hc.mono (le_max_left _ _)
  exact ⟨q, hq, hierarchy F Q, hT, _,
    hasMassGap_of_contractsAt F Q hT hc' hℓ (lt_max_of_lt_right (by norm_num)) (max_lt hw1 (by norm_num))⟩

/-- **Uniform clustering gives the one-scale inequality**: the open statement of this file follows from the
earlier one (`ConstructedUniformClustering`), with `ℓ = 1` and `w = e^{−Δ}`. -/
theorem constructedBlockContraction_of_uniform (h : ConstructedUniformClustering) :
    ConstructedBlockContraction := by
  intro g hg
  obtain ⟨C, hreg, Δ, hΔ, hcl, horders⟩ := h g hg
  refine ⟨C, hreg, fun p hp => ?_⟩
  obtain ⟨q, hq, o, S, F, Q, hT⟩ := horders p hp
  refine ⟨q, hq, o, S, F, Q, hT, 1, Real.exp (-Δ * ((1 : ℝ≥0) : ℝ)), one_pos, ?_,
    contractsAt_of_timeClusters F Q (hierarchy_timeClusters F Q hcl) 1⟩
  have hlt : Real.exp (-Δ * ((1 : ℝ≥0) : ℝ)) < Real.exp 0 := Real.exp_lt_exp.mpr (by simpa using hΔ)
  rwa [Real.exp_zero] at hlt

end YangMills
