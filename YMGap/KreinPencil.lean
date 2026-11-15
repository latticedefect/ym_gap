import YMGap.BlockContraction

/-!
# The pencil form of the transfer step: Krein index one, the swap, and areas (2026-11-15)

The thesis's Brandt tower carries a **pencil form** (`brandt_bridge/BrandtBridge/PontryaginPencil.lean`, sealed in
rh-lean as `RH.BrandtTower.pen`):

  `pen ℓ u v = 4ℓ ⟪u, v⟫ − ⟪T_ℓ u, T_ℓ v⟫`.

It is nonnegative on the cusp hyperplane `⟪𝟙, w⟫ = 0` (Ramanujan at `ℓ`: `‖T_ℓ w‖ ≤ 2√ℓ ‖w‖`), negative on the
photon `𝟙` (`T_ℓ 𝟙 = (ℓ+1) 𝟙`), so it has no negative-definite plane: the Krein index is at most one
(`pen_noNegPlane`, `pencilGram_card_negEigen_le_one`, `RH.KreinLanger.pencilRealisation_card_negEigen_le_one`). The
Fricke involution `W` commutes with everything and fixes the photon, so the `W`-odd sector has no ghost
(`RH.LocalWeil.pen_frickeOdd_nonneg`).

The one-scale inequality of this project, `ContractsAt V ℓ w` (`‖e^{−ℓH}u‖ ≤ w‖u‖` for `u` orthogonal to the
vacuum), is the same statement for the transfer step of the Wilson theory, term for term:

| Brandt tower | here |
|---|---|
| `T_ℓ` | `E_ℓ = e^{−ℓH}` (`V.flow.E ℓ`) |
| the photon `𝟙`, `T_ℓ 𝟙 = (ℓ+1) 𝟙` | the vacuum `Ω`, `E_ℓ Ω = Ω` |
| Ramanujan at `ℓ` on `⟪𝟙, w⟫ = 0` | `ContractsAt V ℓ w` |
| `pen ℓ u u = 4ℓ‖u‖² − ‖T_ℓ u‖²` | `pencil V ℓ w u = w²‖u‖² − ‖E_ℓ u‖²` |

In the thesis the positivity on the cusp hyperplane is Deligne's theorem, a field of the structure. Here it is the
open statement. This file carries over what the thesis proves on top of that field. It is linear algebra, and for
the transfer step every implication reverses, so each item below is a form of the open statement.

## What is here

* `pencil`, `contractsAt_iff_pencil_nonneg`: the one-scale inequality is `pencil ≥ 0` off the vacuum
  (`pen_cusp_nonneg`). `pencil_omega`: `w² − 1` on the vacuum (`pen_photon`).
* **`contractsAt_iff_pencil_paid`**: for every vector, `pencil u + (1 − w²)|⟪Ω, u⟫|² ≥ 0`
  (`pen_add_photon_nonneg`, "pole-paid positivity").
* **`contractsAt_iff_no_negPlane`**: the one-scale inequality holds exactly when the pencil has no
  negative-definite plane, for `0 ≤ w < 1` (`pen_noNegPlane`, and its converse). A second vacuum, or a state with
  energy below the gap, is a second negative direction.
* `Swap`, `Swap.inner_omega_of_odd`, **`Swap.pencil_odd_nonneg`**: for a unitary involution commuting with the
  transfer step and fixing the vacuum, the odd sector has no vacuum component and no ghost
  (`ip_photon_frickeOdd`, `pen_frickeOdd_nonneg`). **`Swap.contractsAt_iff_even_odd`**: the open statement splits
  into the odd sector, with nothing subtracted, and the even sector off the vacuum. No swap of the chamber is
  constructed here; it is a hypothesis, as the swaps of `RHClose.KreinHeckeTwistedMoment` are.
* `gramDet`, **`contractsAt_iff_area`**: the swap of two copies. The antisymmetric part of two copies of the
  theory contains no vacuum, and the norm of `u ∧ v` is the Gram determinant, the squared area of the
  parallelogram of `u` and `v`. The one-scale inequality holds exactly when the transfer step contracts every such
  area: `gramDet (E_ℓ u) (E_ℓ v) ≤ w² · gramDet u v` for all `u`, `v`, with no orthogonality hypothesis and
  nothing subtracted (`0 ≤ w ≤ 1`). Lengths are not contracted, because the vacuum is fixed; areas are, at the rate
  of the first excited state.

## What is not here

Nothing here proves the one-scale inequality. The trace of the antisymmetric part is
`(Z(n)² − Z(2n))/2` (`YMGap/TraceConcentration.lean`, `Spectrum.Z_sq_sub_Z_two_mul`), which is the defect of the
doubling criterion; the identification of the Wilson partition functions with those traces is not proved.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary
open Function Set MeasureTheory Filter
open scoped Topology NNReal InnerProductSpace Matrix.Norms.Frobenius ComplexConjugate

/-! ### The Gram determinant -/

section gram

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The Gram determinant of two vectors: the squared area of the parallelogram they span, and the squared norm of
`u ∧ v` in the antisymmetric part of two copies. -/
def gramDet (u v : E) : ℝ := ‖u‖ ^ 2 * ‖v‖ ^ 2 - ‖inner ℂ u v‖ ^ 2

lemma gramDet_nonneg (u v : E) : 0 ≤ gramDet u v := by
  unfold gramDet
  have h2 : ‖inner ℂ u v‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) u v) 2
  rw [mul_pow] at h2
  linarith

lemma gramDet_le (u v : E) : gramDet u v ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  unfold gramDet
  linarith [sq_nonneg ‖inner ℂ u v‖]

lemma gramDet_comm (u v : E) : gramDet u v = gramDet v u := by
  unfold gramDet
  rw [norm_inner_symm, mul_comm]

lemma gramDet_zero_left (v : E) : gramDet (0 : E) v = 0 := by simp [gramDet]

lemma norm_sq_add_smul_of_orth {x z : E} (h : inner ℂ x z = 0) (t : ℂ) :
    ‖z + t • x‖ ^ 2 = ‖z‖ ^ 2 + ‖t‖ ^ 2 * ‖x‖ ^ 2 := by
  have hzx : inner ℂ z x = 0 := by rw [← inner_conj_symm, h, map_zero]
  rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, hzx, mul_zero, norm_smul, mul_pow]
  simp

/-- If `z` is orthogonal to `x`, the parallelogram of `x` and `z + t x` has squared area `‖x‖² ‖z‖²`. -/
lemma gramDet_orth_add_smul {x z : E} (h : inner ℂ x z = 0) (t : ℂ) :
    gramDet x (z + t • x) = ‖x‖ ^ 2 * ‖z‖ ^ 2 := by
  have hxx : ‖inner ℂ x (z + t • x)‖ = ‖t‖ * ‖x‖ ^ 2 := by
    rw [inner_add_right, h, zero_add, inner_smul_right, norm_mul, inner_self_eq_norm_sq_to_K]
    simp
  unfold gramDet
  rw [norm_sq_add_smul_of_orth h, hxx]
  ring

lemma exists_orth_decomp (x y : E) (hx : x ≠ 0) : ∃ (z : E) (t : ℂ), inner ℂ x z = 0 ∧ y = z + t • x := by
  have hxx : inner ℂ x x ≠ 0 := inner_self_ne_zero.mpr hx
  refine ⟨y - (inner ℂ x y / inner ℂ x x) • x, inner ℂ x y / inner ℂ x x, ?_, (sub_add_cancel _ _).symm⟩
  rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hxx, sub_self]

/-- The Gram determinant does not change when a multiple of the first vector is added to the second. -/
lemma gramDet_add_smul (x y : E) (t : ℂ) : gramDet x (y + t • x) = gramDet x y := by
  by_cases hx : x = 0
  · subst hx
    simp [gramDet]
  · obtain ⟨z, s, hz, rfl⟩ := exists_orth_decomp x y hx
    rw [add_assoc, ← add_smul, gramDet_orth_add_smul hz, gramDet_orth_add_smul hz]

end gram

section chamber

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book} {V : YM.OS.Chamber S YM.timeAxis}

/-! ### The pencil form -/

/-- **The pencil form of the transfer step**, `w²‖u‖² − ‖e^{−ℓH}u‖²`: the thesis's
`pen ℓ u u = 4ℓ‖u‖² − ‖T_ℓ u‖²` with `2√ℓ` replaced by `w` and the Hecke operator by the transfer step. -/
def pencil (V : YM.OS.Chamber S YM.timeAxis) (ℓ : ℝ≥0) (w : ℝ) (u : V.H) : ℝ :=
  w ^ 2 * ‖u‖ ^ 2 - ‖V.flow.E ℓ u‖ ^ 2

/-- **The one-scale inequality is nonnegativity of the pencil off the vacuum** (the thesis's `pen_cusp_nonneg`). -/
theorem contractsAt_iff_pencil_nonneg {ℓ : ℝ≥0} {w : ℝ} (hw : 0 ≤ w) :
    ContractsAt V ℓ w ↔ ∀ u : V.H, inner ℂ V.omega u = 0 → 0 ≤ pencil V ℓ w u := by
  constructor
  · intro h u hu
    have h2 : ‖V.flow.E ℓ u‖ ^ 2 ≤ (w * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h u hu) 2
    rw [mul_pow] at h2
    unfold pencil
    linarith
  · intro h u hu
    have h1 := h u hu
    unfold pencil at h1
    have h2 : ‖V.flow.E ℓ u‖ ^ 2 ≤ (w * ‖u‖) ^ 2 := by rw [mul_pow]; linarith
    exact (abs_le_of_sq_le_sq' h2 (mul_nonneg hw (norm_nonneg _))).2

/-- On the vacuum the pencil is `w² − 1` (the thesis's `pen_photon`: `−(ℓ−1)²` on the photon). -/
lemma pencil_omega (hb : S.Basic) (ℓ : ℝ≥0) (w : ℝ) : pencil V ℓ w V.omega = w ^ 2 - 1 := by
  have hnorm : ‖V.omega‖ = 1 := YM.OS.nil_norm V.GNS hb
  simp [pencil, E_omega, hnorm]

lemma pencil_smul (ℓ : ℝ≥0) (w : ℝ) (c : ℂ) (u : V.H) :
    pencil V ℓ w (c • u) = ‖c‖ ^ 2 * pencil V ℓ w u := by
  unfold pencil
  rw [map_smul, norm_smul, norm_smul]
  ring

lemma norm_sq_omega_add (hb : S.Basic) (c : ℂ) (u : V.H) (hu : inner ℂ V.omega u = 0) :
    ‖c • V.omega + u‖ ^ 2 = ‖c‖ ^ 2 + ‖u‖ ^ 2 := by
  have hnorm : ‖V.omega‖ = 1 := YM.OS.nil_norm V.GNS hb
  rw [norm_add_sq (𝕜 := ℂ), inner_smul_left, hu, mul_zero, norm_smul, hnorm]
  simp

/-- The vacuum and its complement are orthogonal for the pencil (the thesis's `pen_cusp_photon`). -/
lemma pencil_smul_omega_add (hb : S.Basic) (ℓ : ℝ≥0) (w : ℝ) (c : ℂ) {u : V.H}
    (hu : inner ℂ V.omega u = 0) :
    pencil V ℓ w (c • V.omega + u) = ‖c‖ ^ 2 * (w ^ 2 - 1) + pencil V ℓ w u := by
  have hEu : inner ℂ V.omega (V.flow.E ℓ u) = 0 := by rw [inner_omega_E]; exact hu
  unfold pencil
  rw [map_add, map_smul, E_omega, norm_sq_omega_add hb c u hu, norm_sq_omega_add hb c _ hEu]
  ring

lemma omega_smul_add_offVacuum (u : V.H) : inner ℂ V.omega u • V.omega + offVacuum V u = u := by
  unfold offVacuum
  abel

lemma pencil_eq_offVacuum (hb : S.Basic) (ℓ : ℝ≥0) (w : ℝ) (u : V.H) :
    pencil V ℓ w u = pencil V ℓ w (offVacuum V u) - (1 - w ^ 2) * ‖inner ℂ V.omega u‖ ^ 2 := by
  have h := pencil_smul_omega_add (V := V) hb ℓ w (inner ℂ V.omega u) (inner_omega_offVacuum hb u)
  rw [omega_smul_add_offVacuum] at h
  rw [h]
  ring

/-- **Pole-paid positivity** (the thesis's `pen_add_photon_nonneg`): the one-scale inequality holds exactly when,
for every vector, the pencil plus the vacuum's payment `(1 − w²)|⟪Ω, u⟫|²` is nonnegative. -/
theorem contractsAt_iff_pencil_paid (hb : S.Basic) {ℓ : ℝ≥0} {w : ℝ} (hw : 0 ≤ w) :
    ContractsAt V ℓ w ↔
      ∀ u : V.H, 0 ≤ pencil V ℓ w u + (1 - w ^ 2) * ‖inner ℂ V.omega u‖ ^ 2 := by
  rw [contractsAt_iff_pencil_nonneg hw]
  constructor
  · intro h u
    have h1 := h (offVacuum V u) (inner_omega_offVacuum hb u)
    rw [pencil_eq_offVacuum hb]
    linarith
  · intro h u hu
    have h1 := h u
    rw [hu, norm_zero] at h1
    simpa using h1

/-! ### Krein index one -/

/-- A negative-definite plane for the pencil, spanned by `u` and `v` (the thesis's `NegPlane`). -/
def NegPlane (V : YM.OS.Chamber S YM.timeAxis) (ℓ : ℝ≥0) (w : ℝ) (u v : V.H) : Prop :=
  LinearIndependent ℂ ![u, v] ∧ ∀ a b : ℂ, (a, b) ≠ 0 → pencil V ℓ w (a • u + b • v) < 0

/-- **The one-scale inequality leaves no negative-definite plane** (the thesis's `pen_noNegPlane`): a plane meets
the complement of the vacuum in a nonzero vector, where the pencil is nonnegative. -/
theorem not_negPlane_of_contractsAt {ℓ : ℝ≥0} {w : ℝ} (hw : 0 ≤ w) (hc : ContractsAt V ℓ w) (u v : V.H) :
    ¬ NegPlane V ℓ w u v := by
  rintro ⟨_, hneg⟩
  obtain ⟨a, b, hab, hz⟩ :
      ∃ a b : ℂ, (a, b) ≠ 0 ∧ a * inner ℂ V.omega u + b * inner ℂ V.omega v = 0 := by
    by_cases h : inner ℂ V.omega u = 0 ∧ inner ℂ V.omega v = 0
    · exact ⟨1, 0, by simp, by rw [h.1]; simp⟩
    · refine ⟨inner ℂ V.omega v, -inner ℂ V.omega u, ?_, by ring⟩
      intro h0
      apply h
      have h1 : inner ℂ V.omega v = 0 := congrArg Prod.fst h0
      have h2 : -inner ℂ V.omega u = 0 := congrArg Prod.snd h0
      exact ⟨neg_eq_zero.1 h2, h1⟩
  have horth : inner ℂ V.omega (a • u + b • v) = 0 := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    exact hz
  have h1 := (contractsAt_iff_pencil_nonneg hw).1 hc _ horth
  have h2 := hneg a b hab
  linarith

/-- **No negative-definite plane gives the one-scale inequality.** A vector off the vacuum on which the pencil is
negative spans, with the vacuum, a negative-definite plane. -/
theorem contractsAt_of_no_negPlane (hb : S.Basic) {ℓ : ℝ≥0} {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1)
    (h : ∀ u v : V.H, ¬ NegPlane V ℓ w u v) : ContractsAt V ℓ w := by
  rw [contractsAt_iff_pencil_nonneg hw0]
  intro u hu
  by_contra hneg
  rw [not_le] at hneg
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp [pencil] at hneg
  have hΩΩ := inner_omega_omega (V := V) hb
  have hw2 : w ^ 2 - 1 < 0 := by nlinarith
  apply h V.omega u
  refine ⟨?_, ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 : inner ℂ V.omega (s • V.omega + t • u) = 0 := by rw [hst, inner_zero_right]
    rw [inner_add_right, inner_smul_right, inner_smul_right, hΩΩ, hu, mul_one, mul_zero, add_zero] at h1
    subst h1
    rw [zero_smul, zero_add] at hst
    exact ⟨rfl, (smul_eq_zero.1 hst).resolve_right hu0⟩
  · intro a b hab
    have hbu : inner ℂ V.omega (b • u) = 0 := by rw [inner_smul_right, hu, mul_zero]
    rw [pencil_smul_omega_add hb ℓ w a hbu, pencil_smul]
    have h2 : ‖b‖ ^ 2 * pencil V ℓ w u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg.le
    rcases eq_or_ne a 0 with rfl | ha
    · have hb0 : b ≠ 0 := by
        rintro rfl
        exact hab (by simp)
      have h3 : ‖b‖ ^ 2 * pencil V ℓ w u < 0 :=
        mul_neg_of_pos_of_neg (pow_pos (norm_pos_iff.mpr hb0) 2) hneg
      simpa using h3
    · have h3 : ‖a‖ ^ 2 * (w ^ 2 - 1) < 0 :=
        mul_neg_of_pos_of_neg (pow_pos (norm_pos_iff.mpr ha) 2) hw2
      linarith

/-- **The one-scale inequality is "Krein index at most one"**: the pencil of the transfer step has no
negative-definite plane. The one negative direction is the vacuum. -/
theorem contractsAt_iff_no_negPlane (hb : S.Basic) {ℓ : ℝ≥0} {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) :
    ContractsAt V ℓ w ↔ ∀ u v : V.H, ¬ NegPlane V ℓ w u v :=
  ⟨fun hc u v => not_negPlane_of_contractsAt hw0 hc u v, contractsAt_of_no_negPlane hb hw0 hw1⟩

/-! ### The swap -/

/-- **A swap of the chamber**: a unitary involution that commutes with the transfer semigroup and fixes the vacuum
(the thesis's Fricke involution `W = T_p`: `W_sq`, `W_ip_isometry`, `ham_comm_W`, `photon_level`). -/
structure Swap (V : YM.OS.Chamber S YM.timeAxis) where
  W : V.H →ₗ[ℂ] V.H
  sq : ∀ u, W (W u) = u
  isometry : ∀ u v, inner ℂ (W u) (W v) = inner ℂ u v
  comm : ∀ (t : ℝ≥0) (u : V.H), W (V.flow.E t u) = V.flow.E t (W u)
  omega : W V.omega = V.omega

namespace Swap

variable (σ : Swap V)

lemma norm_W (u : V.H) : ‖σ.W u‖ = ‖u‖ := by
  have h := σ.isometry u u
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖σ.W u‖ ^ 2 = ‖u‖ ^ 2 := by exact_mod_cast h
  exact le_antisymm (abs_le_of_sq_le_sq' h2.le (norm_nonneg _)).2 (abs_le_of_sq_le_sq' h2.ge (norm_nonneg _)).2

lemma inner_omega_W (u : V.H) : inner ℂ V.omega (σ.W u) = inner ℂ V.omega u := by
  have h := σ.isometry V.omega u
  rwa [σ.omega] at h

/-- A swap-odd vector has no vacuum component (the thesis's `ip_photon_frickeOdd`). -/
lemma inner_omega_of_odd {u : V.H} (hu : σ.W u = -u) : inner ℂ V.omega u = 0 := by
  have h := σ.inner_omega_W u
  rw [hu, inner_neg_right] at h
  linear_combination (-1 / 2 : ℂ) * h

/-- **The swap-odd sector has no ghost** (the thesis's `pen_frickeOdd_nonneg`): under the one-scale inequality the
pencil is nonnegative on every odd vector, with nothing subtracted. -/
theorem pencil_odd_nonneg {ℓ : ℝ≥0} {w : ℝ} (hw : 0 ≤ w) (hc : ContractsAt V ℓ w) {u : V.H}
    (hu : σ.W u = -u) : 0 ≤ pencil V ℓ w u :=
  (contractsAt_iff_pencil_nonneg hw).1 hc u (σ.inner_omega_of_odd hu)

/-- The even part of a vector. -/
def even (u : V.H) : V.H := (1 / 2 : ℂ) • (u + σ.W u)

/-- The odd part of a vector. -/
def odd (u : V.H) : V.H := (1 / 2 : ℂ) • (u - σ.W u)

lemma W_even (u : V.H) : σ.W (σ.even u) = σ.even u := by
  unfold even
  rw [map_smul, map_add, σ.sq, add_comm]

lemma W_odd (u : V.H) : σ.W (σ.odd u) = -σ.odd u := by
  unfold odd
  rw [map_smul, map_sub, σ.sq, ← smul_neg, neg_sub]

lemma E_even (t : ℝ≥0) (u : V.H) : V.flow.E t (σ.even u) = σ.even (V.flow.E t u) := by
  unfold even
  rw [map_smul, map_add, σ.comm]

lemma E_odd (t : ℝ≥0) (u : V.H) : V.flow.E t (σ.odd u) = σ.odd (V.flow.E t u) := by
  unfold odd
  rw [map_smul, map_sub, σ.comm]

lemma inner_omega_even {u : V.H} (hu : inner ℂ V.omega u = 0) : inner ℂ V.omega (σ.even u) = 0 := by
  unfold even
  rw [inner_smul_right, inner_add_right, σ.inner_omega_W, hu, add_zero, mul_zero]

lemma norm_sq_even_add_odd (u : V.H) : ‖σ.even u‖ ^ 2 + ‖σ.odd u‖ ^ 2 = ‖u‖ ^ 2 := by
  have h := parallelogram_law_with_norm ℂ u (σ.W u)
  rw [σ.norm_W] at h
  have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  unfold even odd
  rw [norm_smul, norm_smul, h12]
  linear_combination (1 / 4 : ℝ) * h

/-- The pencil is the sum of its values on the even and the odd part (the swap is an isometry of the pencil: the
thesis's `W_pen_isometry`). -/
theorem pencil_even_add_odd (ℓ : ℝ≥0) (w : ℝ) (u : V.H) :
    pencil V ℓ w (σ.even u) + pencil V ℓ w (σ.odd u) = pencil V ℓ w u := by
  have h1 := σ.norm_sq_even_add_odd u
  have h2 := σ.norm_sq_even_add_odd (V.flow.E ℓ u)
  unfold pencil
  rw [σ.E_even, σ.E_odd]
  linear_combination w ^ 2 * h1 - h2

/-- **The one-scale inequality, sector by sector.** With a swap, it is nonnegativity of the pencil on the odd
sector, where nothing is subtracted, together with nonnegativity on the even sector off the vacuum. -/
theorem contractsAt_iff_even_odd {ℓ : ℝ≥0} {w : ℝ} (hw : 0 ≤ w) :
    ContractsAt V ℓ w ↔ (∀ u : V.H, σ.W u = -u → 0 ≤ pencil V ℓ w u) ∧
      (∀ u : V.H, σ.W u = u → inner ℂ V.omega u = 0 → 0 ≤ pencil V ℓ w u) := by
  rw [contractsAt_iff_pencil_nonneg hw]
  constructor
  · intro h
    exact ⟨fun u hu => h u (σ.inner_omega_of_odd hu), fun u _ hu => h u hu⟩
  · rintro ⟨ho, he⟩ u hu
    have h1 := ho _ (σ.W_odd u)
    have h2 := he _ (σ.W_even u) (σ.inner_omega_even hu)
    rw [← σ.pencil_even_add_odd]
    linarith

end Swap

/-! ### Two copies: the transfer step contracts areas -/

/-- Off the vacuum, a contraction by `w` contracts areas by `w²`. -/
lemma gramDet_E_le_of_orth {ℓ : ℝ≥0} {w : ℝ} (hc : ContractsAt V ℓ w) {x y : V.H}
    (hx : inner ℂ V.omega x = 0) (hy : inner ℂ V.omega y = 0) :
    gramDet (V.flow.E ℓ x) (V.flow.E ℓ y) ≤ w ^ 4 * gramDet x y := by
  by_cases hx0 : x = 0
  · subst hx0
    simp [gramDet]
  · obtain ⟨z, t, hz, rfl⟩ := exists_orth_decomp x y hx0
    have hzΩ : inner ℂ V.omega z = 0 := by
      rw [inner_add_right, inner_smul_right, hx, mul_zero, add_zero] at hy
      exact hy
    rw [map_add, map_smul, gramDet_add_smul, gramDet_orth_add_smul hz]
    have h1 := hc x hx
    have h2 := hc z hzΩ
    calc gramDet (V.flow.E ℓ x) (V.flow.E ℓ z)
        ≤ ‖V.flow.E ℓ x‖ ^ 2 * ‖V.flow.E ℓ z‖ ^ 2 := gramDet_le _ _
      _ ≤ (w * ‖x‖) ^ 2 * (w * ‖z‖) ^ 2 := by gcongr
      _ = w ^ 4 * (‖x‖ ^ 2 * ‖z‖ ^ 2) := by ring

/-- The area of `u` and `v`, for `v` off the vacuum: the vacuum component of `u` contributes `|⟪Ω, u⟫|² ‖v‖²`. -/
lemma gramDet_omega_decomp (hb : S.Basic) (u v : V.H) (hv : inner ℂ V.omega v = 0) :
    gramDet u v = ‖inner ℂ V.omega u‖ ^ 2 * ‖v‖ ^ 2 + gramDet (offVacuum V u) v := by
  have hu' := inner_omega_offVacuum (V := V) hb u
  have hn : ‖u‖ ^ 2 = ‖inner ℂ V.omega u‖ ^ 2 + ‖offVacuum V u‖ ^ 2 := by
    have h := norm_sq_omega_add hb (inner ℂ V.omega u) (offVacuum V u) hu'
    rwa [omega_smul_add_offVacuum] at h
  have hi : inner ℂ u v = inner ℂ (offVacuum V u) v := by
    have h : inner ℂ (inner ℂ V.omega u • V.omega + offVacuum V u) v = inner ℂ (offVacuum V u) v := by
      rw [inner_add_left, inner_smul_left, hv, mul_zero, zero_add]
    rwa [omega_smul_add_offVacuum] at h
  unfold gramDet
  rw [hn, hi]
  ring

lemma gramDet_E_le_aux (hb : S.Basic) {ℓ : ℝ≥0} {w : ℝ} (hc : ContractsAt V ℓ w) (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) (u v : V.H) (hv : inner ℂ V.omega v = 0) :
    gramDet (V.flow.E ℓ u) (V.flow.E ℓ v) ≤ w ^ 2 * gramDet u v := by
  have hEv : inner ℂ V.omega (V.flow.E ℓ v) = 0 := by rw [inner_omega_E]; exact hv
  rw [gramDet_omega_decomp hb (V.flow.E ℓ u) (V.flow.E ℓ v) hEv, gramDet_omega_decomp hb u v hv,
    inner_omega_E, ← E_offVacuum]
  have h1 := gramDet_E_le_of_orth hc (inner_omega_offVacuum hb u) hv
  have h2 : ‖V.flow.E ℓ v‖ ^ 2 ≤ (w * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hc v hv) 2
  rw [mul_pow] at h2
  have h3 := gramDet_nonneg (offVacuum V u) v
  have hsq : w ^ 2 ≤ 1 := pow_le_one₀ hw0 hw1
  have h4 : w ^ 4 ≤ w ^ 2 := by
    calc w ^ 4 = w ^ 2 * w ^ 2 := by ring
      _ ≤ w ^ 2 * 1 := mul_le_mul_of_nonneg_left hsq (sq_nonneg w)
      _ = w ^ 2 := mul_one _
  have h5 : w ^ 4 * gramDet (offVacuum V u) v ≤ w ^ 2 * gramDet (offVacuum V u) v :=
    mul_le_mul_of_nonneg_right h4 h3
  have h6 : ‖inner ℂ V.omega u‖ ^ 2 * ‖V.flow.E ℓ v‖ ^ 2 ≤ ‖inner ℂ V.omega u‖ ^ 2 * (w ^ 2 * ‖v‖ ^ 2) :=
    mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  linarith

/-- **The one-scale inequality contracts every area.** -/
theorem gramDet_E_le (hb : S.Basic) {ℓ : ℝ≥0} {w : ℝ} (hc : ContractsAt V ℓ w) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (u v : V.H) : gramDet (V.flow.E ℓ u) (V.flow.E ℓ v) ≤ w ^ 2 * gramDet u v := by
  by_cases hα : inner ℂ V.omega u = 0
  · rw [gramDet_comm (V.flow.E ℓ u), gramDet_comm u]
    exact gramDet_E_le_aux hb hc hw0 hw1 v u hα
  · have hv1 : inner ℂ V.omega (v + (-(inner ℂ V.omega v / inner ℂ V.omega u)) • u) = 0 := by
      rw [inner_add_right, inner_smul_right, neg_mul, div_mul_cancel₀ _ hα, add_neg_cancel]
    have h := gramDet_E_le_aux hb hc hw0 hw1 u _ hv1
    rwa [map_add, map_smul, gramDet_add_smul, gramDet_add_smul] at h

/-- **Contraction of areas gives the one-scale inequality**: take the vacuum as one of the two vectors. -/
theorem contractsAt_of_area (hb : S.Basic) {ℓ : ℝ≥0} {w : ℝ} (hw0 : 0 ≤ w)
    (h : ∀ u v : V.H, gramDet (V.flow.E ℓ u) (V.flow.E ℓ v) ≤ w ^ 2 * gramDet u v) : ContractsAt V ℓ w := by
  intro v hv
  have hnorm : ‖V.omega‖ = 1 := YM.OS.nil_norm V.GNS hb
  have h1 := h V.omega v
  have h2 : ‖V.flow.E ℓ v‖ ^ 2 ≤ (w * ‖v‖) ^ 2 := by
    rw [mul_pow]
    simpa [gramDet, E_omega, inner_omega_E, hv, hnorm] using h1
  exact (abs_le_of_sq_le_sq' h2 (mul_nonneg hw0 (norm_nonneg _))).2

/-- **The one-scale inequality as contraction of areas.** For `0 ≤ w ≤ 1`: the transfer step contracts every vector
off the vacuum by `w` exactly when it contracts the area of every pair of vectors by `w²`. The second statement has
no orthogonality hypothesis and nothing subtracted: it is positivity of the pencil of two copies on their
antisymmetric part, which contains no vacuum. -/
theorem contractsAt_iff_area (hb : S.Basic) {ℓ : ℝ≥0} {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    ContractsAt V ℓ w ↔
      ∀ u v : V.H, gramDet (V.flow.E ℓ u) (V.flow.E ℓ v) ≤ w ^ 2 * gramDet u v :=
  ⟨fun hc u v => gramDet_E_le hb hc hw0 hw1 u v, contractsAt_of_area hb hw0⟩

/-! ### Levels -/

/-- **One level gives every level.** The one-scale inequality at the level `ℓ` with factor `w` gives it at every
level `ℓ'` with the factor `e^{−Δℓ'}`, `Δ = −log w / ℓ`: the same rate, and constant one (the semigroup is
self-adjoint). (rh-lean's `RH.Thesis.Fib.PFLevel` is a different statement: positivity of the Weil form on
photon-free windows at a level. It has the same shape, positivity off the pole, and no more than that; it does
not map onto this inequality.) -/
theorem contractsAt_level {ℓ : ℝ≥0} {w : ℝ} (hc : ContractsAt V ℓ w) (hℓ : 0 < ℓ) (hw0 : 0 < w) (hw1 : w < 1)
    (ℓ' : ℝ≥0) : ContractsAt V ℓ' (Real.exp (-(-Real.log w / ℓ) * (ℓ' : ℝ))) := by
  intro u hu
  exact norm_E_le_of_eventually (V := V) (Δ := -Real.log w / ℓ) (K := w⁻¹ * ‖u‖) (t₀ := 0) (u := u)
    (fun t _ => by
      have h := norm_E_le_exp hc hℓ hw0 hw1 t u hu
      calc ‖V.flow.E t u‖ ≤ w⁻¹ * Real.exp (-(-Real.log w / ℓ) * t) * ‖u‖ := h
        _ = w⁻¹ * ‖u‖ * Real.exp (-(-Real.log w / ℓ) * (t : ℝ)) := by ring) ℓ'

/-- The pencil is nonnegative off the vacuum at every level, once it is at one. -/
theorem pencil_nonneg_level {ℓ : ℝ≥0} {w : ℝ} (hc : ContractsAt V ℓ w) (hℓ : 0 < ℓ) (hw0 : 0 < w)
    (hw1 : w < 1) (ℓ' : ℝ≥0) (u : V.H) (hu : inner ℂ V.omega u = 0) :
    0 ≤ pencil V ℓ' (Real.exp (-(-Real.log w / ℓ) * (ℓ' : ℝ))) u :=
  (contractsAt_iff_pencil_nonneg (Real.exp_pos _).le).1 (contractsAt_level hc hℓ hw0 hw1 ℓ') u hu

end chamber

/-! ### The terminal -/

/-- **The Krein index statement (physics; open).** For the submission's construction, at one block scale `ℓ > 0`
and one `w < 1`, the pencil of the transfer step of the mixed theory has no negative-definite plane. This is
`ConstructedBlockContraction` in the thesis's form: for the Brandt tower it is `pen_noNegPlane`, a consequence of
Deligne's bound. -/
def ConstructedKreinIndexOne : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∃ C : Family g.core, WilsonRegularity (wilsonFamily C) ∧
    ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
      ∃ (o : Extraction.Order) (S : Table C.book) (F : Final C o S)
        (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin),
        (hierarchy F Q).Properties (p ∘ q) ∧
          ∃ (ℓ : ℝ≥0) (w : ℝ), 0 < ℓ ∧ 0 ≤ w ∧ w < 1 ∧ ∀ u v : F.α.room.H, ¬ NegPlane F.α.room ℓ w u v

/-- **The area statement (physics; open).** For the submission's construction, at one block scale `ℓ > 0` and one
`w < 1`, the transfer step of the mixed theory contracts the area of every pair of vectors by `w²`. No vacuum is
subtracted and no vector is assumed orthogonal to it. -/
def ConstructedAreaContraction : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∃ C : Family g.core, WilsonRegularity (wilsonFamily C) ∧
    ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
      ∃ (o : Extraction.Order) (S : Table C.book) (F : Final C o S)
        (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin),
        (hierarchy F Q).Properties (p ∘ q) ∧
          ∃ (ℓ : ℝ≥0) (w : ℝ), 0 < ℓ ∧ 0 ≤ w ∧ w < 1 ∧
            ∀ u v : F.α.room.H,
              gramDet (F.α.room.flow.E ℓ u) (F.α.room.flow.E ℓ v) ≤ w ^ 2 * gramDet u v

/-- The one-scale statement is the Krein index statement. -/
theorem constructedBlockContraction_iff_kreinIndexOne :
    ConstructedBlockContraction ↔ ConstructedKreinIndexOne := by
  constructor
  · intro h g hg
    obtain ⟨C, hreg, horders⟩ := h g hg
    refine ⟨C, hreg, fun p hp => ?_⟩
    obtain ⟨q, hq, o, S, F, Q, hT, ℓ, w, hℓ, hw1, hc⟩ := horders p hp
    have hc' : ContractsAt F.α.room ℓ (max w 0) := hc.mono (le_max_left _ _)
    exact ⟨q, hq, o, S, F, Q, hT, ℓ, max w 0, hℓ, le_max_right _ _, max_lt hw1 one_pos,
      fun u v => not_negPlane_of_contractsAt (le_max_right _ _) hc' u v⟩
  · intro h g hg
    obtain ⟨C, hreg, horders⟩ := h g hg
    refine ⟨C, hreg, fun p hp => ?_⟩
    obtain ⟨q, hq, o, S, F, Q, hT, ℓ, w, hℓ, hw0, hw1, hn⟩ := horders p hp
    exact ⟨q, hq, o, S, F, Q, hT, ℓ, w, hℓ, hw1, contractsAt_of_no_negPlane F.room.kernel.laws hw0 hw1 hn⟩

/-- The one-scale statement is the area statement. -/
theorem constructedBlockContraction_iff_areaContraction :
    ConstructedBlockContraction ↔ ConstructedAreaContraction := by
  constructor
  · intro h g hg
    obtain ⟨C, hreg, horders⟩ := h g hg
    refine ⟨C, hreg, fun p hp => ?_⟩
    obtain ⟨q, hq, o, S, F, Q, hT, ℓ, w, hℓ, hw1, hc⟩ := horders p hp
    have hc' : ContractsAt F.α.room ℓ (max w 0) := hc.mono (le_max_left _ _)
    have hlt : max w 0 < 1 := max_lt hw1 one_pos
    exact ⟨q, hq, o, S, F, Q, hT, ℓ, max w 0, hℓ, le_max_right _ _, hlt,
      fun u v => gramDet_E_le F.room.kernel.laws hc' (le_max_right _ _) hlt.le u v⟩
  · intro h g hg
    obtain ⟨C, hreg, horders⟩ := h g hg
    refine ⟨C, hreg, fun p hp => ?_⟩
    obtain ⟨q, hq, o, S, F, Q, hT, ℓ, w, hℓ, hw0, hw1, ha⟩ := horders p hp
    exact ⟨q, hq, o, S, F, Q, hT, ℓ, w, hℓ, hw1, contractsAt_of_area F.room.kernel.laws hw0 ha⟩

/-- **The terminal from the Krein index statement.** -/
theorem jointExistenceWithGap_of_kreinIndexOne (h : ConstructedKreinIndexOne) : JointExistenceWithGap :=
  jointExistenceWithGap_of_blockContraction (constructedBlockContraction_iff_kreinIndexOne.mpr h)

/-- **The terminal from the area statement.** -/
theorem jointExistenceWithGap_of_areaContraction (h : ConstructedAreaContraction) : JointExistenceWithGap :=
  jointExistenceWithGap_of_blockContraction (constructedBlockContraction_iff_areaContraction.mpr h)

end YangMills
