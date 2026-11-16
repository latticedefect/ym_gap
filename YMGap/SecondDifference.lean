import YMGap.TheirTheorem

/-!
# The one-scale inequality is a gap inequality and a unique vacuum (2026-11-15)

The open statement of this project (`OneScaleInequality`, `YMGap/TheirTheorem.lean`) is equivalent, for the
submission's construction, to `ContractsAt V ℓ w`: one step `e^{−ℓH}` contracts every vector orthogonal to the
vacuum by `w < 1`. That statement contains two things. This file separates them.

## The gap above the ground space, with no vacuum subtraction

With `T = e^{−2ℓH}`, a positive contraction that fixes the vacuum, the spectrum of `T` lies in `[0, κ] ∪ {1}` exactly
when `(1 − T)(κ − T) ≥ 0`. As a statement about every vector `u` (`GapAbove V ℓ κ`):

  `κ‖u‖² − (1 + κ)‖e^{−ℓH}u‖² + ‖e^{−2ℓH}u‖² ≥ 0`.

No vacuum component is subtracted: the polynomial `(1 − x)(κ − x)` vanishes at `x = 1`, the eigenvalue of the
vacuum, which is exact (their `atBirth`; `E_omega` here). Two other forms of the same inequality:

* `gapAbove_iff_dissipation`: the dissipation in one step, `‖u‖² − ‖e^{−ℓH}u‖²`, contracts by `κ` in the next;
* `gapAbove_iff_squares`: `‖(T − c)u‖² ≥ r²‖u‖²` with `c = (1 + κ)/2`, `r = (1 − κ)/2`; `T` has no spectrum in the
  open interval between the continuum edge `κ` and the vacuum `1`.

In the continuum these read `‖Hu‖² ≥ Δ ⟪u, Hu⟫`: the form of the squared generator dominates `Δ` times the form of
the generator. On a finite-dimensional space the number of negative directions of the form
`u ↦ ⟪u, (1 − T)(κ − T)u⟫` is the number of eigenvalues of `T` in `(κ, 1)`, the states with energy in `(0, Δ)`.

## What is here

* `GapAbove`, `gapAbove_iff_dissipation`, `gapAbove_iff_squares`.
* **`gapAbove_of_contractsAt`**: the one-scale inequality gives the gap inequality.
* **`contracts_off_ground_of_gapAbove`**: the gap inequality contracts everything orthogonal to the ground space
  (the vectors fixed by the heat semigroup), with no spectral theory: their `Semigroup.emerges` and a monotone
  sequence. This is the step the README listed as not proved ("a mass gap of the mixed theory gives the inequality
  of the limit back").
* **`contractsAt_iff_gapAbove_and_uniqueHeat`**: `ContractsAt V ℓ w ↔ GapAbove V ℓ w² ∧ V.UniqueHeat`.
* `LatticeGapAbove C f s κ`: the gap inequality on the Wilson lattice measures of the family. It uses reflected
  two-point pairs only; no expectation value enters.
* **`gapAbove_of_lattice`**, **`latticeGapAbove_of_gapAbove`**: the lattice statement and the statement on the
  limit are equivalent for the submission's construction.
* **`latticeBlockContraction_iff_gap_and_uniqueHeat`**: the lattice form of the split.
* `OneScaleGap`, `VacuumUnique`, **`oneScaleInequality_iff_gap_and_vacuum`**,
  **`jointExistenceWithGap_of_gap_and_vacuum`**: the open statement is the conjunction of a gap statement and a
  statement that the vacuum of the mixed theory is unique. In the assessment of the submission these are the
  open items 1 (mass gap) and 2 (uniqueness of the vacuum).

## What is not here

That the gap inequality alone, without the unique vacuum, gives the mass gap of the selected phase. The route to
the terminal in this file uses the unique vacuum to identify the selected phase with the mixed state
(`phasesAgree_of_uniqueHeat`). That step is proved without it in `YMGap/PhaseGap.lean` (2026-11-15, evening):
`jointExistenceWithGap_of_gap : OneScaleGap → JointExistenceWithGap`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary
open Function Set MeasureTheory Filter
open scoped Topology NNReal InnerProductSpace Matrix.Norms.Frobenius ComplexConjugate

/-! ### The gap inequality in a chamber -/

section chamber

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book} {V : YM.OS.Chamber S YM.timeAxis}

/-- **The gap above the ground space, as a second difference.** With `T = e^{−2ℓH}`:
`⟪u, (1 − T)(κ − T) u⟫ ≥ 0` for every vector `u`. No vacuum component is subtracted. -/
def GapAbove (V : YM.OS.Chamber S YM.timeAxis) (ℓ : ℝ≥0) (κ : ℝ) : Prop :=
  ∀ u : V.H, 0 ≤ κ * ‖u‖ ^ 2 - (1 + κ) * ‖V.flow.E ℓ u‖ ^ 2 + ‖V.flow.E (ℓ + ℓ) u‖ ^ 2

/-- The same inequality as a contraction of the dissipation `‖u‖² − ‖e^{−ℓH}u‖²` in one step. -/
lemma gapAbove_iff_dissipation {ℓ : ℝ≥0} {κ : ℝ} :
    GapAbove V ℓ κ ↔ ∀ u : V.H, ‖V.flow.E ℓ u‖ ^ 2 - ‖V.flow.E (ℓ + ℓ) u‖ ^ 2
      ≤ κ * (‖u‖ ^ 2 - ‖V.flow.E ℓ u‖ ^ 2) := by
  constructor
  · intro h u
    have := h u
    linarith
  · intro h u
    have := h u
    linarith

/-- The same inequality as a difference of two squares: with `c = (1 + κ)/2` and `r = (1 − κ)/2`,
`‖e^{−2ℓH}u‖² − 2c‖e^{−ℓH}u‖² + c²‖u‖² ≥ r²‖u‖²`, which is `‖(T − c)u‖² ≥ r²‖u‖²` for `T = e^{−2ℓH}`. -/
lemma gapAbove_iff_squares {ℓ : ℝ≥0} {κ : ℝ} :
    GapAbove V ℓ κ ↔ ∀ u : V.H, ((1 - κ) / 2) ^ 2 * ‖u‖ ^ 2
      ≤ ‖V.flow.E (ℓ + ℓ) u‖ ^ 2 - 2 * ((1 + κ) / 2) * ‖V.flow.E ℓ u‖ ^ 2 + ((1 + κ) / 2) ^ 2 * ‖u‖ ^ 2 := by
  constructor
  · intro h u
    have := h u
    nlinarith
  · intro h u
    have := h u
    nlinarith

lemma norm_sq_smul_omega_add (hb : S.Basic) (c : ℂ) (w : V.H) (hw : inner ℂ V.omega w = 0) :
    ‖c • V.omega + w‖ ^ 2 = ‖c‖ ^ 2 + ‖w‖ ^ 2 := by
  have hnorm : ‖V.omega‖ = 1 := YM.OS.nil_norm V.GNS hb
  rw [norm_add_sq (𝕜 := ℂ), inner_smul_left, hw, mul_zero, norm_smul, hnorm]
  simp

/-- `⟪u, e^{−2tH}u⟫ = ‖e^{−tH}u‖²`: the semigroup is self-adjoint. -/
lemma inner_E_add_self (t : ℝ≥0) (u : V.H) :
    inner ℂ u (V.flow.E (t + t) u) = ((‖V.flow.E t u‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : inner ℂ (V.flow.E t u) (V.flow.E t u) = inner ℂ u (V.flow.E (t + t) u) := by
    rw [V.flow.swing, V.flow.time]
    rfl
  rw [← h1, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- **One step of contraction off the vacuum gives the gap inequality for every vector.** The vacuum component
drops out because the vacuum is fixed exactly; on the rest, with `x = ‖v‖²`, `y = ‖e^{−ℓH}v‖²`,
`z = ‖e^{−2ℓH}v‖²`: `y ≤ w²x`, `y ≤ x`, and the Cauchy–Schwarz inequality `y² ≤ xz`. -/
theorem gapAbove_of_contractsAt (hb : S.Basic) {ℓ : ℝ≥0} {w : ℝ} (hc : ContractsAt V ℓ w) :
    GapAbove V ℓ (w ^ 2) := by
  intro u
  obtain ⟨c, hcdef⟩ : ∃ c : ℂ, c = inner ℂ V.omega u := ⟨_, rfl⟩
  obtain ⟨v, hvdef⟩ : ∃ v : V.H, v = offVacuum V u := ⟨_, rfl⟩
  have hu : u = c • V.omega + v := by
    rw [hvdef, hcdef, offVacuum]; abel
  have hv0 : inner ℂ V.omega v = 0 := by rw [hvdef]; exact inner_omega_offVacuum hb u
  have hE : ∀ t : ℝ≥0, V.flow.E t u = c • V.omega + V.flow.E t v := by
    intro t
    conv_lhs => rw [hu]
    rw [map_add, map_smul, E_omega]
  have hEv0 : ∀ t : ℝ≥0, inner ℂ V.omega (V.flow.E t v) = 0 := fun t => by
    rw [inner_omega_E]; exact hv0
  have h0 : ‖u‖ ^ 2 = ‖c‖ ^ 2 + ‖v‖ ^ 2 := by
    conv_lhs => rw [hu]
    exact norm_sq_smul_omega_add hb c v hv0
  have h1 : ‖V.flow.E ℓ u‖ ^ 2 = ‖c‖ ^ 2 + ‖V.flow.E ℓ v‖ ^ 2 := by
    rw [hE]; exact norm_sq_smul_omega_add hb c _ (hEv0 ℓ)
  have h2 : ‖V.flow.E (ℓ + ℓ) u‖ ^ 2 = ‖c‖ ^ 2 + ‖V.flow.E (ℓ + ℓ) v‖ ^ 2 := by
    rw [hE]; exact norm_sq_smul_omega_add hb c _ (hEv0 (ℓ + ℓ))
  rw [h0, h1, h2]
  have hy0 : 0 ≤ ‖V.flow.E ℓ v‖ := norm_nonneg _
  have hy : ‖V.flow.E ℓ v‖ ≤ w * ‖v‖ := hc v hv0
  have hy1 : ‖V.flow.E ℓ v‖ ≤ ‖v‖ :=
    ((V.flow.E ℓ).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) (V.flow.shrinks ℓ))
  have hcs : ‖V.flow.E ℓ v‖ ^ 2 ≤ ‖v‖ * ‖V.flow.E (ℓ + ℓ) v‖ := norm_E_sq_le ℓ v
  have hY : ‖V.flow.E ℓ v‖ ^ 2 ≤ w ^ 2 * ‖v‖ ^ 2 := by
    have := pow_le_pow_left₀ hy0 hy 2
    rwa [mul_pow] at this
  have hY1 : ‖V.flow.E ℓ v‖ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ hy0 hy1 2
  have hCS : (‖V.flow.E ℓ v‖ ^ 2) ^ 2 ≤ ‖v‖ ^ 2 * ‖V.flow.E (ℓ + ℓ) v‖ ^ 2 := by
    have := pow_le_pow_left₀ (sq_nonneg _) hcs 2
    rwa [mul_pow] at this
  suffices hmain : 0 ≤ w ^ 2 * ‖v‖ ^ 2 - (1 + w ^ 2) * ‖V.flow.E ℓ v‖ ^ 2 + ‖V.flow.E (ℓ + ℓ) v‖ ^ 2 by
    linarith
  rcases eq_or_lt_of_le (sq_nonneg ‖v‖) with hX | hX
  · have hYz : ‖V.flow.E ℓ v‖ ^ 2 = 0 := le_antisymm (by rw [← hX] at hY1; exact hY1) (sq_nonneg _)
    rw [← hX, hYz]
    nlinarith [sq_nonneg ‖V.flow.E (ℓ + ℓ) v‖]
  · have hprod : 0 ≤ ‖v‖ ^ 2 * (w ^ 2 * ‖v‖ ^ 2 - (1 + w ^ 2) * ‖V.flow.E ℓ v‖ ^ 2
        + ‖V.flow.E (ℓ + ℓ) v‖ ^ 2) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hY) (sub_nonneg.2 hY1)]
    exact (mul_nonneg_iff_of_pos_left hX).mp hprod

/-- **The gap inequality contracts everything orthogonal to the ground space.** For `v` with `P_D v = 0` the
sequence `c_k = ‖e^{−kℓH}v‖²` tends to zero (their `Semigroup.emerges`), and the inequality makes
`c_{k+1} − κ c_k` nondecreasing; a nondecreasing sequence with limit zero is nonpositive. -/
theorem contracts_off_ground_of_gapAbove {ℓ : ℝ≥0} {κ : ℝ} (hℓ : 0 < ℓ) (h : GapAbove V ℓ κ) (v : V.H)
    (hv : V.flow.orth v = 0) : ‖V.flow.E ℓ v‖ ^ 2 ≤ κ * ‖v‖ ^ 2 := by
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ → ℝ, ∀ k, c k = ‖V.flow.E (k • ℓ) v‖ ^ 2 := ⟨_, fun _ => rfl⟩
  have hstep : ∀ k, 0 ≤ κ * c k - (1 + κ) * c (k + 1) + c (k + 2) := by
    intro k
    have hk := h (V.flow.E (k • ℓ) v)
    have e1 : V.flow.E ℓ (V.flow.E (k • ℓ) v) = V.flow.E ((k + 1) • ℓ) v := by
      rw [← ContinuousLinearMap.comp_apply, ← V.flow.time, succ_nsmul']
    have e2 : V.flow.E (ℓ + ℓ) (V.flow.E (k • ℓ) v) = V.flow.E ((k + 2) • ℓ) v := by
      rw [← ContinuousLinearMap.comp_apply, ← V.flow.time]
      congr 2
      rw [add_nsmul, two_nsmul, add_comm]
    rw [e1, e2] at hk
    rw [hcdef, hcdef, hcdef]
    exact hk
  obtain ⟨d, hddef⟩ : ∃ d : ℕ → ℝ, ∀ k, d k = c (k + 1) - κ * c k := ⟨_, fun _ => rfl⟩
  have hmono : Monotone d := monotone_nat_of_le_succ fun k => by
    have := hstep k
    rw [hddef, hddef]
    linarith
  have htime : Tendsto (fun k : ℕ => k • ℓ) atTop atTop := tendsto_id.atTop_nsmul_const hℓ
  have htend : Tendsto (fun k : ℕ => V.flow.E (k • ℓ) v) atTop (𝓝 0) := by
    have he := V.flow.emerges v
    rw [hv] at he
    exact he.comp htime
  have hc0 : Tendsto c atTop (𝓝 0) := by
    have := (htend.norm).pow 2
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
    exact this.congr fun k => (hcdef k).symm
  have hd0 : Tendsto d atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => c (k + 1)) atTop (𝓝 0) := hc0.comp (tendsto_add_atTop_nat 1)
    have h2 := h1.sub (hc0.const_mul κ)
    simp only [mul_zero, sub_zero] at h2
    exact h2.congr fun k => (hddef k).symm
  have hd : d 0 ≤ 0 := hmono.ge_of_tendsto hd0 0
  rw [hddef, hcdef, hcdef, zero_nsmul, V.flow.eZero, zero_add, one_nsmul] at hd
  simpa using hd

/-- With a unique vacuum, a vector orthogonal to the vacuum is orthogonal to the ground space. -/
lemma orth_eq_zero_of_uniqueHeat (hb : S.Basic) (hU : V.UniqueHeat) {u : V.H}
    (hu : inner ℂ V.omega u = 0) : V.flow.orth u = 0 := by
  have hmem : V.flow.orth u ∈ V.flow.ground := V.flow.ground.starProjection_apply_mem u
  obtain ⟨z, hz⟩ := hU ⟨V.flow.orth u, hmem⟩
  have hz' : z • V.omega = V.flow.orth u := congrArg Subtype.val hz
  have horthω : V.flow.orth V.omega = V.omega :=
    V.flow.ground.starProjection_eq_self_iff.mpr V.omega0.2
  have h1 : inner ℂ V.omega (V.flow.orth u) = 0 := by
    rw [← Submodule.inner_starProjection_left_eq_right, horthω]; exact hu
  rw [← hz', inner_smul_right, inner_omega_omega hb, mul_one] at h1
  rw [← hz', h1, zero_smul]

/-- The gap inequality and a unique vacuum give the one-scale inequality with the factor `√κ`. -/
theorem contractsAt_of_gapAbove_of_uniqueHeat (hb : S.Basic) {ℓ : ℝ≥0} {κ : ℝ} (hℓ : 0 < ℓ)
    (hg : GapAbove V ℓ κ) (hU : V.UniqueHeat) : ContractsAt V ℓ (Real.sqrt κ) := by
  intro u hu
  have h := contracts_off_ground_of_gapAbove hℓ hg u (orth_eq_zero_of_uniqueHeat hb hU hu)
  have hκ : 0 ≤ κ * ‖u‖ ^ 2 := (sq_nonneg _).trans h
  rcases eq_or_lt_of_le (sq_nonneg ‖u‖) with hu0 | hu0
  · have hE : ‖V.flow.E ℓ u‖ ^ 2 ≤ 0 := by rw [← hu0, mul_zero] at h; exact h
    have hE0 : ‖V.flow.E ℓ u‖ = 0 := by
      have := le_antisymm hE (sq_nonneg _)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    rw [hE0]
    exact mul_nonneg (Real.sqrt_nonneg κ) (norm_nonneg u)
  · have hκ0 : 0 ≤ κ := by
      by_contra hneg
      rw [not_le] at hneg
      have : κ * ‖u‖ ^ 2 < 0 := mul_neg_of_neg_of_pos hneg hu0
      linarith
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg κ) (norm_nonneg _))).1 ?_
    rw [mul_pow, Real.sq_sqrt hκ0]
    exact h

/-- **The one-scale inequality is the gap above the ground space together with uniqueness of the vacuum.** -/
theorem contractsAt_iff_gapAbove_and_uniqueHeat (hb : S.Basic) {ℓ : ℝ≥0} {w : ℝ} (hℓ : 0 < ℓ) (hw0 : 0 ≤ w)
    (hw1 : w < 1) : ContractsAt V ℓ w ↔ GapAbove V ℓ (w ^ 2) ∧ V.UniqueHeat := by
  constructor
  · intro hc
    exact ⟨gapAbove_of_contractsAt hb hc, uniqueHeat_of_contractsAt hb hc hw1⟩
  · rintro ⟨hg, hU⟩
    have h := contractsAt_of_gapAbove_of_uniqueHeat hb hℓ hg hU
    rwa [Real.sqrt_sq hw0] at h

/-- **It suffices to check the gap inequality on finite combinations of words.** -/
theorem gapAbove_of_stems {ℓ : ℝ≥0} {κ : ℝ}
    (h : ∀ c : YM.OS.Future C.book YM.timeAxis →₀ ℂ,
      0 ≤ κ * ‖V.GNS.stems c‖ ^ 2 - (1 + κ) * ‖V.flow.E ℓ (V.GNS.stems c)‖ ^ 2
        + ‖V.flow.E (ℓ + ℓ) (V.GNS.stems c)‖ ^ 2) :
    GapAbove V ℓ κ := by
  intro u
  have hclosed : IsClosed {z : V.H | 0 ≤ κ * ‖z‖ ^ 2 - (1 + κ) * ‖V.flow.E ℓ z‖ ^ 2
      + ‖V.flow.E (ℓ + ℓ) z‖ ^ 2} :=
    isClosed_le continuous_const
      (((continuous_const.mul (continuous_norm.pow 2)).sub
        (continuous_const.mul ((V.flow.E ℓ).continuous.norm.pow 2))).add
        ((V.flow.E (ℓ + ℓ)).continuous.norm.pow 2))
  exact V.GNS.whole.induction_on
    (p := fun z => 0 ≤ κ * ‖z‖ ^ 2 - (1 + κ) * ‖V.flow.E ℓ z‖ ^ 2 + ‖V.flow.E (ℓ + ℓ) z‖ ^ 2) u hclosed h

end chamber

/-! ### The gap inequality on the lattice family -/

section lattice

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book} {f : YM.Extraction.Order}

/-- **The gap inequality on the Wilson lattice measures of the family.** For every finite combination `F` of
smeared words in the future half-space and every `ε > 0`, on all large volumes and, in each, all fine lattices,

  `κ Re⟨(θF)^* F⟩ − (1 + κ) Re⟨(θF)^* F_s⟩ + Re⟨(θF)^* F_{2s}⟩ ≥ −ε`,

where `F_t` is `F` moved forward in time by `t`. Only reflected two-point pairs enter; no expectation value. -/
def LatticeGapAbove (C : YM.Family G) (f : YM.Extraction.Order) (s : ℝ≥0) (κ : ℝ) : Prop :=
  ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (ε : ℝ), 0 < ε →
    ∀ᶠ x in f.fuse,
      -ε ≤ κ * (∑ i, ∑ j, star (c i) * c j * latticePair C x.1 x.2 (W i) (W j)).re
          - (1 + κ) * (∑ i, ∑ j, star (c i) * c j * latticePair C x.1 x.2 (W i) (shiftTest s (W j))).re
          + (∑ i, ∑ j, star (c i) * c j * latticePair C x.1 x.2 (W i) (shiftTest (s + s) (W j))).re

/-- The gap inequality for the smeared correlations of a table. -/
def SmearedGapAbove (S : YM.Table C.book) (s : ℝ≥0) (κ : ℝ) : Prop :=
  ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ),
    0 ≤ κ * (∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (W j)).re
        - (1 + κ) * (∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (shiftTest s (W j))).re
        + (∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (shiftTest (s + s) (W j))).re

lemma tendsto_latticeGapForm (H : f.Ordered C S) (hs : S.Symmetric) (hsm : S.Smooth) (s : ℝ≥0) (κ : ℝ) {m : ℕ}
    (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) :
    Tendsto (fun x : ℕ × ℕ =>
        κ * (∑ i, ∑ j, star (c i) * c j * latticePair C x.1 x.2 (W i) (W j)).re
          - (1 + κ) * (∑ i, ∑ j, star (c i) * c j * latticePair C x.1 x.2 (W i) (shiftTest s (W j))).re
          + (∑ i, ∑ j, star (c i) * c j * latticePair C x.1 x.2 (W i) (shiftTest (s + s) (W j))).re) f.fuse
      (𝓝 (κ * (∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (W j)).re
          - (1 + κ) * (∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (shiftTest s (W j))).re
          + (∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (shiftTest (s + s) (W j))).re)) := by
  have hP : ∀ V : Fin m → YM.Table.PastTest C.book YM.timeAxis,
      Tendsto (fun x : ℕ × ℕ => (∑ i, ∑ j, star (c i) * c j * latticePair C x.1 x.2 (W i) (V j)).re) f.fuse
        (𝓝 (∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (V j)).re) := fun V =>
    (Complex.continuous_re.tendsto _).comp
      (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        (tendsto_latticePair H hs hsm _ _).const_mul _)
  exact (((hP W).const_mul κ).sub ((hP fun j => shiftTest s (W j)).const_mul (1 + κ))).add
    (hP fun j => shiftTest (s + s) (W j))

/-- **The lattice gap inequality passes to the smeared correlations of the limit table.** -/
theorem smearedGapAbove_of_lattice (H : f.Ordered C S) (hs : S.Symmetric) (hsm : S.Smooth) {s : ℝ≥0} {κ : ℝ}
    (h : LatticeGapAbove C f s κ) : SmearedGapAbove S s κ := by
  intro m W c
  have hlim := tendsto_latticeGapForm H hs hsm s κ W c
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 := ge_of_tendsto hlim (h m W c ε hε)
  linarith

/-- **The smeared gap inequality of the limit table gives the lattice gap inequality.** -/
theorem latticeGapAbove_of_smeared (H : f.Ordered C S) (hs : S.Symmetric) (hsm : S.Smooth) {s : ℝ≥0} {κ : ℝ}
    (h : SmearedGapAbove S s κ) : LatticeGapAbove C f s κ := by
  intro m W c ε hε
  have hlim := tendsto_latticeGapForm H hs hsm s κ W c
  have hlt : -ε < κ * (∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (W j)).re
        - (1 + κ) * (∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (shiftTest s (W j))).re
        + (∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (shiftTest (s + s) (W j))).re :=
    lt_of_lt_of_le (neg_lt_zero.mpr hε) (h m W c)
  filter_upwards [hlim.eventually (lt_mem_nhds hlt)] with x hx
  exact hx.le

end lattice

/-! ### From smeared correlations to words, and back -/

section pointwise

open YM.Table YM.Table.Pairing YM.Word

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book}

/-- **The smeared gap inequality gives the inequality for finite combinations of words**, by peaking the tests
at the configurations of the words. -/
theorem pointwise_gap_of_smeared (hs : S.Symmetric) (hsm : S.Smooth) {s : ℝ≥0} {κ : ℝ}
    (h : SmearedGapAbove S s κ) {m : ℕ} (u : Fin m → C.book.Word) (hu : ∀ i, Positive (u i) YM.timeAxis)
    (c : Fin m → ℂ) :
    0 ≤ κ * (∑ i, ∑ j, star (c i) * c j * S.gram YM.timeAxis (u i) (u j)).re
        - (1 + κ) * (∑ i, ∑ j, star (c i) * c j
            * S.gram YM.timeAxis (u i) (carry (u j) ((s : ℝ) • YM.basis YM.timeAxis))).re
        + (∑ i, ∑ j, star (c i) * c j
            * S.gram YM.timeAxis (u i) (carry (u j) (((s + s : ℝ≥0) : ℝ) • YM.basis YM.timeAxis))).re := by
  choose B hB using fun i => Bulb.available (u i) (hu i)
  have hsing : ∀ i, single (positions (u i)) YM.timeAxis :=
    fun i => ⟨(hu i).1, fun k => (hu i).2 _ (List.get_mem ..)⟩
  let W (k : ℕ) (i : Fin m) : PastTest C.book YM.timeAxis := (B i k).tests (tokens (u i))
  have h1 : ∀ i j, Tendsto (fun k => smearedPair S (W k i) (W k j)) atTop
      (𝓝 (S.gram YM.timeAxis (u i) (u j))) := by
    intro i j
    have h0 := tendsto_smeared_bulbs hs hsm (tokens (u i)) (tokens (u j)) (hsing i) (hsing j) (hB i) (hB j)
    rwa [rebuilt, rebuilt] at h0
  have h2 : ∀ (t : ℝ≥0) i j, Tendsto (fun k => smearedPair S (W k i) (shiftTest t (W k j))) atTop
      (𝓝 (S.gram YM.timeAxis (u i) (carry (u j) ((t : ℝ) • YM.basis YM.timeAxis)))) := by
    intro t i j
    have hsing' : single (positions (u j) + timeVec (u j).length t) YM.timeAxis :=
      (bulbShift (B j 0) t).active _ (by
        rw [ContDiffBump.tsupport_eq]
        exact Metric.mem_closedBall_self (bulbShift (B j 0) t).bump.rOut_pos.le)
    have h0 := tendsto_smeared_bulbs hs hsm (tokens (u i)) (tokens (u j)) (hsing i) hsing'
      (B := fun k => B i k) (J := fun k => bulbShift (B j k) t) (hB i) (hB j)
    rw [rebuilt, ← carry_eq_realize] at h0
    refine h0.congr fun k => ?_
    exact integral_congr_ae (Eventually.of_forall fun z => (smeared_shift_bulb _ _ _ _ z).symm)
  have hP0 : Tendsto (fun k => (∑ i, ∑ j, star (c i) * c j * smearedPair S (W k i) (W k j)).re) atTop
      (𝓝 (∑ i, ∑ j, star (c i) * c j * S.gram YM.timeAxis (u i) (u j)).re) :=
    (Complex.continuous_re.tendsto _).comp
      (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (h1 i j).const_mul _)
  have hP : ∀ t : ℝ≥0, Tendsto
      (fun k => (∑ i, ∑ j, star (c i) * c j * smearedPair S (W k i) (shiftTest t (W k j))).re) atTop
      (𝓝 (∑ i, ∑ j, star (c i) * c j
        * S.gram YM.timeAxis (u i) (carry (u j) ((t : ℝ) • YM.basis YM.timeAxis))).re) := fun t =>
    (Complex.continuous_re.tendsto _).comp
      (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (h2 t i j).const_mul _)
  have hlim := ((hP0.const_mul κ).sub ((hP s).const_mul (1 + κ))).add (hP (s + s))
  exact ge_of_tendsto' hlim fun k => h m (W k) c

variable {V : YM.OS.Chamber S YM.timeAxis}

/-- **The gap inequality of a chamber gives the smeared gap inequality of its table**, at the time `2ℓ`: apply it
to the finite combination of the vectors of the smeared words. -/
theorem smearedGapAbove_of_gapAbove (hs : S.Symmetric) (hsm : S.Smooth) {ℓ : ℝ≥0} {κ : ℝ}
    (hg : GapAbove V ℓ κ) : SmearedGapAbove S (ℓ + ℓ) κ := by
  intro m W c
  obtain ⟨v, hv⟩ : ∃ v : V.H, v = ∑ i, c i • smearedVec V (W i) := ⟨_, rfl⟩
  have hA : ∀ t : ℝ≥0, inner ℂ v (V.flow.E t v)
      = ∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (shiftTest t (W j)) := by
    intro t
    have hEv : V.flow.E t v = ∑ j, c j • smearedVec V (shiftTest t (W j)) := by
      rw [hv]
      simp only [map_sum, map_smul, E_smearedVec hs hsm]
    rw [hEv, hv, inner_sum_smul_sum_smul]
    simp only [inner_smearedVec hs hsm]
  have hB : inner ℂ v v = ∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (W j) := by
    rw [hv, inner_sum_smul_sum_smul]
    simp only [inner_smearedVec hs hsm]
  have h0 : (∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (W j)).re = ‖v‖ ^ 2 := by
    rw [← hB, inner_self_eq_norm_sq_to_K]
    norm_cast
  have h1 : (∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (shiftTest (ℓ + ℓ) (W j))).re
      = ‖V.flow.E ℓ v‖ ^ 2 := by
    rw [← hA, inner_E_add_self, Complex.ofReal_re]
  have h2 : (∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (shiftTest (ℓ + ℓ + (ℓ + ℓ)) (W j))).re
      = ‖V.flow.E (ℓ + ℓ) v‖ ^ 2 := by
    rw [← hA, inner_E_add_self, Complex.ofReal_re]
  rw [h0, h1, h2]
  exact hg v

end pointwise

/-! ### The equivalence for the submission's construction -/

section final

variable {g : GaugeGroup} {C : Family g.core} {p : Extraction.Order} {S : Table C.book}
variable (F : Final C p S)

/-- **The lattice gap inequality gives the gap inequality of the limit.** -/
theorem gapAbove_of_lattice {ℓ : ℝ≥0} {κ : ℝ} (h : LatticeGapAbove C p (ℓ + ℓ) κ) :
    GapAbove F.α.room ℓ κ := by
  have hb := F.room.kernel.laws
  have hs := hb.toSymmetric
  have hsm := F.room.kernel.smooth
  have hpt := fun (m : ℕ) => pointwise_gap_of_smeared (m := m) hs hsm
    (smearedGapAbove_of_lattice F.room.ordered hs hsm h)
  refine gapAbove_of_stems fun c => ?_
  let e := c.support.equivFin
  let b : Fin c.support.card → YM.OS.Future C.book YM.timeAxis := fun i => (e.symm i).val
  let d : Fin c.support.card → ℂ := fun i => c (b i)
  have hv : F.α.room.GNS.stems c = ∑ i, d i • F.α.room.GNS.plant (b i) := by
    have h1 : F.α.room.GNS.stems c = ∑ a ∈ c.support, c a • F.α.room.GNS.plant a := by
      unfold YM.Kernel.Gram.stems
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
    rw [h1, ← Finset.sum_coe_sort c.support (fun a => c a • F.α.room.GNS.plant a)]
    exact (Equiv.sum_comp e.symm (fun a : c.support => c a • F.α.room.GNS.plant a)).symm
  have hpair : ∀ (t : ℝ≥0) i j, inner ℂ (F.α.room.GNS.plant (b i))
      (F.α.room.flow.E t (F.α.room.GNS.plant (b j)))
      = S.gram YM.timeAxis (b i).val (YM.Word.carry (b j).val ((t : ℝ) • YM.basis YM.timeAxis)) := by
    intro t i j
    rw [← F.α.room.atBirth, F.α.room.GNS.measure]
    rfl
  have hA : ∀ t : ℝ≥0, inner ℂ (F.α.room.GNS.stems c) (F.α.room.flow.E t (F.α.room.GNS.stems c))
      = ∑ i, ∑ j, star (d i) * d j
          * S.gram YM.timeAxis (b i).val (YM.Word.carry (b j).val ((t : ℝ) • YM.basis YM.timeAxis)) := by
    intro t
    rw [hv]
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hpair,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [starRingEnd_apply]
    ring
  have hcarry0 : ∀ j, YM.Word.carry (b j).val (((0 : ℝ≥0) : ℝ) • YM.basis YM.timeAxis) = (b j).val := by
    intro j
    simp
  have hineq := hpt _ (fun i => (b i).val) (fun i => (b i).property) d
  have h0 : (∑ i, ∑ j, star (d i) * d j * S.gram YM.timeAxis (b i).val (b j).val).re
      = ‖F.α.room.GNS.stems c‖ ^ 2 := by
    have hz := hA 0
    simp only [hcarry0] at hz
    rw [← hz, F.α.room.flow.eZero]
    change (inner ℂ (F.α.room.GNS.stems c) (F.α.room.GNS.stems c)).re = _
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have h1 : (∑ i, ∑ j, star (d i) * d j * S.gram YM.timeAxis (b i).val
        (YM.Word.carry (b j).val (((ℓ + ℓ : ℝ≥0) : ℝ) • YM.basis YM.timeAxis))).re
      = ‖F.α.room.flow.E ℓ (F.α.room.GNS.stems c)‖ ^ 2 := by
    rw [← hA, inner_E_add_self, Complex.ofReal_re]
  have h2 : (∑ i, ∑ j, star (d i) * d j * S.gram YM.timeAxis (b i).val
        (YM.Word.carry (b j).val (((ℓ + ℓ + (ℓ + ℓ) : ℝ≥0) : ℝ) • YM.basis YM.timeAxis))).re
      = ‖F.α.room.flow.E (ℓ + ℓ) (F.α.room.GNS.stems c)‖ ^ 2 := by
    rw [← hA, inner_E_add_self, Complex.ofReal_re]
  rw [h0, h1, h2] at hineq
  exact hineq

/-- **The gap inequality of the limit gives the lattice gap inequality.** -/
theorem latticeGapAbove_of_gapAbove {ℓ : ℝ≥0} {κ : ℝ} (hg : GapAbove F.α.room ℓ κ) :
    LatticeGapAbove C p (ℓ + ℓ) κ :=
  latticeGapAbove_of_smeared F.room.ordered F.room.kernel.laws.toSymmetric F.room.kernel.smooth
    (smearedGapAbove_of_gapAbove F.room.kernel.laws.toSymmetric F.room.kernel.smooth hg)

/-- The lattice gap inequality is the gap inequality of the limit. -/
theorem latticeGapAbove_iff_gapAbove {ℓ : ℝ≥0} {κ : ℝ} :
    LatticeGapAbove C p (ℓ + ℓ) κ ↔ GapAbove F.α.room ℓ κ :=
  ⟨gapAbove_of_lattice F, latticeGapAbove_of_gapAbove F⟩

/-- **The split on the lattice family.** The one-scale inequality on the Wilson lattice measures is the lattice
gap inequality together with uniqueness of the vacuum of the mixed theory. -/
theorem latticeBlockContraction_iff_gap_and_uniqueHeat {ℓ : ℝ≥0} {κ : ℝ} (hℓ : 0 < ℓ) (hκ0 : 0 ≤ κ)
    (hκ1 : κ < 1) :
    LatticeBlockContraction C p (ℓ + ℓ) κ ↔ LatticeGapAbove C p (ℓ + ℓ) κ ∧ F.α.room.UniqueHeat := by
  have hb := F.room.kernel.laws
  have hsq0 : 0 ≤ Real.sqrt κ := Real.sqrt_nonneg κ
  have hsq1 : Real.sqrt κ < 1 := by
    calc Real.sqrt κ < Real.sqrt 1 := Real.sqrt_lt_sqrt hκ0 hκ1
      _ = 1 := Real.sqrt_one
  constructor
  · intro h
    have hc : ContractsAt F.α.room ℓ (Real.sqrt κ) := contractsAt_of_lattice F hκ0 h
    obtain ⟨hg, hU⟩ := (contractsAt_iff_gapAbove_and_uniqueHeat hb hℓ hsq0 hsq1).mp hc
    rw [Real.sq_sqrt hκ0] at hg
    exact ⟨latticeGapAbove_of_gapAbove F hg, hU⟩
  · rintro ⟨hg, hU⟩
    have hc : ContractsAt F.α.room ℓ (Real.sqrt κ) :=
      contractsAt_of_gapAbove_of_uniqueHeat hb hℓ (gapAbove_of_lattice F hg) hU
    have h := latticeBlockContraction_of_contractsAt F hc
    rwa [Real.sq_sqrt hκ0] at h

end final

/-! ### The open statement as two statements -/

/-- **The gap statement (physics; open).** Every family carrying the data of the submission's construction
satisfies the lattice gap inequality at some physical time `2ℓ > 0` with some `κ < 1`. In the assessment of the
submission this is the open item "mass gap". -/
def OneScaleGap : Prop :=
  ∀ (g : GaugeGroup), g.IsSimple → ∀ (C : YM.Family g.core) (o : Extraction.Order) (S : Table C.book),
    Final C o S →
      ∃ (ℓ : ℝ≥0) (κ : ℝ), 0 < ℓ ∧ 0 ≤ κ ∧ κ < 1 ∧ LatticeGapAbove C o (ℓ + ℓ) κ

/-- **The vacuum statement (physics; open).** For every family carrying the data of the submission's
construction, the vectors of the Osterwalder–Schrader space of the mixed table fixed by the heat semigroup are
the multiples of the vacuum. In the assessment of the submission this is the open item "uniqueness of the
vacuum". -/
def VacuumUnique : Prop :=
  ∀ (g : GaugeGroup), g.IsSimple → ∀ (C : YM.Family g.core) (o : Extraction.Order) (S : Table C.book)
    (F : Final C o S), F.α.room.UniqueHeat

/-- **The open statement is the gap statement and the vacuum statement.** -/
theorem oneScaleInequality_iff_gap_and_vacuum : OneScaleInequality ↔ OneScaleGap ∧ VacuumUnique := by
  constructor
  · intro h
    refine ⟨fun g hg C o S F => ?_, fun g hg C o S F => ?_⟩
    · obtain ⟨ℓ, κ, hℓ, hκ0, hκ1, hc⟩ := h g hg C o S F
      exact ⟨ℓ, κ, hℓ, hκ0, hκ1,
        ((latticeBlockContraction_iff_gap_and_uniqueHeat F hℓ hκ0 hκ1).mp hc).1⟩
    · obtain ⟨ℓ, κ, hℓ, hκ0, hκ1, hc⟩ := h g hg C o S F
      exact ((latticeBlockContraction_iff_gap_and_uniqueHeat F hℓ hκ0 hκ1).mp hc).2
  · rintro ⟨hgap, hvac⟩ g hg C o S F
    obtain ⟨ℓ, κ, hℓ, hκ0, hκ1, hc⟩ := hgap g hg C o S F
    exact ⟨ℓ, κ, hℓ, hκ0, hκ1,
      (latticeBlockContraction_iff_gap_and_uniqueHeat F hℓ hκ0 hκ1).mpr ⟨hc, hvac g hg C o S F⟩⟩

/-- **The terminal from the gap statement and the vacuum statement.** -/
theorem jointExistenceWithGap_of_gap_and_vacuum (hgap : OneScaleGap) (hvac : VacuumUnique) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_inequality (oneScaleInequality_iff_gap_and_vacuum.mpr ⟨hgap, hvac⟩)

end YangMills
