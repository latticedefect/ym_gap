import YMGap.SevenOpt
import YMGap.ClosedEight

/-!
# The tail of the order-seven expansion counted through the closed sets (2026-11-18)

## Where this comes from

Tom, 2026-11-18: "count only the tail sets holding a closed set".

In `YMGap/SevenOpt.lean` the tail, the linked sets of eight plaquettes or more, is the whole constant
(`≈ 1.48 · 10¹⁵`): every linked set is paid, although only those holding a closed set have a term
(`SpatialClosedSet.integral_prod_mul_sub`). This file pays only those.

## The argument

* `YMGap/ClosedEight.lean`: every closed set of at most eight plaquettes on the coarse loop holds one of the nineteen
  Fano surfaces. So a linked set holding a closed set either holds a Fano surface `R`, or has at least nine
  plaquettes.
* **The sets holding a surface `R`, rooted at `R`.** `K ↦ K \ R` takes them, one to one, to the sets linked to the word
  and the links of `R` (`linkedX_sdiff`, `QX_sdiff`), and the tree inequality of `SevenTree` bounds those:
  `Σ_{K ⊋ R} δ^{|K|} Z(Q_K) ≤ δ^{|R|} (δ/μ) θ^{t_R} Z` (`rooted_bound`), `t_R ≤ T + |R| κ` (`card_touch_sdiff_le`).
  **Split (Tom, 2026-11-19: "Split one-plaquette sets"):** a set `R` and one plaquette more is `R` and one of the
  `t_R` plaquettes touching the word or `R`, so those are paid by their number, `δ^{|R|} δ t_R Z`
  (`rooted_bound_one`), and only the sets with two plaquettes more or more go through the tree, with two factors
  `δ/μ`: `δ^{|R|} (δ/μ)² θ^{t_R} Z` (`rooted_bound_ge`, `rooted_bound_split`).
* **The others** have at least nine plaquettes and are paid as in `SevenOpt`, one order higher: `(δ/μ)⁹ θ^T`.

## What is here

* `lnkS`, `lnkS_insert`, **`linkedX_sdiff`**, **`QX_sdiff`**, **`card_touch_sdiff_le`**, **`rooted_bound`**
  (`K ⊋ R`), **`rooted_bound_ge`** (`n` plaquettes more or more: `δ^{|R|} (δ/μ)^n θ^{t_R} Z`), **`rooted_bound_one`**
  (one more: `δ^{|R|} δ t_R Z`), **`rooted_bound_split`** (`K ⊋ R`: `δ^{|R|} (δ t_R + (δ/μ)² θ^{t_R}) Z`),
  **`rooted_bound_incl`** (`K ⊇ R`: `δ^{|R|} θ^{t_R} Z`).
* **`abs_tilt_sub_term_le_closed`**: `SevenOpt.abs_tilt_sub_term_le_opt` with a family `𝒞` of roots of `k` plaquettes
  and a family `𝒟` of roots of `j` plaquettes such that every closed set of at most `n₁` plaquettes holds one of
  either: the tail is `|𝒞| Mψ δ^k (δ T_R + (δ/μ)² θ^{T_R}) + |𝒟| Mψ δ^j θ^{T_D} + Mψ (δ/μ)^{n₁+1} θ^T`, `T_R`, `T_D` bounds on the
  plaquettes outside each root touching the word or the root. Here `𝒟 = ∅`; `YMGap/SevenNine.lean` takes the closed
  sets of nine for `𝒟`.
* In a finite region of `ℤ⁴`: `roots` (the Fano surfaces of the plane in the region), `roots_card`,
  `card_roots_le` (at most five), **`roots_cert`** (from `ClosedEight.closed_holds_seven`); the exact counts, by the
  kernel in `ℤ⁴` and carried to the region: `touchLoopL`, **`touchLoop_le`** (at most 61 plaquettes on a coarse loop's
  links: 61, 61, 60, 51, 61, 51), `touchRootL`, **`touchRoot_le`** (at most 80 outside a Fano surface on the links of
  the loop or the surface: 73 to 80 over the nineteen), `card_touch_exact`, `card_touch_root_exact`; `K8c`, `K9c`;
  **`coarse_seven_term_closed`** (`|v| ≤ 1`, `|s| ≤ 1/60`); **`coarse_loop_seven_closed_of`**, `_su`, `_su2`, `_u`:
  the tilted mean of `ret` on the coarse loop is `(s/2)⁷ · #(closed sets) · c` up to `K8c 1 · |s|⁸ + K9c 1 · |s|⁹`.

## The constants

For the coarse loop with the Wilson price (radius `|s| ≤ 1/60`, `θ = 29/28`, `μ = (1/28)(28/29)²⁰`, `T = 61`,
`T_R = 80`): `K8c 1 ≈ 798` (the closed sets of seven `≈ 341`, a Fano surface and one plaquette `5 · 80 · (60/59)⁸
≈ 458`) and `K9c 1 ≈ 5.79 · 10¹⁶` (of which a Fano surface and two plaquettes or more, `5 (60/59)⁹ θ⁸⁰/μ² ≈ 3.1 · 10⁵`).
Before the split, the sets holding a Fano surface were paid `5 (60/59)⁸ θ⁸⁰/μ ≈ 5.35 · 10³` at `|s|⁸` (`K8c 1 ≈ 5.69 · 10³`);
with the per-link bounds `T = 72`, `T_R = 212`, `≈ 5.50 · 10⁵`; in `SevenOpt` the coefficient of `|s|⁸` was
`≈ 1.48 · 10¹⁵`. The order-seven term dominates the remainder for `|s|` below `≈ 2.9 · 10⁻¹²` (`SU(2)`), `9.5 · 10⁻¹⁵`
(`SU(3)`; was `2.2 · 10⁻¹⁵`), `3.2 · 10⁻¹¹` (`U(1)`); for `SU(2)` and `U(1)` the `|s|⁹` part sets it, which
`YMGap/SevenNine.lean` removes.

## What is not here

* **Depth nine**: in `YMGap/ClosedNine.lean` (every closed set of at most nine plaquettes holds a Fano surface or one
  of 79 closed sets of nine) and `YMGap/SevenNine.lean` (the tail rooted at both, the generic part at `|s|¹⁰`).
* One `θ`, `μ` for the tree in the rooted part and in the rest. A separate pair for the rooted part needs `μ ≥ δ`;
  at the radius `1/60` the best (`θ ≈ 1.0315`) gains a quarter of that part, and `θ = 100/99` would need
  `|s| ≤ 1/122`; the split above gains more at the same radius.
* The Haar kinetic law only (zero temporal coupling); one half-step; no infinite-volume limit is stated.
* Nothing on the levels below their reference coupling, nor on `WordLossContraction`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.SevenClosedTail

open MeasureTheory YM Function Relation
open YangMills.LatticeLetter YangMills.KineticDoeblin YangMills.SliceTensor YangMills.WordHolonomy
open YangMills.WordHalfStep YangMills.SpatialFirstOrder YangMills.SpatialCluster YangMills.SpatialClosedSet
open YangMills.SevenTerm YangMills.SevenUniform YangMills.SevenTree YangMills.SevenOpt
open scoped BigOperators

/-! ### Rooting a linked set at a subset -/

section rooted

open Classical

variable {ι I : Type*} [DecidableEq ι] (π : I → List (ι × Bool))

/-- The links of a set of plaquettes. -/
def lnkS (R : Finset I) : Finset ι := R.biUnion (lnk π)

variable {π}

lemma lnkS_insert (r : I) (R : Finset I) (X : Finset ι) :
    X ∪ lnkS π (insert r R) = (X ∪ lnkS π R) ∪ lnk π r := by
  ext u
  simp only [lnkS, Finset.biUnion_insert, Finset.mem_union]
  tauto

/-- **Taking a subset out of a linked set**: the rest is linked to `X` and the links of the subset. -/
lemma linkedX_sdiff {X : Finset ι} {K : Finset I} (hK : LinkedX π X K) :
    ∀ R : Finset I, R ⊆ K → LinkedX π (X ∪ lnkS π R) (K \ R) := by
  intro R
  induction R using Finset.induction_on with
  | empty =>
    intro _
    simpa [lnkS] using hK
  | insert r R hr ih =>
    intro hRK
    have hR : R ⊆ K := (Finset.subset_insert r R).trans hRK
    have h := linkedX_erase (ih hR) r
    rw [← lnkS_insert, ← Finset.sdiff_insert] at h
    exact h

/-- The clear plaquettes after taking a subset out. -/
lemma QX_sdiff {Q : Finset I} {X : Finset ι} {K : Finset I} :
    ∀ R : Finset I, R ⊆ K → QX π Q X K = QX π (Q \ R) (X ∪ lnkS π R) (K \ R) := by
  intro R
  induction R using Finset.induction_on with
  | empty =>
    intro _
    simp [lnkS]
  | insert r R hr ih =>
    intro hRK
    have hR : R ⊆ K := (Finset.subset_insert r R).trans hRK
    have hrK : r ∈ K \ R := Finset.mem_sdiff.mpr ⟨hRK (Finset.mem_insert_self r R), hr⟩
    rw [ih hR, QX_erase hrK, lnkS_insert, ← Finset.sdiff_insert, ← Finset.sdiff_insert]

/-- **The plaquettes touching the word and a subset `R`**: at most those touching the word and `κ` for each plaquette
of `R`. -/
lemma card_touch_sdiff_le [Fintype I] {κ : ℕ}
    (hκ : ∀ p, (Finset.univ.filter fun q => q ≠ p ∧ Adj π p q).card ≤ κ) (Q : Finset I) (X : Finset ι)
    (R : Finset I) :
    ((Q \ R).filter (TouchX π (X ∪ lnkS π R))).card ≤ (Q.filter (TouchX π X)).card + R.card * κ := by
  refine (Finset.card_le_card (t := Q.filter (TouchX π X)
    ∪ R.biUnion fun r => Finset.univ.filter fun q => q ≠ r ∧ Adj π r q) ?_).trans
    ((Finset.card_union_le _ _).trans (add_le_add le_rfl ?_))
  · intro q hq
    obtain ⟨hqQR, hqT⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqQ, hqR⟩ := Finset.mem_sdiff.mp hqQR
    obtain ⟨u, hu⟩ := hqT
    obtain ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu
    rcases Finset.mem_union.mp hu2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqQ, u, Finset.mem_inter.mpr ⟨hu1, h⟩⟩)
    · obtain ⟨r, hr, hur⟩ := Finset.mem_biUnion.mp h
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun h => hqR (h ▸ hr), u, Finset.mem_inter.mpr ⟨hur, hu1⟩⟩⟩)
  · refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun r _ => hκ r).trans ?_)
    rw [Finset.sum_const, smul_eq_mul]

/-- **The sets holding `R` properly, rooted at `R`**: for a set function `Z` that grows with the set,
`Σ_{K ⊆ Q linked to X, R ⊊ K} δ^{|K|} Z(Q_K) ≤ δ^{|R|} (δ/μ) θ^{t} Z(Q)`, `t` the number of plaquettes of `Q \ R`
touching `X` and the links of `R`, when `1 + μ θ^κ ≤ θ` and `δ ≤ μ`. -/
theorem rooted_bound [Fintype I] (Zf : Finset I → ℝ) (hmono : ∀ P P' : Finset I, P ⊆ P' → Zf P ≤ Zf P')
    (hnn : ∀ P, 0 ≤ Zf P) {κ : ℕ} (hκ : ∀ p, (Finset.univ.filter fun q => q ≠ p ∧ Adj π p q).card ≤ κ)
    {μ θ δ : ℝ} (hμ : 0 < μ) (hθ : 1 ≤ θ) (hstep : 1 + μ * θ ^ κ ≤ θ) (hδ0 : 0 ≤ δ) (hδμ : δ ≤ μ)
    (Q : Finset I) (X : Finset ι) (R : Finset I) :
    ∑ K ∈ (Q.powerset.filter (LinkedX π X)).filter (fun K => R ⊆ K ∧ R ≠ K), δ ^ K.card * Zf (QX π Q X K)
      ≤ δ ^ R.card * (δ / μ) * θ ^ ((Q \ R).filter (TouchX π (X ∪ lnkS π R))).card * Zf Q := by
  set XR := X ∪ lnkS π R with hXR
  have hq0 : 0 ≤ δ / μ := div_nonneg hδ0 hμ.le
  have hq1 : δ / μ ≤ 1 := (div_le_one hμ).mpr hδμ
  -- each term, through the rest of the set
  have hterm : ∀ K ∈ (Q.powerset.filter (LinkedX π X)).filter (fun K => R ⊆ K ∧ R ≠ K),
      δ ^ K.card * Zf (QX π Q X K) ≤ δ ^ R.card * (δ / μ) * (μ ^ (K \ R).card * Zf (QX π (Q \ R) XR (K \ R))) := by
    intro K hK
    obtain ⟨hK1, hRK, hne⟩ := Finset.mem_filter.mp hK
    have hcard : K.card = R.card + (K \ R).card := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card hRK]
    have hpos : 1 ≤ (K \ R).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr fun h => by
      exact hne (Finset.Subset.antisymm hRK (Finset.sdiff_eq_empty_iff_subset.mp h)))
    have hpow : δ ^ (K \ R).card ≤ (δ / μ) * μ ^ (K \ R).card := by
      have e : δ ^ (K \ R).card = (δ / μ) ^ (K \ R).card * μ ^ (K \ R).card := by
        rw [← mul_pow, div_mul_cancel₀ _ hμ.ne']
      rw [e]
      exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hq0 hq1 (by omega)) (pow_nonneg hμ.le _)
    rw [QX_sdiff R hRK, hcard, pow_add]
    have hZ := hnn (QX π (Q \ R) XR (K \ R))
    calc δ ^ R.card * δ ^ (K \ R).card * Zf (QX π (Q \ R) XR (K \ R))
        ≤ δ ^ R.card * ((δ / μ) * μ ^ (K \ R).card) * Zf (QX π (Q \ R) XR (K \ R)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (pow_nonneg hδ0 _)) hZ
      _ = δ ^ R.card * (δ / μ) * (μ ^ (K \ R).card * Zf (QX π (Q \ R) XR (K \ R))) := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  -- the rests are linked sets of `Q \ R`, each once
  have hinj : Set.InjOn (fun K => K \ R) ((Q.powerset.filter (LinkedX π X)).filter (fun K => R ⊆ K ∧ R ≠ K) : Set (Finset I)) := by
    intro K hK K' hK' h
    have h1 := (Finset.mem_filter.mp hK).2.1
    have h2 := (Finset.mem_filter.mp hK').2.1
    simp only at h
    rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, h]
  rw [← Finset.sum_image (f := fun K' => μ ^ K'.card * Zf (QX π (Q \ R) XR K')) hinj]
  have hsub : ((Q.powerset.filter (LinkedX π X)).filter (fun K => R ⊆ K ∧ R ≠ K)).image (fun K => K \ R)
      ⊆ (Q \ R).powerset.filter (LinkedX π XR) := by
    intro K' hK'
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hK'
    obtain ⟨hK1, hRK, -⟩ := Finset.mem_filter.mp hK
    obtain ⟨hKQ, hKl⟩ := Finset.mem_filter.mp hK1
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hKQ)
      le_rfl), linkedX_sdiff hKl R hRK⟩
  have htree := tree_bound (π := π) Zf hmono hnn hκ hμ.le hθ hstep (Q \ R) XR
  have hθ0 : 0 ≤ θ := le_trans zero_le_one hθ
  calc δ ^ R.card * (δ / μ) * ∑ K' ∈ ((Q.powerset.filter (LinkedX π X)).filter (fun K => R ⊆ K ∧ R ≠ K)).image
        (fun K => K \ R), μ ^ K'.card * Zf (QX π (Q \ R) XR K')
      ≤ δ ^ R.card * (δ / μ) * ∑ K' ∈ (Q \ R).powerset.filter (LinkedX π XR),
          μ ^ K'.card * Zf (QX π (Q \ R) XR K') :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun K' _ _ =>
          mul_nonneg (pow_nonneg hμ.le _) (hnn _)) (mul_nonneg (pow_nonneg hδ0 _) hq0)
    _ ≤ δ ^ R.card * (δ / μ) * (θ ^ ((Q \ R).filter (TouchX π XR)).card * Zf (Q \ R)) :=
        mul_le_mul_of_nonneg_left htree (mul_nonneg (pow_nonneg hδ0 _) hq0)
    _ ≤ δ ^ R.card * (δ / μ) * (θ ^ ((Q \ R).filter (TouchX π XR)).card * Zf Q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmono _ _ Finset.sdiff_subset) (pow_nonneg hθ0 _))
          (mul_nonneg (pow_nonneg hδ0 _) hq0)
    _ = δ ^ R.card * (δ / μ) * θ ^ ((Q \ R).filter (TouchX π XR)).card * Zf Q := by ring

/-- **The sets holding `R` and at least `n` more plaquettes, rooted at `R`**:
`Σ δ^{|K|} Z(Q_K) ≤ δ^{|R|} (δ/μ)^n θ^{t} Z(Q)`, when `1 + μ θ^κ ≤ θ` and `δ ≤ μ`. -/
theorem rooted_bound_ge [Fintype I] (Zf : Finset I → ℝ) (hmono : ∀ P P' : Finset I, P ⊆ P' → Zf P ≤ Zf P')
    (hnn : ∀ P, 0 ≤ Zf P) {κ : ℕ} (hκ : ∀ p, (Finset.univ.filter fun q => q ≠ p ∧ Adj π p q).card ≤ κ)
    {μ θ δ : ℝ} (hμ : 0 < μ) (hθ : 1 ≤ θ) (hstep : 1 + μ * θ ^ κ ≤ θ) (hδ0 : 0 ≤ δ) (hδμ : δ ≤ μ)
    (Q : Finset I) (X : Finset ι) (R : Finset I) (n : ℕ) :
    ∑ K ∈ (Q.powerset.filter (LinkedX π X)).filter (fun K => R ⊆ K ∧ n ≤ (K \ R).card),
        δ ^ K.card * Zf (QX π Q X K)
      ≤ δ ^ R.card * (δ / μ) ^ n * θ ^ ((Q \ R).filter (TouchX π (X ∪ lnkS π R))).card * Zf Q := by
  set XR := X ∪ lnkS π R with hXR
  have hq0 : 0 ≤ δ / μ := div_nonneg hδ0 hμ.le
  have hq1 : δ / μ ≤ 1 := (div_le_one hμ).mpr hδμ
  have hterm : ∀ K ∈ (Q.powerset.filter (LinkedX π X)).filter (fun K => R ⊆ K ∧ n ≤ (K \ R).card),
      δ ^ K.card * Zf (QX π Q X K)
        ≤ δ ^ R.card * (δ / μ) ^ n * (μ ^ (K \ R).card * Zf (QX π (Q \ R) XR (K \ R))) := by
    intro K hK
    obtain ⟨-, hRK, hn⟩ := Finset.mem_filter.mp hK
    have hcard : K.card = R.card + (K \ R).card := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card hRK]
    have hpow : δ ^ (K \ R).card ≤ (δ / μ) ^ n * μ ^ (K \ R).card := by
      have e : δ ^ (K \ R).card = (δ / μ) ^ (K \ R).card * μ ^ (K \ R).card := by
        rw [← mul_pow, div_mul_cancel₀ _ hμ.ne']
      rw [e]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0 hq1 hn) (pow_nonneg hμ.le _)
    rw [QX_sdiff R hRK, hcard, pow_add]
    have hZ := hnn (QX π (Q \ R) XR (K \ R))
    calc δ ^ R.card * δ ^ (K \ R).card * Zf (QX π (Q \ R) XR (K \ R))
        ≤ δ ^ R.card * ((δ / μ) ^ n * μ ^ (K \ R).card) * Zf (QX π (Q \ R) XR (K \ R)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (pow_nonneg hδ0 _)) hZ
      _ = δ ^ R.card * (δ / μ) ^ n * (μ ^ (K \ R).card * Zf (QX π (Q \ R) XR (K \ R))) := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hinj : Set.InjOn (fun K => K \ R)
      ((Q.powerset.filter (LinkedX π X)).filter (fun K => R ⊆ K ∧ n ≤ (K \ R).card) : Set (Finset I)) := by
    intro K hK K' hK' h
    have h1 := (Finset.mem_filter.mp hK).2.1
    have h2 := (Finset.mem_filter.mp hK').2.1
    simp only at h
    rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, h]
  rw [← Finset.sum_image (f := fun K' => μ ^ K'.card * Zf (QX π (Q \ R) XR K')) hinj]
  have hsub : ((Q.powerset.filter (LinkedX π X)).filter (fun K => R ⊆ K ∧ n ≤ (K \ R).card)).image
      (fun K => K \ R) ⊆ (Q \ R).powerset.filter (LinkedX π XR) := by
    intro K' hK'
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hK'
    obtain ⟨hK1, hRK, -⟩ := Finset.mem_filter.mp hK
    obtain ⟨hKQ, hKl⟩ := Finset.mem_filter.mp hK1
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hKQ)
      le_rfl), linkedX_sdiff hKl R hRK⟩
  have htree := tree_bound (π := π) Zf hmono hnn hκ hμ.le hθ hstep (Q \ R) XR
  have hθ0 : 0 ≤ θ := le_trans zero_le_one hθ
  have hc0 : 0 ≤ δ ^ R.card * (δ / μ) ^ n := mul_nonneg (pow_nonneg hδ0 _) (pow_nonneg hq0 _)
  calc δ ^ R.card * (δ / μ) ^ n * ∑ K' ∈ ((Q.powerset.filter (LinkedX π X)).filter
        (fun K => R ⊆ K ∧ n ≤ (K \ R).card)).image (fun K => K \ R), μ ^ K'.card * Zf (QX π (Q \ R) XR K')
      ≤ δ ^ R.card * (δ / μ) ^ n * ∑ K' ∈ (Q \ R).powerset.filter (LinkedX π XR),
          μ ^ K'.card * Zf (QX π (Q \ R) XR K') :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun K' _ _ =>
          mul_nonneg (pow_nonneg hμ.le _) (hnn _)) hc0
    _ ≤ δ ^ R.card * (δ / μ) ^ n * (θ ^ ((Q \ R).filter (TouchX π XR)).card * Zf (Q \ R)) :=
        mul_le_mul_of_nonneg_left htree hc0
    _ ≤ δ ^ R.card * (δ / μ) ^ n * (θ ^ ((Q \ R).filter (TouchX π XR)).card * Zf Q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmono _ _ Finset.sdiff_subset) (pow_nonneg hθ0 _))
          hc0
    _ = δ ^ R.card * (δ / μ) ^ n * θ ^ ((Q \ R).filter (TouchX π XR)).card * Zf Q := by ring

/-- **The sets holding `R` and exactly one more plaquette**: each is `R` and one plaquette of `Q \ R` touching `X` or
the links of `R`, so `Σ δ^{|K|} Z(Q_K) ≤ δ^{|R|} δ t Z(Q)`, `t` the number of those. -/
theorem rooted_bound_one [Fintype I] (Zf : Finset I → ℝ) (hmono : ∀ P P' : Finset I, P ⊆ P' → Zf P ≤ Zf P')
    (hnn : ∀ P, 0 ≤ Zf P) {δ : ℝ} (hδ0 : 0 ≤ δ) (Q : Finset I) (X : Finset ι) (R : Finset I) :
    ∑ K ∈ (Q.powerset.filter (LinkedX π X)).filter (fun K => R ⊆ K ∧ (K \ R).card = 1),
        δ ^ K.card * Zf (QX π Q X K)
      ≤ δ ^ R.card * (δ * ((Q \ R).filter (TouchX π (X ∪ lnkS π R))).card) * Zf Q := by
  have hterm : ∀ K ∈ (Q.powerset.filter (LinkedX π X)).filter (fun K => R ⊆ K ∧ (K \ R).card = 1),
      δ ^ K.card * Zf (QX π Q X K) ≤ δ ^ (R.card + 1) * Zf Q := by
    intro K hK
    obtain ⟨-, hRK, h1⟩ := Finset.mem_filter.mp hK
    have hcard : K.card = R.card + 1 := by
      rw [← h1, add_comm, Finset.card_sdiff_add_card_eq_card hRK]
    rw [hcard]
    have hQX : QX π Q X K ⊆ Q := fun x hx => by
      simp only [QX, Finset.mem_filter] at hx
      exact hx.1
    exact mul_le_mul_of_nonneg_left (hmono _ _ hQX) (pow_nonneg hδ0 _)
  have hsub : (Q.powerset.filter (LinkedX π X)).filter (fun K => R ⊆ K ∧ (K \ R).card = 1)
      ⊆ ((Q \ R).filter (TouchX π (X ∪ lnkS π R))).image (fun q => insert q R) := by
    intro K hK
    obtain ⟨hK1, hRK, h1⟩ := Finset.mem_filter.mp hK
    obtain ⟨hKQ, hKl⟩ := Finset.mem_filter.mp hK1
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h1
    have hqK : q ∈ K \ R := by rw [hq]; exact Finset.mem_singleton_self q
    obtain ⟨hqK', hqR⟩ := Finset.mem_sdiff.mp hqK
    have hl := linkedX_sdiff hKl R hRK
    rw [hq] at hl
    obtain ⟨q', hq', hT, -⟩ := hl q (Finset.mem_singleton_self q)
    rw [Finset.mem_singleton.mp hq'] at hT
    refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mp hKQ hqK', hqR⟩, hT⟩, ?_⟩
    rw [Finset.insert_eq, Finset.union_comm, ← hq, Finset.union_sdiff_of_subset hRK]
  have hc0 : 0 ≤ δ ^ (R.card + 1) * Zf Q := mul_nonneg (pow_nonneg hδ0 _) (hnn _)
  calc ∑ K ∈ (Q.powerset.filter (LinkedX π X)).filter (fun K => R ⊆ K ∧ (K \ R).card = 1),
        δ ^ K.card * Zf (QX π Q X K)
      ≤ ∑ K ∈ (Q.powerset.filter (LinkedX π X)).filter (fun K => R ⊆ K ∧ (K \ R).card = 1),
          δ ^ (R.card + 1) * Zf Q := Finset.sum_le_sum hterm
    _ = ((Q.powerset.filter (LinkedX π X)).filter (fun K => R ⊆ K ∧ (K \ R).card = 1)).card
          * (δ ^ (R.card + 1) * Zf Q) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Q \ R).filter (TouchX π (X ∪ lnkS π R))).card * (δ ^ (R.card + 1) * Zf Q) := by
        refine mul_le_mul_of_nonneg_right ?_ hc0
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
    _ = δ ^ R.card * (δ * ((Q \ R).filter (TouchX π (X ∪ lnkS π R))).card) * Zf Q := by ring

/-- **The sets holding `R` properly, split**: those with one more plaquette counted (`rooted_bound_one`), the others
through the tree with two factors `δ/μ` (`rooted_bound_ge`): `Σ_{K ⊋ R} δ^{|K|} Z(Q_K) ≤ δ^{|R|} (δ t + (δ/μ)² θ^t) Z(Q)`.
-/
theorem rooted_bound_split [Fintype I] (Zf : Finset I → ℝ) (hmono : ∀ P P' : Finset I, P ⊆ P' → Zf P ≤ Zf P')
    (hnn : ∀ P, 0 ≤ Zf P) {κ : ℕ} (hκ : ∀ p, (Finset.univ.filter fun q => q ≠ p ∧ Adj π p q).card ≤ κ)
    {μ θ δ : ℝ} (hμ : 0 < μ) (hθ : 1 ≤ θ) (hstep : 1 + μ * θ ^ κ ≤ θ) (hδ0 : 0 ≤ δ) (hδμ : δ ≤ μ)
    (Q : Finset I) (X : Finset ι) (R : Finset I) :
    ∑ K ∈ (Q.powerset.filter (LinkedX π X)).filter (fun K => R ⊆ K ∧ R ≠ K), δ ^ K.card * Zf (QX π Q X K)
      ≤ δ ^ R.card * (δ * ((Q \ R).filter (TouchX π (X ∪ lnkS π R))).card
          + (δ / μ) ^ 2 * θ ^ ((Q \ R).filter (TouchX π (X ∪ lnkS π R))).card) * Zf Q := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun K => (K \ R).card = 1)]
  have h1 : ((Q.powerset.filter (LinkedX π X)).filter (fun K => R ⊆ K ∧ R ≠ K)).filter (fun K => (K \ R).card = 1)
      ⊆ (Q.powerset.filter (LinkedX π X)).filter (fun K => R ⊆ K ∧ (K \ R).card = 1) := by
    intro K hK
    obtain ⟨hK1, hK2⟩ := Finset.mem_filter.mp hK
    obtain ⟨hK3, hRK, -⟩ := Finset.mem_filter.mp hK1
    exact Finset.mem_filter.mpr ⟨hK3, hRK, hK2⟩
  have h2 : ((Q.powerset.filter (LinkedX π X)).filter (fun K => R ⊆ K ∧ R ≠ K)).filter
      (fun K => ¬ (K \ R).card = 1) ⊆ (Q.powerset.filter (LinkedX π X)).filter (fun K => R ⊆ K ∧ 2 ≤ (K \ R).card) := by
    intro K hK
    obtain ⟨hK1, hK2⟩ := Finset.mem_filter.mp hK
    obtain ⟨hK3, hRK, hne⟩ := Finset.mem_filter.mp hK1
    have hpos : 1 ≤ (K \ R).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr fun h =>
      hne (Finset.Subset.antisymm hRK (Finset.sdiff_eq_empty_iff_subset.mp h)))
    exact Finset.mem_filter.mpr ⟨hK3, hRK, by omega⟩
  have hnn' : ∀ K, 0 ≤ δ ^ K.card * Zf (QX π Q X K) := fun K => mul_nonneg (pow_nonneg hδ0 _) (hnn _)
  have a1 := (Finset.sum_le_sum_of_subset_of_nonneg h1 fun K _ _ => hnn' K).trans
    (rooted_bound_one Zf hmono hnn hδ0 Q X R)
  have a2 := (Finset.sum_le_sum_of_subset_of_nonneg h2 fun K _ _ => hnn' K).trans
    (rooted_bound_ge Zf hmono hnn hκ hμ hθ hstep hδ0 hδμ Q X R 2)
  refine (add_le_add a1 a2).trans (le_of_eq ?_)
  ring

/-- **The sets holding `R`, rooted at `R`, `R` itself included**: `Σ_{K ⊆ Q linked to X, R ⊆ K} δ^{|K|} Z(Q_K)
≤ δ^{|R|} θ^{t} Z(Q)`, when `1 + μ θ^κ ≤ θ` and `δ ≤ μ`. -/
theorem rooted_bound_incl [Fintype I] (Zf : Finset I → ℝ) (hmono : ∀ P P' : Finset I, P ⊆ P' → Zf P ≤ Zf P')
    (hnn : ∀ P, 0 ≤ Zf P) {κ : ℕ} (hκ : ∀ p, (Finset.univ.filter fun q => q ≠ p ∧ Adj π p q).card ≤ κ)
    {μ θ δ : ℝ} (hμ : 0 < μ) (hθ : 1 ≤ θ) (hstep : 1 + μ * θ ^ κ ≤ θ) (hδ0 : 0 ≤ δ) (hδμ : δ ≤ μ)
    (Q : Finset I) (X : Finset ι) (R : Finset I) :
    ∑ K ∈ (Q.powerset.filter (LinkedX π X)).filter (fun K => R ⊆ K), δ ^ K.card * Zf (QX π Q X K)
      ≤ δ ^ R.card * θ ^ ((Q \ R).filter (TouchX π (X ∪ lnkS π R))).card * Zf Q := by
  set XR := X ∪ lnkS π R with hXR
  have hterm : ∀ K ∈ (Q.powerset.filter (LinkedX π X)).filter (fun K => R ⊆ K),
      δ ^ K.card * Zf (QX π Q X K) ≤ δ ^ R.card * (μ ^ (K \ R).card * Zf (QX π (Q \ R) XR (K \ R))) := by
    intro K hK
    obtain ⟨-, hRK⟩ := Finset.mem_filter.mp hK
    have hcard : K.card = R.card + (K \ R).card := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card hRK]
    rw [QX_sdiff R hRK, hcard, pow_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ0 hδμ _) (hnn _))
      (pow_nonneg hδ0 _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hinj : Set.InjOn (fun K => K \ R) ((Q.powerset.filter (LinkedX π X)).filter (fun K => R ⊆ K) : Set (Finset I)) := by
    intro K hK K' hK' h
    have h1 := (Finset.mem_filter.mp hK).2
    have h2 := (Finset.mem_filter.mp hK').2
    simp only at h
    rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, h]
  rw [← Finset.sum_image (f := fun K' => μ ^ K'.card * Zf (QX π (Q \ R) XR K')) hinj]
  have hsub : ((Q.powerset.filter (LinkedX π X)).filter (fun K => R ⊆ K)).image (fun K => K \ R)
      ⊆ (Q \ R).powerset.filter (LinkedX π XR) := by
    intro K' hK'
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hK'
    obtain ⟨hK1, hRK⟩ := Finset.mem_filter.mp hK
    obtain ⟨hKQ, hKl⟩ := Finset.mem_filter.mp hK1
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hKQ)
      le_rfl), linkedX_sdiff hKl R hRK⟩
  have htree := tree_bound (π := π) Zf hmono hnn hκ hμ.le hθ hstep (Q \ R) XR
  have hθ0 : 0 ≤ θ := le_trans zero_le_one hθ
  calc δ ^ R.card * ∑ K' ∈ ((Q.powerset.filter (LinkedX π X)).filter (fun K => R ⊆ K)).image
        (fun K => K \ R), μ ^ K'.card * Zf (QX π (Q \ R) XR K')
      ≤ δ ^ R.card * ∑ K' ∈ (Q \ R).powerset.filter (LinkedX π XR), μ ^ K'.card * Zf (QX π (Q \ R) XR K') :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun K' _ _ =>
          mul_nonneg (pow_nonneg hμ.le _) (hnn _)) (pow_nonneg hδ0 _)
    _ ≤ δ ^ R.card * (θ ^ ((Q \ R).filter (TouchX π XR)).card * Zf (Q \ R)) :=
        mul_le_mul_of_nonneg_left htree (pow_nonneg hδ0 _)
    _ ≤ δ ^ R.card * (θ ^ ((Q \ R).filter (TouchX π XR)).card * Zf Q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmono _ _ Finset.sdiff_subset) (pow_nonneg hθ0 _))
          (pow_nonneg hδ0 _)
    _ = δ ^ R.card * θ ^ ((Q \ R).filter (TouchX π XR)).card * Zf Q := by ring

end rooted

/-! ### The bound with the tail counted through the closed sets -/

section closed

open Classical

variable (G : Gauge) {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 2000000 in
/-- **The term of order `k`, uniformly in the volume, with the tail counted through the closed sets.** As
`SevenOpt.abs_tilt_sub_term_le_opt`, and moreover a family `𝒞` of sets of `k` plaquettes (the roots) such that every
closed set of at most `n₁` plaquettes holds one of them. With `δ = e^{|s| M} − 1`:

  `|⟨φ(hol γ)⟩_s − ∫ φ − (−s/2)^k termA|`
    `≤ N Mψ (|s|^k ((M + |s| M²)^k − M^k) + (|s| M/2)^k |s| M m e^{|s| M m})`
      `+ |𝒞| Mψ δ^k (δ T_R + (δ/μ)² θ^{T_R}) + |𝒟| Mψ δ^j θ^{T_D} + Mψ (δ/μ)^{n₁+1} θ^T`,

`T_R` a bound on the plaquettes outside each root touching the word or the root (at most `T + k κ`,
`card_touch_sdiff_le`); a root of `𝒞` with one plaquette more is paid by `T_R`, with two or more through the tree
(`rooted_bound_split`); a root of `𝒟` is paid with itself (`rooted_bound_incl`). -/
theorem abs_tilt_sub_term_le_closed {I : Type*} [Fintype I] (v : I → G.El → ℝ)
    (hv : ∀ p, Continuous (v p)) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ p y, |v p y| ≤ M)
    (π : I → List (ι × Bool)) (hπ : ∀ p, ((π p).map Prod.fst).Nodup) {φ : G.El → ℝ} (hφ : Continuous φ)
    {Mψ : ℝ} (hψ : ∀ y, |φ y - ∫ y, φ y ∂G.probHaar| ≤ Mψ) (γ : List (ι × Bool)) (hγ : (γ.map Prod.fst).Nodup)
    (k : ℕ) (hk : ∀ C : Finset I, ClosedOn π γ C → k ≤ C.card) {N : ℕ}
    (hN : (((Finset.univ : Finset I).powersetCard k).filter (ClosedOn π γ)).card ≤ N) {T κ : ℕ}
    (hT : (Finset.univ.filter fun q => Touch π γ q).card ≤ T)
    (hκ : ∀ p, (Finset.univ.filter fun q => q ≠ p ∧ Adj π p q).card ≤ κ)
    {θ μ : ℝ} (hθ : 1 ≤ θ) (hμ : 0 < μ) (hstep : 1 + μ * θ ^ κ ≤ θ)
    (𝒞 : Finset (Finset I)) (hroot : ∀ R ∈ 𝒞, R.card = k) (𝒟 : Finset (Finset I)) {j : ℕ}
    (hDj : ∀ R ∈ 𝒟, R.card = j) {n₁ : ℕ}
    (hcert : ∀ C : Finset I, ClosedOn π γ C → C.card ≤ n₁ → (∃ R ∈ 𝒞, R ⊆ C) ∨ ∃ R ∈ 𝒟, R ⊆ C) {TR : ℕ}
    (hTR : ∀ R ∈ 𝒞, ((Finset.univ \ R).filter (TouchX π ((γ.map Prod.fst).toFinset ∪ lnkS π R))).card ≤ TR)
    {TD : ℕ} (hTD : ∀ R ∈ 𝒟, ((Finset.univ \ R).filter (TouchX π ((γ.map Prod.fst).toFinset ∪ lnkS π R))).card ≤ TD)
    {s : ℝ} (hsM : |s| * M ≤ 1) (hδμ : Real.exp (|s| * M) - 1 ≤ μ) (X : ι → G.El) :
    |tilt G 0 s (fun Y => ∑ p, v p (hol G (π p) Y)) (fun Y => φ (hol G γ Y)) X - ∫ y, φ y ∂G.probHaar
        - (-s / 2) ^ k * termA G v π φ γ k|
      ≤ N * Mψ * (|s| ^ k * ((M + |s| * M ^ 2) ^ k - M ^ k)
          + (|s| * M / 2) ^ k * (|s| * M * (k + T + k * (κ + 1)) * Real.exp (|s| * M * (k + T + k * (κ + 1)))))
        + 𝒞.card * (Mψ * (Real.exp (|s| * M) - 1) ^ k
          * ((Real.exp (|s| * M) - 1) * TR + ((Real.exp (|s| * M) - 1) / μ) ^ 2 * θ ^ TR))
        + 𝒟.card * (Mψ * (Real.exp (|s| * M) - 1) ^ j * θ ^ TD)
        + Mψ * ((Real.exp (|s| * M) - 1) / μ) ^ (n₁ + 1) * θ ^ T := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ∫ y, φ y ∂G.probHaar := ⟨_, rfl⟩
  have hphic : ∀ Y : ι → G.El, |φ (hol G γ Y) - c| ≤ Mψ := fun Y => by rw [hc]; exact hψ _
  have hMψ0 : 0 ≤ Mψ := le_trans (abs_nonneg _) (hphic (fun _ => 1))
  have hs0 : 0 ≤ |s| := abs_nonneg s
  have hwc : Continuous fun Y : ι → G.El => φ (hol G γ Y) := hφ.comp (continuous_hol G γ)
  -- the shift of the potential
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = if 0 ≤ s then M else -M := ⟨_, rfl⟩
  have hsa : s * a = |s| * M := by
    rw [ha]
    split_ifs with h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]
      ring
  have hab : |a| = M := by
    rw [ha]
    split_ifs <;> simp [abs_of_nonneg hM0]
  obtain ⟨v', hv'⟩ : ∃ v' : I → G.El → ℝ, v' = fun p y => v p y - a := ⟨_, rfl⟩
  have hv'c : ∀ p, Continuous (v' p) := fun p => by rw [hv']; exact (hv p).sub continuous_const
  have hM' : ∀ p y, |v' p y| ≤ 2 * M := fun p y => by
    rw [hv']
    calc |v p y - a| ≤ |v p y| + |a| := abs_sub _ _
      _ ≤ 2 * M := by rw [hab]; linarith [hM p y]
  have hyb : ∀ p y, |-s * v p y / 2| ≤ |s| * M / 2 := fun p y => by
    rw [abs_div, abs_mul, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have := mul_le_mul_of_nonneg_left (hM p y) hs0
    linarith
  have hxe : ∀ p y, -s * v' p y / 2 = -s * v p y / 2 + |s| * M / 2 := fun p y => by
    rw [hv', ← hsa]
    ring
  have hx0 : ∀ p y, 0 ≤ -s * v' p y / 2 := fun p y => by
    rw [hxe]
    linarith [neg_abs_le (-s * v p y / 2), hyb p y]
  have hx1 : ∀ p y, -s * v' p y / 2 ≤ |s| * M := fun p y => by
    rw [hxe]
    linarith [le_abs_self (-s * v p y / 2), hyb p y]
  -- the decomposition and the term
  have hts : tilt G 0 s (fun Y => ∑ p, v' p (hol G (π p) Y)) (fun Y => φ (hol G γ Y)) X
      = tilt G 0 s (fun Y => ∑ p, v p (hol G (π p) Y)) (fun Y => φ (hol G γ Y)) X := by
    rw [hv']
    exact tilt_shift G v π _ a s X
  have hdec := tilt_sub_eq_sum G v' hv'c hM' π hφ γ s X
  rw [hts, ← hc] at hdec
  have hterm := term_eq_linked G v hv π hπ hφ γ hγ k hk s
  rw [← hc] at hterm
  rw [← hc, hdec, hterm, Finset.sum_filter, ← Finset.sum_sub_distrib]
  -- the activities
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = Real.exp (|s| * M) - 1 := ⟨_, rfl⟩
  rw [← hδdef]
  rw [← hδdef] at hδμ
  have hδ0 : 0 ≤ δ := by rw [hδdef]; linarith [Real.one_le_exp (mul_nonneg hs0 hM0)]
  have hgb : ∀ p y, |Real.exp (-s * v' p y / 2) - 1| ≤ δ := fun p y => by
    rw [abs_of_nonneg (by linarith [Real.one_le_exp (hx0 p y)]), hδdef]
    linarith [Real.exp_le_exp.mpr (hx1 p y)]
  have hprodc : ∀ (g : I → G.El → ℝ), (∀ p, Continuous (g p)) → ∀ A : Finset I,
      Continuous fun Y : ι → G.El => ∏ p ∈ A, g p (hol G (π p) Y) := fun g hg A =>
    continuous_finsetProd _ fun p _ => (hg p).comp (continuous_hol G (π p))
  have hgc : ∀ p, Continuous fun z => Real.exp (-s * v' p z / 2) - 1 := fun p =>
    (Real.continuous_exp.comp ((continuous_const.mul (hv'c p)).div_const 2)).sub continuous_const
  have hxc : ∀ p, Continuous fun z => -s * v' p z / 2 := fun p => (continuous_const.mul (hv'c p)).div_const 2
  have hyc : ∀ p, Continuous fun z => -s * v p z / 2 := fun p => (continuous_const.mul (hv p)).div_const 2
  -- the terms of the sets
  have hnc : ∀ K : Finset I, K.card ≤ k → ¬ ClosedOn π γ K → ∀ C, C ⊆ K → ¬ ClosedOn π γ C := by
    intro K hK hncl C hC hclC
    have h1 := hk C hclC
    have h2 := Finset.card_le_card hC
    have hCK : C = K := Finset.eq_of_subset_of_card_le hC (by omega)
    exact hncl (hCK ▸ hclC)
  have hlt : ∀ K : Finset I, K.card < k → ∀ C, C ⊆ K → ¬ ClosedOn π γ C := fun K hK C hC hclC => by
    have := hk C hclC
    have := Finset.card_le_card hC
    omega
  have hw0 : ∀ K : Finset I, (∀ C, C ⊆ K → ¬ ClosedOn π γ C) →
      ∫ Y, (∏ p ∈ K, (Real.exp (-s * v' p (hol G (π p) Y) / 2) - 1)) * (φ (hol G γ Y) - c) ∂(law G ι) = 0 := by
    intro K hK
    have h0 := integral_prod_mul_sub G π hπ (fun p z => Real.exp (-s * v' p z / 2) - 1) hgc hφ γ hγ K hK
    rw [← hc] at h0
    exact h0
  have hY0 : ∀ K : Finset I, (∀ C, C ⊆ K → ¬ ClosedOn π γ C) →
      ∫ Y, (∏ p ∈ K, (-s * v p (hol G (π p) Y) / 2)) * (φ (hol G γ Y) - c) ∂(law G ι) = 0 := by
    intro K hK
    have h0 := integral_prod_mul_sub G π hπ (fun p z => -s * v p z / 2) hyc hφ γ hγ K hK
    rw [← hc] at h0
    exact h0
  have hwb : ∀ K : Finset I,
      |∫ Y, (∏ p ∈ K, (Real.exp (-s * v' p (hol G (π p) Y) / 2) - 1)) * (φ (hol G γ Y) - c) ∂(law G ι)|
        ≤ Mψ * δ ^ K.card := fun K => by
    apply abs_integral_law_le G
    intro Y
    rw [abs_mul, Finset.abs_prod]
    calc (∏ p ∈ K, |Real.exp (-s * v' p (hol G (π p) Y) / 2) - 1|) * |φ (hol G γ Y) - c|
        ≤ δ ^ K.card * Mψ := by
          refine mul_le_mul ?_ (hphic Y) (abs_nonneg _) (pow_nonneg hδ0 _)
          rw [← Finset.prod_const]
          exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p _ => hgb p _
      _ = Mψ * δ ^ K.card := by ring
  have hYb : ∀ K : Finset I,
      |∫ Y, (∏ p ∈ K, (-s * v p (hol G (π p) Y) / 2)) * (φ (hol G γ Y) - c) ∂(law G ι)|
        ≤ Mψ * (|s| * M / 2) ^ K.card := fun K => by
    apply abs_integral_law_le G
    intro Y
    rw [abs_mul, Finset.abs_prod]
    calc (∏ p ∈ K, |-s * v p (hol G (π p) Y) / 2|) * |φ (hol G γ Y) - c|
        ≤ (|s| * M / 2) ^ K.card * Mψ := by
          refine mul_le_mul ?_ (hphic Y) (abs_nonneg _) (pow_nonneg (by positivity) _)
          rw [← Finset.prod_const]
          exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p _ => hyb p _
      _ = Mψ * (|s| * M / 2) ^ K.card := by ring
  have hwY : ∀ K : Finset I, K.card = k →
      |(∫ Y, (∏ p ∈ K, (Real.exp (-s * v' p (hol G (π p) Y) / 2) - 1)) * (φ (hol G γ Y) - c) ∂(law G ι))
        - ∫ Y, (∏ p ∈ K, (-s * v p (hol G (π p) Y) / 2)) * (φ (hol G γ Y) - c) ∂(law G ι)|
        ≤ Mψ * (|s| ^ k * ((M + |s| * M ^ 2) ^ k - M ^ k)) := by
    intro K hK
    have hadd := integral_prod_add_const G π hπ (fun p z => -s * v p z / 2) hyc hφ γ hγ k hk (|s| * M / 2) K hK
    rw [← hc] at hadd
    rw [← hadd]
    simp_rw [← hxe]
    have i1 : Integrable (fun Y : ι → G.El =>
        (∏ p ∈ K, (Real.exp (-s * v' p (hol G (π p) Y) / 2) - 1)) * (φ (hol G γ Y) - c)) (law G ι) :=
      integrable_compact _ ((hprodc _ hgc K).mul (hwc.sub continuous_const))
    have i2 : Integrable (fun Y : ι → G.El =>
        (∏ p ∈ K, (-s * v' p (hol G (π p) Y) / 2)) * (φ (hol G γ Y) - c)) (law G ι) :=
      integrable_compact _ ((hprodc _ hxc K).mul (hwc.sub continuous_const))
    rw [← integral_sub i1 i2]
    apply abs_integral_law_le G
    intro Y
    rw [← sub_mul, abs_mul]
    have h1 := prod_sub_prod_le K (fun p => Real.exp (-s * v' p (hol G (π p) Y) / 2) - 1)
      (fun p => -s * v' p (hol G (π p) Y) / 2) (mul_nonneg hs0 hM0) (sq_nonneg (|s| * M))
      (fun p _ => ⟨hx0 p _, hx1 p _⟩)
      (fun p _ => by
        have h0 := hx0 p (hol G (π p) Y)
        have h1 := hx1 p (hol G (π p) Y)
        constructor
        · linarith [Real.add_one_le_exp (-s * v' p (hol G (π p) Y) / 2)]
        · have hxp1 : |-s * v' p (hol G (π p) Y) / 2| ≤ 1 := by rw [abs_of_nonneg h0]; linarith
          have h2 := abs_exp_sub_one_sub_le' hxp1
          have h3 : (-s * v' p (hol G (π p) Y) / 2) ^ 2 ≤ (|s| * M) ^ 2 := pow_le_pow_left₀ h0 h1 2
          have h4 := le_abs_self (Real.exp (-s * v' p (hol G (π p) Y) / 2) - 1 - -s * v' p (hol G (π p) Y) / 2)
          linarith)
    rw [hK, abs_of_nonneg h1.1] at *
    have e : (|s| * M + (|s| * M) ^ 2) ^ k - (|s| * M) ^ k = |s| ^ k * ((M + |s| * M ^ 2) ^ k - M ^ k) := by
      rw [show |s| * M + (|s| * M) ^ 2 = |s| * (M + |s| * M ^ 2) by ring, mul_pow, mul_pow]
      ring
    calc (∏ p ∈ K, (Real.exp (-s * v' p (hol G (π p) Y) / 2) - 1) - ∏ p ∈ K, (-s * v' p (hol G (π p) Y) / 2))
          * |φ (hol G γ Y) - c|
        ≤ ((|s| * M + (|s| * M) ^ 2) ^ k - (|s| * M) ^ k) * Mψ :=
          mul_le_mul h1.2 (hphic Y) (abs_nonneg _) (by linarith [h1.1, h1.2])
      _ = Mψ * (|s| ^ k * ((M + |s| * M ^ 2) ^ k - M ^ k)) := by rw [e]; ring
  -- the ratios
  have hD : ∀ p, (Finset.univ.filter fun q => Adj π p q).card ≤ κ + 1 := fun p => by
    refine (Finset.card_le_card (t := insert p (Finset.univ.filter fun q => q ≠ p ∧ Adj π p q)) ?_).trans
      ((Finset.card_insert_le _ _).trans (by have := hκ p; omega))
    intro q hq
    by_cases hqp : q = p
    · exact hqp ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqp, (Finset.mem_filter.mp hq).2⟩)
  have hZ := Zp_pos G v' hv'c hM' π s (Finset.univ : Finset I)
  have hρ : ∀ K : Finset I,
      0 ≤ Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ ∧
        Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ ≤ 1 ∧
        1 - Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ
          ≤ Real.exp (|s| * M * (K.card + T + K.card * (κ + 1))) - 1 := by
    intro K
    have hZP := Zp_pos G v' hv'c hM' π s (Qset π γ K)
    have hle : Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ ≤ 1 :=
      (div_le_one hZ).mpr (Zp_mono G v' hv'c π s hx0 (Finset.subset_univ _))
    refine ⟨(div_pos hZP hZ).le, hle, ?_⟩
    obtain ⟨-, h2⟩ := Zp_ratio G v' hv'c hM' π s (Qset π γ K)
    have hc' : ((Finset.univ \ Qset π γ K).card : ℝ) ≤ K.card + T + K.card * (κ + 1) := by
      exact_mod_cast card_sdiff_Q_le π γ hT hD K
    have he : Real.exp (|s| * (2 * M) * ((Finset.univ \ Qset π γ K).card : ℝ) / 2)
        ≤ Real.exp (|s| * M * (K.card + T + K.card * (κ + 1))) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hc' (mul_nonneg hs0 hM0)
      linarith
    have h3 : 1 ≤ Real.exp (|s| * M * (K.card + T + K.card * (κ + 1)))
        * (Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ) := by
      rw [← mul_div_assoc, le_div_iff₀ hZ, one_mul]
      exact h2.trans (mul_le_mul_of_nonneg_right he hZP.le)
    have hpos : (0 : ℝ) ≤ (K.card : ℝ) + (T : ℝ) + (K.card : ℝ) * ((κ : ℝ) + 1) :=
      add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) zero_le_one))
    have hE := Real.one_le_exp (mul_nonneg (mul_nonneg hs0 hM0) hpos)
    obtain ⟨E, hE'⟩ : ∃ E, E = Real.exp (|s| * M * (K.card + T + K.card * (κ + 1))) := ⟨_, rfl⟩
    obtain ⟨ρ, hρ'⟩ : ∃ ρ, ρ = Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ := ⟨_, rfl⟩
    rw [← hE', ← hρ'] at h3
    rw [← hE'] at hE
    rw [← hE', ← hρ']
    rw [← hρ'] at hle
    have h4 : (E - 1) * ρ ≤ E - 1 := mul_le_of_le_one_right (by linarith) hle
    linarith
  -- the tree inequality
  have hS : ∑ K ∈ linked (π := π) (γ := γ),
      μ ^ K.card * (Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ) ≤ θ ^ T := by
    have htb := tree_bound (π := π) (Zp G v' π s) (fun P P' h => Zp_mono G v' hv'c π s hx0 h)
      (fun P => (Zp_pos G v' hv'c hM' π s P).le) hκ hμ.le hθ hstep Finset.univ (γ.map Prod.fst).toFinset
    rw [← linked_eq π γ, ← touch_eq π γ] at htb
    simp_rw [← Qset_eq π γ] at htb
    have hθT : θ ^ (Finset.univ.filter fun q => Touch π γ q).card ≤ θ ^ T := pow_le_pow_right₀ hθ hT
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, div_le_iff₀ hZ]
    exact htb.trans (mul_le_mul_of_nonneg_right hθT hZ.le)
  -- the bound on each linked set
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Mψ * (|s| ^ k * ((M + |s| * M ^ 2) ^ k - M ^ k)
      + (|s| * M / 2) ^ k * (|s| * M * (k + T + k * (κ + 1)) * Real.exp (|s| * M * (k + T + k * (κ + 1))))) :=
    ⟨_, rfl⟩
  have hm0 : 0 ≤ |s| * M * (k + T + k * (κ + 1)) := mul_nonneg (mul_nonneg hs0 hM0) (by positivity)
  have hA0 : 0 ≤ A := by
    rw [hA]
    refine mul_nonneg hMψ0 (add_nonneg (mul_nonneg (pow_nonneg hs0 _) ?_)
      (mul_nonneg (pow_nonneg (by positivity) _) (mul_nonneg hm0 (Real.exp_pos _).le)))
    have : M ^ k ≤ (M + |s| * M ^ 2) ^ k :=
      pow_le_pow_left₀ hM0 (le_add_of_nonneg_right (mul_nonneg hs0 (sq_nonneg M))) _
    linarith
  have hq0 : 0 ≤ δ / μ := div_nonneg hδ0 hμ.le
  have hq1 : δ / μ ≤ 1 := (div_le_one hμ).mpr hδμ
  have hK : ∀ K ∈ linked (π := π) (γ := γ),
      |(∫ Y, (∏ p ∈ K, (Real.exp (-s * v' p (hol G (π p) Y) / 2) - 1)) * (φ (hol G γ Y) - c) ∂(law G ι))
          * (Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ)
        - (if K.card = k then
            ∫ Y, (∏ p ∈ K, (-s * v p (hol G (π p) Y) / 2)) * (φ (hol G γ Y) - c) ∂(law G ι) else 0)|
        ≤ (if K.card = k ∧ ClosedOn π γ K then A else 0)
          + ∑ R ∈ 𝒞, (if R ⊆ K ∧ R ≠ K then
              Mψ * δ ^ K.card * (Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ) else 0)
          + ∑ R ∈ 𝒟, (if R ⊆ K then
              Mψ * δ ^ K.card * (Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ) else 0)
          + (if n₁ < K.card then
              Mψ * (δ / μ) ^ (n₁ + 1) * (μ ^ K.card * (Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ))
              else 0) := by
    intro K _
    obtain ⟨hρ0, hρle, hρ1⟩ := hρ K
    have hw := hwb K
    have hYK := hYb K
    have h0 := hw0 K
    have hY := hY0 K
    have hwYK := hwY K
    generalize Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ = ρ at hρ0 hρle hρ1 ⊢
    generalize (∫ Y, (∏ p ∈ K, (Real.exp (-s * v' p (hol G (π p) Y) / 2) - 1)) * (φ (hol G γ Y) - c)
      ∂(law G ι)) = w at hw h0 hwYK ⊢
    generalize (∫ Y, (∏ p ∈ K, (-s * v p (hol G (π p) Y) / 2)) * (φ (hol G γ Y) - c) ∂(law G ι)) = Yv
      at hYK hY hwYK ⊢
    have hR0 : 0 ≤ ∑ R ∈ 𝒞, (if R ⊆ K ∧ R ≠ K then Mψ * δ ^ K.card * ρ else 0) :=
      Finset.sum_nonneg fun R _ => by
        split_ifs
        · exact mul_nonneg (mul_nonneg hMψ0 (pow_nonneg hδ0 _)) hρ0
        · exact le_rfl
    have hD0 : 0 ≤ ∑ R ∈ 𝒟, (if R ⊆ K then Mψ * δ ^ K.card * ρ else 0) :=
      Finset.sum_nonneg fun R _ => by
        split_ifs
        · exact mul_nonneg (mul_nonneg hMψ0 (pow_nonneg hδ0 _)) hρ0
        · exact le_rfl
    have hG0 : 0 ≤ (if n₁ < K.card then Mψ * (δ / μ) ^ (n₁ + 1) * (μ ^ K.card * ρ) else 0) := by
      split_ifs
      · exact mul_nonneg (mul_nonneg hMψ0 (pow_nonneg hq0 _)) (mul_nonneg (pow_nonneg hμ.le _) hρ0)
      · exact le_rfl
    have hI0 : 0 ≤ (if K.card = k ∧ ClosedOn π γ K then A else 0) := by split_ifs <;> simp [hA0]
    rcases lt_trichotomy K.card k with hlt' | heq | hgt
    · rw [h0 (hlt K hlt'), zero_mul, if_neg (show ¬ K.card = k by omega), sub_zero, abs_zero]
      exact add_nonneg (add_nonneg (add_nonneg hI0 hR0) hD0) hG0
    · rw [if_pos heq]
      by_cases hcl : ClosedOn π γ K
      · rw [if_pos ⟨heq, hcl⟩]
        rw [heq] at hρ1 hYK
        have hm : Real.exp (|s| * M * (k + T + k * (κ + 1))) - 1
            ≤ |s| * M * (k + T + k * (κ + 1)) * Real.exp (|s| * M * (k + T + k * (κ + 1))) := by
          have h := abs_exp_sub_one_le (|s| * M * (k + T + k * (κ + 1)))
          rw [abs_of_nonneg hm0] at h
          linarith [le_abs_self (Real.exp (|s| * M * (k + T + k * (κ + 1))) - 1)]
        have h1ρ : |1 - ρ| ≤ |s| * M * (k + T + k * (κ + 1)) * Real.exp (|s| * M * (k + T + k * (κ + 1))) := by
          rw [abs_of_nonneg (by linarith)]
          linarith
        calc |w * ρ - Yv| = |(w - Yv) * ρ - Yv * (1 - ρ)| := by ring_nf
          _ ≤ |(w - Yv) * ρ| + |Yv * (1 - ρ)| := abs_sub _ _
          _ = |w - Yv| * ρ + |Yv| * |1 - ρ| := by rw [abs_mul, abs_mul, abs_of_nonneg hρ0]
          _ ≤ |w - Yv| * 1 + |Yv| * |1 - ρ| := by gcongr
          _ ≤ Mψ * (|s| ^ k * ((M + |s| * M ^ 2) ^ k - M ^ k))
                + Mψ * (|s| * M / 2) ^ k
                  * (|s| * M * (k + T + k * (κ + 1)) * Real.exp (|s| * M * (k + T + k * (κ + 1)))) := by
              rw [mul_one]
              exact add_le_add (hwYK heq) (mul_le_mul hYK h1ρ (abs_nonneg _)
                (mul_nonneg hMψ0 (pow_nonneg (by positivity) _)))
          _ = A := by rw [hA]; ring
          _ ≤ A + ∑ R ∈ 𝒞, (if R ⊆ K ∧ R ≠ K then Mψ * δ ^ K.card * ρ else 0)
                + ∑ R ∈ 𝒟, (if R ⊆ K then Mψ * δ ^ K.card * ρ else 0)
                + (if n₁ < K.card then Mψ * (δ / μ) ^ (n₁ + 1) * (μ ^ K.card * ρ) else 0) := by
              linarith
      · rw [if_neg (fun h => hcl h.2), h0 (hnc K heq.le hcl), hY (hnc K heq.le hcl), zero_mul, sub_zero,
          abs_zero, zero_add]
        exact add_nonneg (add_nonneg hR0 hD0) hG0
    · rw [if_neg (show ¬ K.card = k by omega), sub_zero, abs_mul, abs_of_nonneg hρ0,
        if_neg (show ¬ (K.card = k ∧ ClosedOn π γ K) from fun h => by omega), zero_add]
      by_cases hhold : ∃ C, C ⊆ K ∧ ClosedOn π γ C
      · obtain ⟨C, hCK, hC⟩ := hhold
        have hwρ : |w| * ρ ≤ Mψ * δ ^ K.card * ρ := mul_le_mul_of_nonneg_right hw hρ0
        by_cases hCn : C.card ≤ n₁
        · rcases hcert C hC hCn with ⟨R, hR𝒞, hRC⟩ | ⟨R, hR𝒟, hRC⟩
          swap
          · have hRK : R ⊆ K := hRC.trans hCK
            have hsingle := Finset.single_le_sum
              (f := fun R' => if R' ⊆ K then Mψ * δ ^ K.card * ρ else 0) (fun R' _ => by
                show 0 ≤ (if R' ⊆ K then Mψ * δ ^ K.card * ρ else 0)
                split_ifs
                · exact mul_nonneg (mul_nonneg hMψ0 (pow_nonneg hδ0 _)) hρ0
                · exact le_rfl) hR𝒟
            simp only [if_pos hRK] at hsingle
            linarith
          have hRK : R ⊆ K := hRC.trans hCK
          have hRne : R ≠ K := fun h => by
            have := hroot R hR𝒞
            rw [h] at this
            omega
          have hsingle := Finset.single_le_sum
            (f := fun R' => if R' ⊆ K ∧ R' ≠ K then Mψ * δ ^ K.card * ρ else 0) (fun R' _ => by
              show 0 ≤ (if R' ⊆ K ∧ R' ≠ K then Mψ * δ ^ K.card * ρ else 0)
              split_ifs
              · exact mul_nonneg (mul_nonneg hMψ0 (pow_nonneg hδ0 _)) hρ0
              · exact le_rfl) hR𝒞
          simp only [if_pos (show R ⊆ K ∧ R ≠ K from ⟨hRK, hRne⟩)] at hsingle
          linarith
        · have hn : n₁ < K.card := lt_of_lt_of_le (not_le.mp hCn) (Finset.card_le_card hCK)
          rw [if_pos hn]
          have hpow : δ ^ K.card = (δ / μ) ^ K.card * μ ^ K.card := by
            rw [← mul_pow, div_mul_cancel₀ _ hμ.ne']
          have hle : (δ / μ) ^ K.card ≤ (δ / μ) ^ (n₁ + 1) := pow_le_pow_of_le_one hq0 hq1 (by omega)
          have h2 : Mψ * δ ^ K.card * ρ ≤ Mψ * (δ / μ) ^ (n₁ + 1) * (μ ^ K.card * ρ) := by
            rw [hpow]
            calc Mψ * ((δ / μ) ^ K.card * μ ^ K.card) * ρ = Mψ * (δ / μ) ^ K.card * (μ ^ K.card * ρ) := by ring
              _ ≤ Mψ * (δ / μ) ^ (n₁ + 1) * (μ ^ K.card * ρ) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hMψ0)
                    (mul_nonneg (pow_nonneg hμ.le _) hρ0)
          linarith
      · have hnone : ∀ C, C ⊆ K → ¬ ClosedOn π γ C := fun C hC hclC => hhold ⟨C, hC, hclC⟩
        rw [h0 hnone, abs_zero, zero_mul]
        exact add_nonneg (add_nonneg hR0 hD0) hG0
  -- the sets holding a root
  have hrootsum : ∀ R ∈ 𝒞, ∑ K ∈ linked (π := π) (γ := γ), (if R ⊆ K ∧ R ≠ K then
      Mψ * δ ^ K.card * (Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ) else 0)
        ≤ Mψ * δ ^ k * (δ * TR + (δ / μ) ^ 2 * θ ^ TR) := by
    intro R hR
    rw [← Finset.sum_filter]
    have hrb := rooted_bound_split (π := π) (Zp G v' π s) (fun P P' h => Zp_mono G v' hv'c π s hx0 h)
      (fun P => (Zp_pos G v' hv'c hM' π s P).le) hκ hμ hθ hstep hδ0 hδμ Finset.univ (γ.map Prod.fst).toFinset R
    rw [← linked_eq π γ, hroot R hR] at hrb
    simp_rw [← Qset_eq π γ] at hrb
    have hθt : θ ^ ((Finset.univ \ R).filter (TouchX π ((γ.map Prod.fst).toFinset ∪ lnkS π R))).card
        ≤ θ ^ TR := pow_le_pow_right₀ hθ (hTR R hR)
    have htR : (((Finset.univ \ R).filter (TouchX π ((γ.map Prod.fst).toFinset ∪ lnkS π R))).card : ℝ)
        ≤ TR := by exact_mod_cast hTR R hR
    have hin : δ * ((Finset.univ \ R).filter (TouchX π ((γ.map Prod.fst).toFinset ∪ lnkS π R))).card
          + (δ / μ) ^ 2 * θ ^ ((Finset.univ \ R).filter (TouchX π ((γ.map Prod.fst).toFinset ∪ lnkS π R))).card
        ≤ δ * TR + (δ / μ) ^ 2 * θ ^ TR :=
      add_le_add (mul_le_mul_of_nonneg_left htR hδ0) (mul_le_mul_of_nonneg_left hθt (pow_nonneg hq0 _))
    have hc0 : 0 ≤ Mψ * δ ^ k := mul_nonneg hMψ0 (pow_nonneg hδ0 _)
    calc ∑ K ∈ (linked (π := π) (γ := γ)).filter (fun K => R ⊆ K ∧ R ≠ K),
          Mψ * δ ^ K.card * (Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ)
        = Mψ / Zp G v' π s Finset.univ * ∑ K ∈ (linked (π := π) (γ := γ)).filter (fun K => R ⊆ K ∧ R ≠ K),
            δ ^ K.card * Zp G v' π s (Qset π γ K) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun K _ => by ring
      _ ≤ Mψ / Zp G v' π s Finset.univ * (δ ^ k
            * (δ * ((Finset.univ \ R).filter (TouchX π ((γ.map Prod.fst).toFinset ∪ lnkS π R))).card
              + (δ / μ) ^ 2
                * θ ^ ((Finset.univ \ R).filter (TouchX π ((γ.map Prod.fst).toFinset ∪ lnkS π R))).card)
            * Zp G v' π s Finset.univ) := mul_le_mul_of_nonneg_left hrb (div_nonneg hMψ0 hZ.le)
      _ = Mψ * δ ^ k
            * (δ * ((Finset.univ \ R).filter (TouchX π ((γ.map Prod.fst).toFinset ∪ lnkS π R))).card
              + (δ / μ) ^ 2
                * θ ^ ((Finset.univ \ R).filter (TouchX π ((γ.map Prod.fst).toFinset ∪ lnkS π R))).card)
            * (Zp G v' π s Finset.univ / Zp G v' π s Finset.univ) := by ring
      _ = Mψ * δ ^ k
            * (δ * ((Finset.univ \ R).filter (TouchX π ((γ.map Prod.fst).toFinset ∪ lnkS π R))).card
              + (δ / μ) ^ 2
                * θ ^ ((Finset.univ \ R).filter (TouchX π ((γ.map Prod.fst).toFinset ∪ lnkS π R))).card) := by
          rw [div_self hZ.ne', mul_one]
      _ ≤ Mψ * δ ^ k * (δ * TR + (δ / μ) ^ 2 * θ ^ TR) := mul_le_mul_of_nonneg_left hin hc0
  -- the sets holding a root of `𝒟`
  have hrootsumD : ∀ R ∈ 𝒟, ∑ K ∈ linked (π := π) (γ := γ), (if R ⊆ K then
      Mψ * δ ^ K.card * (Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ) else 0)
        ≤ Mψ * δ ^ j * θ ^ TD := by
    intro R hR
    rw [← Finset.sum_filter]
    have hrb := rooted_bound_incl (π := π) (Zp G v' π s) (fun P P' h => Zp_mono G v' hv'c π s hx0 h)
      (fun P => (Zp_pos G v' hv'c hM' π s P).le) hκ hμ hθ hstep hδ0 hδμ Finset.univ (γ.map Prod.fst).toFinset R
    rw [← linked_eq π γ, hDj R hR] at hrb
    simp_rw [← Qset_eq π γ] at hrb
    have hθt : θ ^ ((Finset.univ \ R).filter (TouchX π ((γ.map Prod.fst).toFinset ∪ lnkS π R))).card
        ≤ θ ^ TD := pow_le_pow_right₀ hθ (hTD R hR)
    have hc0 : 0 ≤ Mψ * δ ^ j := mul_nonneg hMψ0 (pow_nonneg hδ0 _)
    calc ∑ K ∈ (linked (π := π) (γ := γ)).filter (fun K => R ⊆ K),
          Mψ * δ ^ K.card * (Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ)
        = Mψ / Zp G v' π s Finset.univ * ∑ K ∈ (linked (π := π) (γ := γ)).filter (fun K => R ⊆ K),
            δ ^ K.card * Zp G v' π s (Qset π γ K) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun K _ => by ring
      _ ≤ Mψ / Zp G v' π s Finset.univ * (δ ^ j
            * θ ^ ((Finset.univ \ R).filter (TouchX π ((γ.map Prod.fst).toFinset ∪ lnkS π R))).card
            * Zp G v' π s Finset.univ) := mul_le_mul_of_nonneg_left hrb (div_nonneg hMψ0 hZ.le)
      _ = Mψ * δ ^ j
            * θ ^ ((Finset.univ \ R).filter (TouchX π ((γ.map Prod.fst).toFinset ∪ lnkS π R))).card
            * (Zp G v' π s Finset.univ / Zp G v' π s Finset.univ) := by ring
      _ = Mψ * δ ^ j
            * θ ^ ((Finset.univ \ R).filter (TouchX π ((γ.map Prod.fst).toFinset ∪ lnkS π R))).card := by
          rw [div_self hZ.ne', mul_one]
      _ ≤ Mψ * δ ^ j * θ ^ TD := mul_le_mul_of_nonneg_left hθt hc0
  -- the other sets of more than `n₁`
  have hgen : ∑ K ∈ linked (π := π) (γ := γ), (if n₁ < K.card then Mψ * (δ / μ) ^ (n₁ + 1)
      * (μ ^ K.card * (Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ)) else 0)
        ≤ Mψ * (δ / μ) ^ (n₁ + 1) * θ ^ T := by
    calc ∑ K ∈ linked (π := π) (γ := γ), (if n₁ < K.card then Mψ * (δ / μ) ^ (n₁ + 1)
          * (μ ^ K.card * (Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ)) else 0)
        ≤ ∑ K ∈ linked (π := π) (γ := γ), Mψ * (δ / μ) ^ (n₁ + 1)
          * (μ ^ K.card * (Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ)) := by
          refine Finset.sum_le_sum fun K _ => ?_
          obtain ⟨hρ0, -, -⟩ := hρ K
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (mul_nonneg hMψ0 (pow_nonneg hq0 _)) (mul_nonneg (pow_nonneg hμ.le _) hρ0)
      _ = Mψ * (δ / μ) ^ (n₁ + 1) * ∑ K ∈ linked (π := π) (γ := γ),
          μ ^ K.card * (Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ) := by rw [Finset.mul_sum]
      _ ≤ Mψ * (δ / μ) ^ (n₁ + 1) * θ ^ T := mul_le_mul_of_nonneg_left hS (mul_nonneg hMψ0 (pow_nonneg hq0 _))
  -- the sum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hK).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]
  have hcount : (((linked (π := π) (γ := γ)).filter fun K => K.card = k ∧ ClosedOn π γ K).card : ℝ) ≤ N := by
    have h : ((linked (π := π) (γ := γ)).filter fun K => K.card = k ∧ ClosedOn π γ K).card
        ≤ (((Finset.univ : Finset I).powersetCard k).filter (ClosedOn π γ)).card := by
      refine Finset.card_le_card fun K hK => ?_
      obtain ⟨-, hKk, hKc⟩ := Finset.mem_filter.mp hK
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hKk⟩, hKc⟩
    exact_mod_cast h.trans hN
  have hroots : ∑ K ∈ linked (π := π) (γ := γ), ∑ R ∈ 𝒞, (if R ⊆ K ∧ R ≠ K then
      Mψ * δ ^ K.card * (Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ) else 0)
        ≤ 𝒞.card * (Mψ * δ ^ k * (δ * TR + (δ / μ) ^ 2 * θ ^ TR)) := by
    rw [Finset.sum_comm]
    have h := Finset.sum_le_card_nsmul 𝒞 _ _ hrootsum
    rwa [nsmul_eq_mul] at h
  have hrootsD : ∑ K ∈ linked (π := π) (γ := γ), ∑ R ∈ 𝒟, (if R ⊆ K then
      Mψ * δ ^ K.card * (Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ) else 0)
        ≤ 𝒟.card * (Mψ * δ ^ j * θ ^ TD) := by
    rw [Finset.sum_comm]
    have h := Finset.sum_le_card_nsmul 𝒟 _ _ hrootsumD
    rwa [nsmul_eq_mul] at h
  calc (((linked (π := π) (γ := γ)).filter fun K => K.card = k ∧ ClosedOn π γ K).card : ℝ) * A
        + ∑ K ∈ linked (π := π) (γ := γ), ∑ R ∈ 𝒞, (if R ⊆ K ∧ R ≠ K then
          Mψ * δ ^ K.card * (Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ) else 0)
        + ∑ K ∈ linked (π := π) (γ := γ), ∑ R ∈ 𝒟, (if R ⊆ K then
          Mψ * δ ^ K.card * (Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ) else 0)
        + ∑ K ∈ linked (π := π) (γ := γ), (if n₁ < K.card then Mψ * (δ / μ) ^ (n₁ + 1)
          * (μ ^ K.card * (Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ)) else 0)
      ≤ N * A + 𝒞.card * (Mψ * δ ^ k * (δ * TR + (δ / μ) ^ 2 * θ ^ TR)) + 𝒟.card * (Mψ * δ ^ j * θ ^ TD)
        + Mψ * (δ / μ) ^ (n₁ + 1) * θ ^ T :=
        add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hcount hA0) hroots) hrootsD) hgen
    _ = _ := by rw [hA]; ring

end closed

/-! ### The coarse plaquette of `1 + i + j` in a finite region of `ℤ⁴` -/

section region

open Classical

variable (G : Gauge) (L : Finset Link) (F : Finset Face) (hF : ∀ f ∈ F, ∀ r ∈ faceWord f, r.1 ∈ L)

/-- **The roots**: the Fano surfaces of the plane `k` (`ClosedSeven.closedSeven k`) that lie in the region. -/
def roots (k : Fin 6) : Finset (Finset {f : Face // f ∈ F}) :=
  ((Finset.univ : Finset {f : Face // f ∈ F}).powersetCard 7).filter fun R =>
    R.map (Function.Embedding.subtype _) ∈ (ClosedSeven.closedSeven k).map List.toFinset

lemma roots_card (k : Fin 6) : ∀ R ∈ roots F k, R.card = 7 := fun _ hR =>
  (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR).1).2

lemma card_roots_le (k : Fin 6) : (roots F k).card ≤ 5 := by
  refine (Finset.card_le_card_of_injOn (fun R => R.map (Function.Embedding.subtype _))
    (t := ((ClosedSeven.closedSeven k).map List.toFinset).toFinset) ?_ ?_).trans ?_
  · intro R hR
    exact List.mem_toFinset.mpr (Finset.mem_filter.mp hR).2
  · intro R _ R' _ h
    exact Finset.map_injective _ h
  · refine (List.toFinset_card_le _).trans ?_
    rw [List.length_map, ClosedSeven.closedSeven_length]
    fin_cases k <;> simp

/-- **Every closed set of at most eight plaquettes in the region holds a root** (`ClosedEight.closed_holds_seven`). -/
lemma roots_cert (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) :
    ∀ C : Finset {f : Face // f ∈ F}, ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) C →
      C.card ≤ 8 → ∃ R ∈ roots F k, R ⊆ C := by
  intro C hC h8
  obtain ⟨Lst, hL, hLC⟩ := ClosedEight.closed_holds_seven k _ (closedOn_region L F hF hk C hC)
    (by rw [Finset.card_map]; exact h8)
  obtain ⟨-, hnd, hlen, -⟩ := (ClosedSeven.searched7 k).2 Lst hL
  refine ⟨C.filter fun p => p.1 ∈ Lst.toFinset, ?_, Finset.filter_subset _ _⟩
  have hmap : (C.filter fun p => p.1 ∈ Lst.toFinset).map (Function.Embedding.subtype _) = Lst.toFinset := by
    ext f
    simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩
      exact hp
    · intro hf
      obtain ⟨p, hp, hpf⟩ := Finset.mem_map.mp (hLC hf)
      exact ⟨p, ⟨hp, by rw [← hpf] at hf; exact hf⟩, hpf⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
  · rw [← Finset.card_map (Function.Embedding.subtype _), hmap, List.toFinset_card_of_nodup hnd, hlen]
  · rw [hmap]
    exact List.mem_map.mpr ⟨Lst, hL, rfl⟩

/-- The plaquettes of `ℤ⁴` on the links of the coarse loop. -/
def touchLoopL (k : Fin 6) : List Face := ((coarseLoop k).map Prod.fst).flatMap around

/-- The plaquettes of `ℤ⁴` not in `L` on the links of the coarse loop and of `L`. -/
def touchRootL (k : Fin 6) (L : List Face) : List Face :=
  (((coarseLoop k).map Prod.fst ++ L.flatMap faceLinks).flatMap around).filter fun f => !inFaces f L

set_option maxRecDepth 1000000 in
/-- **At most 61 plaquettes touch a coarse loop** (61, 61, 60, 51, 61, 51 in the six planes). -/
lemma touchLoop_le : ∀ k : Fin 6, (touchLoopL k).toFinset.card ≤ 61 := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma touchRoot_le_0 : ∀ L ∈ ClosedSeven.closedSeven 0, (touchRootL 0 L).toFinset.card ≤ 80 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma touchRoot_le_1 : ∀ L ∈ ClosedSeven.closedSeven 1, (touchRootL 1 L).toFinset.card ≤ 80 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma touchRoot_le_2 : ∀ L ∈ ClosedSeven.closedSeven 2, (touchRootL 2 L).toFinset.card ≤ 80 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma touchRoot_le_3 : ∀ L ∈ ClosedSeven.closedSeven 3, (touchRootL 3 L).toFinset.card ≤ 80 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma touchRoot_le_4 : ∀ L ∈ ClosedSeven.closedSeven 4, (touchRootL 4 L).toFinset.card ≤ 80 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma touchRoot_le_5 : ∀ L ∈ ClosedSeven.closedSeven 5, (touchRootL 5 L).toFinset.card ≤ 80 := by decide +kernel

/-- **At most 80 plaquettes outside a Fano surface touch the loop or the surface** (73 to 80 over the nineteen). -/
theorem touchRoot_le : ∀ k : Fin 6, ∀ L ∈ ClosedSeven.closedSeven k, (touchRootL k L).toFinset.card ≤ 80 := by
  intro k
  fin_cases k
  · exact touchRoot_le_0
  · exact touchRoot_le_1
  · exact touchRoot_le_2
  · exact touchRoot_le_3
  · exact touchRoot_le_4
  · exact touchRoot_le_5

/-- In the region: at most 61 plaquettes touch the coarse loop. -/
lemma card_touch_exact (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) :
    (Finset.univ.filter fun q => Touch (regionWord L F hF) (restrictWord L (coarseLoop k) hk) q).card ≤ 61 := by
  refine (Finset.card_le_card_of_injOn Subtype.val (t := (touchLoopL k).toFinset) ?_ ?_).trans (touchLoop_le k)
  · intro q hq
    obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hq).2
    obtain ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu
    rw [mem_lnk_region] at hu1
    have hu2' : u.1 ∈ (coarseLoop k).map Prod.fst := (mem_restrictWord L).mp (List.mem_toFinset.mp hu2)
    exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨u.1, hu2', mem_around hu1⟩)
  · intro q _ q' _ h
    exact Subtype.ext h

/-- In the region: at most 80 plaquettes outside a root touch the coarse loop or the root. -/
lemma card_touch_root_exact (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) : ∀ R ∈ roots F k,
    ((Finset.univ \ R).filter (TouchX (regionWord L F hF)
      (((restrictWord L (coarseLoop k) hk).map Prod.fst).toFinset ∪ lnkS (regionWord L F hF) R))).card ≤ 80 := by
  intro R hR
  obtain ⟨Lst, hL, hLR⟩ := List.mem_map.mp (Finset.mem_filter.mp hR).2
  refine (Finset.card_le_card_of_injOn Subtype.val (t := (touchRootL k Lst).toFinset) ?_ ?_).trans
    (touchRoot_le k Lst hL)
  · intro q hq
    obtain ⟨hqR, u, hu⟩ := Finset.mem_filter.mp hq
    obtain ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu
    rw [mem_lnk_region] at hu1
    have hqL : q.1 ∉ Lst := by
      intro h
      have h' : q.1 ∈ R.map (Function.Embedding.subtype _) := by rw [← hLR]; exact List.mem_toFinset.mpr h
      obtain ⟨r, hr, hrq⟩ := Finset.mem_map.mp h'
      have hrq' : r = q := Subtype.ext hrq
      exact (Finset.mem_sdiff.mp hqR).2 (hrq' ▸ hr)
    have hmem : u.1 ∈ (coarseLoop k).map Prod.fst ++ Lst.flatMap faceLinks := by
      rcases Finset.mem_union.mp hu2 with h | h
      · exact List.mem_append_left _ ((mem_restrictWord L).mp (List.mem_toFinset.mp h))
      · obtain ⟨r, hr, hur⟩ := Finset.mem_biUnion.mp h
        rw [mem_lnk_region] at hur
        have hrL : r.1 ∈ Lst := by
          have h' : r.1 ∈ R.map (Function.Embedding.subtype _) := Finset.mem_map_of_mem _ hr
          rw [← hLR] at h'
          exact List.mem_toFinset.mp h'
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨r.1, hrL, hur⟩)
    have hnot : (!inFaces q.1 Lst) = true := by
      cases h : inFaces q.1 Lst
      · rfl
      · exact absurd (inFaces_iff.mp h) hqL
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨u.1, hmem, mem_around hu1⟩, hnot⟩)
  · intro q _ q' _ h
    exact Subtype.ext h

/-- The coefficient of `|s|⁸`: the closed sets of seven, and a Fano surface with one more plaquette (at most 80
for each surface). -/
def K8c (Mψ : ℝ) : ℝ := Mψ * (5 * (7 * (61 / 60) ^ 6 + (1 / 2) ^ 7 * 215 * Real.exp (215 / 60))
    + 5 * (80 * (60 / 59) ^ 8))

/-- The coefficient of `|s|⁹`: a Fano surface with two more plaquettes or more, through the tree, and the other sets,
of nine plaquettes or more. -/
def K9c (Mψ : ℝ) : ℝ := Mψ * (5 * ((60 / 59) ^ 9 / ((1 / 28) * (28 / 29) ^ 20) ^ 2 * (29 / 28) ^ 80)
    + ((60 / 59) / ((1 / 28) * (28 / 29) ^ 20)) ^ 9 * (29 / 28) ^ 61)

/-- **The term of order seven of the coarse plaquette, uniformly in the volume, with the tail counted through the
closed sets.** On any finite set `L` of links of `ℤ⁴` holding the coarse loop of `1 + i + j`, with one coupling `s` on
every plaquette of any finite set `F` of plaquettes of `L`, `|v_p| ≤ 1`, `|φ − ∫ φ| ≤ Mψ` and `|s| ≤ 1/60`: the tilted
mean is `∫ φ + (−s/2)⁷ · termA` up to `K8c Mψ · |s|⁸ + K9c Mψ · |s|⁹`. -/
theorem coarse_seven_term_closed (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L)
    (v : {f : Face // f ∈ F} → G.El → ℝ) (hv : ∀ p, Continuous (v p)) (hM : ∀ p y, |v p y| ≤ 1)
    {φ : G.El → ℝ} (hφ : Continuous φ) {Mψ : ℝ} (hψ : ∀ y, |φ y - ∫ y, φ y ∂G.probHaar| ≤ Mψ)
    {s : ℝ} (hs : |s| ≤ 1 / 60) (X : {u : Link // u ∈ L} → G.El) :
    |tilt G 0 s (fun Y => ∑ p, v p (hol G (regionWord L F hF p) Y))
        (fun Y => φ (hol G (restrictWord L (coarseLoop k) hk) Y)) X - ∫ y, φ y ∂G.probHaar
        - (-s / 2) ^ 7 * termA G v (regionWord L F hF) φ (restrictWord L (coarseLoop k) hk) 7|
      ≤ K8c Mψ * |s| ^ 8 + K9c Mψ * |s| ^ 9 := by
  have hs0 := abs_nonneg s
  have hMψ0 : 0 ≤ Mψ := le_trans (abs_nonneg _) (hψ 1)
  have hexp : Real.exp |s| ≤ 60 / 59 := exp_le_small hs0 hs
  have hδ : Real.exp |s| - 1 ≤ |s| * (60 / 59) := by
    have h := abs_exp_sub_one_le |s|
    rw [abs_of_nonneg hs0] at h
    calc Real.exp |s| - 1 ≤ |Real.exp |s| - 1| := le_abs_self _
      _ ≤ |s| * Real.exp |s| := h
      _ ≤ |s| * (60 / 59) := mul_le_mul_of_nonneg_left hexp hs0
  have hδ0 : 0 ≤ Real.exp |s| - 1 := by linarith [Real.one_le_exp hs0]
  have hμ : (0 : ℝ) < (1 / 28) * (28 / 29) ^ 20 := by positivity
  have hμ59 : (1 / 59 : ℝ) ≤ (1 / 28) * (28 / 29) ^ 20 := by norm_num
  have hδμ : Real.exp (|s| * 1) - 1 ≤ (1 / 28) * (28 / 29) ^ 20 := by
    rw [mul_one]
    refine hδ.trans (le_trans ?_ hμ59)
    linarith
  have h := abs_tilt_sub_term_le_closed G v hv zero_le_one hM (regionWord L F hF) (regionWord_nodup L F hF) hφ hψ
    _ (restrictWord_nodup L hk (coarseLoop_nodup k)) 7 (seven_le_card_region L F hF k hk)
    (card_closed_le L F hF k hk) (card_touch_exact L F hF k hk) (fun p => by convert card_adj_ne_le L F hF p using 3)
    (θ := 29 / 28) (μ := (1 / 28) * (28 / 29) ^ 20) (by norm_num) hμ (by norm_num) (roots F k) (roots_card F k)
    (∅ : Finset (Finset {f : Face // f ∈ F})) (j := 8) (fun R hR => absurd hR (Finset.notMem_empty R))
    (n₁ := 8) (fun C hC h8 => Or.inl (roots_cert L F hF k hk C hC h8))
    (TR := 80) (fun R hR => by convert card_touch_root_exact L F hF k hk R hR) (TD := 0)
    (fun R hR => absurd hR (Finset.notMem_empty R)) (by linarith) hδμ X
  rw [Finset.card_empty, Nat.cast_zero, zero_mul, add_zero] at h
  refine h.trans ?_
  have hc : ((7 : ℕ) : ℝ) + ((61 : ℕ) : ℝ) + ((7 : ℕ) : ℝ) * (((20 : ℕ) : ℝ) + 1) = 215 := by norm_num
  have h5 : ((5 : ℕ) : ℝ) = 5 := by norm_num
  have h80 : ((80 : ℕ) : ℝ) = 80 := by norm_num
  rw [hc, h5, h80, show (8 + 1 : ℕ) = 9 from rfl]
  simp only [one_pow, mul_one]
  have hcard : ((roots F k).card : ℝ) ≤ 5 := by exact_mod_cast card_roots_le F k
  -- the closed sets of seven
  have p1 : (1 + |s|) ^ 7 - 1 ≤ 7 * (61 / 60) ^ 6 * |s| := by
    have h1 := pow_succ_sub_pow_le zero_le_one hs0 6
    have h6 : (1 + |s|) ^ 6 ≤ (61 / 60) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
    have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 7 * |s|)
    norm_num at h1
    linarith
  have t1 : |s| ^ 7 * ((1 + |s|) ^ 7 - 1) ≤ 7 * (61 / 60) ^ 6 * |s| ^ 8 := by
    calc |s| ^ 7 * ((1 + |s|) ^ 7 - 1) ≤ |s| ^ 7 * (7 * (61 / 60) ^ 6 * |s|) :=
          mul_le_mul_of_nonneg_left p1 (pow_nonneg hs0 7)
      _ = 7 * (61 / 60) ^ 6 * |s| ^ 8 := by ring
  have t2 : (|s| / 2) ^ 7 * (|s| * 215 * Real.exp (|s| * 215))
      ≤ (1 / 2) ^ 7 * 215 * Real.exp (215 / 60) * |s| ^ 8 := by
    have hE : Real.exp (|s| * 215) ≤ Real.exp (215 / 60) := Real.exp_le_exp.mpr (by linarith)
    calc (|s| / 2) ^ 7 * (|s| * 215 * Real.exp (|s| * 215))
        = (1 / 2) ^ 7 * 215 * |s| ^ 8 * Real.exp (|s| * 215) := by rw [div_pow]; ring
      _ ≤ (1 / 2) ^ 7 * 215 * |s| ^ 8 * Real.exp (215 / 60) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ = (1 / 2) ^ 7 * 215 * Real.exp (215 / 60) * |s| ^ 8 := by ring
  -- the sets holding a Fano surface
  have hδ8 : (Real.exp |s| - 1) ^ 8 ≤ (60 / 59) ^ 8 * |s| ^ 8 := by
    rw [← mul_pow, mul_comm]
    exact pow_le_pow_left₀ hδ0 hδ 8
  have hδ9 : (Real.exp |s| - 1) ^ 9 ≤ (60 / 59) ^ 9 * |s| ^ 9 := by
    rw [← mul_pow, mul_comm]
    exact pow_le_pow_left₀ hδ0 hδ 9
  have t3 : Mψ * (Real.exp |s| - 1) ^ 7 * ((Real.exp |s| - 1) * 80
        + ((Real.exp |s| - 1) / ((1 / 28) * (28 / 29) ^ 20)) ^ 2 * (29 / 28) ^ 80)
      ≤ Mψ * (80 * (60 / 59) ^ 8) * |s| ^ 8
        + Mψ * ((60 / 59) ^ 9 / ((1 / 28) * (28 / 29) ^ 20) ^ 2 * (29 / 28) ^ 80) * |s| ^ 9 := by
    have e : Mψ * (Real.exp |s| - 1) ^ 7 * ((Real.exp |s| - 1) * 80
        + ((Real.exp |s| - 1) / ((1 / 28) * (28 / 29) ^ 20)) ^ 2 * (29 / 28) ^ 80)
        = Mψ * 80 * (Real.exp |s| - 1) ^ 8
          + Mψ * (29 / 28) ^ 80 / ((1 / 28) * (28 / 29) ^ 20) ^ 2 * (Real.exp |s| - 1) ^ 9 := by ring
    rw [e]
    have a : Mψ * 80 * (Real.exp |s| - 1) ^ 8 ≤ Mψ * 80 * ((60 / 59) ^ 8 * |s| ^ 8) :=
      mul_le_mul_of_nonneg_left hδ8 (by positivity)
    have b : Mψ * (29 / 28) ^ 80 / ((1 / 28) * (28 / 29) ^ 20) ^ 2 * (Real.exp |s| - 1) ^ 9
        ≤ Mψ * (29 / 28) ^ 80 / ((1 / 28) * (28 / 29) ^ 20) ^ 2 * ((60 / 59) ^ 9 * |s| ^ 9) :=
      mul_le_mul_of_nonneg_left hδ9 (by positivity)
    calc Mψ * 80 * (Real.exp |s| - 1) ^ 8
          + Mψ * (29 / 28) ^ 80 / ((1 / 28) * (28 / 29) ^ 20) ^ 2 * (Real.exp |s| - 1) ^ 9
        ≤ Mψ * 80 * ((60 / 59) ^ 8 * |s| ^ 8)
          + Mψ * (29 / 28) ^ 80 / ((1 / 28) * (28 / 29) ^ 20) ^ 2 * ((60 / 59) ^ 9 * |s| ^ 9) := add_le_add a b
      _ = Mψ * (80 * (60 / 59) ^ 8) * |s| ^ 8
          + Mψ * ((60 / 59) ^ 9 / ((1 / 28) * (28 / 29) ^ 20) ^ 2 * (29 / 28) ^ 80) * |s| ^ 9 := by ring
  have t3' : ((roots F k).card : ℝ) * (Mψ * (Real.exp |s| - 1) ^ 7
      * ((Real.exp |s| - 1) * 80 + ((Real.exp |s| - 1) / ((1 / 28) * (28 / 29) ^ 20)) ^ 2 * (29 / 28) ^ 80))
      ≤ 5 * (Mψ * (80 * (60 / 59) ^ 8) * |s| ^ 8
        + Mψ * ((60 / 59) ^ 9 / ((1 / 28) * (28 / 29) ^ 20) ^ 2 * (29 / 28) ^ 80) * |s| ^ 9) :=
    mul_le_mul hcard t3 (by positivity) (by norm_num)
  -- the others, of nine or more
  have t4 : ((Real.exp |s| - 1) / ((1 / 28) * (28 / 29) ^ 20)) ^ 9 * (29 / 28) ^ 61
      ≤ ((60 / 59) / ((1 / 28) * (28 / 29) ^ 20)) ^ 9 * (29 / 28) ^ 61 * |s| ^ 9 := by
    have hq0 : 0 ≤ (Real.exp |s| - 1) / ((1 / 28) * (28 / 29) ^ 20) := div_nonneg hδ0 hμ.le
    have hq : (Real.exp |s| - 1) / ((1 / 28) * (28 / 29) ^ 20) ≤ |s| * ((60 / 59) / ((1 / 28) * (28 / 29) ^ 20)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hδ hμ.le
    calc ((Real.exp |s| - 1) / ((1 / 28) * (28 / 29) ^ 20)) ^ 9 * (29 / 28) ^ 61
        ≤ (|s| * ((60 / 59) / ((1 / 28) * (28 / 29) ^ 20))) ^ 9 * (29 / 28) ^ 61 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq0 hq 9) (by positivity)
      _ = ((60 / 59) / ((1 / 28) * (28 / 29) ^ 20)) ^ 9 * (29 / 28) ^ 61 * |s| ^ 9 := by rw [mul_pow]; ring
  calc 5 * Mψ * (|s| ^ 7 * ((1 + |s|) ^ 7 - 1) + (|s| / 2) ^ 7 * (|s| * 215 * Real.exp (|s| * 215)))
        + ((roots F k).card : ℝ) * (Mψ * (Real.exp |s| - 1) ^ 7
          * ((Real.exp |s| - 1) * 80 + ((Real.exp |s| - 1) / ((1 / 28) * (28 / 29) ^ 20)) ^ 2 * (29 / 28) ^ 80))
        + Mψ * ((Real.exp |s| - 1) / ((1 / 28) * (28 / 29) ^ 20)) ^ 9 * (29 / 28) ^ 61
      ≤ 5 * Mψ * (7 * (61 / 60) ^ 6 * |s| ^ 8 + (1 / 2) ^ 7 * 215 * Real.exp (215 / 60) * |s| ^ 8)
        + 5 * (Mψ * (80 * (60 / 59) ^ 8) * |s| ^ 8
          + Mψ * ((60 / 59) ^ 9 / ((1 / 28) * (28 / 29) ^ 20) ^ 2 * (29 / 28) ^ 80) * |s| ^ 9)
        + Mψ * (((60 / 59) / ((1 / 28) * (28 / 29) ^ 20)) ^ 9 * (29 / 28) ^ 61 * |s| ^ 9) := by
        rw [mul_assoc Mψ (((Real.exp |s| - 1) / ((1 / 28) * (28 / 29) ^ 20)) ^ 9)]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add t1 t2) (by positivity)) t3')
          (mul_le_mul_of_nonneg_left t4 hMψ0)
    _ = K8c Mψ * |s| ^ 8 + K9c Mψ * |s| ^ 9 := by unfold K8c K9c; ring

/-- **The coarse loop first moves at order seven, uniformly in the volume, with the tail counted through the closed
sets**, for any group, given the value `c` of every Fano sphere and the mean zero of `ret`: with the Wilson action on
the plaquettes of `F` and `|s| ≤ 1/60`, the tilted mean of `ret` on the coarse loop is
`(s/2)⁷ · #(closed sets of seven) · c` up to `K8c 1 · |s|⁸ + K9c 1 · |s|⁹` (the Wilson price centred). -/
theorem coarse_loop_seven_closed_of (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) (c : ℝ)
    (hsph : SevenNonzero.SphereValueIs G L k c) (hret : ∫ g, ret G g ∂G.probHaar = 0) {s : ℝ}
    (hs : |s| ≤ 1 / 60) (X : {u : Link // u ∈ L} → G.El) :
    |SpatialFirstOrder.tilt G 0 s (fun Y => ∑ p, G.price (hol G (regionWord L F hF p) Y))
        (fun Y => ret G (hol G (restrictWord L (coarseLoop k) hk) Y)) X
        - (s / 2) ^ 7 * (((Finset.univ : Finset {f : Face // f ∈ F}).powersetCard 7 |>.filter fun S =>
          ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S).card : ℝ) * c|
      ≤ K8c 1 * |s| ^ 8 + K9c 1 * |s| ^ 9 := by
  have hv : ∀ (p : {f : Face // f ∈ F}) (y : G.El), |G.price y - 1| ≤ 1 := fun _ y => by
    have h := ret_mem G y
    simp only [ret] at h
    exact abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩
  have hψ : ∀ y, |ret G y - ∫ y, ret G y ∂G.probHaar| ≤ 1 := fun y => by
    rw [hret, sub_zero]
    exact abs_le.mpr (ret_mem G y)
  have h := coarse_seven_term_closed G L F hF k hk (fun _ y => G.price y - 1)
    (fun _ => G.continuous_price.sub continuous_const) hv (continuous_ret G) hψ hs X
  have hts := SevenTree.tilt_shift G (fun _ => G.price) (regionWord L F hF)
    (fun Y => ret G (hol G (restrictWord L (coarseLoop k) hk) Y)) 1 s X
  have hta := termA_sub_const G (fun _ => G.price) (fun _ => G.continuous_price) (regionWord L F hF)
    (regionWord_nodup L F hF) (continuous_ret G) _ (restrictWord_nodup L hk (coarseLoop_nodup k)) 7
    (seven_le_card_region L F hF k hk) 1
  beta_reduce at h hts hta
  rw [hts, hta, SevenNonzero.coefficient_eq_of G L F hF k hk c hsph hret, hret, sub_zero] at h
  convert h using 3
  ring

/-- **For `SU(N)`, `N ≥ 3`, with the tail counted through the closed sets.** -/
theorem coarse_loop_seven_closed_su (n : ℕ) (hn : 2 ≤ n) (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) {s : ℝ}
    (hs : |s| ≤ 1 / 60) (X : {u : Link // u ∈ L} → (SpecialUnitary.suGauge n).El) :
    |SpatialFirstOrder.tilt (SpecialUnitary.suGauge n) 0 s
        (fun Y => ∑ p, (SpecialUnitary.suGauge n).price (hol (SpecialUnitary.suGauge n) (regionWord L F hF p) Y))
        (fun Y => ret (SpecialUnitary.suGauge n)
          (hol (SpecialUnitary.suGauge n) (restrictWord L (coarseLoop k) hk) Y)) X
        - (s / 2) ^ 7 * (((Finset.univ : Finset {f : Face // f ∈ F}).powersetCard 7 |>.filter fun S =>
          ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S).card : ℝ)
          * SevenNonzero.surfaceValue (SpecialUnitary.suGauge n)|
      ≤ K8c 1 * |s| ^ 8 + K9c 1 * |s| ^ 9 := by
  obtain ⟨z, ω, hz, hω, hω2⟩ := SevenNonzero.exists_central_su_sq n hn
  exact coarse_loop_seven_closed_of _ L F hF k hk _
    (SevenNonzero.sphereValueIs_center _ L (SpecialUnitary.scalarCommutant_suGauge n) hz hω hω2 k)
    (SevenNonzero.integral_ret_eq_zero _ hz (SevenNonzero.ne_one_of_sq_ne_one hω2)) hs X

/-- **For `SU(2)`, with the tail counted through the closed sets**: the value of a sphere is `(1/2)¹⁴`. -/
theorem coarse_loop_seven_closed_su2 (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) {s : ℝ} (hs : |s| ≤ 1 / 60)
    (X : {u : Link // u ∈ L} → (SpecialUnitary.suGauge 1).El) :
    |SpatialFirstOrder.tilt (SpecialUnitary.suGauge 1) 0 s
        (fun Y => ∑ p, (SpecialUnitary.suGauge 1).price (hol (SpecialUnitary.suGauge 1) (regionWord L F hF p) Y))
        (fun Y => ret (SpecialUnitary.suGauge 1)
          (hol (SpecialUnitary.suGauge 1) (restrictWord L (coarseLoop k) hk) Y)) X
        - (s / 2) ^ 7 * (((Finset.univ : Finset {f : Face // f ∈ F}).powersetCard 7 |>.filter fun S =>
          ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S).card : ℝ) * (1 / 2) ^ 14|
      ≤ K8c 1 * |s| ^ 8 + K9c 1 * |s| ^ 9 :=
  coarse_loop_seven_closed_of _ L F hF k hk _ (SevenNonzero.sphereValueIs_su2 L k) SevenNonzero.integral_ret_su2
    hs X

/-- **For `U(N)`, `N ≥ 1`, with the tail counted through the closed sets.** -/
theorem coarse_loop_seven_closed_u (n : ℕ) (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) {s : ℝ}
    (hs : |s| ≤ 1 / 60) (X : {u : Link // u ∈ L} → (UnitaryCommutant.unitaryGauge n).El) :
    |SpatialFirstOrder.tilt (UnitaryCommutant.unitaryGauge n) 0 s
        (fun Y => ∑ p, (UnitaryCommutant.unitaryGauge n).price
          (hol (UnitaryCommutant.unitaryGauge n) (regionWord L F hF p) Y))
        (fun Y => ret (UnitaryCommutant.unitaryGauge n)
          (hol (UnitaryCommutant.unitaryGauge n) (restrictWord L (coarseLoop k) hk) Y)) X
        - (s / 2) ^ 7 * (((Finset.univ : Finset {f : Face // f ∈ F}).powersetCard 7 |>.filter fun S =>
          ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S).card : ℝ)
          * SevenNonzero.surfaceValue (UnitaryCommutant.unitaryGauge n)|
      ≤ K8c 1 * |s| ^ 8 + K9c 1 * |s| ^ 9 := by
  obtain ⟨z, ω, hz, hω, hω2⟩ := SevenNonzero.exists_central_unitary_sq n
  exact coarse_loop_seven_closed_of _ L F hF k hk _
    (SevenNonzero.sphereValueIs_center _ L (UnitaryCommutant.scalarCommutant_unitaryGauge n) hz hω hω2 k)
    (SevenNonzero.integral_ret_eq_zero _ hz (SevenNonzero.ne_one_of_sq_ne_one hω2)) hs X

end region

end YangMills.SevenClosedTail
