import YMGap.SevenClosedTail
import YMGap.ClosedNine

/-!
# The tail of the order-seven expansion rooted to depth nine (2026-11-18)

## Where this comes from

Tom, 2026-11-18: "do depth nine".

In `YMGap/SevenClosedTail.lean` the tail is rooted at the nineteen Fano surfaces (every closed set of at most eight
plaquettes holds one, `ClosedEight`), and the other sets, of nine plaquettes or more, are paid generically at `|s|⁹`
(`K9c 1 ≈ 5.79 · 10¹⁶`). `YMGap/ClosedNine.lean` takes the search one step further: every closed set of at most nine
plaquettes holds a Fano surface or one of seventy-nine closed sets of nine plaquettes. This file roots the tail at
those too, so the generic part moves to `|s|¹⁰`.

## The argument

* The sets holding a Fano surface `R` and more: `Σ_{K ⊋ R}`, as in `SevenClosedTail`: one plaquette more by the
  touching count (`|s|⁸`), two or more through the tree (`|s|⁹`, `rooted_bound_split`).
* **The sets holding a closed set `R` of nine**, `R` itself included: `K ↦ K \ R` and the tree inequality,
  `Σ_{K ⊇ R} δ^{|K|} Z(Q_K) ≤ δ⁹ θ^{t_R} Z` (`SevenClosedTail.rooted_bound_incl`); `t_R ≤ 94` by the kernel.
* **The others** hold no closed set of at most nine plaquettes, so they have at least ten and are paid at
  `(δ/μ)¹⁰ θ^T`.

## What is here

* In a finite region of `ℤ⁴`: `rootsN F k n` (the roots of `ClosedNine.rootsL k` of `n` plaquettes that lie in the
  region), `rootsN_card`, `card_rootsN_le`, `rootsL_count` (at most five of seven plaquettes, at most eighteen of nine:
  2, 2, 3, 5, 2, 5 and 8, 11, 13, 18, 11, 18 in the six planes), **`rootsN_cert`** (from
  `ClosedNine.closed_holds_root`); `touchN_k`, **`touchN_le`** (at most 80 plaquettes outside a root of seven and at
  most 94 outside a root of nine touch the loop or the root, by the kernel in `ℤ⁴` on the literal roots),
  `card_touch_list` (carried to the region).
* `K9n`, `K10n`; **`coarse_seven_term_nine`** (`|v| ≤ 1`, `|s| ≤ 1/60`); **`coarse_loop_seven_nine_of`**, `_su`, `_su2`,
  `_u`: the tilted mean of `ret` on the coarse loop is `(s/2)⁷ · #(closed sets) · c` up to
  `K8c 1 · |s|⁸ + K9n 1 · |s|⁹ + K10n 1 · |s|¹⁰`.

## The constants

Radius `|s| ≤ 1/60`, `θ = 29/28`, `μ = (1/28)(28/29)²⁰`, `T = 61`, `T_R = 80`, `T_D = 94`: `K8c 1 ≈ 798` (as in
`SevenClosedTail`), `K9n 1 = 5 (60/59)⁹ θ⁸⁰/μ² + 18 (60/59)⁹ θ⁹⁴ ≈ 3.08 · 10⁵` (a Fano surface and two plaquettes or more
`≈ 3.07 · 10⁵`, the closed sets of nine `≈ 567`; was `K9c 1 ≈ 5.79 · 10¹⁶`), `K10n 1 ≈ 3.3 · 10¹⁸`. The order-seven term
dominates the remainder for `|s|` below `≈ 6.0 · 10⁻¹⁰` (`SU(2)`), `1.6 · 10⁻¹⁴` (`SU(3)`), `2.3 · 10⁻⁸` (`U(1)`); the
`|s|⁸` coefficient sets it for `SU(2)` and `SU(3)`, the `|s|¹⁰` one for `U(1)`.

## What is not here

* Depth ten and beyond.
* One `θ`, `μ` for every part.
* The Haar kinetic law only (zero temporal coupling); one half-step; no infinite-volume limit is stated.
* Nothing on the levels below their reference coupling, nor on `WordLossContraction`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.SevenNine

open MeasureTheory YM Function Relation
open YangMills.LatticeLetter YangMills.KineticDoeblin YangMills.SliceTensor YangMills.WordHolonomy
open YangMills.WordHalfStep YangMills.SpatialFirstOrder YangMills.SpatialCluster YangMills.SpatialClosedSet
open YangMills.SevenTerm YangMills.SevenUniform YangMills.SevenTree YangMills.SevenOpt YangMills.SevenClosedTail
open scoped BigOperators

section counts

set_option maxRecDepth 100000 in
/-- **The number of roots**: at most five of seven plaquettes and at most eighteen of nine in each plane. -/
lemma rootsL_count : ∀ k : Fin 6, ((ClosedNine.rootsL k).filter fun N => N.length = 7).length ≤ 5 ∧
    ((ClosedNine.rootsL k).filter fun N => N.length = 9).length ≤ 18 := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma touchN_0 : ∀ N ∈ ClosedNine.rootsL 0, (N.length = 7 → (touchRootL 0 N).toFinset.card ≤ 80) ∧
    (N.length = 9 → (touchRootL 0 N).toFinset.card ≤ 94) := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma touchN_1 : ∀ N ∈ ClosedNine.rootsL 1, (N.length = 7 → (touchRootL 1 N).toFinset.card ≤ 80) ∧
    (N.length = 9 → (touchRootL 1 N).toFinset.card ≤ 94) := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma touchN_2 : ∀ N ∈ ClosedNine.rootsL 2, (N.length = 7 → (touchRootL 2 N).toFinset.card ≤ 80) ∧
    (N.length = 9 → (touchRootL 2 N).toFinset.card ≤ 94) := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma touchN_3 : ∀ N ∈ ClosedNine.rootsL 3, (N.length = 7 → (touchRootL 3 N).toFinset.card ≤ 80) ∧
    (N.length = 9 → (touchRootL 3 N).toFinset.card ≤ 94) := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma touchN_4 : ∀ N ∈ ClosedNine.rootsL 4, (N.length = 7 → (touchRootL 4 N).toFinset.card ≤ 80) ∧
    (N.length = 9 → (touchRootL 4 N).toFinset.card ≤ 94) := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma touchN_5 : ∀ N ∈ ClosedNine.rootsL 5, (N.length = 7 → (touchRootL 5 N).toFinset.card ≤ 80) ∧
    (N.length = 9 → (touchRootL 5 N).toFinset.card ≤ 94) := by decide +kernel

/-- **At most 80 plaquettes outside a root of seven, and at most 94 outside a root of nine, touch the loop or the
root** (73 to 80 over the nineteen Fano surfaces, 87 to 94 over the seventy-nine closed sets of nine). -/
theorem touchN_le : ∀ k : Fin 6, ∀ N ∈ ClosedNine.rootsL k, (N.length = 7 → (touchRootL k N).toFinset.card ≤ 80) ∧
    (N.length = 9 → (touchRootL k N).toFinset.card ≤ 94) := by
  intro k
  fin_cases k
  · exact touchN_0
  · exact touchN_1
  · exact touchN_2
  · exact touchN_3
  · exact touchN_4
  · exact touchN_5

end counts

section region

open Classical

variable (G : Gauge) (L : Finset Link) (F : Finset Face) (hF : ∀ f ∈ F, ∀ r ∈ faceWord f, r.1 ∈ L)

/-- **The roots of `n` plaquettes** of the plane `k` (`ClosedNine.rootsL k`) that lie in the region. -/
def rootsN (k : Fin 6) (n : ℕ) : Finset (Finset {f : Face // f ∈ F}) :=
  ((Finset.univ : Finset {f : Face // f ∈ F}).powersetCard n).filter fun R =>
    R.map (Function.Embedding.subtype _) ∈ (ClosedNine.rootsL k).map List.toFinset

lemma rootsN_card (k : Fin 6) (n : ℕ) : ∀ R ∈ rootsN F k n, R.card = n := fun _ hR =>
  (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR).1).2

lemma card_rootsN_le (k : Fin 6) (n : ℕ) :
    (rootsN F k n).card ≤ ((ClosedNine.rootsL k).filter fun N => N.length = n).length := by
  refine (Finset.card_le_card_of_injOn (fun R => R.map (Function.Embedding.subtype _))
    (t := (((ClosedNine.rootsL k).filter fun N => N.length = n).map List.toFinset).toFinset) ?_ ?_).trans ?_
  · intro R hR
    obtain ⟨hR1, hR2⟩ := Finset.mem_filter.mp hR
    obtain ⟨N, hN, hNR⟩ := List.mem_map.mp hR2
    have hlen : N.length = n := by
      rw [← List.toFinset_card_of_nodup ((ClosedNine.rootsL_spec k N hN).1), hNR, Finset.card_map]
      exact (Finset.mem_powersetCard.mp hR1).2
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨N, List.mem_filter.mpr ⟨hN, by simpa using hlen⟩, hNR⟩)
  · intro R _ R' _ h
    exact Finset.map_injective _ h
  · exact (List.toFinset_card_le _).trans (by rw [List.length_map])

/-- **Every closed set of at most nine plaquettes in the region holds a root** of seven or of nine
(`ClosedNine.closed_holds_root`). -/
lemma rootsN_cert (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) :
    ∀ C : Finset {f : Face // f ∈ F}, ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) C →
      C.card ≤ 9 → (∃ R ∈ rootsN F k 7, R ⊆ C) ∨ ∃ R ∈ rootsN F k 9, R ⊆ C := by
  intro C hC h9
  obtain ⟨N, hN, hNC⟩ := ClosedNine.closed_holds_root k _ (closedOn_region L F hF hk C hC)
    (by rw [Finset.card_map]; exact h9)
  obtain ⟨hnd, hlen⟩ := ClosedNine.rootsL_spec k N hN
  have hmap : (C.filter fun p => p.1 ∈ N.toFinset).map (Function.Embedding.subtype _) = N.toFinset := by
    ext f
    simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩
      exact hp
    · intro hf
      obtain ⟨p, hp, hpf⟩ := Finset.mem_map.mp (hNC hf)
      exact ⟨p, ⟨hp, by rw [← hpf] at hf; exact hf⟩, hpf⟩
  have hR : (C.filter fun p => p.1 ∈ N.toFinset) ∈ rootsN F k N.length := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [← Finset.card_map (Function.Embedding.subtype _), hmap, List.toFinset_card_of_nodup hnd]
    · rw [hmap]
      exact List.mem_map.mpr ⟨N, hN, rfl⟩
  rcases hlen with h | h
  · rw [h] at hR
    exact Or.inl ⟨_, hR, Finset.filter_subset _ _⟩
  · rw [h] at hR
    exact Or.inr ⟨_, hR, Finset.filter_subset _ _⟩

/-- In the region: the plaquettes outside a root touching the coarse loop or the root are at most those of
`touchRootL` of its list. -/
lemma card_touch_list (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) (Lst : List Face)
    (R : Finset {f : Face // f ∈ F}) (hLR : Lst.toFinset = R.map (Function.Embedding.subtype _)) :
    ((Finset.univ \ R).filter (TouchX (regionWord L F hF)
      (((restrictWord L (coarseLoop k) hk).map Prod.fst).toFinset ∪ lnkS (regionWord L F hF) R))).card
      ≤ (touchRootL k Lst).toFinset.card := by
  refine Finset.card_le_card_of_injOn Subtype.val (t := (touchRootL k Lst).toFinset) ?_ ?_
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

/-- In the region: a bound on the touching counts of the roots of `n` plaquettes in `ℤ⁴` holds for those in the
region (`B = 80` for seven, `B = 94` for nine, `touchN_le`). -/
lemma card_touch_rootsN (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) (n B : ℕ)
    (hB : ∀ N ∈ ClosedNine.rootsL k, N.length = n → (touchRootL k N).toFinset.card ≤ B) :
    ∀ R ∈ rootsN F k n, ((Finset.univ \ R).filter (TouchX (regionWord L F hF)
      (((restrictWord L (coarseLoop k) hk).map Prod.fst).toFinset ∪ lnkS (regionWord L F hF) R))).card ≤ B := by
  intro R hR
  obtain ⟨hR1, hR2⟩ := Finset.mem_filter.mp hR
  obtain ⟨N, hN, hNR⟩ := List.mem_map.mp hR2
  have hlen : N.length = n := by
    rw [← List.toFinset_card_of_nodup ((ClosedNine.rootsL_spec k N hN).1), hNR, Finset.card_map]
    exact (Finset.mem_powersetCard.mp hR1).2
  exact (card_touch_list L F hF k hk N R hNR).trans (hB N hN hlen)

/-- The coefficient of `|s|⁹`: a Fano surface with two more plaquettes or more, through the tree, and the sets holding
a closed set of nine. -/
def K9n (Mψ : ℝ) : ℝ := Mψ * (5 * ((60 / 59) ^ 9 / ((1 / 28) * (28 / 29) ^ 20) ^ 2 * (29 / 28) ^ 80) + 18 * (60 / 59) ^ 9 * (29 / 28) ^ 94)

/-- The coefficient of `|s|¹⁰`: the other sets, of ten plaquettes or more. -/
def K10n (Mψ : ℝ) : ℝ := Mψ * (((60 / 59) / ((1 / 28) * (28 / 29) ^ 20)) ^ 10 * (29 / 28) ^ 61)

/-- **The term of order seven of the coarse plaquette, uniformly in the volume, with the tail rooted to depth nine.**
On any finite set `L` of links of `ℤ⁴` holding the coarse loop of `1 + i + j`, with one coupling `s` on every
plaquette of any finite set `F` of plaquettes of `L`, `|v_p| ≤ 1`, `|φ − ∫ φ| ≤ Mψ` and `|s| ≤ 1/60`: the tilted
mean is `∫ φ + (−s/2)⁷ · termA` up to `K8c Mψ · |s|⁸ + K9n Mψ · |s|⁹ + K10n Mψ · |s|¹⁰`. -/
theorem coarse_seven_term_nine (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L)
    (v : {f : Face // f ∈ F} → G.El → ℝ) (hv : ∀ p, Continuous (v p)) (hM : ∀ p y, |v p y| ≤ 1)
    {φ : G.El → ℝ} (hφ : Continuous φ) {Mψ : ℝ} (hψ : ∀ y, |φ y - ∫ y, φ y ∂G.probHaar| ≤ Mψ)
    {s : ℝ} (hs : |s| ≤ 1 / 60) (X : {u : Link // u ∈ L} → G.El) :
    |tilt G 0 s (fun Y => ∑ p, v p (hol G (regionWord L F hF p) Y))
        (fun Y => φ (hol G (restrictWord L (coarseLoop k) hk) Y)) X - ∫ y, φ y ∂G.probHaar
        - (-s / 2) ^ 7 * termA G v (regionWord L F hF) φ (restrictWord L (coarseLoop k) hk) 7|
      ≤ K8c Mψ * |s| ^ 8 + K9n Mψ * |s| ^ 9 + K10n Mψ * |s| ^ 10 := by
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
    (θ := 29 / 28) (μ := (1 / 28) * (28 / 29) ^ 20) (by norm_num) hμ (by norm_num)
    (rootsN F k 7) (rootsN_card F k 7) (rootsN F k 9) (rootsN_card F k 9) (n₁ := 9)
    (rootsN_cert L F hF k hk) (TR := 80)
    (fun R hR => by convert card_touch_rootsN L F hF k hk 7 80 (fun N hN => (touchN_le k N hN).1) R hR) (TD := 94)
    (fun R hR => by convert card_touch_rootsN L F hF k hk 9 94 (fun N hN => (touchN_le k N hN).2) R hR)
    (by linarith) hδμ X
  refine h.trans ?_
  have hc : ((7 : ℕ) : ℝ) + ((61 : ℕ) : ℝ) + ((7 : ℕ) : ℝ) * (((20 : ℕ) : ℝ) + 1) = 215 := by norm_num
  have h5 : ((5 : ℕ) : ℝ) = 5 := by norm_num
  have h80 : ((80 : ℕ) : ℝ) = 80 := by norm_num
  rw [hc, h5, h80, show (9 + 1 : ℕ) = 10 from rfl]
  simp only [one_pow, mul_one]
  have hcard7 : ((rootsN F k 7).card : ℝ) ≤ 5 := by
    exact_mod_cast (card_rootsN_le F k 7).trans (rootsL_count k).1
  have hcard9 : ((rootsN F k 9).card : ℝ) ≤ 18 := by
    exact_mod_cast (card_rootsN_le F k 9).trans (rootsL_count k).2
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
  -- the sets holding a Fano surface and more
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
  have t3' : ((rootsN F k 7).card : ℝ) * (Mψ * (Real.exp |s| - 1) ^ 7
      * ((Real.exp |s| - 1) * 80 + ((Real.exp |s| - 1) / ((1 / 28) * (28 / 29) ^ 20)) ^ 2 * (29 / 28) ^ 80))
      ≤ 5 * (Mψ * (80 * (60 / 59) ^ 8) * |s| ^ 8
        + Mψ * ((60 / 59) ^ 9 / ((1 / 28) * (28 / 29) ^ 20) ^ 2 * (29 / 28) ^ 80) * |s| ^ 9) :=
    mul_le_mul hcard7 t3 (by positivity) (by norm_num)
  -- the sets holding a closed set of nine
  have t5 : ((rootsN F k 9).card : ℝ) * (Mψ * (Real.exp |s| - 1) ^ 9 * (29 / 28) ^ 94)
      ≤ Mψ * (18 * (60 / 59) ^ 9 * (29 / 28) ^ 94) * |s| ^ 9 := by
    have hin : Mψ * (Real.exp |s| - 1) ^ 9 * (29 / 28) ^ 94 ≤ Mψ * (29 / 28) ^ 94 * ((60 / 59) ^ 9 * |s| ^ 9) := by
      have e : Mψ * (Real.exp |s| - 1) ^ 9 * (29 / 28) ^ 94 = Mψ * (29 / 28) ^ 94 * (Real.exp |s| - 1) ^ 9 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hδ9 (by positivity)
    calc ((rootsN F k 9).card : ℝ) * (Mψ * (Real.exp |s| - 1) ^ 9 * (29 / 28) ^ 94)
        ≤ 18 * (Mψ * (29 / 28) ^ 94 * ((60 / 59) ^ 9 * |s| ^ 9)) := mul_le_mul hcard9 hin (by positivity) (by norm_num)
      _ = Mψ * (18 * (60 / 59) ^ 9 * (29 / 28) ^ 94) * |s| ^ 9 := by ring
  -- the others, of ten or more
  have t4 : ((Real.exp |s| - 1) / ((1 / 28) * (28 / 29) ^ 20)) ^ 10 * (29 / 28) ^ 61
      ≤ ((60 / 59) / ((1 / 28) * (28 / 29) ^ 20)) ^ 10 * (29 / 28) ^ 61 * |s| ^ 10 := by
    have hq0 : 0 ≤ (Real.exp |s| - 1) / ((1 / 28) * (28 / 29) ^ 20) := div_nonneg hδ0 hμ.le
    have hq : (Real.exp |s| - 1) / ((1 / 28) * (28 / 29) ^ 20) ≤ |s| * ((60 / 59) / ((1 / 28) * (28 / 29) ^ 20)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hδ hμ.le
    calc ((Real.exp |s| - 1) / ((1 / 28) * (28 / 29) ^ 20)) ^ 10 * (29 / 28) ^ 61
        ≤ (|s| * ((60 / 59) / ((1 / 28) * (28 / 29) ^ 20))) ^ 10 * (29 / 28) ^ 61 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq0 hq 10) (by positivity)
      _ = ((60 / 59) / ((1 / 28) * (28 / 29) ^ 20)) ^ 10 * (29 / 28) ^ 61 * |s| ^ 10 := by rw [mul_pow]; ring
  calc 5 * Mψ * (|s| ^ 7 * ((1 + |s|) ^ 7 - 1) + (|s| / 2) ^ 7 * (|s| * 215 * Real.exp (|s| * 215)))
        + ((rootsN F k 7).card : ℝ) * (Mψ * (Real.exp |s| - 1) ^ 7
          * ((Real.exp |s| - 1) * 80 + ((Real.exp |s| - 1) / ((1 / 28) * (28 / 29) ^ 20)) ^ 2 * (29 / 28) ^ 80))
        + ((rootsN F k 9).card : ℝ) * (Mψ * (Real.exp |s| - 1) ^ 9 * (29 / 28) ^ 94)
        + Mψ * ((Real.exp |s| - 1) / ((1 / 28) * (28 / 29) ^ 20)) ^ 10 * (29 / 28) ^ 61
      ≤ 5 * Mψ * (7 * (61 / 60) ^ 6 * |s| ^ 8 + (1 / 2) ^ 7 * 215 * Real.exp (215 / 60) * |s| ^ 8)
        + 5 * (Mψ * (80 * (60 / 59) ^ 8) * |s| ^ 8
          + Mψ * ((60 / 59) ^ 9 / ((1 / 28) * (28 / 29) ^ 20) ^ 2 * (29 / 28) ^ 80) * |s| ^ 9)
        + Mψ * (18 * (60 / 59) ^ 9 * (29 / 28) ^ 94) * |s| ^ 9
        + Mψ * (((60 / 59) / ((1 / 28) * (28 / 29) ^ 20)) ^ 10 * (29 / 28) ^ 61 * |s| ^ 10) := by
        rw [mul_assoc Mψ (((Real.exp |s| - 1) / ((1 / 28) * (28 / 29) ^ 20)) ^ 10)]
        exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add t1 t2) (by positivity))
          t3') t5) (mul_le_mul_of_nonneg_left t4 hMψ0)
    _ = K8c Mψ * |s| ^ 8 + K9n Mψ * |s| ^ 9 + K10n Mψ * |s| ^ 10 := by unfold K8c K9n K10n; ring

/-- **The coarse loop first moves at order seven, uniformly in the volume, with the tail rooted to depth nine**, for
any group, given the value `c` of every Fano sphere and the mean zero of `ret`: with the Wilson action on the
plaquettes of `F` and `|s| ≤ 1/60`, the tilted mean of `ret` on the coarse loop is
`(s/2)⁷ · #(closed sets of seven) · c` up to `K8c 1 · |s|⁸ + K9n 1 · |s|⁹ + K10n 1 · |s|¹⁰`. -/
theorem coarse_loop_seven_nine_of (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) (c : ℝ)
    (hsph : SevenNonzero.SphereValueIs G L k c) (hret : ∫ g, ret G g ∂G.probHaar = 0) {s : ℝ}
    (hs : |s| ≤ 1 / 60) (X : {u : Link // u ∈ L} → G.El) :
    |SpatialFirstOrder.tilt G 0 s (fun Y => ∑ p, G.price (hol G (regionWord L F hF p) Y))
        (fun Y => ret G (hol G (restrictWord L (coarseLoop k) hk) Y)) X
        - (s / 2) ^ 7 * (((Finset.univ : Finset {f : Face // f ∈ F}).powersetCard 7 |>.filter fun S =>
          ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S).card : ℝ) * c|
      ≤ K8c 1 * |s| ^ 8 + K9n 1 * |s| ^ 9 + K10n 1 * |s| ^ 10 := by
  have hv : ∀ (p : {f : Face // f ∈ F}) (y : G.El), |G.price y - 1| ≤ 1 := fun _ y => by
    have h := ret_mem G y
    simp only [ret] at h
    exact abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩
  have hψ : ∀ y, |ret G y - ∫ y, ret G y ∂G.probHaar| ≤ 1 := fun y => by
    rw [hret, sub_zero]
    exact abs_le.mpr (ret_mem G y)
  have h := coarse_seven_term_nine G L F hF k hk (fun _ y => G.price y - 1)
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

/-- **For `SU(N)`, `N ≥ 3`, with the tail rooted to depth nine.** -/
theorem coarse_loop_seven_nine_su (n : ℕ) (hn : 2 ≤ n) (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) {s : ℝ}
    (hs : |s| ≤ 1 / 60) (X : {u : Link // u ∈ L} → (SpecialUnitary.suGauge n).El) :
    |SpatialFirstOrder.tilt (SpecialUnitary.suGauge n) 0 s
        (fun Y => ∑ p, (SpecialUnitary.suGauge n).price (hol (SpecialUnitary.suGauge n) (regionWord L F hF p) Y))
        (fun Y => ret (SpecialUnitary.suGauge n)
          (hol (SpecialUnitary.suGauge n) (restrictWord L (coarseLoop k) hk) Y)) X
        - (s / 2) ^ 7 * (((Finset.univ : Finset {f : Face // f ∈ F}).powersetCard 7 |>.filter fun S =>
          ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S).card : ℝ)
          * SevenNonzero.surfaceValue (SpecialUnitary.suGauge n)|
      ≤ K8c 1 * |s| ^ 8 + K9n 1 * |s| ^ 9 + K10n 1 * |s| ^ 10 := by
  obtain ⟨z, ω, hz, hω, hω2⟩ := SevenNonzero.exists_central_su_sq n hn
  exact coarse_loop_seven_nine_of _ L F hF k hk _
    (SevenNonzero.sphereValueIs_center _ L (SpecialUnitary.scalarCommutant_suGauge n) hz hω hω2 k)
    (SevenNonzero.integral_ret_eq_zero _ hz (SevenNonzero.ne_one_of_sq_ne_one hω2)) hs X

/-- **For `SU(2)`, with the tail rooted to depth nine**: the value of a sphere is `(1/2)¹⁴`. -/
theorem coarse_loop_seven_nine_su2 (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) {s : ℝ} (hs : |s| ≤ 1 / 60)
    (X : {u : Link // u ∈ L} → (SpecialUnitary.suGauge 1).El) :
    |SpatialFirstOrder.tilt (SpecialUnitary.suGauge 1) 0 s
        (fun Y => ∑ p, (SpecialUnitary.suGauge 1).price (hol (SpecialUnitary.suGauge 1) (regionWord L F hF p) Y))
        (fun Y => ret (SpecialUnitary.suGauge 1)
          (hol (SpecialUnitary.suGauge 1) (restrictWord L (coarseLoop k) hk) Y)) X
        - (s / 2) ^ 7 * (((Finset.univ : Finset {f : Face // f ∈ F}).powersetCard 7 |>.filter fun S =>
          ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S).card : ℝ) * (1 / 2) ^ 14|
      ≤ K8c 1 * |s| ^ 8 + K9n 1 * |s| ^ 9 + K10n 1 * |s| ^ 10 :=
  coarse_loop_seven_nine_of _ L F hF k hk _ (SevenNonzero.sphereValueIs_su2 L k) SevenNonzero.integral_ret_su2
    hs X

/-- **For `U(N)`, `N ≥ 1`, with the tail rooted to depth nine.** -/
theorem coarse_loop_seven_nine_u (n : ℕ) (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) {s : ℝ}
    (hs : |s| ≤ 1 / 60) (X : {u : Link // u ∈ L} → (UnitaryCommutant.unitaryGauge n).El) :
    |SpatialFirstOrder.tilt (UnitaryCommutant.unitaryGauge n) 0 s
        (fun Y => ∑ p, (UnitaryCommutant.unitaryGauge n).price
          (hol (UnitaryCommutant.unitaryGauge n) (regionWord L F hF p) Y))
        (fun Y => ret (UnitaryCommutant.unitaryGauge n)
          (hol (UnitaryCommutant.unitaryGauge n) (restrictWord L (coarseLoop k) hk) Y)) X
        - (s / 2) ^ 7 * (((Finset.univ : Finset {f : Face // f ∈ F}).powersetCard 7 |>.filter fun S =>
          ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S).card : ℝ)
          * SevenNonzero.surfaceValue (UnitaryCommutant.unitaryGauge n)|
      ≤ K8c 1 * |s| ^ 8 + K9n 1 * |s| ^ 9 + K10n 1 * |s| ^ 10 := by
  obtain ⟨z, ω, hz, hω, hω2⟩ := SevenNonzero.exists_central_unitary_sq n
  exact coarse_loop_seven_nine_of _ L F hF k hk _
    (SevenNonzero.sphereValueIs_center _ L (UnitaryCommutant.scalarCommutant_unitaryGauge n) hz hω hω2 k)
    (SevenNonzero.integral_ret_eq_zero _ hz (SevenNonzero.ne_one_of_sq_ne_one hω2)) hs X

end region

end YangMills.SevenNine
