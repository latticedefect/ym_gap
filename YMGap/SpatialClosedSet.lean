import Mathlib
import YMGap.SpatialCluster

/-!
# The smallest closed set of fine plaquettes on the coarse loop: seven (2026-11-17)

Tom, 2026-11-17: "find the smallest closed set on the coarse loop".

`YMGap/SpatialCluster.lean` ends with peeling: in the Haar law (the kinetic law at zero temporal coupling) a
plaquette with a link that nothing else reads drops out of the mean of a word, at every coupling. What peeling
leaves is a set of plaquettes in which no link is read once. This file names those sets, proves what they do, and
finds the smallest one on the fine loop of a coarse plaquette of the half-step by `1 + i + j`: seven plaquettes,
in each of the six planes.

## Closed sets

* **`ClosedOn π γ C`**: the set `C` of plaquettes is closed on the word `γ` when every link of `γ` lies on a
  plaquette of `C`, and every link of a plaquette of `C` lies on `γ` or on another plaquette of `C`.
* **`integral_prod_mul_sub`**: for a set `S` of plaquettes with no closed subset, the Haar integral of any product
  `∏_{p ∈ S} g_p(hol π_p)` against the centred word `φ(hol γ) − ∫ φ` is zero. (Take out a plaquette with a free
  link, `SpatialCluster.integral_word_mul`; when no plaquette has one, the set is not closed, so the word has a
  link that nothing reads.)
* **`tilt_haar_of_no_closed`**: with a coupling `t_p` on every plaquette, if the plaquettes with `t_p ≠ 0` contain
  no closed set on the word, the tilted Haar mean of the word is its Haar mean, at every value of the couplings.
  **`tilt_haar_of_card_lt`**: so if every closed set has at least `k` plaquettes, fewer than `k` couplings do not
  move the word.
* **`abs_tilt_haar_sub_le`**: with one coupling `s` on all `n` plaquettes, `|v_p| ≤ M`, `|φ| ≤ Mφ`, `|s| ≤ 1`:
  `|⟨φ(hol γ)⟩_s − ∫ φ| ≤ 2 Mφ (1 + (M/2) e^{M/2})ⁿ e^{nM/2} |s|^k`. The word moves at order `k` or later. The
  weight is `∏_p (1 + f_p)` with `f_p = e^{−s v_p/2} − 1 = O(s)`; expanded over the sets of plaquettes, the term
  of a set against the centred word is zero unless the set contains a closed set.

## Seven

On `ℤ⁴`: `Link`, `Face` (a plaquette: its lowest corner and one of the six planes, so that every plaquette has
one name), `faceWord`, `faceLinks`. `coarseLoop k` is the fine loop of the coarse plaquette of `1 + i + j` at the
origin in the plane `k`, as a word that uses every link once (`coarseLoop_nodup`): twelve links in four planes;
ten in the planes `(1, 2)` and `(2, 3)`, where the staircase loop uses one link forwards and backwards and that
link is left out (`coarseLoop_length`). **`hol_coarseLoop`**: a function invariant under conjugation has the same
value on the staircase loop and on `coarseLoop`.

* **`seven_le_card`**: every set of fine plaquettes closed on `coarseLoop k` has at least seven plaquettes, for
  each of the six planes.
* **`exists_closed_seven`**: in each plane there is a closed set of seven (`seven`, found by
  `scratch_closed_set/search.py`).

How the lower bound is proved. `noClosed A cap n P` is a search: given plaquettes `P` already chosen, take a
deficient link (a link of a plaquette of `P` that is not on the loop and on no other plaquette of `P`, or a link
of the loop on no plaquette of `P`); a closed set that contains `P` must contain one of the six plaquettes around
that link (`exists_new_face`, `mem_around`); try each. The budget (`uncov_length_le`): a plaquette has at most
`cap` links of the loop (`capOK`), so the uncovered links of the loop cannot be more than `cap` times the
plaquettes still allowed. **`noClosed_sound`**: if the search returns `true`, every closed set that contains `P`
has more than `P.length + n` plaquettes. The kernel runs the search to depth six from the empty list, one lemma
for each plane (`searched_0` … `searched_5`, `decide +kernel`): 1,322 nodes in all.

## On a finite region

`restrictWord L γ`: a word of `ℤ⁴` with its links in a finite set `L`, as a word on the links of `L`
(`hol_restrictWord`: same holonomy). `regionWord`: the plaquettes of a finite set `F` on `L`.
`closedOn_region`: a closed set in the region is a closed set of `ℤ⁴`; **`seven_le_card_region`**.

* **`tilt_coarseLoop_of_card_lt`**: on every finite set of links that contains the coarse loop, with a coupling on
  every plaquette of a finite set, fewer than seven nonzero couplings leave the mean of every continuous function
  of the loop's holonomy at its Haar mean, at every value of the couplings.
* **`abs_tilt_coarseLoop_sub_le`**: with one coupling `s` on all of them, the mean is within
  `2 Mφ (1 + (M/2) e^{M/2})^{|F|} e^{|F| M/2} |s|⁷` of the Haar mean for `|s| ≤ 1`. A coarse plaquette of the
  half-step by `1 + i + j` moves at the seventh order of the fine coupling, or later.

## What is not here

* **That the seventh order is not zero.** The bound is one-sided: the first six orders vanish. That the
  coefficient of `s⁷` is not zero depends on the group and on the price; it is not proved.
* **A bound uniform in the volume.** The constant grows with the number of plaquettes `|F|`. Combining with
  `SpatialCluster.tilt_cluster_couplings` (only the cluster of the word matters) is not done.
* **The coupling of the half-stepped law.** No coarse law is defined. "The coarse coupling begins at the seventh
  power of the fine one" is here a statement about the mean of one coarse plaquette, in the Haar kinetic law, at
  small `s`. The submission's reference level is at large coupling; nothing here reaches it.
* **Nonzero temporal coupling.** There one common link already correlates a plaquette with a word
  (`SpatialFirstOrder.kinCov_potential`), and the closed sets of this file are not the right notion.
* **Other coarse sites, and the half-step map on a finite lattice.** The loop is at the origin (other sites by
  translation, `WordHalfStep.fineWord_plaquette`, not written). On a region the statements are for the loop as a
  word; the blocked field on a finite lattice is not set up.
* **How many smallest closed sets there are** (2, 2, 3, 5, 2, 5 in the six planes by the script) is not in Lean.
* The gap, and anything on `WordLossContraction`.
-/

noncomputable section

namespace YangMills.SpatialClosedSet

open MeasureTheory YM Function
open YangMills.LatticeLetter YangMills.KineticDoeblin YangMills.SliceTensor YangMills.WordHolonomy
open YangMills.WordHalfStep YangMills.SpatialFirstOrder YangMills.SpatialCluster
open scoped BigOperators

/-! ### Closed sets of plaquettes on a word -/

/-- **A set `C` of plaquettes is closed on the word `γ`**: every link of `γ` lies on a plaquette of `C`, and
every link of a plaquette of `C` lies on `γ` or on another plaquette of `C`. No link is read once. -/
def ClosedOn {ι I : Type*} (π : I → List (ι × Bool)) (γ : List (ι × Bool)) (C : Finset I) : Prop :=
  (∀ u ∈ γ.map Prod.fst, ∃ p ∈ C, u ∈ (π p).map Prod.fst) ∧
    ∀ p ∈ C, ∀ u ∈ (π p).map Prod.fst,
      u ∈ γ.map Prod.fst ∨ ∃ q ∈ C, q ≠ p ∧ u ∈ (π q).map Prod.fst

variable (G : Gauge) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### A set of plaquettes with no closed subset does not move a word -/

/-- **The Haar integral of a product over a set of plaquettes with no closed subset, against a centred word,
is zero.** For any continuous functions `g p` of the plaquette holonomies. Either a plaquette of the set has a
free link, and integrating that link takes its factor out (`integral_word_mul`), leaving a smaller set; or no
plaquette has one, and then, the set not being closed, the word has a link that no plaquette reads, and
integrating it makes the word Haar distributed. -/
theorem integral_prod_mul_sub {I : Type*} [DecidableEq I] (π : I → List (ι × Bool))
    (hπ : ∀ p, ((π p).map Prod.fst).Nodup) (g : I → G.El → ℝ) (hg : ∀ p, Continuous (g p))
    {φ : G.El → ℝ} (hφ : Continuous φ) (γ : List (ι × Bool)) (hγ : (γ.map Prod.fst).Nodup)
    (S : Finset I) (hS : ∀ C, C ⊆ S → ¬ ClosedOn π γ C) :
    ∫ X, (∏ p ∈ S, g p (hol G (π p) X)) * (φ (hol G γ X) - ∫ y, φ y ∂G.probHaar) ∂(law G ι) = 0 := by
  revert hS
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS
    have hgc : ∀ T : Finset I, Continuous fun X : ι → G.El => ∏ p ∈ T, g p (hol G (π p) X) := fun T =>
      continuous_finsetProd _ fun p _ => (hg p).comp (continuous_hol G (π p))
    have hwc : Continuous fun X : ι → G.El => φ (hol G γ X) := hφ.comp (continuous_hol G γ)
    by_cases hfree : ∃ p ∈ S, ∃ u ∈ (π p).map Prod.fst,
        u ∉ γ.map Prod.fst ∧ ∀ q ∈ S, q ≠ p → u ∉ (π q).map Prod.fst
    · -- a plaquette with a free link: take its factor out
      obtain ⟨p, hp, u, hu, huγ, huS⟩ := hfree
      have hΨc : Continuous fun X : ι → G.El =>
          (∏ q ∈ S.erase p, g q (hol G (π q) X)) * (φ (hol G γ X) - ∫ y, φ y ∂G.probHaar) :=
        (hgc (S.erase p)).mul (hwc.sub continuous_const)
      have hΨu : Ignores G (fun X : ι → G.El =>
          (∏ q ∈ S.erase p, g q (hol G (π q) X)) * (φ (hol G γ X) - ∫ y, φ y ∂G.probHaar)) u := by
        intro X x
        show (∏ q ∈ S.erase p, g q (hol G (π q) (update X u x)))
            * (φ (hol G γ (update X u x)) - ∫ y, φ y ∂G.probHaar)
          = (∏ q ∈ S.erase p, g q (hol G (π q) X)) * (φ (hol G γ X) - ∫ y, φ y ∂G.probHaar)
        rw [hol_update_of_ne G γ (fun r hr hru => huγ (List.mem_map.mpr ⟨r, hr, hru⟩))]
        congr 1
        refine Finset.prod_congr rfl fun q hq => ?_
        rw [hol_update_of_ne G (π q) (fun r hr hru =>
          huS q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq) (List.mem_map.mpr ⟨r, hr, hru⟩))]
      have e : (fun X : ι → G.El =>
            (∏ q ∈ S, g q (hol G (π q) X)) * (φ (hol G γ X) - ∫ y, φ y ∂G.probHaar))
          = fun X => g p (hol G (π p) X)
              * ((∏ q ∈ S.erase p, g q (hol G (π q) X)) * (φ (hol G γ X) - ∫ y, φ y ∂G.probHaar)) :=
        funext fun X => by rw [← Finset.mul_prod_erase S _ hp, mul_assoc]
      rw [e, integral_word_mul G (hg p) (π p) (hπ p) hΨc hu hΨu,
        ih (S.erase p) (Finset.erase_ssubset hp) fun C hC => hS C (hC.trans (Finset.erase_subset p S)),
        mul_zero]
    · -- no plaquette has a free link: the word has a link that no plaquette reads
      have h2 : ∀ p ∈ S, ∀ u ∈ (π p).map Prod.fst,
          u ∈ γ.map Prod.fst ∨ ∃ q ∈ S, q ≠ p ∧ u ∈ (π q).map Prod.fst := by
        intro p hp u hu
        by_contra hcon
        exact hfree ⟨p, hp, u, hu, fun h => hcon (Or.inl h),
          fun q hq hqp hmem => hcon (Or.inr ⟨q, hq, hqp, hmem⟩)⟩
      have h1 : ¬ ∀ u ∈ γ.map Prod.fst, ∃ p ∈ S, u ∈ (π p).map Prod.fst := fun h =>
        hS S (Finset.Subset.refl S) ⟨h, h2⟩
      obtain ⟨u, hu⟩ := not_forall.mp h1
      obtain ⟨huγ, hnone⟩ := Classical.not_imp.mp hu
      have hΨu : Ignores G (fun X : ι → G.El => ∏ q ∈ S, g q (hol G (π q) X)) u := by
        intro X x
        refine Finset.prod_congr rfl fun q hq => ?_
        show g q (hol G (π q) (update X u x)) = g q (hol G (π q) X)
        rw [hol_update_of_ne G (π q) (fun r hr hru => hnone ⟨q, hq, List.mem_map.mpr ⟨r, hr, hru⟩⟩)]
      have e : (fun X : ι → G.El =>
            (∏ q ∈ S, g q (hol G (π q) X)) * (φ (hol G γ X) - ∫ y, φ y ∂G.probHaar))
          = fun X => φ (hol G γ X) * (∏ q ∈ S, g q (hol G (π q) X))
              - (∫ y, φ y ∂G.probHaar) * ∏ q ∈ S, g q (hol G (π q) X) :=
        funext fun X => by ring
      have i1 : Integrable (fun X : ι → G.El => φ (hol G γ X) * ∏ q ∈ S, g q (hol G (π q) X)) (law G ι) :=
        integrable_compact _ (hwc.mul (hgc S))
      have i2 : Integrable (fun X : ι → G.El =>
          (∫ y, φ y ∂G.probHaar) * ∏ q ∈ S, g q (hol G (π q) X)) (law G ι) :=
        integrable_compact _ (continuous_const.mul (hgc S))
      rw [e, integral_sub i1 i2, integral_const_mul, integral_word_mul G hφ γ hγ (hgc S) huγ hΨu, sub_self]

/-- **With a coupling on every plaquette: if the plaquettes with a nonzero coupling contain no closed set on
the word, the tilted Haar mean of the word is its Haar mean, at every value of the couplings.** -/
theorem tilt_haar_of_no_closed {I : Type*} [Fintype I] (s : ℝ) (t : I → ℝ) (v : I → G.El → ℝ)
    (hv : ∀ p, Continuous (v p)) (π : I → List (ι × Bool)) (hπ : ∀ p, ((π p).map Prod.fst).Nodup)
    {φ : G.El → ℝ} (hφ : Continuous φ) (γ : List (ι × Bool)) (hγ : (γ.map Prod.fst).Nodup)
    (hno : ∀ C : Finset I, (∀ p ∈ C, t p ≠ 0) → ¬ ClosedOn π γ C) (X : ι → G.El) :
    tilt G 0 s (fun Y => ∑ p, t p * v p (hol G (π p) Y)) (fun Y => φ (hol G γ Y)) X
      = ∫ y, φ y ∂G.probHaar := by
  classical
  obtain ⟨g, hgdef⟩ : ∃ g : I → G.El → ℝ, g = fun p y => Real.exp (-s * (t p * v p y) / 2) := ⟨_, rfl⟩
  have hg : ∀ p, Continuous (g p) := fun p => by
    rw [hgdef]
    exact Real.continuous_exp.comp ((continuous_const.mul (continuous_const.mul (hv p))).div_const 2)
  have hE : ∀ Y : ι → G.El, Real.exp (-s * (∑ p, t p * v p (hol G (π p) Y)) / 2)
      = ∏ p ∈ Finset.univ.filter (fun p => t p ≠ 0), g p (hol G (π p) Y) := by
    intro Y
    rw [Finset.prod_filter_of_ne, hgdef, ← Real.exp_sum]
    · congr 1
      rw [Finset.mul_sum, Finset.sum_div]
    · intro p _ hp
      by_contra ht
      refine hp ?_
      rw [hgdef]
      simp [ht]
  have hEc : Continuous fun Y : ι → G.El => Real.exp (-s * (∑ p, t p * v p (hol G (π p) Y)) / 2) :=
    Real.continuous_exp.comp ((continuous_const.mul (continuous_finsetSum _ fun p _ =>
      continuous_const.mul ((hv p).comp (continuous_hol G (π p))))).div_const 2)
  have hwc : Continuous fun X : ι → G.El => φ (hol G γ X) := hφ.comp (continuous_hol G γ)
  have key := integral_prod_mul_sub G π hπ g hg hφ γ hγ (Finset.univ.filter fun p => t p ≠ 0)
    fun C hC => hno C fun p hp => (Finset.mem_filter.mp (hC hp)).2
  simp_rw [← hE] at key
  have e : (fun X : ι → G.El => Real.exp (-s * (∑ p, t p * v p (hol G (π p) X)) / 2)
        * (φ (hol G γ X) - ∫ y, φ y ∂G.probHaar))
      = fun X => Real.exp (-s * (∑ p, t p * v p (hol G (π p) X)) / 2) * φ (hol G γ X)
          - (∫ y, φ y ∂G.probHaar) * Real.exp (-s * (∑ p, t p * v p (hol G (π p) X)) / 2) :=
    funext fun X => by ring
  have i1 : Integrable (fun X : ι → G.El =>
      Real.exp (-s * (∑ p, t p * v p (hol G (π p) X)) / 2) * φ (hol G γ X)) (law G ι) :=
    integrable_compact _ (hEc.mul hwc)
  have i2 : Integrable (fun X : ι → G.El =>
      (∫ y, φ y ∂G.probHaar) * Real.exp (-s * (∑ p, t p * v p (hol G (π p) X)) / 2)) (law G ι) :=
    integrable_compact _ (continuous_const.mul hEc)
  rw [e, integral_sub i1 i2, integral_const_mul] at key
  have hD : 0 < kinStep G 0 (fun Y => Real.exp (-s * (∑ p, t p * v p (hol G (π p) Y)) / 2)) X :=
    kinStep_pos G le_rfl hEc (fun Y => Real.exp_pos _) X
  unfold tilt
  rw [div_eq_iff hD.ne', kinStep_zero, kinStep_zero]
  linarith

/-- **If every closed set on the word has at least `k` plaquettes, fewer than `k` couplings do not move the
word**: with the nonzero couplings inside a set of fewer than `k` plaquettes, the tilted Haar mean of the word is
its Haar mean. -/
theorem tilt_haar_of_card_lt {I : Type*} [Fintype I] (s : ℝ) (t : I → ℝ) (v : I → G.El → ℝ)
    (hv : ∀ p, Continuous (v p)) (π : I → List (ι × Bool)) (hπ : ∀ p, ((π p).map Prod.fst).Nodup)
    {φ : G.El → ℝ} (hφ : Continuous φ) (γ : List (ι × Bool)) (hγ : (γ.map Prod.fst).Nodup) (k : ℕ)
    (hk : ∀ C : Finset I, ClosedOn π γ C → k ≤ C.card) (T : Finset I) (hT : ∀ p, t p ≠ 0 → p ∈ T)
    (hTk : T.card < k) (X : ι → G.El) :
    tilt G 0 s (fun Y => ∑ p, t p * v p (hol G (π p) Y)) (fun Y => φ (hol G γ Y)) X
      = ∫ y, φ y ∂G.probHaar :=
  tilt_haar_of_no_closed G s t v hv π hπ hφ γ hγ (fun C hC hcl =>
    absurd (hk C hcl) (not_le.mpr (lt_of_le_of_lt (Finset.card_le_card fun p hp => hT p (hC p hp)) hTk))) X

/-! ### The order at which a word first moves -/

omit G in
/-- `|e^x − 1| ≤ |x| e^{|x|}`. -/
lemma abs_exp_sub_one_le (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp h))]
    have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have h2 : Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
    nlinarith
  · rw [abs_of_nonpos h, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr h))]
    have h1 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
    have h2 : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h2 (neg_nonneg.mpr h)]

/-- **If every closed set on the word has at least `k` plaquettes, the word moves at order `k` or later.** With
one coupling `s` on every plaquette, `|v_p| ≤ M`, `|φ| ≤ Mφ`, `n` plaquettes and `|s| ≤ 1`:

  `|⟨φ(hol γ)⟩_s − ∫ φ| ≤ 2 Mφ (1 + (M/2) e^{M/2})ⁿ e^{nM/2} |s|^k`.

The weight `e^{−sV/2}` is the product over the plaquettes of `1 + f_p` with `f_p = e^{−s v_p/2} − 1 = O(s)`.
Expanded over the sets `S` of plaquettes, the term of `S` against the centred word is zero unless `S` contains a
closed set (`integral_prod_mul_sub`), so unless `S` has `k` plaquettes or more; and it is at most
`(|s| (M/2) e^{M/2})^{|S|} · 2 Mφ`. The constant grows with the number of plaquettes: the bound is for a fixed
finite family, not uniform in the volume. -/
theorem abs_tilt_haar_sub_le {I : Type*} [Fintype I] (v : I → G.El → ℝ) (hv : ∀ p, Continuous (v p))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ p y, |v p y| ≤ M) (π : I → List (ι × Bool))
    (hπ : ∀ p, ((π p).map Prod.fst).Nodup) {φ : G.El → ℝ} (hφ : Continuous φ) {Mφ : ℝ}
    (hMφ : ∀ y, |φ y| ≤ Mφ) (γ : List (ι × Bool)) (hγ : (γ.map Prod.fst).Nodup) (k : ℕ)
    (hk : ∀ C : Finset I, ClosedOn π γ C → k ≤ C.card) {s : ℝ} (hs : |s| ≤ 1) (X : ι → G.El) :
    |tilt G 0 s (fun Y => ∑ p, v p (hol G (π p) Y)) (fun Y => φ (hol G γ Y)) X - ∫ y, φ y ∂G.probHaar|
      ≤ 2 * Mφ * (1 + M / 2 * Real.exp (M / 2)) ^ Fintype.card I
          * Real.exp (Fintype.card I * M / 2) * |s| ^ k := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ∫ y, φ y ∂G.probHaar := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = M / 2 * Real.exp (M / 2) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Fintype.card I := ⟨_, rfl⟩
  rw [← hc, ← ha, ← hn]
  have ha0 : 0 ≤ a := by
    rw [ha]
    exact mul_nonneg (by linarith) (Real.exp_pos _).le
  have hMφ0 : 0 ≤ Mφ := le_trans (abs_nonneg _) (hMφ 1)
  have hcb : |c| ≤ Mφ := by
    rw [hc]
    calc |∫ y, φ y ∂G.probHaar| ≤ ∫ y, |φ y| ∂G.probHaar := abs_integral_le_integral_abs
      _ ≤ ∫ _y, Mφ ∂G.probHaar :=
          integral_mono (integrable_of_continuous G hφ.abs) (integrable_const _) hMφ
      _ = Mφ := by rw [integral_const]; simp
  -- the factors `f_p = e^{−s v_p/2} − 1`
  obtain ⟨f, hfdef⟩ : ∃ f : I → G.El → ℝ, f = fun p y => Real.exp (-s * v p y / 2) - 1 := ⟨_, rfl⟩
  have hf : ∀ p, Continuous (f p) := fun p => by
    rw [hfdef]
    exact (Real.continuous_exp.comp ((continuous_const.mul (hv p)).div_const 2)).sub continuous_const
  have hfb : ∀ p y, |f p y| ≤ |s| * a := by
    intro p y
    rw [hfdef]
    refine (abs_exp_sub_one_le _).trans ?_
    have hx : |-s * v p y / 2| ≤ |s| * (M / 2) := by
      rw [abs_div, abs_mul, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      have := mul_le_mul_of_nonneg_left (hM p y) (abs_nonneg s)
      linarith
    have hx' : |-s * v p y / 2| ≤ M / 2 := hx.trans (by nlinarith [abs_nonneg s])
    calc |-s * v p y / 2| * Real.exp |-s * v p y / 2|
        ≤ (|s| * (M / 2)) * Real.exp (M / 2) :=
          mul_le_mul hx (Real.exp_le_exp.mpr hx') (Real.exp_pos _).le
            (mul_nonneg (abs_nonneg s) (by linarith))
      _ = |s| * a := by rw [ha]; ring
  -- the weight, expanded over the sets of plaquettes
  obtain ⟨E, hEdef⟩ : ∃ E : (ι → G.El) → ℝ,
      E = fun Y => Real.exp (-s * (∑ p, v p (hol G (π p) Y)) / 2) := ⟨_, rfl⟩
  have hEc : Continuous E := by
    rw [hEdef]
    exact Real.continuous_exp.comp ((continuous_const.mul (continuous_finsetSum _ fun p _ =>
      (hv p).comp (continuous_hol G (π p)))).div_const 2)
  have hE : ∀ Y : ι → G.El,
      E Y = ∑ S ∈ (Finset.univ : Finset I).powerset, ∏ p ∈ S, f p (hol G (π p) Y) := by
    intro Y
    rw [← Finset.prod_one_add, hfdef, hEdef]
    simp only [add_sub_cancel]
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, Finset.sum_div]
  have hwc : Continuous fun X : ι → G.El => φ (hol G γ X) := hφ.comp (continuous_hol G γ)
  have hFc : ∀ S : Finset I, Continuous fun Y : ι → G.El =>
      (∏ p ∈ S, f p (hol G (π p) Y)) * (φ (hol G γ Y) - c) := fun S =>
    (continuous_finsetProd _ fun p _ => (hf p).comp (continuous_hol G (π p))).mul
      (hwc.sub continuous_const)
  -- every term is at most `2 Mφ |s|^k a^{|S|}`
  have hterm : ∀ S : Finset I,
      |∫ Y, (∏ p ∈ S, f p (hol G (π p) Y)) * (φ (hol G γ Y) - c) ∂(law G ι)|
        ≤ 2 * Mφ * |s| ^ k * a ^ S.card := by
    intro S
    have hR : 0 ≤ 2 * Mφ * |s| ^ k * a ^ S.card :=
      mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (abs_nonneg s) k)) (pow_nonneg ha0 _)
    by_cases hSk : S.card < k
    · have h0 := integral_prod_mul_sub G π hπ f hf hφ γ hγ S fun C hC hcl =>
        absurd (hk C hcl) (not_le.mpr (lt_of_le_of_lt (Finset.card_le_card hC) hSk))
      rw [← hc] at h0
      rw [h0, abs_zero]
      exact hR
    · have hb : ∀ Y : ι → G.El, |(∏ p ∈ S, f p (hol G (π p) Y)) * (φ (hol G γ Y) - c)|
          ≤ 2 * Mφ * |s| ^ k * a ^ S.card := by
        intro Y
        rw [abs_mul, Finset.abs_prod]
        have h1 : ∏ p ∈ S, |f p (hol G (π p) Y)| ≤ |s| ^ k * a ^ S.card := by
          calc ∏ p ∈ S, |f p (hol G (π p) Y)| ≤ ∏ _p ∈ S, |s| * a :=
                Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p _ => hfb p _
            _ = |s| ^ S.card * a ^ S.card := by rw [Finset.prod_const, mul_pow]
            _ ≤ |s| ^ k * a ^ S.card :=
                mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (abs_nonneg s) hs (not_lt.mp hSk))
                  (pow_nonneg ha0 _)
        have h2 : |φ (hol G γ Y) - c| ≤ 2 * Mφ := by
          have := abs_sub (φ (hol G γ Y)) c
          linarith [hMφ (hol G γ Y)]
        calc (∏ p ∈ S, |f p (hol G (π p) Y)|) * |φ (hol G γ Y) - c|
            ≤ (|s| ^ k * a ^ S.card) * (2 * Mφ) :=
              mul_le_mul h1 h2 (abs_nonneg _)
                (mul_nonneg (pow_nonneg (abs_nonneg s) k) (pow_nonneg ha0 _))
          _ = 2 * Mφ * |s| ^ k * a ^ S.card := by ring
      have h := abs_kinStep_le G (le_refl (0 : ℝ)) (hFc S) hb X
      rw [kinStep_zero] at h
      exact h
  -- the numerator
  have hnum : |∫ Y, E Y * (φ (hol G γ Y) - c) ∂(law G ι)| ≤ 2 * Mφ * |s| ^ k * (1 + a) ^ n := by
    have e : (fun Y : ι → G.El => E Y * (φ (hol G γ Y) - c))
        = fun Y => ∑ S ∈ (Finset.univ : Finset I).powerset,
            (∏ p ∈ S, f p (hol G (π p) Y)) * (φ (hol G γ Y) - c) :=
      funext fun Y => by rw [hE Y, Finset.sum_mul]
    rw [e, integral_finsetSum _ fun S _ => integrable_compact _ (hFc S)]
    have hsum : ∑ S ∈ (Finset.univ : Finset I).powerset, a ^ S.card = (1 + a) ^ n := by
      have h := Finset.prod_one_add (f := fun _ : I => a) (Finset.univ : Finset I)
      simp only [Finset.prod_const, Finset.card_univ] at h
      rw [hn, h]
    calc |∑ S ∈ (Finset.univ : Finset I).powerset,
            ∫ Y, (∏ p ∈ S, f p (hol G (π p) Y)) * (φ (hol G γ Y) - c) ∂(law G ι)|
        ≤ ∑ S ∈ (Finset.univ : Finset I).powerset,
            |∫ Y, (∏ p ∈ S, f p (hol G (π p) Y)) * (φ (hol G γ Y) - c) ∂(law G ι)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S ∈ (Finset.univ : Finset I).powerset, 2 * Mφ * |s| ^ k * a ^ S.card :=
          Finset.sum_le_sum fun S _ => hterm S
      _ = 2 * Mφ * |s| ^ k * (1 + a) ^ n := by rw [← Finset.mul_sum, hsum]
  -- the denominator
  have hEge : ∀ Y : ι → G.El, Real.exp (-(n * M / 2)) ≤ E Y := by
    intro Y
    rw [hEdef]
    refine Real.exp_le_exp.mpr ?_
    have h1 : |∑ p, v p (hol G (π p) Y)| ≤ n * M := by
      calc |∑ p, v p (hol G (π p) Y)| ≤ ∑ p, |v p (hol G (π p) Y)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ (Finset.univ : Finset I).card • M := Finset.sum_le_card_nsmul _ _ _ fun p _ => hM p _
        _ = n * M := by rw [nsmul_eq_mul, Finset.card_univ, hn]
    have h2 : |s * ∑ p, v p (hol G (π p) Y)| ≤ n * M := by
      rw [abs_mul]
      calc |s| * |∑ p, v p (hol G (π p) Y)| ≤ 1 * (n * M) :=
            mul_le_mul hs h1 (abs_nonneg _) zero_le_one
        _ = n * M := one_mul _
    have h3 := (abs_le.mp h2).2
    linarith
  have hD0 : Real.exp (-(n * M / 2)) ≤ ∫ Y, E Y ∂(law G ι) := by
    calc Real.exp (-(n * M / 2)) = ∫ _Y : ι → G.El, Real.exp (-(n * M / 2)) ∂(law G ι) :=
          (integral_const_law G _).symm
      _ ≤ ∫ Y, E Y ∂(law G ι) := integral_mono (integrable_const _) (integrable_compact _ hEc) hEge
  have hDpos : 0 < ∫ Y, E Y ∂(law G ι) := lt_of_lt_of_le (Real.exp_pos _) hD0
  -- together
  have i1 : Integrable (fun Y : ι → G.El => E Y * φ (hol G γ Y)) (law G ι) :=
    integrable_compact _ (hEc.mul hwc)
  have i2 : Integrable (fun Y : ι → G.El => c * E Y) (law G ι) :=
    integrable_compact _ (continuous_const.mul hEc)
  have e2 : (fun Y : ι → G.El => E Y * (φ (hol G γ Y) - c))
      = fun Y => E Y * φ (hol G γ Y) - c * E Y := funext fun Y => by ring
  rw [e2, integral_sub i1 i2, integral_const_mul] at hnum
  have et : tilt G 0 s (fun Y => ∑ p, v p (hol G (π p) Y)) (fun Y => φ (hol G γ Y)) X
      = (∫ Y, E Y * φ (hol G γ Y) ∂(law G ι)) / ∫ Y, E Y ∂(law G ι) := by
    unfold tilt
    rw [kinStep_zero, kinStep_zero, hEdef]
  have e3 : (∫ Y, E Y * φ (hol G γ Y) ∂(law G ι)) / (∫ Y, E Y ∂(law G ι)) - c
      = ((∫ Y, E Y * φ (hol G γ Y) ∂(law G ι)) - c * ∫ Y, E Y ∂(law G ι)) / ∫ Y, E Y ∂(law G ι) := by
    field_simp
  rw [et, e3, abs_div, abs_of_pos hDpos, div_le_iff₀ hDpos]
  calc |(∫ Y, E Y * φ (hol G γ Y) ∂(law G ι)) - c * ∫ Y, E Y ∂(law G ι)|
      ≤ 2 * Mφ * |s| ^ k * (1 + a) ^ n := hnum
    _ = (2 * Mφ * (1 + a) ^ n * Real.exp (n * M / 2) * |s| ^ k) * Real.exp (-(n * M / 2)) := by
        have h1 : Real.exp (n * M / 2) * Real.exp (-(n * M / 2)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        calc 2 * Mφ * |s| ^ k * (1 + a) ^ n
            = 2 * Mφ * (1 + a) ^ n * |s| ^ k * (Real.exp (n * M / 2) * Real.exp (-(n * M / 2))) := by
              rw [h1]; ring
          _ = _ := by ring
    _ ≤ (2 * Mφ * (1 + a) ^ n * Real.exp (n * M / 2) * |s| ^ k) * ∫ Y, E Y ∂(law G ι) :=
        mul_le_mul_of_nonneg_left hD0 (mul_nonneg (mul_nonneg (mul_nonneg (by linarith)
          (pow_nonneg (by linarith) n)) (Real.exp_pos _).le) (pow_nonneg (abs_nonneg s) k))

/-! ### On `ℤ⁴`: the plaquettes, and a search that excludes small closed sets -/

section lattice

open YangMills.HalfBlock

/-- A link of `ℤ⁴`: its lower end and its direction. -/
abbrev Link := Q4 × Fin 4

/-- A plaquette of `ℤ⁴`: its lowest corner and its plane. Every plaquette has one name. -/
abbrev Face := Q4 × Fin 6

/-- The six planes. -/
def plane : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (1, 2) | 4 => (1, 3) | 5 => (2, 3)

/-- The word of a plaquette. -/
def faceWord (f : Face) : List (Link × Bool) := WordHalfStep.plaquette f.1 (plane f.2).1 (plane f.2).2

/-- The four links of a plaquette. -/
def faceLinks (f : Face) : List Link :=
  [(f.1, (plane f.2).1), (f.1 + e (plane f.2).1, (plane f.2).2), (f.1 + e (plane f.2).2, (plane f.2).1),
    (f.1, (plane f.2).2)]

lemma faceWord_links (f : Face) : (faceWord f).map Prod.fst = faceLinks f := rfl

/-- For a direction, the planes that contain it, each with its other direction. -/
def others : Fin 4 → List (Fin 6 × Fin 4)
  | 0 => [(0, 1), (1, 2), (2, 3)] | 1 => [(0, 0), (3, 2), (4, 3)]
  | 2 => [(1, 0), (3, 1), (5, 3)] | 3 => [(2, 0), (4, 1), (5, 2)]

/-- The six plaquettes on a link. -/
def around (u : Link) : List Face := (others u.2).flatMap fun k => [(u.1, k.1), (u.1 - e k.2, k.1)]

/-- A plaquette that has the link `u` is one of the six around `u`. -/
lemma mem_around {u : Link} {f : Face} (h : u ∈ faceLinks f) : f ∈ around u := by
  obtain ⟨y, k⟩ := f
  simp only [faceLinks, List.mem_cons, List.not_mem_nil, or_false] at h
  fin_cases k <;> rcases h with rfl | rfl | rfl | rfl <;> simp [around, others, plane]

/-! #### Equality as Booleans

The search below is run by the kernel (`decide +kernel`). Equality through `DecidableEq` on `ℤ × ℤ × ℤ × ℤ`
carries proofs along and costs the kernel about three times as much as these. -/

/-- Equality of two integers, as a Boolean. -/
def intBeq : ℤ → ℤ → Bool
  | Int.ofNat a, Int.ofNat b => Nat.beq a b
  | Int.negSucc a, Int.negSucc b => Nat.beq a b
  | _, _ => false

lemma intBeq_iff {a b : ℤ} : intBeq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [intBeq, Nat.beq_eq]

/-- Equality of two points of `ℤ⁴`, as a Boolean. -/
def siteBeq (x y : Q4) : Bool :=
  intBeq x.1 y.1 && (intBeq x.2.1 y.2.1 && (intBeq x.2.2.1 y.2.2.1 && intBeq x.2.2.2 y.2.2.2))

lemma siteBeq_iff {x y : Q4} : siteBeq x y = true ↔ x = y := by
  obtain ⟨a, b, c, d⟩ := x
  obtain ⟨a', b', c', d'⟩ := y
  simp [siteBeq, intBeq_iff]

/-- Equality of two links, as a Boolean. -/
def linkBeq (u v : Link) : Bool := Nat.beq u.2.val v.2.val && siteBeq u.1 v.1

lemma linkBeq_iff {u v : Link} : linkBeq u v = true ↔ u = v := by
  obtain ⟨x, μ⟩ := u
  obtain ⟨y, ν⟩ := v
  simp [linkBeq, siteBeq_iff, Nat.beq_eq, Fin.val_inj, and_comm]

/-- Equality of two plaquettes, as a Boolean. -/
def faceBeq (f g : Face) : Bool := Nat.beq f.2.val g.2.val && siteBeq f.1 g.1

lemma faceBeq_iff {f g : Face} : faceBeq f g = true ↔ f = g := by
  obtain ⟨x, k⟩ := f
  obtain ⟨y, l⟩ := g
  simp [faceBeq, siteBeq_iff, Nat.beq_eq, Fin.val_inj, and_comm]

/-- Whether the link `u` is in the list `A`. -/
def inLinks (u : Link) (A : List Link) : Bool := A.any (linkBeq u)

lemma inLinks_iff {u : Link} {A : List Link} : inLinks u A = true ↔ u ∈ A := by
  simp [inLinks, List.any_eq_true, linkBeq_iff]

/-- Whether the link `u` is on the plaquette `f`. -/
def onFace (u : Link) (f : Face) : Bool := inLinks u (faceLinks f)

lemma onFace_iff {u : Link} {f : Face} : onFace u f = true ↔ u ∈ faceLinks f := inLinks_iff

lemma not_onFace {u : Link} {f : Face} (h : (!onFace u f) = true) : u ∉ faceLinks f := fun hm => by
  rw [onFace_iff.mpr hm] at h
  exact absurd h (by decide)

/-- Whether the plaquette `f` is in the list `P`. -/
def inFaces (f : Face) (P : List Face) : Bool := P.any (faceBeq f)

lemma inFaces_iff {f : Face} {P : List Face} : inFaces f P = true ↔ f ∈ P := by
  simp [inFaces, List.any_eq_true, faceBeq_iff]

/-! #### The search -/

/-- The links of `A` on no plaquette of `P`. -/
def uncov (A : List Link) (P : List Face) : List Link :=
  A.filter fun u => P.all fun f => !onFace u f

/-- The links of the plaquettes of `P` that are not in `A` and on no other plaquette of `P`. -/
def freeLinks (A : List Link) (P : List Face) : List Link :=
  P.flatMap fun p => (faceLinks p).filter fun u =>
    !inLinks u A && P.all fun q => faceBeq q p || !onFace u q

/-- A link that shows `P` is not closed on `A`, if there is one: a free link of a plaquette of `P` first, then
a link of `A` not yet covered. (Any order is sound; with the free links first the search of
`search_coarseLoop` walks 1,322 nodes over the six planes, with the links of `A` first 21,759:
`scratch_closed_set/count_nodes.py`.) -/
def deficient (A : List Link) (P : List Face) : Option Link := (freeLinks A P ++ uncov A P).head?

lemma deficient_spec {A : List Link} {P : List Face} {u : Link} (h : deficient A P = some u) :
    (u ∈ A ∧ ∀ f ∈ P, u ∉ faceLinks f) ∨
      (u ∉ A ∧ ∃ p ∈ P, u ∈ faceLinks p ∧ ∀ q ∈ P, q ≠ p → u ∉ faceLinks q) := by
  have hm : u ∈ freeLinks A P ++ uncov A P := List.mem_of_mem_head? (Option.mem_def.mpr h)
  rcases List.mem_append.mp hm with h2 | h1
  · right
    obtain ⟨p, hp, hu⟩ := List.mem_flatMap.mp h2
    obtain ⟨hup, hb⟩ := List.mem_filter.mp hu
    obtain ⟨hb1, hb2⟩ := Bool.and_eq_true_iff.mp hb
    refine ⟨fun hA => ?_, p, hp, hup, fun q hq hqp => ?_⟩
    · rw [inLinks_iff.mpr hA] at hb1
      exact absurd hb1 (by decide)
    · rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hb2 q hq) with h4 | h4
      · exact absurd (faceBeq_iff.mp h4) hqp
      · exact not_onFace h4
  · left
    obtain ⟨hA, hall⟩ := List.mem_filter.mp h1
    exact ⟨hA, fun f hf => not_onFace (List.all_eq_true.mp hall f hf)⟩

/-- A closed set that contains `P` has a plaquette on a deficient link that is not in `P`. -/
lemma exists_new_face {A : List Link} {P : List Face} {u : Link} (h : deficient A P = some u)
    {C : Finset Face} (hP : ∀ f ∈ P, f ∈ C) (hi : ∀ u ∈ A, ∃ p ∈ C, u ∈ faceLinks p)
    (hii : ∀ p ∈ C, ∀ u ∈ faceLinks p, u ∈ A ∨ ∃ q ∈ C, q ≠ p ∧ u ∈ faceLinks q) :
    ∃ f ∈ around u, f ∉ P ∧ f ∈ C := by
  rcases deficient_spec h with ⟨hA, hnone⟩ | ⟨hA, p, hp, hup, hother⟩
  · obtain ⟨q, hq, huq⟩ := hi u hA
    exact ⟨q, mem_around huq, fun hqP => hnone q hqP huq, hq⟩
  · rcases hii p (hP p hp) u hup with h1 | ⟨q, hq, hqp, huq⟩
    · exact absurd h1 hA
    · exact ⟨q, mem_around huq, fun hqP => hother q hqP hqp huq, hq⟩

lemma length_le_card {P : List Face} (hPn : P.Nodup) {C : Finset Face} (hP : ∀ f ∈ P, f ∈ C) :
    P.length ≤ C.card := by
  rw [← List.toFinset_card_of_nodup hPn]
  exact Finset.card_le_card fun f hf => hP f (List.mem_toFinset.mp hf)

/-- Whether every plaquette has at most `cap` links of `A`: checked on the plaquettes around the links of
`A`, the others have none. -/
def capOK (A : List Link) (cap : ℕ) : Bool :=
  A.all fun u => (around u).all fun f => decide ((A.filter fun v => onFace v f).length ≤ cap)

lemma le_cap {A : List Link} {cap : ℕ} (h : capOK A cap = true) (f : Face) :
    (A.filter fun v => onFace v f).length ≤ cap := by
  by_cases hne : A.filter (fun v => onFace v f) = []
  · rw [hne]
    exact Nat.zero_le _
  · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨hvA, hvf⟩ := List.mem_filter.mp hv
    exact of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp h v hvA) f (mem_around (onFace_iff.mp hvf)))

/-- **The budget.** A set closed on `A` that contains `P` covers the links of `A` that `P` leaves uncovered
with its other plaquettes, at most `cap` links each. -/
lemma uncov_length_le {A : List Link} (hA : A.Nodup) {cap : ℕ} (hcap : capOK A cap = true)
    {P : List Face} (hPn : P.Nodup) {C : Finset Face} (hP : ∀ f ∈ P, f ∈ C)
    (hi : ∀ u ∈ A, ∃ p ∈ C, u ∈ faceLinks p) :
    (uncov A P).length ≤ cap * (C.card - P.length) := by
  have hsub : (uncov A P).toFinset
      ⊆ (C \ P.toFinset).biUnion fun f => (A.filter fun v => onFace v f).toFinset := by
    intro u hu
    obtain ⟨huA, hall⟩ := List.mem_filter.mp (List.mem_toFinset.mp hu)
    obtain ⟨p, hpC, hup⟩ := hi u huA
    have hpP : p ∉ P := fun hpP => not_onFace (List.all_eq_true.mp hall p hpP) hup
    refine Finset.mem_biUnion.mpr
      ⟨p, Finset.mem_sdiff.mpr ⟨hpC, fun h => hpP (List.mem_toFinset.mp h)⟩, ?_⟩
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨huA, onFace_iff.mpr hup⟩)
  have hcard : (C \ P.toFinset).card = C.card - P.length := by
    rw [Finset.card_sdiff_of_subset fun f hf => hP f (List.mem_toFinset.mp hf),
      List.toFinset_card_of_nodup hPn]
  calc (uncov A P).length = (uncov A P).toFinset.card :=
        (List.toFinset_card_of_nodup (hA.filter _)).symm
    _ ≤ ((C \ P.toFinset).biUnion fun f => (A.filter fun v => onFace v f).toFinset).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ f ∈ C \ P.toFinset, ((A.filter fun v => onFace v f).toFinset).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _f ∈ C \ P.toFinset, cap :=
        Finset.sum_le_sum fun f _ => (List.toFinset_card_le _).trans (le_cap hcap f)
    _ = cap * (C.card - P.length) := by rw [Finset.sum_const, smul_eq_mul, hcard, mul_comm]

/-- **The search.** `noClosed A cap n P = true` when a walk over the ways of completing `P` finds no set closed
on `A`, containing `P`, with `P.length + n` plaquettes or fewer. At each step: stop if the uncovered links of `A`
are more than the remaining plaquettes can cover; otherwise take a deficient link and try each of the six
plaquettes on it. -/
def noClosed (A : List Link) (cap : ℕ) : ℕ → List Face → Bool
  | 0, P => (deficient A P).isSome
  | n + 1, P =>
    decide (cap * (n + 1) < (uncov A P).length) ||
      match deficient A P with
      | none => false
      | some u => (around u).all fun f => inFaces f P || noClosed A cap n (f :: P)

/-- **The search is sound**: if it returns `true`, every set closed on `A` that contains `P` has more than
`P.length + n` plaquettes. -/
theorem noClosed_sound {A : List Link} (hA : A.Nodup) {cap : ℕ} (hcap : capOK A cap = true) :
    ∀ (n : ℕ) (P : List Face), noClosed A cap n P = true → P.Nodup →
      ∀ C : Finset Face, (∀ f ∈ P, f ∈ C) → (∀ u ∈ A, ∃ p ∈ C, u ∈ faceLinks p) →
        (∀ p ∈ C, ∀ u ∈ faceLinks p, u ∈ A ∨ ∃ q ∈ C, q ≠ p ∧ u ∈ faceLinks q) →
        P.length + n < C.card := by
  intro n
  induction n with
  | zero =>
    intro P h hPn C hP hi hii
    simp only [noClosed] at h
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨f, _, hfP, hfC⟩ := exists_new_face hu hP hi hii
    have h1 := length_le_card (List.nodup_cons.mpr ⟨hfP, hPn⟩) (C := C) (by
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact hfC
      · exact hP g hg)
    rw [List.length_cons] at h1
    omega
  | succ n ih =>
    intro P h hPn C hP hi hii
    simp only [noClosed] at h
    rcases Bool.or_eq_true_iff.mp h with hb | hm
    · have h1 := of_decide_eq_true hb
      have h2 := uncov_length_le hA hcap hPn hP hi
      have h3 := Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 h2)
      omega
    · cases hd : deficient A P with
      | none =>
        rw [hd] at hm
        exact absurd hm (by simp)
      | some u =>
        rw [hd] at hm
        obtain ⟨f, hfa, hfP, hfC⟩ := exists_new_face hd hP hi hii
        rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hm f hfa) with h5 | h5
        · exact absurd (inFaces_iff.mp h5) hfP
        · have h6 := ih (f :: P) h5 (List.nodup_cons.mpr ⟨hfP, hPn⟩) C (by
            intro g hg
            rcases List.mem_cons.mp hg with rfl | hg
            · exact hfC
            · exact hP g hg) hi hii
          rw [List.length_cons] at h6
          omega

/-- Whether the list `P` of plaquettes is closed on `A`. -/
def isClosed (A : List Link) (P : List Face) : Bool :=
  (A.all fun u => P.any fun p => onFace u p) &&
    P.all fun p => (faceLinks p).all fun u =>
      inLinks u A || P.any fun q => !faceBeq q p && onFace u q

lemma closedOn_of_isClosed {γ : List (Link × Bool)} {P : List Face}
    (h : isClosed (γ.map Prod.fst) P = true) : ClosedOn faceWord γ P.toFinset := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨fun u hu => ?_, fun p hp u hu => ?_⟩
  · obtain ⟨p, hp, hup⟩ := List.any_eq_true.mp (List.all_eq_true.mp h1 u hu)
    exact ⟨p, List.mem_toFinset.mpr hp, onFace_iff.mp hup⟩
  · rcases Bool.or_eq_true_iff.mp
      (List.all_eq_true.mp (List.all_eq_true.mp h2 p (List.mem_toFinset.mp hp)) u hu) with h4 | h4
    · exact Or.inl (inLinks_iff.mp h4)
    · obtain ⟨q, hq, hb⟩ := List.any_eq_true.mp h4
      obtain ⟨hb1, hb2⟩ := Bool.and_eq_true_iff.mp hb
      refine Or.inr ⟨q, List.mem_toFinset.mpr hq, fun hqp => ?_, onFace_iff.mp hb2⟩
      rw [faceBeq_iff.mpr hqp] at hb1
      exact absurd hb1 (by decide)

/-! ### The coarse loop of `1 + i + j`: seven plaquettes -/

/-- **The fine loop of the coarse plaquette of `1 + i + j` at the origin, in the plane `k`**, as a word that
uses every link once. In four planes it is the fine word of the plaquette, twelve links
(`WordHalfStep.plaquette_α₃`). In the planes `(1, 2)` and `(2, 3)` the staircase loop uses one link forwards and
backwards (`plaquette_α₃_12`, `plaquette_α₃_23`); that link is left out, ten links remain. -/
def coarseLoop : Fin 6 → List (Link × Bool)
  | 3 => ((fineWord (quatWord α₃) (WordHalfStep.plaquette 0 1 2)).drop 1).take 10
  | 5 => (fineWord (quatWord α₃) (WordHalfStep.plaquette 0 2 3)).take 5
      ++ (fineWord (quatWord α₃) (WordHalfStep.plaquette 0 2 3)).drop 7
  | k => fineWord (quatWord α₃) (WordHalfStep.plaquette 0 (plane k).1 (plane k).2)

set_option maxRecDepth 100000 in
/-- The loop uses every link once. -/
theorem coarseLoop_nodup : ∀ k : Fin 6, ((coarseLoop k).map Prod.fst).Nodup := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Twelve links in four planes, ten in the planes `(1, 2)` and `(2, 3)`. -/
theorem coarseLoop_length : ∀ k : Fin 6, (coarseLoop k).length = if k = 3 ∨ k = 5 then 10 else 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **A function invariant under conjugation has the same value on the staircase loop of the coarse plaquette
and on `coarseLoop`.** -/
theorem hol_coarseLoop {φ : G.El → ℝ} (hcl : ∀ a y : G.El, φ (a * y * a⁻¹) = φ y) (k : Fin 6)
    (U : Link → G.El) :
    φ (hol G (fineWord (quatWord α₃) (WordHalfStep.plaquette 0 (plane k).1 (plane k).2)) U)
      = φ (hol G (coarseLoop k) U) := by
  fin_cases k
  · rfl
  · rfl
  · rfl
  · have e : fineWord (quatWord α₃) (WordHalfStep.plaquette 0 1 2)
        = (((-1, 0, 0, 0), 0), false) :: coarseLoop 3 ++ [(((-1, 0, 0, 0), 0), true)] := by
      decide +kernel
    show φ (hol G (fineWord (quatWord α₃) (WordHalfStep.plaquette 0 1 2)) U) = _
    rw [e]
    exact hol_ends_class G hcl (coarseLoop 3) ((((-1, 0, 0, 0), 0) : Link), true) U
  · rfl
  · have e : fineWord (quatWord α₃) (WordHalfStep.plaquette 0 2 3)
        = (fineWord (quatWord α₃) (WordHalfStep.plaquette 0 2 3)).take 5
          ++ (((-1, 1, 0, 1), 3), true) :: (((-1, 1, 0, 1), 3), false)
            :: (fineWord (quatWord α₃) (WordHalfStep.plaquette 0 2 3)).drop 7 := by
      decide +kernel
    show φ (hol G (fineWord (quatWord α₃) (WordHalfStep.plaquette 0 2 3)) U) = _
    rw [e]
    exact congrArg φ (hol_backtrack G _ _ ((((-1, 1, 0, 1), 3) : Link), true) U)

/-- A bound on the number of links of the loop on one plaquette, plane by plane (checked by `capOK`). -/
def capOf : Fin 6 → ℕ
  | 0 => 2 | 3 => 2 | 5 => 2 | _ => 3

/-- What the search establishes in the plane `k`: the cap is right, and no closed set has six plaquettes or
fewer. -/
def Searched (k : Fin 6) : Prop :=
  capOK ((coarseLoop k).map Prod.fst) (capOf k) = true
    ∧ noClosed ((coarseLoop k).map Prod.fst) (capOf k) 6 [] = true

instance (k : Fin 6) : Decidable (Searched k) := by
  unfold Searched
  infer_instance

set_option maxRecDepth 1000000 in
lemma searched_0 : Searched 0 := by decide +kernel
set_option maxRecDepth 1000000 in
lemma searched_1 : Searched 1 := by decide +kernel
set_option maxRecDepth 1000000 in
lemma searched_2 : Searched 2 := by decide +kernel
set_option maxRecDepth 1000000 in
lemma searched_3 : Searched 3 := by decide +kernel
set_option maxRecDepth 1000000 in
lemma searched_4 : Searched 4 := by decide +kernel
set_option maxRecDepth 1000000 in
lemma searched_5 : Searched 5 := by decide +kernel

/-- The search finds no closed set of six plaquettes or fewer, in any of the six planes. (One lemma for each
plane, so that the kernel drops its work between them.) -/
lemma search_coarseLoop (k : Fin 6) :
    capOK ((coarseLoop k).map Prod.fst) (capOf k) = true
      ∧ noClosed ((coarseLoop k).map Prod.fst) (capOf k) 6 [] = true := by
  fin_cases k
  · exact searched_0
  · exact searched_1
  · exact searched_2
  · exact searched_3
  · exact searched_4
  · exact searched_5

/-- **Every set of fine plaquettes closed on the coarse loop of `1 + i + j` has at least seven plaquettes**, in
each of the six planes. -/
theorem seven_le_card (k : Fin 6) (C : Finset Face) (h : ClosedOn faceWord (coarseLoop k) C) :
    7 ≤ C.card := by
  obtain ⟨h1, h2⟩ := search_coarseLoop k
  have h3 := noClosed_sound (coarseLoop_nodup k) h1 6 [] h2 List.nodup_nil C (by simp) h.1 h.2
  rw [List.length_nil] at h3
  omega

/-- A closed set of seven plaquettes in each plane (found by `scratch_closed_set/search.py`). -/
def seven : Fin 6 → List Face
  | 0 => [((-1, 0, 0, 0), 0), ((-1, 1, 0, -1), 2), ((0, 0, 0, 0), 0), ((0, 1, 0, -1), 3), ((0, 1, 0, -1), 5),
      ((0, 1, 0, 0), 1), ((0, 1, 1, -1), 4)]
  | 1 => [((-1, 0, 0, 0), 1), ((-1, 0, 1, 0), 2), ((0, 0, 0, 0), 0), ((0, 0, 0, 0), 3), ((0, 0, 1, 0), 4),
      ((0, 1, 0, 0), 1), ((0, 1, 1, 0), 5)]
  | 2 => [((0, 0, 0, 0), 0), ((0, 1, -1, 0), 1), ((0, 1, -1, 0), 2), ((1, 1, -1, 0), 3), ((1, 1, -1, 0), 4),
      ((1, 1, 0, 0), 3), ((1, 2, -1, 0), 5)]
  | 3 => [((-2, 0, 0, 0), 0), ((-2, 0, 0, 0), 1), ((-2, 0, 0, 0), 3), ((-2, 0, 1, 0), 2), ((-2, 0, 1, 0), 4),
      ((-2, 1, 0, -1), 2), ((-2, 1, 0, -1), 5)]
  | 4 => [((-1, 0, 0, 0), 0), ((-1, 1, -1, -1), 3), ((-1, 1, -1, -1), 4), ((-1, 1, -1, -1), 5),
      ((-1, 1, -1, 0), 1), ((-1, 1, -1, 0), 2), ((-1, 1, -1, 0), 4)]
  | 5 => [((-1, 0, 0, 0), 0), ((-1, 0, 0, 0), 3), ((-1, 0, 1, 0), 4), ((-1, 1, -1, 0), 1), ((-1, 1, -1, 0), 2),
      ((-1, 1, -1, 0), 5), ((-1, 1, 0, 0), 5)]

set_option maxRecDepth 100000 in
lemma seven_spec : ∀ k : Fin 6,
    (seven k).Nodup ∧ (seven k).length = 7 ∧ isClosed ((coarseLoop k).map Prod.fst) (seven k) = true := by
  decide +kernel

/-- **In each of the six planes there is a closed set of seven fine plaquettes on the coarse loop.** With
`seven_le_card`: the smallest closed set has seven plaquettes. -/
theorem exists_closed_seven (k : Fin 6) :
    ∃ C : Finset Face, C.card = 7 ∧ ClosedOn faceWord (coarseLoop k) C := by
  obtain ⟨h1, h2, h3⟩ := seven_spec k
  exact ⟨(seven k).toFinset, by rw [List.toFinset_card_of_nodup h1, h2], closedOn_of_isClosed h3⟩

/-! ### On a finite region of `ℤ⁴` -/

section region

/-- The four links of a plaquette are different. -/
lemma faceLinks_nodup (f : Face) : (faceLinks f).Nodup := by
  obtain ⟨⟨a, b, c, d⟩, k⟩ := f
  fin_cases k <;> simp [faceLinks, plane, e]

variable (L : Finset Link)

/-- A word of `ℤ⁴` whose links are in the finite set `L`, as a word on the links of `L`. -/
def restrictWord (γ : List (Link × Bool)) (h : ∀ r ∈ γ, r.1 ∈ L) : List ({u : Link // u ∈ L} × Bool) :=
  γ.pmap (fun r hr => (⟨r.1, hr⟩, r.2)) h

lemma restrictWord_links (γ : List (Link × Bool)) (h : ∀ r ∈ γ, r.1 ∈ L) :
    ((restrictWord L γ h).map Prod.fst).map Subtype.val = γ.map Prod.fst := by
  unfold restrictWord
  rw [List.map_pmap, List.map_pmap, List.pmap_eq_map]

lemma mem_restrictWord {γ : List (Link × Bool)} {h : ∀ r ∈ γ, r.1 ∈ L} {u : {u : Link // u ∈ L}} :
    u ∈ (restrictWord L γ h).map Prod.fst ↔ u.1 ∈ γ.map Prod.fst := by
  rw [← restrictWord_links L γ h]
  constructor
  · exact fun hu => List.mem_map_of_mem hu
  · intro hu
    obtain ⟨u', hu', e'⟩ := List.mem_map.mp hu
    rwa [← Subtype.ext e']

lemma restrictWord_nodup {γ : List (Link × Bool)} (h : ∀ r ∈ γ, r.1 ∈ L) (hγ : (γ.map Prod.fst).Nodup) :
    ((restrictWord L γ h).map Prod.fst).Nodup := by
  refine List.Nodup.of_map Subtype.val ?_
  rw [restrictWord_links]
  exact hγ

/-- The holonomy of the restricted word on the restricted field is the holonomy of the word. -/
lemma hol_restrictWord (γ : List (Link × Bool)) (h : ∀ r ∈ γ, r.1 ∈ L) (U : Link → G.El) :
    hol G (restrictWord L γ h) (fun u => U u.1) = hol G γ U := by
  induction γ with
  | nil => rfl
  | cons r γ ih =>
    have h' : ∀ r' ∈ γ, r'.1 ∈ L := fun r' hr' => h r' (List.mem_cons_of_mem r hr')
    show hol G ((⟨r.1, h r List.mem_cons_self⟩, r.2) :: restrictWord L γ h') (fun u => U u.1) = _
    rw [hol_cons, hol_cons, ih h']
    rfl

variable (F : Finset Face) (hF : ∀ f ∈ F, ∀ r ∈ faceWord f, r.1 ∈ L)

/-- The plaquettes of `F`, as words on the links of `L`. -/
def regionWord (p : {f : Face // f ∈ F}) : List ({u : Link // u ∈ L} × Bool) :=
  restrictWord L (faceWord p.1) (hF p.1 p.2)

lemma regionWord_nodup (p : {f : Face // f ∈ F}) : ((regionWord L F hF p).map Prod.fst).Nodup :=
  restrictWord_nodup L _ (faceLinks_nodup p.1)

/-- **A closed set in a finite region is a closed set of `ℤ⁴`.** -/
lemma closedOn_region {γ : List (Link × Bool)} (hγ : ∀ r ∈ γ, r.1 ∈ L) (C : Finset {f : Face // f ∈ F})
    (h : ClosedOn (regionWord L F hF) (restrictWord L γ hγ) C) :
    ClosedOn faceWord γ (C.map (Function.Embedding.subtype _)) := by
  have hL : ∀ u ∈ γ.map Prod.fst, u ∈ L := by
    intro u hu
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hu
    exact hγ r hr
  refine ⟨fun u hu => ?_, fun p hp u hu => ?_⟩
  · obtain ⟨p, hpC, hup⟩ := h.1 ⟨u, hL u hu⟩ ((mem_restrictWord L).mpr hu)
    exact ⟨p.1, Finset.mem_map.mpr ⟨p, hpC, rfl⟩, (mem_restrictWord L).mp hup⟩
  · obtain ⟨p', hp', rfl⟩ := Finset.mem_map.mp hp
    have huL : u ∈ L := by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hu
      exact hF p'.1 p'.2 r hr
    rcases h.2 p' hp' ⟨u, huL⟩ ((mem_restrictWord L).mpr hu) with h1 | ⟨q, hq, hqp, huq⟩
    · exact Or.inl ((mem_restrictWord L).mp h1)
    · exact Or.inr ⟨q.1, Finset.mem_map.mpr ⟨q, hq, rfl⟩, fun e' => hqp (Subtype.ext e'),
        (mem_restrictWord L).mp huq⟩

/-- **In every finite region, a set of plaquettes closed on the coarse loop of `1 + i + j` has at least seven
plaquettes.** -/
theorem seven_le_card_region (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L)
    (C : Finset {f : Face // f ∈ F})
    (h : ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) C) : 7 ≤ C.card := by
  have h7 := seven_le_card k _ (closedOn_region L F hF hk C h)
  rwa [Finset.card_map] at h7

/-- **Fewer than seven fine couplings do not move the coarse plaquette of `1 + i + j`.** On a finite set `L` of
links of `ℤ⁴` that contains the coarse loop, with a potential `Σ_p t_p v_p` on a finite set `F` of plaquettes of
`L`: if the couplings `t_p ≠ 0` lie in a set of fewer than seven plaquettes, the tilted Haar mean of every
continuous function of the holonomy of the loop is its Haar mean, at every value of the couplings. -/
theorem tilt_coarseLoop_of_card_lt (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) (s : ℝ)
    (t : {f : Face // f ∈ F} → ℝ) (v : {f : Face // f ∈ F} → G.El → ℝ) (hv : ∀ p, Continuous (v p))
    {φ : G.El → ℝ} (hφ : Continuous φ) (T : Finset {f : Face // f ∈ F}) (hT : ∀ p, t p ≠ 0 → p ∈ T)
    (hT7 : T.card < 7) (X : {u : Link // u ∈ L} → G.El) :
    tilt G 0 s (fun Y => ∑ p, t p * v p (hol G (regionWord L F hF p) Y))
        (fun Y => φ (hol G (restrictWord L (coarseLoop k) hk) Y)) X
      = ∫ y, φ y ∂G.probHaar :=
  tilt_haar_of_card_lt G s t v hv (regionWord L F hF) (regionWord_nodup L F hF) hφ _
    (restrictWord_nodup L hk (coarseLoop_nodup k)) 7 (seven_le_card_region L F hF k hk) T hT hT7 X

/-- **The coarse plaquette of `1 + i + j` moves at the seventh order of the fine coupling, or later.** On a
finite set `L` of links of `ℤ⁴` that contains the coarse loop, with one coupling `s` on every plaquette of a
finite set `F` of plaquettes of `L`, `|v_p| ≤ M`, `|φ| ≤ Mφ`, `|s| ≤ 1`:

  `|⟨φ(hol loop)⟩_s − ∫ φ| ≤ 2 Mφ (1 + (M/2) e^{M/2})^{|F|} e^{|F| M/2} |s|⁷`. -/
theorem abs_tilt_coarseLoop_sub_le (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L)
    (v : {f : Face // f ∈ F} → G.El → ℝ) (hv : ∀ p, Continuous (v p)) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ p y, |v p y| ≤ M) {φ : G.El → ℝ} (hφ : Continuous φ) {Mφ : ℝ} (hMφ : ∀ y, |φ y| ≤ Mφ)
    {s : ℝ} (hs : |s| ≤ 1) (X : {u : Link // u ∈ L} → G.El) :
    |tilt G 0 s (fun Y => ∑ p, v p (hol G (regionWord L F hF p) Y))
        (fun Y => φ (hol G (restrictWord L (coarseLoop k) hk) Y)) X - ∫ y, φ y ∂G.probHaar|
      ≤ 2 * Mφ * (1 + M / 2 * Real.exp (M / 2)) ^ F.card * Real.exp (F.card * M / 2) * |s| ^ 7 := by
  have h := abs_tilt_haar_sub_le G v hv hM0 hM (regionWord L F hF) (regionWord_nodup L F hF) hφ hMφ _
    (restrictWord_nodup L hk (coarseLoop_nodup k)) 7 (seven_le_card_region L F hF k hk) hs X
  rwa [Fintype.card_coe] at h

end region

end lattice

end YangMills.SpatialClosedSet
