import YMGap.ClosedSeven

/-!
# The term of order seven through `D`: the sum over the Fano surfaces (2026-11-18)

## Where this comes from

Tom, 2026-11-18: "Yes, the coefficient".

`YMGap/SpatialClosedSet.lean` bounds how far the tilted Haar mean of a word moves when every closed set on it has at
least `k` plaquettes: `|⟨φ(hol γ)⟩_s − ∫ φ| ≤ C |s|^k` (`abs_tilt_haar_sub_le`). Its proof expands the weight
`e^{−sV/2} = ∏_p (1 + f_p)`, `f_p = e^{−s v_p/2} − 1`, over the sets of plaquettes, and a set with no closed subset
gives nothing (`integral_prod_mul_sub`). `YMGap/ClosedSeven.lean` finds every closed set of seven on the coarse
loop of `1 + i + j`: nineteen, each a Fano surface. This file gives the term of order `k` itself.

## What is here

* `abs_exp_sub_one_sub_le'`: `|e^x − 1 − x| ≤ x²` for `|x| ≤ 1` (Mathlib's `Real.abs_exp_sub_one_sub_id_le`).
* `termA G v π φ γ k`: the sum over the sets `S` of `k` plaquettes of `∫ (∏_{p ∈ S} v_p(hol π_p)) (φ(hol γ) − ∫ φ)`.
* **`abs_tilt_sub_term_le`**: if every closed set has at least `k` plaquettes, then for `|s| ≤ 1` and `|s| M ≤ 2`,
  `|⟨φ(hol γ)⟩_s − ∫ φ − (−s/2)^k · termA| ≤ K |s|^{k+1}`, with `K` explicit in the number of plaquettes `n`, `M`
  and `Mφ`. The terms of the sets of `k` plaquettes are `∏ f_p = ∏ (y_p + r_p)` with `y_p = −s v_p/2` and
  `|r_p| ≤ s² M²/4`; expanded over the subsets of the `r_p`, all but `∏ y_p` are of order `k + 1`. The sets of
  more than `k` plaquettes are of order `k + 1`; the denominator is `1 + O(s)`.
* **`termA_eq_closed`**: only the closed sets of `k` plaquettes contribute to `termA` (a set of `k` plaquettes
  that is not closed has no closed subset).
* **`coarse_seven_term`**: for the coarse loop of `1 + i + j` in a finite region, the term of order seven is
  `(−s/2)⁷ termA` up to `K |s|⁸`; **`coarse_term_fano`**: every set of seven plaquettes whose term is not zero is,
  in `ℤ⁴`, one of the nineteen closed sets of `ClosedSeven.closedSeven`, each a Fano surface
  (`ClosedSeven.closedSeven_fano`).

## What is not here

* **That the coefficient is not zero.** Each surface is a disc with seven independent plaquette holonomies
  (`E − V + 1 = 7`), so each term is a Haar integral of a product of characters; it is not computed here, and the
  sum over the surfaces is not shown to be nonzero.
* The constant `K` grows with the number of plaquettes (as in `abs_tilt_haar_sub_le`); the Haar kinetic law only
  (zero temporal coupling); one half-step.
* Nothing on `WordLossContraction`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.SevenTerm

open MeasureTheory YM Function
open YangMills.LatticeLetter YangMills.KineticDoeblin YangMills.SliceTensor YangMills.WordHolonomy
open YangMills.WordHalfStep YangMills.SpatialFirstOrder YangMills.SpatialCluster YangMills.SpatialClosedSet
open scoped BigOperators

/-- `|e^x − 1 − x| ≤ x²` for `|x| ≤ 1`. -/
lemma abs_exp_sub_one_sub_le' {x : ℝ} (hx : |x| ≤ 1) : |Real.exp x - 1 - x| ≤ x ^ 2 :=
  Real.abs_exp_sub_one_sub_id_le hx

variable (G : Gauge) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The coefficient**: the sum over the sets of `k` plaquettes of `∫ (∏_{p ∈ S} v_p(hol π_p)) (φ(hol γ) − ∫ φ)`. -/
def termA {I : Type*} [Fintype I] (v : I → G.El → ℝ) (π : I → List (ι × Bool)) (φ : G.El → ℝ)
    (γ : List (ι × Bool)) (k : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset I).powersetCard k,
    ∫ Y, (∏ p ∈ S, v p (hol G (π p) Y)) * (φ (hol G γ Y) - ∫ y, φ y ∂G.probHaar) ∂(law G ι)

open Classical in
/-- **Only the closed sets of `k` plaquettes contribute to the coefficient.** -/
theorem termA_eq_closed {I : Type*} [Fintype I] [DecidableEq I] (v : I → G.El → ℝ) (hv : ∀ p, Continuous (v p))
    (π : I → List (ι × Bool)) (hπ : ∀ p, ((π p).map Prod.fst).Nodup) {φ : G.El → ℝ} (hφ : Continuous φ)
    (γ : List (ι × Bool)) (hγ : (γ.map Prod.fst).Nodup) (k : ℕ)
    (hk : ∀ C : Finset I, ClosedOn π γ C → k ≤ C.card) :
    termA G v π φ γ k = ∑ S ∈ ((Finset.univ : Finset I).powersetCard k).filter (fun S => ClosedOn π γ S),
      ∫ Y, (∏ p ∈ S, v p (hol G (π p) Y)) * (φ (hol G γ Y) - ∫ y, φ y ∂G.probHaar) ∂(law G ι) := by
  classical
  unfold termA
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun S hS => ?_
  split_ifs with hcl
  · rfl
  · have hSk : S.card = k := (Finset.mem_powersetCard.mp hS).2
    exact integral_prod_mul_sub G π hπ v hv hφ γ hγ S fun C hC hclC => by
      have h1 := hk C hclC
      have h2 := Finset.card_le_card hC
      have hCS : C = S := Finset.eq_of_subset_of_card_le hC (by omega)
      exact hcl (hCS ▸ hclC)

omit [DecidableEq ι] in
lemma abs_integral_law_le {g : (ι → G.El) → ℝ} {B : ℝ} (hb : ∀ Y, |g Y| ≤ B) :
    |∫ Y, g Y ∂(law G ι)| ≤ B := by
  have h := norm_integral_le_of_norm_le_const (μ := law G ι) (f := g) (C := B)
    (Filter.Eventually.of_forall fun Y => by rw [Real.norm_eq_abs]; exact hb Y)
  rw [Real.norm_eq_abs] at h
  simpa [measure_univ] using h

omit G in
/-- **A product of `y_p + r_p` less the product of `y_p`**, with `|y_p| ≤ σα`, `|r_p| ≤ σ²β`, `0 ≤ σ ≤ 1`: at most
`σ^{|T|+1} (α + β)^{|T|}`. -/
lemma abs_prod_sub_prod_le {J : Type*} [DecidableEq J] (T : Finset J) (f y : J → ℝ) {α β σ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hy : ∀ p ∈ T, |y p| ≤ σ * α)
    (hr : ∀ p ∈ T, |f p - y p| ≤ σ ^ 2 * β) :
    |∏ p ∈ T, f p - ∏ p ∈ T, y p| ≤ σ ^ (T.card + 1) * (α + β) ^ T.card := by
  have hexp : ∏ p ∈ T, f p = ∑ U ∈ T.powerset, (∏ p ∈ U, (f p - y p)) * ∏ p ∈ T \ U, y p := by
    rw [← Finset.prod_add]
    exact Finset.prod_congr rfl fun p _ => by ring
  have h0 : (∅ : Finset J) ∈ T.powerset := Finset.empty_mem_powerset T
  rw [hexp, ← Finset.add_sum_erase _ _ h0]
  simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty, add_sub_cancel_left]
  have hbound : ∀ U ∈ T.powerset.erase ∅, |(∏ p ∈ U, (f p - y p)) * ∏ p ∈ T \ U, y p|
      ≤ σ ^ (T.card + 1) * (β ^ U.card * α ^ (T \ U).card) := by
    intro U hU
    obtain ⟨hU0, hUT⟩ := Finset.mem_erase.mp hU
    have hUT' := Finset.mem_powerset.mp hUT
    have hcard : 1 ≤ U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU0)
    have hle : U.card ≤ T.card := Finset.card_le_card hUT'
    have hsd : (T \ U).card = T.card - U.card := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUT']
    rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
    have h1 : ∏ p ∈ U, |f p - y p| ≤ (σ ^ 2 * β) ^ U.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p hp => hr p (hUT' hp)
    have h2 : ∏ p ∈ T \ U, |y p| ≤ (σ * α) ^ (T \ U).card := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p hp => hy p (Finset.sdiff_subset hp)
    calc (∏ p ∈ U, |f p - y p|) * ∏ p ∈ T \ U, |y p|
        ≤ (σ ^ 2 * β) ^ U.card * (σ * α) ^ (T \ U).card :=
          mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _)
            (pow_nonneg (mul_nonneg (pow_nonneg hσ0 2) hβ) _)
      _ = σ ^ (T.card + U.card) * (β ^ U.card * α ^ (T \ U).card) := by
          rw [mul_pow, mul_pow, ← pow_mul, hsd]
          have e : T.card + U.card = 2 * U.card + (T.card - U.card) := by omega
          rw [e, pow_add]
          ring
      _ ≤ σ ^ (T.card + 1) * (β ^ U.card * α ^ (T \ U).card) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hσ0 hσ1 (by omega))
            (mul_nonneg (pow_nonneg hβ _) (pow_nonneg hα _))
  calc |∑ U ∈ T.powerset.erase ∅, (∏ p ∈ U, (f p - y p)) * ∏ p ∈ T \ U, y p|
      ≤ ∑ U ∈ T.powerset.erase ∅, |(∏ p ∈ U, (f p - y p)) * ∏ p ∈ T \ U, y p| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ U ∈ T.powerset.erase ∅, σ ^ (T.card + 1) * (β ^ U.card * α ^ (T \ U).card) :=
        Finset.sum_le_sum hbound
    _ ≤ ∑ U ∈ T.powerset, σ ^ (T.card + 1) * (β ^ U.card * α ^ (T \ U).card) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun U _ _ =>
          mul_nonneg (pow_nonneg hσ0 _) (mul_nonneg (pow_nonneg hβ _) (pow_nonneg hα _))
    _ = σ ^ (T.card + 1) * (α + β) ^ T.card := by
        rw [← Finset.mul_sum]
        congr 1
        have h := Finset.prod_add (fun _ : J => β) (fun _ : J => α) T
        simp only [Finset.prod_const] at h
        rw [add_comm α β, h]

/-- **The term of order `k`.** If every closed set on the word has at least `k` plaquettes, then for `|s| ≤ 1` and
`|s| M ≤ 2`, with `n` plaquettes, `a = (M/2) e^{M/2}` and `b = M²/4`:

  `|⟨φ(hol γ)⟩_s − ∫ φ − (−s/2)^k · termA| ≤ 2 Mφ ((1 + a + b)ⁿ + (1 + M)ⁿ (nM/2) e^{nM/2}) e^{nM/2} |s|^{k+1}`. -/
theorem abs_tilt_sub_term_le {I : Type*} [Fintype I] [DecidableEq I] (v : I → G.El → ℝ)
    (hv : ∀ p, Continuous (v p)) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ p y, |v p y| ≤ M)
    (π : I → List (ι × Bool)) (hπ : ∀ p, ((π p).map Prod.fst).Nodup) {φ : G.El → ℝ} (hφ : Continuous φ)
    {Mφ : ℝ} (hMφ : ∀ y, |φ y| ≤ Mφ) (γ : List (ι × Bool)) (hγ : (γ.map Prod.fst).Nodup) (k : ℕ)
    (hk : ∀ C : Finset I, ClosedOn π γ C → k ≤ C.card) {s : ℝ} (hs : |s| ≤ 1) (hsM : |s| * M ≤ 2)
    (X : ι → G.El) :
    |tilt G 0 s (fun Y => ∑ p, v p (hol G (π p) Y)) (fun Y => φ (hol G γ Y)) X - ∫ y, φ y ∂G.probHaar
        - (-s / 2) ^ k * termA G v π φ γ k|
      ≤ 2 * Mφ * ((1 + (M / 2 * Real.exp (M / 2) + M ^ 2 / 4)) ^ Fintype.card I
          + (1 + M) ^ Fintype.card I * (Fintype.card I * M / 2 * Real.exp (Fintype.card I * M / 2)))
        * Real.exp (Fintype.card I * M / 2) * |s| ^ (k + 1) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ∫ y, φ y ∂G.probHaar := ⟨_, rfl⟩
  have hA : termA G v π φ γ k = ∑ S ∈ (Finset.univ : Finset I).powersetCard k,
      ∫ Y, (∏ p ∈ S, v p (hol G (π p) Y)) * (φ (hol G γ Y) - c) ∂(law G ι) := by
    rw [hc]; rfl
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = M / 2 * Real.exp (M / 2) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = M ^ 2 / 4 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Fintype.card I := ⟨_, rfl⟩
  rw [hA, ← hc, ← ha, ← hb, ← hn]
  have ha0 : 0 ≤ a := by rw [ha]; exact mul_nonneg (by linarith) (Real.exp_pos _).le
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hMa : M / 2 ≤ a := by
    rw [ha]; exact le_mul_of_one_le_right (by linarith) (Real.one_le_exp (by linarith))
  have hMφ0 : 0 ≤ Mφ := le_trans (abs_nonneg _) (hMφ 1)
  have hcb : |c| ≤ Mφ := by
    rw [hc]
    have h := norm_integral_le_of_norm_le_const (μ := G.probHaar) (f := φ) (C := Mφ)
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hMφ y)
    rw [Real.norm_eq_abs] at h
    simpa [measure_univ] using h
  have hphic : ∀ Y : ι → G.El, |φ (hol G γ Y) - c| ≤ 2 * Mφ := fun Y => by
    have := abs_sub (φ (hol G γ Y)) c
    linarith [hMφ (hol G γ Y)]
  have hs0 : 0 ≤ |s| := abs_nonneg s
  -- the factors
  obtain ⟨f, hfdef⟩ : ∃ f : I → G.El → ℝ, f = fun p y => Real.exp (-s * v p y / 2) - 1 := ⟨_, rfl⟩
  have hf : ∀ p, Continuous (f p) := fun p => by
    rw [hfdef]
    exact (Real.continuous_exp.comp ((continuous_const.mul (hv p)).div_const 2)).sub continuous_const
  have hx : ∀ p y, |-s * v p y / 2| ≤ |s| * (M / 2) := by
    intro p y
    rw [abs_div, abs_mul, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have := mul_le_mul_of_nonneg_left (hM p y) hs0
    linarith
  have hfb : ∀ p y, |f p y| ≤ |s| * a := by
    intro p y
    rw [hfdef]
    refine (abs_exp_sub_one_le _).trans ?_
    have hx' : |-s * v p y / 2| ≤ M / 2 := (hx p y).trans (by nlinarith)
    calc |-s * v p y / 2| * Real.exp |-s * v p y / 2|
        ≤ (|s| * (M / 2)) * Real.exp (M / 2) :=
          mul_le_mul (hx p y) (Real.exp_le_exp.mpr hx') (Real.exp_pos _).le (mul_nonneg hs0 (by linarith))
      _ = |s| * a := by rw [ha]; ring
  have hyb : ∀ p y, |-s * v p y / 2| ≤ |s| * a := fun p y =>
    (hx p y).trans (mul_le_mul_of_nonneg_left hMa hs0)
  have hrb : ∀ p y, |f p y - (-s * v p y / 2)| ≤ |s| ^ 2 * b := by
    intro p y
    rw [hfdef]
    have h1 : |-s * v p y / 2| ≤ 1 := (hx p y).trans (by nlinarith)
    refine (abs_exp_sub_one_sub_le' h1).trans ?_
    have e : (-s * v p y / 2) ^ 2 = s ^ 2 * (v p y) ^ 2 / 4 := by ring
    have hv2 : (v p y) ^ 2 ≤ M ^ 2 := by
      have h2 := hM p y
      have h3 : |v p y| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      rwa [sq_abs] at h3
    rw [e, sq_abs, hb]
    nlinarith [sq_nonneg s]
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
    (continuous_finsetProd _ fun p _ => (hf p).comp (continuous_hol G (π p))).mul (hwc.sub continuous_const)
  have hVc : ∀ S : Finset I, Continuous fun Y : ι → G.El =>
      (∏ p ∈ S, v p (hol G (π p) Y)) * (φ (hol G γ Y) - c) := fun S =>
    (continuous_finsetProd _ fun p _ => (hv p).comp (continuous_hol G (π p))).mul (hwc.sub continuous_const)
  -- each set, less its part of the term of order `k`
  have hdiff : ∀ S : Finset I,
      |(∫ Y, (∏ p ∈ S, f p (hol G (π p) Y)) * (φ (hol G γ Y) - c) ∂(law G ι))
        - (if S.card = k then (-s / 2) ^ k *
            ∫ Y, (∏ p ∈ S, v p (hol G (π p) Y)) * (φ (hol G γ Y) - c) ∂(law G ι) else 0)|
        ≤ 2 * Mφ * |s| ^ (k + 1) * (a + b) ^ S.card := by
    intro S
    have hR : 0 ≤ 2 * Mφ * |s| ^ (k + 1) * (a + b) ^ S.card := by positivity
    by_cases hSk : S.card < k
    · rw [if_neg (by omega), sub_zero]
      have h0 := integral_prod_mul_sub G π hπ f hf hφ γ hγ S fun C hC hcl =>
        absurd (hk C hcl) (not_le.mpr (lt_of_le_of_lt (Finset.card_le_card hC) hSk))
      rw [← hc] at h0
      rw [h0, abs_zero]
      exact hR
    · by_cases hSeq : S.card = k
      · rw [if_pos hSeq]
        have hprody : ∀ Y : ι → G.El, ∏ p ∈ S, (-s * v p (hol G (π p) Y) / 2)
            = (-s / 2) ^ k * ∏ p ∈ S, v p (hol G (π p) Y) := by
          intro Y
          rw [← hSeq, ← Finset.prod_const, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun p _ => by ring
        have hi1 := integrable_compact (law G ι) (hFc S)
        have hi2 : Integrable (fun Y : ι → G.El => (-s / 2) ^ k *
            ((∏ p ∈ S, v p (hol G (π p) Y)) * (φ (hol G γ Y) - c))) (law G ι) :=
          integrable_compact _ (continuous_const.mul (hVc S))
        rw [← integral_const_mul, ← integral_sub hi1 hi2]
        apply abs_integral_law_le
        intro Y
        rw [← mul_assoc, ← hprody, ← sub_mul, abs_mul]
        have h1 := abs_prod_sub_prod_le S (fun p => f p (hol G (π p) Y))
          (fun p => -s * v p (hol G (π p) Y) / 2) ha0 hb0 hs0 hs (fun p _ => hyb p _) (fun p _ => hrb p _)
        rw [hSeq] at h1
        calc |∏ p ∈ S, f p (hol G (π p) Y) - ∏ p ∈ S, -s * v p (hol G (π p) Y) / 2| * |φ (hol G γ Y) - c|
            ≤ (|s| ^ (k + 1) * (a + b) ^ k) * (2 * Mφ) :=
              mul_le_mul h1 (hphic Y) (abs_nonneg _) (by positivity)
          _ = 2 * Mφ * |s| ^ (k + 1) * (a + b) ^ S.card := by rw [hSeq]; ring
      · rw [if_neg hSeq, sub_zero]
        apply abs_integral_law_le
        intro Y
        rw [abs_mul, Finset.abs_prod]
        have hgt : k + 1 ≤ S.card := by omega
        have h1 : ∏ p ∈ S, |f p (hol G (π p) Y)| ≤ |s| ^ (k + 1) * (a + b) ^ S.card := by
          calc ∏ p ∈ S, |f p (hol G (π p) Y)| ≤ ∏ _p ∈ S, |s| * a :=
                Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p _ => hfb p _
            _ = |s| ^ S.card * a ^ S.card := by rw [Finset.prod_const, mul_pow]
            _ ≤ |s| ^ (k + 1) * (a + b) ^ S.card :=
                mul_le_mul (pow_le_pow_of_le_one hs0 hs hgt)
                  (pow_le_pow_left₀ ha0 (le_add_of_nonneg_right hb0) _) (pow_nonneg ha0 _) (pow_nonneg hs0 _)
        calc (∏ p ∈ S, |f p (hol G (π p) Y)|) * |φ (hol G γ Y) - c|
            ≤ (|s| ^ (k + 1) * (a + b) ^ S.card) * (2 * Mφ) :=
              mul_le_mul h1 (hphic Y) (abs_nonneg _) (by positivity)
          _ = 2 * Mφ * |s| ^ (k + 1) * (a + b) ^ S.card := by ring
  -- the numerator
  have hsum : ∑ S ∈ (Finset.univ : Finset I).powerset, (a + b) ^ S.card = (1 + (a + b)) ^ n := by
    have h := Finset.prod_one_add (f := fun _ : I => a + b) (Finset.univ : Finset I)
    simp only [Finset.prod_const, Finset.card_univ] at h
    rw [hn, h]
  have hN : |(∫ Y, E Y * (φ (hol G γ Y) - c) ∂(law G ι))
      - (-s / 2) ^ k * ∑ S ∈ (Finset.univ : Finset I).powersetCard k,
          ∫ Y, (∏ p ∈ S, v p (hol G (π p) Y)) * (φ (hol G γ Y) - c) ∂(law G ι)|
      ≤ 2 * Mφ * |s| ^ (k + 1) * (1 + (a + b)) ^ n := by
    have e1 : (fun Y : ι → G.El => E Y * (φ (hol G γ Y) - c))
        = fun Y => ∑ S ∈ (Finset.univ : Finset I).powerset,
            (∏ p ∈ S, f p (hol G (π p) Y)) * (φ (hol G γ Y) - c) :=
      funext fun Y => by rw [hE Y, Finset.sum_mul]
    rw [e1, integral_finsetSum _ fun S _ => integrable_compact _ (hFc S), Finset.powersetCard_eq_filter,
      Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp_rw [mul_ite, mul_zero]
    calc |∑ S ∈ (Finset.univ : Finset I).powerset,
            ((∫ Y, (∏ p ∈ S, f p (hol G (π p) Y)) * (φ (hol G γ Y) - c) ∂(law G ι))
              - (if S.card = k then (-s / 2) ^ k *
                ∫ Y, (∏ p ∈ S, v p (hol G (π p) Y)) * (φ (hol G γ Y) - c) ∂(law G ι) else 0))|
        ≤ ∑ S ∈ (Finset.univ : Finset I).powerset, 2 * Mφ * |s| ^ (k + 1) * (a + b) ^ S.card :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => hdiff S)
      _ = 2 * Mφ * |s| ^ (k + 1) * (1 + (a + b)) ^ n := by rw [← Finset.mul_sum, hsum]
  -- the coefficient is bounded
  have hAb : |∑ S ∈ (Finset.univ : Finset I).powersetCard k,
      ∫ Y, (∏ p ∈ S, v p (hol G (π p) Y)) * (φ (hol G γ Y) - c) ∂(law G ι)| ≤ 2 * Mφ * (1 + M) ^ n := by
    have hsumM : ∑ S ∈ (Finset.univ : Finset I).powerset, M ^ S.card = (1 + M) ^ n := by
      have h := Finset.prod_one_add (f := fun _ : I => M) (Finset.univ : Finset I)
      simp only [Finset.prod_const, Finset.card_univ] at h
      rw [hn, h]
    calc _ ≤ ∑ S ∈ (Finset.univ : Finset I).powersetCard k,
            |∫ Y, (∏ p ∈ S, v p (hol G (π p) Y)) * (φ (hol G γ Y) - c) ∂(law G ι)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S ∈ (Finset.univ : Finset I).powersetCard k, 2 * Mφ * M ^ S.card := by
          refine Finset.sum_le_sum fun S _ => abs_integral_law_le G fun Y => ?_
          rw [abs_mul, Finset.abs_prod]
          have h1 : ∏ p ∈ S, |v p (hol G (π p) Y)| ≤ M ^ S.card := by
            rw [← Finset.prod_const]
            exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p _ => hM p _
          calc (∏ p ∈ S, |v p (hol G (π p) Y)|) * |φ (hol G γ Y) - c| ≤ M ^ S.card * (2 * Mφ) :=
                mul_le_mul h1 (hphic Y) (abs_nonneg _) (pow_nonneg hM0 _)
            _ = 2 * Mφ * M ^ S.card := by ring
      _ ≤ ∑ S ∈ (Finset.univ : Finset I).powerset, 2 * Mφ * M ^ S.card :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun S hS => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hS).1) fun _ _ _ =>
            mul_nonneg (by linarith) (pow_nonneg hM0 _)
      _ = 2 * Mφ * (1 + M) ^ n := by rw [← Finset.mul_sum, hsumM]
  -- the denominator
  have hVb : ∀ Y : ι → G.El, |-s * (∑ p, v p (hol G (π p) Y)) / 2| ≤ |s| * (n * M / 2) := by
    intro Y
    have h1 : |∑ p, v p (hol G (π p) Y)| ≤ n * M := by
      calc |∑ p, v p (hol G (π p) Y)| ≤ ∑ p, |v p (hol G (π p) Y)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ (Finset.univ : Finset I).card • M := Finset.sum_le_card_nsmul _ _ _ fun p _ => hM p _
        _ = n * M := by rw [nsmul_eq_mul, Finset.card_univ, hn]
    rw [abs_div, abs_mul, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have := mul_le_mul_of_nonneg_left h1 hs0
    linarith
  have hnM : 0 ≤ (n : ℝ) * M := mul_nonneg (Nat.cast_nonneg _) hM0
  have hEge : ∀ Y : ι → G.El, Real.exp (-(n * M / 2)) ≤ E Y := by
    intro Y
    rw [hEdef]
    refine Real.exp_le_exp.mpr ?_
    have h2 := (abs_le.mp ((hVb Y).trans (by nlinarith : |s| * (n * M / 2) ≤ n * M / 2))).1
    linarith
  have hD0 : Real.exp (-(n * M / 2)) ≤ ∫ Y, E Y ∂(law G ι) := by
    calc Real.exp (-(n * M / 2)) = ∫ _Y : ι → G.El, Real.exp (-(n * M / 2)) ∂(law G ι) :=
          (integral_const_law G _).symm
      _ ≤ ∫ Y, E Y ∂(law G ι) := integral_mono (integrable_const _) (integrable_compact _ hEc) hEge
  have hDpos : 0 < ∫ Y, E Y ∂(law G ι) := lt_of_lt_of_le (Real.exp_pos _) hD0
  have hD1 : |1 - ∫ Y, E Y ∂(law G ι)| ≤ |s| * (n * M / 2 * Real.exp (n * M / 2)) := by
    have e : (1 : ℝ) - ∫ Y, E Y ∂(law G ι) = ∫ Y, (1 - E Y) ∂(law G ι) := by
      rw [integral_sub (integrable_const _) (integrable_compact _ hEc), integral_const_law]
    rw [e]
    apply abs_integral_law_le
    intro Y
    rw [abs_sub_comm, hEdef]
    refine (abs_exp_sub_one_le _).trans ?_
    have hV' : |-s * (∑ p, v p (hol G (π p) Y)) / 2| ≤ n * M / 2 := (hVb Y).trans (by nlinarith)
    calc |-s * (∑ p, v p (hol G (π p) Y)) / 2| * Real.exp |-s * (∑ p, v p (hol G (π p) Y)) / 2|
        ≤ (|s| * (n * M / 2)) * Real.exp (n * M / 2) :=
          mul_le_mul (hVb Y) (Real.exp_le_exp.mpr hV') (Real.exp_pos _).le (by positivity)
      _ = |s| * (n * M / 2 * Real.exp (n * M / 2)) := by ring
  -- together
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = ∑ S ∈ (Finset.univ : Finset I).powersetCard k,
      ∫ Y, (∏ p ∈ S, v p (hol G (π p) Y)) * (φ (hol G γ Y) - c) ∂(law G ι) := ⟨_, rfl⟩
  rw [← hAdef] at hN hAb ⊢
  have i1 : Integrable (fun Y : ι → G.El => E Y * φ (hol G γ Y)) (law G ι) :=
    integrable_compact _ (hEc.mul hwc)
  have i2 : Integrable (fun Y : ι → G.El => c * E Y) (law G ι) :=
    integrable_compact _ (continuous_const.mul hEc)
  have eN : ∫ Y, E Y * (φ (hol G γ Y) - c) ∂(law G ι)
      = (∫ Y, E Y * φ (hol G γ Y) ∂(law G ι)) - c * ∫ Y, E Y ∂(law G ι) := by
    have e2 : (fun Y : ι → G.El => E Y * (φ (hol G γ Y) - c))
        = fun Y => E Y * φ (hol G γ Y) - c * E Y := funext fun Y => by ring
    rw [e2, integral_sub i1 i2, integral_const_mul]
  have et : tilt G 0 s (fun Y => ∑ p, v p (hol G (π p) Y)) (fun Y => φ (hol G γ Y)) X
      = (∫ Y, E Y * φ (hol G γ Y) ∂(law G ι)) / ∫ Y, E Y ∂(law G ι) := by
    unfold tilt
    rw [kinStep_zero, kinStep_zero, hEdef]
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = ∫ Y, E Y * (φ (hol G γ Y) - c) ∂(law G ι) := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = ∫ Y, E Y ∂(law G ι) := ⟨_, rfl⟩
  rw [← hNdef] at hN eN
  rw [← hDdef] at hD0 hDpos hD1 eN
  rw [← hDdef] at et
  have key : tilt G 0 s (fun Y => ∑ p, v p (hol G (π p) Y)) (fun Y => φ (hol G γ Y)) X - c - (-s / 2) ^ k * A
      = ((N - (-s / 2) ^ k * A) + (-s / 2) ^ k * A * (1 - D)) / D := by
    rw [et]
    have hE' : (∫ Y, E Y * φ (hol G γ Y) ∂(law G ι)) = N + c * D := by rw [eN]; ring
    rw [hE']
    field_simp
    ring
  rw [key, abs_div, abs_of_pos hDpos, div_le_iff₀ hDpos]
  have hsk : |(-s / 2) ^ k| ≤ |s| ^ k := by
    rw [abs_pow, abs_div, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hbound : |(N - (-s / 2) ^ k * A) + (-s / 2) ^ k * A * (1 - D)|
      ≤ 2 * Mφ * ((1 + (a + b)) ^ n + (1 + M) ^ n * (n * M / 2 * Real.exp (n * M / 2))) * |s| ^ (k + 1) := by
    calc |(N - (-s / 2) ^ k * A) + (-s / 2) ^ k * A * (1 - D)|
        ≤ |N - (-s / 2) ^ k * A| + |(-s / 2) ^ k| * |A| * |1 - D| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ 2 * Mφ * |s| ^ (k + 1) * (1 + (a + b)) ^ n
          + |s| ^ k * (2 * Mφ * (1 + M) ^ n) * (|s| * (n * M / 2 * Real.exp (n * M / 2))) := by
          gcongr
      _ = 2 * Mφ * ((1 + (a + b)) ^ n + (1 + M) ^ n * (n * M / 2 * Real.exp (n * M / 2))) * |s| ^ (k + 1) := by
          ring
  calc |(N - (-s / 2) ^ k * A) + (-s / 2) ^ k * A * (1 - D)|
      ≤ 2 * Mφ * ((1 + (a + b)) ^ n + (1 + M) ^ n * (n * M / 2 * Real.exp (n * M / 2))) * |s| ^ (k + 1) :=
        hbound
    _ = (2 * Mφ * ((1 + (a + b)) ^ n + (1 + M) ^ n * (n * M / 2 * Real.exp (n * M / 2)))
          * Real.exp (n * M / 2) * |s| ^ (k + 1)) * Real.exp (-(n * M / 2)) := by
        have h1 : Real.exp (n * M / 2) * Real.exp (-(n * M / 2)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        calc _ = 2 * Mφ * ((1 + (a + b)) ^ n + (1 + M) ^ n * (n * M / 2 * Real.exp (n * M / 2)))
                * |s| ^ (k + 1) * (Real.exp (n * M / 2) * Real.exp (-(n * M / 2))) := by rw [h1]; ring
          _ = _ := by ring
    _ ≤ (2 * Mφ * ((1 + (a + b)) ^ n + (1 + M) ^ n * (n * M / 2 * Real.exp (n * M / 2)))
          * Real.exp (n * M / 2) * |s| ^ (k + 1)) * D :=
        mul_le_mul_of_nonneg_left hD0 (by positivity)

/-! ### The coarse loop of `1 + i + j` in a finite region -/

section region

open YangMills.HalfBlock

variable (L : Finset Link) (F : Finset Face) (hF : ∀ f ∈ F, ∀ r ∈ faceWord f, r.1 ∈ L)

/-- **The term of order seven of the coarse plaquette.** On a finite set `L` of links of `ℤ⁴` containing the coarse
loop of `1 + i + j`, with one coupling `s` on every plaquette of a finite set `F` of plaquettes of `L`, `|v_p| ≤ M`,
`|φ| ≤ Mφ`, `|s| ≤ 1`, `|s| M ≤ 2`: the tilted mean is `∫ φ + (−s/2)⁷ · termA` up to `K |s|⁸`. -/
theorem coarse_seven_term (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L)
    (v : {f : Face // f ∈ F} → G.El → ℝ) (hv : ∀ p, Continuous (v p)) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ p y, |v p y| ≤ M) {φ : G.El → ℝ} (hφ : Continuous φ) {Mφ : ℝ} (hMφ : ∀ y, |φ y| ≤ Mφ)
    {s : ℝ} (hs : |s| ≤ 1) (hsM : |s| * M ≤ 2) (X : {u : Link // u ∈ L} → G.El) :
    |tilt G 0 s (fun Y => ∑ p, v p (hol G (regionWord L F hF p) Y))
        (fun Y => φ (hol G (restrictWord L (coarseLoop k) hk) Y)) X - ∫ y, φ y ∂G.probHaar
        - (-s / 2) ^ 7 * termA G v (regionWord L F hF) φ (restrictWord L (coarseLoop k) hk) 7|
      ≤ 2 * Mφ * ((1 + (M / 2 * Real.exp (M / 2) + M ^ 2 / 4)) ^ F.card
          + (1 + M) ^ F.card * (F.card * M / 2 * Real.exp (F.card * M / 2)))
        * Real.exp (F.card * M / 2) * |s| ^ 8 := by
  have h := abs_tilt_sub_term_le G v hv hM0 hM (regionWord L F hF) (regionWord_nodup L F hF) hφ hMφ _
    (restrictWord_nodup L hk (coarseLoop_nodup k)) 7 (seven_le_card_region L F hF k hk) hs hsM X
  rwa [Fintype.card_coe] at h

/-- **Every set of seven plaquettes with a term is a Fano surface.** A set of seven plaquettes of the region whose
integral in `termA` is not zero is, in `ℤ⁴`, one of the nineteen closed sets of `ClosedSeven.closedSeven`, each of
which carries the thesis's Fano plane (`ClosedSeven.closedSeven_fano`). -/
theorem coarse_term_fano (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L)
    (v : {f : Face // f ∈ F} → G.El → ℝ) (hv : ∀ p, Continuous (v p)) {φ : G.El → ℝ} (hφ : Continuous φ)
    (S : Finset {f : Face // f ∈ F}) (hS7 : S.card = 7)
    (hS : ∫ Y, (∏ p ∈ S, v p (hol G (regionWord L F hF p) Y))
        * (φ (hol G (restrictWord L (coarseLoop k) hk) Y) - ∫ y, φ y ∂G.probHaar)
        ∂(law G {u : Link // u ∈ L}) ≠ 0) :
    ∃ Lst ∈ ClosedSeven.closedSeven k, Lst.toFinset = S.map (Function.Embedding.subtype _) := by
  classical
  have hcl : ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S := by
    by_contra hcl
    apply hS
    exact integral_prod_mul_sub G (regionWord L F hF) (regionWord_nodup L F hF) v hv hφ _
      (restrictWord_nodup L hk (coarseLoop_nodup k)) S fun C hC hclC => by
        have h1 := seven_le_card_region L F hF k hk C hclC
        have h2 := Finset.card_le_card hC
        have hCS : C = S := Finset.eq_of_subset_of_card_le hC (by omega)
        exact hcl (hCS ▸ hclC)
  have hZ := closedOn_region L F hF hk S hcl
  have hcard : (S.map (Function.Embedding.subtype _)).card = 7 := by rw [Finset.card_map, hS7]
  exact ClosedSeven.closed_seven_eq k _ hZ hcard

end region

end YangMills.SevenTerm
