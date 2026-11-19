import YMGap.SevenTree

/-!
# The term of order seven, uniformly in the volume, with optimised constants (2026-11-18)

## Where this comes from

Tom, 2026-11-18: "now optimise the constants".

`YMGap/SevenTree.lean` has the order-seven expansion of the coarse plaquette uniformly in the volume by the cluster
induction, with radius `1/452` and constant `≈ 4.3 · 10²¹`. This file sharpens it.

## The changes

* **Only the closed sets of seven count at order seven.** A linked set of seven plaquettes that is not closed has no
  closed subset, so both its term and its part of `termA` vanish; there are at most five closed sets of seven on each
  coarse loop (`ClosedSeven.closedSeven_length`). The sets of seven are no longer paid through the tree sum
  (`μ^{−7} θ^T`).
* **The Wilson price centred**: `price − 1 = −ret ∈ [−1, 1]`, so `M = 1` instead of `2`; the tilt and `termA` do not
  change (`SevenTree.tilt_shift`, `termA_sub_const`).
* **The activities bounded by `|s| M e^{|s| M}`** with `e^{|s| M} ≤ 60/59`, not `e`.
* **The best `θ`, `μ` for the tail**: `θ = 1 + x`, `μ = x/(1 + x)^κ` minimise `μ^{−8} θ^T`, at `x = 8/(8κ + T − 8) = 1/28`.
* **`|φ − ∫ φ| ≤ Mψ`** in place of `2 Mφ` (`1` for `ret`, of mean zero), and the product difference bounded by
  `(a + b)^n − a^n` (`prod_sub_prod_le`), not `σ^{n+1} (α + β)^n`.

## What is here

* `pow_succ_sub_pow_le`, **`prod_sub_prod_le`**; **`termA_sub_const`**.
* **`abs_tilt_sub_term_le_opt`**: with `N` closed sets of `k`, `T` touching plaquettes, `κ` neighbours,
  `|φ − ∫ φ| ≤ Mψ`, any `θ ≥ 1`, `μ > 0` with `1 + μ θ^κ ≤ θ`, `|s| M ≤ 1` and `e^{|s| M} − 1 ≤ μ`:
  `|⟨φ⟩_s − ∫ φ − (−s/2)^k termA| ≤ N Mψ (|s|^k ((M + |s| M²)^k − M^k) + (|s| M/2)^k |s| M m e^{|s| M m})
  + Mψ ((e^{|s| M} − 1)/μ)^{k+1} θ^T`, `m = k + T + k(κ + 1)`.
* In a finite region of `ℤ⁴`: **`card_closed_le`** (at most five closed sets of seven), `exp_le_small`, `Kopt`;
  **`coarse_seven_term_opt`** (`|v| ≤ 1`, `|s| ≤ 1/60`); **`coarse_loop_seven_opt_of`**, `_su` (`SU(N)`, `N ≥ 3`),
  `_su2`, `_u` (`U(N)`, `N ≥ 1`): the tilted mean of `ret` on the coarse loop is `(s/2)⁷ · #(closed sets) · c` up to
  `Kopt 1 · |s|⁸`.

## The constants

For the coarse loop with the Wilson price: radius `|s| ≤ 1/60 ≈ 1.7 · 10⁻²` (`SevenTree`: `1/452`; `SevenUniform`:
`4.9 · 10⁻¹⁶`) and `Kopt 1 ≈ 1.48 · 10¹⁵` (`SevenTree`: `4.3 · 10²¹`; `SevenUniform`: `4.3 · 10¹⁵⁵`). The sets of seven
now contribute `≈ 420`; the rest is the tail, `((60/59)/μ)⁸ (29/28)⁷² ≈ 1.48 · 10¹⁵` with `μ = (1/28)(28/29)²⁰ ≈ 0.0177`.
The order-seven term dominates the remainder for `|s|` below `≈ 3.2 · 10⁻²²` (`SU(2)`), `8.6 · 10⁻²⁷` (`SU(3)`),
`4.1 · 10⁻²⁰` (`U(1)`).

## What is not here

* **The tail is the whole constant.** It counts every linked set of eight or more plaquettes, although only those
  that hold a closed set have a term; using that would need the closed sets of eight and more (done since:
  `ClosedEight`, `SevenClosedTail`: `|s|⁸` coefficient `≈ 5.5 · 10⁵`, the rest at `|s|⁹`). `T = 72` is the
  per-link bound, not the exact number of plaquettes on each coarse loop (which is smaller, and would lower
  `θ^T` and move the best `θ`).
* The Haar kinetic law only (zero temporal coupling); one half-step; no infinite-volume limit is stated.
* Nothing on the levels below their reference coupling, nor on `WordLossContraction`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.SevenOpt

open MeasureTheory YM Function Relation
open YangMills.LatticeLetter YangMills.KineticDoeblin YangMills.SliceTensor YangMills.WordHolonomy
open YangMills.WordHalfStep YangMills.SpatialFirstOrder YangMills.SpatialCluster YangMills.SpatialClosedSet
open YangMills.SevenTerm YangMills.SevenUniform YangMills.SevenTree
open scoped BigOperators

/-! ### Two inequalities -/

/-- `(a + b)^{n+1} − a^{n+1} ≤ (n + 1) b (a + b)^n` for `a, b ≥ 0`. -/
lemma pow_succ_sub_pow_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (a + b) ^ (n + 1) - a ^ (n + 1) ≤ (n + 1) * b * (a + b) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hab : 0 ≤ a + b := by linarith
    have e : (a + b) ^ (n + 1 + 1) - a ^ (n + 1 + 1)
        = (a + b) * ((a + b) ^ (n + 1) - a ^ (n + 1)) + b * a ^ (n + 1) := by ring
    rw [e]
    have h1 : a ^ (n + 1) ≤ (a + b) ^ (n + 1) := pow_le_pow_left₀ ha (by linarith) _
    calc (a + b) * ((a + b) ^ (n + 1) - a ^ (n + 1)) + b * a ^ (n + 1)
        ≤ (a + b) * ((n + 1) * b * (a + b) ^ n) + b * (a + b) ^ (n + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left ih hab) (mul_le_mul_of_nonneg_left h1 hb)
      _ = ((n + 1 : ℕ) + 1) * b * (a + b) ^ (n + 1) := by push_cast; ring

/-- **A product of factors each between `x_p` and `x_p + b`, with `0 ≤ x_p ≤ a`**: `0 ≤ ∏ g − ∏ x ≤ (a + b)^n − a^n`. -/
lemma prod_sub_prod_le {J : Type*} [DecidableEq J] (S : Finset J) (g x : J → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hx : ∀ p ∈ S, 0 ≤ x p ∧ x p ≤ a) (hg : ∀ p ∈ S, x p ≤ g p ∧ g p ≤ x p + b) :
    0 ≤ ∏ p ∈ S, g p - ∏ p ∈ S, x p ∧ ∏ p ∈ S, g p - ∏ p ∈ S, x p ≤ (a + b) ^ S.card - a ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert q S hq ih =>
    have hx' : ∀ p ∈ S, 0 ≤ x p ∧ x p ≤ a := fun p hp => hx p (Finset.mem_insert_of_mem hp)
    have hg' : ∀ p ∈ S, x p ≤ g p ∧ g p ≤ x p + b := fun p hp => hg p (Finset.mem_insert_of_mem hp)
    obtain ⟨h1, h2⟩ := ih hx' hg'
    obtain ⟨hxq0, hxqa⟩ := hx q (Finset.mem_insert_self _ _)
    obtain ⟨hgq1, hgq2⟩ := hg q (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert hq, Finset.prod_insert hq, Finset.card_insert_of_notMem hq]
    have hX0 : 0 ≤ ∏ p ∈ S, x p := Finset.prod_nonneg fun p hp => (hx' p hp).1
    have hXa : ∏ p ∈ S, x p ≤ a ^ S.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun p hp => (hx' p hp).1) fun p hp => (hx' p hp).2
    obtain ⟨X, hXdef⟩ : ∃ X, X = ∏ p ∈ S, x p := ⟨_, rfl⟩
    obtain ⟨Gp, hGdef⟩ : ∃ Gp, Gp = ∏ p ∈ S, g p := ⟨_, rfl⟩
    rw [← hXdef] at hX0 hXa h1 h2 ⊢
    rw [← hGdef] at h1 h2 ⊢
    have hG : Gp ≤ (a + b) ^ S.card := by linarith
    have hab : 0 ≤ a + b := by linarith
    have e : g q * Gp - x q * X = (g q - x q) * Gp + x q * (Gp - X) := by ring
    rw [e]
    constructor
    · exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg hxq0 h1)
    · calc (g q - x q) * Gp + x q * (Gp - X) ≤ b * (a + b) ^ S.card + a * ((a + b) ^ S.card - a ^ S.card) :=
            add_le_add (mul_le_mul (by linarith) hG (by linarith) hb) (mul_le_mul hxqa h2 h1 ha)
        _ = (a + b) ^ (S.card + 1) - a ^ (S.card + 1) := by ring

/-! ### A constant shift of the potential does not change the coefficient -/

section shift

variable (G : Gauge) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **`termA` does not change when a constant is taken from every plaquette's potential.** -/
theorem termA_sub_const {I : Type*} [Fintype I] (v : I → G.El → ℝ) (hv : ∀ p, Continuous (v p))
    (π : I → List (ι × Bool)) (hπ : ∀ p, ((π p).map Prod.fst).Nodup) {φ : G.El → ℝ} (hφ : Continuous φ)
    (γ : List (ι × Bool)) (hγ : (γ.map Prod.fst).Nodup) (k : ℕ)
    (hk : ∀ C : Finset I, ClosedOn π γ C → k ≤ C.card) (a : ℝ) :
    termA G (fun p y => v p y - a) π φ γ k = termA G v π φ γ k := by
  unfold termA
  refine Finset.sum_congr rfl fun S hS => ?_
  have h := integral_prod_add_const G π hπ v hv hφ γ hγ k hk (-a) S (Finset.mem_powersetCard.mp hS).2
  simp only [sub_eq_add_neg] at h ⊢
  exact h

end shift

/-! ### The optimised bound -/

section opt

open Classical

variable (G : Gauge) {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 2000000 in
/-- **The term of order `k`, uniformly in the volume, with the closed sets counted.** If every closed set on the
word has at least `k` plaquettes, at most `N` of the sets of `k` are closed, at most `T` plaquettes touch the word and
every plaquette meets at most `κ` others, `|φ − ∫ φ| ≤ Mψ`, `1 + μ θ^κ ≤ θ`, `|s| M ≤ 1` and `e^{|s| M} − 1 ≤ μ`, then
with `m = k + T + k (κ + 1)`:

  `|⟨φ(hol γ)⟩_s − ∫ φ − (−s/2)^k termA|`
    `≤ N Mψ (|s|^k ((M + |s| M²)^k − M^k) + (|s| M/2)^k |s| M m e^{|s| M m}) + Mψ ((e^{|s| M} − 1)/μ)^{k+1} θ^T`. -/
theorem abs_tilt_sub_term_le_opt {I : Type*} [Fintype I] (v : I → G.El → ℝ)
    (hv : ∀ p, Continuous (v p)) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ p y, |v p y| ≤ M)
    (π : I → List (ι × Bool)) (hπ : ∀ p, ((π p).map Prod.fst).Nodup) {φ : G.El → ℝ} (hφ : Continuous φ)
    {Mψ : ℝ} (hψ : ∀ y, |φ y - ∫ y, φ y ∂G.probHaar| ≤ Mψ) (γ : List (ι × Bool)) (hγ : (γ.map Prod.fst).Nodup)
    (k : ℕ) (hk : ∀ C : Finset I, ClosedOn π γ C → k ≤ C.card) {N : ℕ}
    (hN : (((Finset.univ : Finset I).powersetCard k).filter (ClosedOn π γ)).card ≤ N) {T κ : ℕ}
    (hT : (Finset.univ.filter fun q => Touch π γ q).card ≤ T)
    (hκ : ∀ p, (Finset.univ.filter fun q => q ≠ p ∧ Adj π p q).card ≤ κ)
    {θ μ : ℝ} (hθ : 1 ≤ θ) (hμ : 0 < μ) (hstep : 1 + μ * θ ^ κ ≤ θ)
    {s : ℝ} (hsM : |s| * M ≤ 1) (hδμ : Real.exp (|s| * M) - 1 ≤ μ) (X : ι → G.El) :
    |tilt G 0 s (fun Y => ∑ p, v p (hol G (π p) Y)) (fun Y => φ (hol G γ Y)) X - ∫ y, φ y ∂G.probHaar
        - (-s / 2) ^ k * termA G v π φ γ k|
      ≤ N * Mψ * (|s| ^ k * ((M + |s| * M ^ 2) ^ k - M ^ k)
          + (|s| * M / 2) ^ k * (|s| * M * (k + T + k * (κ + 1)) * Real.exp (|s| * M * (k + T + k * (κ + 1)))))
        + Mψ * ((Real.exp (|s| * M) - 1) / μ) ^ (k + 1) * θ ^ T := by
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
          + Mψ * (δ / μ) ^ (k + 1) * (μ ^ K.card * (Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ)) := by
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
    have hT0 : 0 ≤ Mψ * (δ / μ) ^ (k + 1) * (μ ^ K.card * ρ) :=
      mul_nonneg (mul_nonneg hMψ0 (pow_nonneg hq0 _)) (mul_nonneg (pow_nonneg hμ.le _) hρ0)
    have hI0 : 0 ≤ (if K.card = k ∧ ClosedOn π γ K then A else 0) := by split_ifs <;> simp [hA0]
    rcases lt_trichotomy K.card k with hlt' | heq | hgt
    · rw [h0 (hlt K hlt'), zero_mul, if_neg (by omega), sub_zero, abs_zero]
      exact add_nonneg hI0 hT0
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
          _ ≤ A + Mψ * (δ / μ) ^ (k + 1) * (μ ^ K.card * ρ) := le_add_of_nonneg_right hT0
      · rw [if_neg (fun h => hcl h.2), h0 (hnc K heq.le hcl), hY (hnc K heq.le hcl), zero_mul, sub_zero,
          abs_zero, zero_add]
        exact hT0
    · rw [if_neg (by omega), if_neg (by omega), sub_zero, abs_mul, abs_of_nonneg hρ0, zero_add]
      have hpow : δ ^ K.card = (δ / μ) ^ K.card * μ ^ K.card := by
        rw [← mul_pow, div_mul_cancel₀ _ hμ.ne']
      have hle : (δ / μ) ^ K.card ≤ (δ / μ) ^ (k + 1) := pow_le_pow_of_le_one hq0 hq1 (by omega)
      calc |w| * ρ ≤ Mψ * δ ^ K.card * ρ := mul_le_mul_of_nonneg_right hw hρ0
        _ = Mψ * (δ / μ) ^ K.card * (μ ^ K.card * ρ) := by rw [hpow]; ring
        _ ≤ Mψ * (δ / μ) ^ (k + 1) * (μ ^ K.card * ρ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hMψ0)
              (mul_nonneg (pow_nonneg hμ.le _) hρ0)
  -- the sum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hK).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcount : (((linked (π := π) (γ := γ)).filter fun K => K.card = k ∧ ClosedOn π γ K).card : ℝ) ≤ N := by
    have h : ((linked (π := π) (γ := γ)).filter fun K => K.card = k ∧ ClosedOn π γ K).card
        ≤ (((Finset.univ : Finset I).powersetCard k).filter (ClosedOn π γ)).card := by
      refine Finset.card_le_card fun K hK => ?_
      obtain ⟨-, hKk, hKc⟩ := Finset.mem_filter.mp hK
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hKk⟩, hKc⟩
    exact_mod_cast h.trans hN
  calc (((linked (π := π) (γ := γ)).filter fun K => K.card = k ∧ ClosedOn π γ K).card : ℝ) * A
        + Mψ * (δ / μ) ^ (k + 1) * ∑ K ∈ linked (π := π) (γ := γ),
          μ ^ K.card * (Zp G v' π s (Qset π γ K) / Zp G v' π s Finset.univ)
      ≤ N * A + Mψ * (δ / μ) ^ (k + 1) * θ ^ T :=
        add_le_add (mul_le_mul_of_nonneg_right hcount hA0)
          (mul_le_mul_of_nonneg_left hS (mul_nonneg hMψ0 (pow_nonneg hq0 _)))
    _ = _ := by rw [hA]; ring

end opt

/-! ### The coarse plaquette of `1 + i + j` in a finite region of `ℤ⁴` -/

section region

open Classical

variable (G : Gauge) (L : Finset Link) (F : Finset Face) (hF : ∀ f ∈ F, ∀ r ∈ faceWord f, r.1 ∈ L)

/-- **At most five closed sets of seven** on a coarse loop in a region: each is one of `ClosedSeven.closedSeven k`
(2, 2, 3, 5, 2, 5 in the six planes). -/
lemma card_closed_le (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) :
    (((Finset.univ : Finset {f : Face // f ∈ F}).powersetCard 7).filter
      (ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk))).card ≤ 5 := by
  refine (Finset.card_le_card_of_injOn (fun C => C.map (Function.Embedding.subtype _))
    (t := ((ClosedSeven.closedSeven k).map List.toFinset).toFinset) ?_ ?_).trans ?_
  · intro C hC
    obtain ⟨hC7, hcl⟩ := Finset.mem_filter.mp hC
    have h7 := (Finset.mem_powersetCard.mp hC7).2
    obtain ⟨Lst, hL, hLeq⟩ := ClosedSeven.closed_seven_eq k _ (closedOn_region L F hF hk C hcl)
      (by rw [Finset.card_map, h7])
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨Lst, hL, hLeq⟩)
  · intro C _ C' _ h
    exact Finset.map_injective _ h
  · refine (List.toFinset_card_le _).trans ?_
    rw [List.length_map, ClosedSeven.closedSeven_length]
    fin_cases k <;> simp

omit G in
lemma exp_le_small {x : ℝ} (_hx0 : 0 ≤ x) (hx : x ≤ 1 / 60) : Real.exp x ≤ 60 / 59 := by
  have h := Real.add_one_le_exp (-x)
  have hpos := Real.exp_pos x
  have he : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h2 : (-x + 1) * Real.exp x ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h hpos.le
    linarith
  have h3 : 59 / 60 * Real.exp x ≤ (-x + 1) * Real.exp x := mul_le_mul_of_nonneg_right (by linarith) hpos.le
  linarith

/-- **The optimised constant**: `Mψ (5 (7 (61/60)⁶ + 2⁻⁷ · 226 · e^{226/60}) + ((60/59)/μ)⁸ (29/28)⁷²)`,
`μ = (1/28)(28/29)²⁰`. -/
def Kopt (Mψ : ℝ) : ℝ := Mψ * (5 * (7 * (61 / 60) ^ 6 + (1 / 2) ^ 7 * 226 * Real.exp (226 / 60))
    + ((60 / 59) / ((1 / 28) * (28 / 29) ^ 20)) ^ 8 * (29 / 28) ^ 72)

/-- **The term of order seven of the coarse plaquette, uniformly in the volume, with optimised constants.** On any
finite set `L` of links of `ℤ⁴` holding the coarse loop of `1 + i + j`, with one coupling `s` on every plaquette of
any finite set `F` of plaquettes of `L`, `|v_p| ≤ 1`, `|φ − ∫ φ| ≤ Mψ` and `|s| ≤ 1/60`: the tilted mean is
`∫ φ + (−s/2)⁷ · termA` up to `Kopt Mψ · |s|⁸`. -/
theorem coarse_seven_term_opt (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L)
    (v : {f : Face // f ∈ F} → G.El → ℝ) (hv : ∀ p, Continuous (v p)) (hM : ∀ p y, |v p y| ≤ 1)
    {φ : G.El → ℝ} (hφ : Continuous φ) {Mψ : ℝ} (hψ : ∀ y, |φ y - ∫ y, φ y ∂G.probHaar| ≤ Mψ)
    {s : ℝ} (hs : |s| ≤ 1 / 60) (X : {u : Link // u ∈ L} → G.El) :
    |tilt G 0 s (fun Y => ∑ p, v p (hol G (regionWord L F hF p) Y))
        (fun Y => φ (hol G (restrictWord L (coarseLoop k) hk) Y)) X - ∫ y, φ y ∂G.probHaar
        - (-s / 2) ^ 7 * termA G v (regionWord L F hF) φ (restrictWord L (coarseLoop k) hk) 7|
      ≤ Kopt Mψ * |s| ^ 8 := by
  have hs0 := abs_nonneg s
  have hMψ0 : 0 ≤ Mψ := le_trans (abs_nonneg _) (hψ 1)
  have hexp : Real.exp |s| ≤ 60 / 59 := exp_le_small hs0 hs
  have hδ : Real.exp |s| - 1 ≤ |s| * (60 / 59) := by
    have h := abs_exp_sub_one_le |s|
    rw [abs_of_nonneg hs0] at h
    calc Real.exp |s| - 1 ≤ |Real.exp |s| - 1| := le_abs_self _
      _ ≤ |s| * Real.exp |s| := h
      _ ≤ |s| * (60 / 59) := mul_le_mul_of_nonneg_left hexp hs0
  have hμ : (0 : ℝ) < (1 / 28) * (28 / 29) ^ 20 := by positivity
  have hμ59 : (1 / 59 : ℝ) ≤ (1 / 28) * (28 / 29) ^ 20 := by norm_num
  have hδμ : Real.exp (|s| * 1) - 1 ≤ (1 / 28) * (28 / 29) ^ 20 := by
    rw [mul_one]
    refine hδ.trans (le_trans ?_ hμ59)
    linarith
  have h := abs_tilt_sub_term_le_opt G v hv zero_le_one hM (regionWord L F hF) (regionWord_nodup L F hF) hφ hψ _
    (restrictWord_nodup L hk (coarseLoop_nodup k)) 7 (seven_le_card_region L F hF k hk) (card_closed_le L F hF k hk)
    (card_touch_le L F hF k hk) (fun p => by convert card_adj_ne_le L F hF p using 3)
    (θ := 29 / 28) (μ := (1 / 28) * (28 / 29) ^ 20) (by norm_num) hμ (by norm_num) (by linarith) hδμ X
  refine h.trans ?_
  have hc : ((7 : ℕ) : ℝ) + ((72 : ℕ) : ℝ) + ((7 : ℕ) : ℝ) * (((20 : ℕ) : ℝ) + 1) = 226 := by norm_num
  have h5 : ((5 : ℕ) : ℝ) = 5 := by norm_num
  rw [hc, h5, show (7 + 1 : ℕ) = 8 from rfl]
  simp only [one_pow, mul_one]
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
  have t2 : (|s| / 2) ^ 7 * (|s| * 226 * Real.exp (|s| * 226))
      ≤ (1 / 2) ^ 7 * 226 * Real.exp (226 / 60) * |s| ^ 8 := by
    have hE : Real.exp (|s| * 226) ≤ Real.exp (226 / 60) := Real.exp_le_exp.mpr (by linarith)
    calc (|s| / 2) ^ 7 * (|s| * 226 * Real.exp (|s| * 226))
        = (1 / 2) ^ 7 * 226 * |s| ^ 8 * Real.exp (|s| * 226) := by rw [div_pow]; ring
      _ ≤ (1 / 2) ^ 7 * 226 * |s| ^ 8 * Real.exp (226 / 60) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ = (1 / 2) ^ 7 * 226 * Real.exp (226 / 60) * |s| ^ 8 := by ring
  -- the larger sets
  have t3 : ((Real.exp |s| - 1) / ((1 / 28) * (28 / 29) ^ 20)) ^ 8 * (29 / 28) ^ 72
      ≤ ((60 / 59) / ((1 / 28) * (28 / 29) ^ 20)) ^ 8 * (29 / 28) ^ 72 * |s| ^ 8 := by
    have hq0 : 0 ≤ (Real.exp |s| - 1) / ((1 / 28) * (28 / 29) ^ 20) :=
      div_nonneg (by linarith [Real.one_le_exp hs0]) hμ.le
    have hq : (Real.exp |s| - 1) / ((1 / 28) * (28 / 29) ^ 20) ≤ |s| * ((60 / 59) / ((1 / 28) * (28 / 29) ^ 20)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hδ hμ.le
    calc ((Real.exp |s| - 1) / ((1 / 28) * (28 / 29) ^ 20)) ^ 8 * (29 / 28) ^ 72
        ≤ (|s| * ((60 / 59) / ((1 / 28) * (28 / 29) ^ 20))) ^ 8 * (29 / 28) ^ 72 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq0 hq 8) (by positivity)
      _ = ((60 / 59) / ((1 / 28) * (28 / 29) ^ 20)) ^ 8 * (29 / 28) ^ 72 * |s| ^ 8 := by rw [mul_pow]; ring
  calc 5 * Mψ * (|s| ^ 7 * ((1 + |s|) ^ 7 - 1) + (|s| / 2) ^ 7 * (|s| * 226 * Real.exp (|s| * 226)))
        + Mψ * ((Real.exp |s| - 1) / ((1 / 28) * (28 / 29) ^ 20)) ^ 8 * (29 / 28) ^ 72
      ≤ 5 * Mψ * (7 * (61 / 60) ^ 6 * |s| ^ 8 + (1 / 2) ^ 7 * 226 * Real.exp (226 / 60) * |s| ^ 8)
        + Mψ * (((60 / 59) / ((1 / 28) * (28 / 29) ^ 20)) ^ 8 * (29 / 28) ^ 72 * |s| ^ 8) := by
        rw [mul_assoc Mψ]
        exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add t1 t2) (by positivity))
          (mul_le_mul_of_nonneg_left t3 hMψ0)
    _ = Kopt Mψ * |s| ^ 8 := by unfold Kopt; ring

/-- **The coarse loop first moves at order seven, uniformly in the volume, with optimised constants**, for any
group, given the value `c` of every Fano sphere and the mean zero of `ret`: with the Wilson action on the plaquettes
of `F` and `|s| ≤ 1/60`, the tilted mean of `ret` on the coarse loop is `(s/2)⁷ · #(closed sets of seven) · c` up to
`Kopt 1 · |s|⁸`. The Wilson price is centred, `price − 1 = −ret`, so that `M = 1`. -/
theorem coarse_loop_seven_opt_of (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) (c : ℝ)
    (hsph : SevenNonzero.SphereValueIs G L k c) (hret : ∫ g, ret G g ∂G.probHaar = 0) {s : ℝ}
    (hs : |s| ≤ 1 / 60) (X : {u : Link // u ∈ L} → G.El) :
    |SpatialFirstOrder.tilt G 0 s (fun Y => ∑ p, G.price (hol G (regionWord L F hF p) Y))
        (fun Y => ret G (hol G (restrictWord L (coarseLoop k) hk) Y)) X
        - (s / 2) ^ 7 * (((Finset.univ : Finset {f : Face // f ∈ F}).powersetCard 7 |>.filter fun S =>
          ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S).card : ℝ) * c|
      ≤ Kopt 1 * |s| ^ 8 := by
  have hv : ∀ (p : {f : Face // f ∈ F}) (y : G.El), |G.price y - 1| ≤ 1 := fun _ y => by
    have h := ret_mem G y
    simp only [ret] at h
    exact abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩
  have hψ : ∀ y, |ret G y - ∫ y, ret G y ∂G.probHaar| ≤ 1 := fun y => by
    rw [hret, sub_zero]
    exact abs_le.mpr (ret_mem G y)
  have h := coarse_seven_term_opt G L F hF k hk (fun _ y => G.price y - 1)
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

/-- **For `SU(N)`, `N ≥ 3`, with optimised constants.** -/
theorem coarse_loop_seven_opt_su (n : ℕ) (hn : 2 ≤ n) (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) {s : ℝ}
    (hs : |s| ≤ 1 / 60) (X : {u : Link // u ∈ L} → (SpecialUnitary.suGauge n).El) :
    |SpatialFirstOrder.tilt (SpecialUnitary.suGauge n) 0 s
        (fun Y => ∑ p, (SpecialUnitary.suGauge n).price (hol (SpecialUnitary.suGauge n) (regionWord L F hF p) Y))
        (fun Y => ret (SpecialUnitary.suGauge n)
          (hol (SpecialUnitary.suGauge n) (restrictWord L (coarseLoop k) hk) Y)) X
        - (s / 2) ^ 7 * (((Finset.univ : Finset {f : Face // f ∈ F}).powersetCard 7 |>.filter fun S =>
          ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S).card : ℝ)
          * SevenNonzero.surfaceValue (SpecialUnitary.suGauge n)|
      ≤ Kopt 1 * |s| ^ 8 := by
  obtain ⟨z, ω, hz, hω, hω2⟩ := SevenNonzero.exists_central_su_sq n hn
  exact coarse_loop_seven_opt_of _ L F hF k hk _
    (SevenNonzero.sphereValueIs_center _ L (SpecialUnitary.scalarCommutant_suGauge n) hz hω hω2 k)
    (SevenNonzero.integral_ret_eq_zero _ hz (SevenNonzero.ne_one_of_sq_ne_one hω2)) hs X

/-- **For `SU(2)`, with optimised constants**: the value of a sphere is `(1/2)¹⁴`. -/
theorem coarse_loop_seven_opt_su2 (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) {s : ℝ} (hs : |s| ≤ 1 / 60)
    (X : {u : Link // u ∈ L} → (SpecialUnitary.suGauge 1).El) :
    |SpatialFirstOrder.tilt (SpecialUnitary.suGauge 1) 0 s
        (fun Y => ∑ p, (SpecialUnitary.suGauge 1).price (hol (SpecialUnitary.suGauge 1) (regionWord L F hF p) Y))
        (fun Y => ret (SpecialUnitary.suGauge 1)
          (hol (SpecialUnitary.suGauge 1) (restrictWord L (coarseLoop k) hk) Y)) X
        - (s / 2) ^ 7 * (((Finset.univ : Finset {f : Face // f ∈ F}).powersetCard 7 |>.filter fun S =>
          ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S).card : ℝ) * (1 / 2) ^ 14|
      ≤ Kopt 1 * |s| ^ 8 :=
  coarse_loop_seven_opt_of _ L F hF k hk _ (SevenNonzero.sphereValueIs_su2 L k) SevenNonzero.integral_ret_su2 hs X

/-- **For `U(N)`, `N ≥ 1`, with optimised constants.** -/
theorem coarse_loop_seven_opt_u (n : ℕ) (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) {s : ℝ}
    (hs : |s| ≤ 1 / 60) (X : {u : Link // u ∈ L} → (UnitaryCommutant.unitaryGauge n).El) :
    |SpatialFirstOrder.tilt (UnitaryCommutant.unitaryGauge n) 0 s
        (fun Y => ∑ p, (UnitaryCommutant.unitaryGauge n).price
          (hol (UnitaryCommutant.unitaryGauge n) (regionWord L F hF p) Y))
        (fun Y => ret (UnitaryCommutant.unitaryGauge n)
          (hol (UnitaryCommutant.unitaryGauge n) (restrictWord L (coarseLoop k) hk) Y)) X
        - (s / 2) ^ 7 * (((Finset.univ : Finset {f : Face // f ∈ F}).powersetCard 7 |>.filter fun S =>
          ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S).card : ℝ)
          * SevenNonzero.surfaceValue (UnitaryCommutant.unitaryGauge n)|
      ≤ Kopt 1 * |s| ^ 8 := by
  obtain ⟨z, ω, hz, hω, hω2⟩ := SevenNonzero.exists_central_unitary_sq n
  exact coarse_loop_seven_opt_of _ L F hF k hk _
    (SevenNonzero.sphereValueIs_center _ L (UnitaryCommutant.scalarCommutant_unitaryGauge n) hz hω hω2 k)
    (SevenNonzero.integral_ret_eq_zero _ hz (SevenNonzero.ne_one_of_sq_ne_one hω2)) hs X

end region

end YangMills.SevenOpt
