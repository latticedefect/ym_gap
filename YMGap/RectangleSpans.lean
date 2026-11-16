import Mathlib
import YMGap.WilsonSelection

/-!
# A planar rectangle needs its area in plaquettes (2026-11-16)

`YMGap/WilsonSelection.lean` reduces the order of vanishing of a Wilson loop at strong coupling to a geometric
hypothesis, `Spans ω γ A`: every family of fewer than `A` plaquettes is missed by the coboundary of some integer
function `k` on the links with `ω ^ ⟨k, γ⟩ ≠ 1`. This file proves it for the boundary of the `R × T` rectangle in
the plane of the axes `0` and `1` through the origin, with

  `A = R · min(T, l − T)`,

the smaller of the two areas the loop bounds on the torus of side `l` in the direction `1`.

## The argument

For a column `a₀ < R` and two heights `c < T ≤ d < l`, the **strip** `k` is one on the links in the direction `0`
at `x₀ = a₀` with height `c < x₁ ≤ d` and zero elsewhere. The loop crosses the strip once, on its top side, so
`⟨k, γ⟩ = −1` (`linkPairing_strip_rect`). The coboundary of `k` is supported on the plaquettes in the plane
`(0, 1)` over the column `a₀` at the two heights `c` and `d` (`plaqCoboundary_strip_eq_zero`). A family of fewer
than `R · min(T, l − T)` plaquettes has a column `a₀` in which it uses fewer than `min(T, l − T)` heights, so
some `c < T` and some `d ≥ T` are unused there, and the strip of `(a₀, c, d)` misses the whole family
(`spans_rect`).

## What is here

* `rectPt`, `rect l R T`: the four sides of the rectangle as a list of steps.
* `strip l a₀ c d`, `linkPairing_strip_rect`, `plaqCoboundary_strip_eq_zero`.
* **`spans_rect`**: `Spans ω (rect l R T) (R · min(T, l − T))` for `ω ≠ 1`, `R ≤ l`, `T < l`.
* **`norm_integral_wilsonLoop_rect_le`**: for a gauge group with a scalar `z = ω · 1`, `ω ≠ 1`, and every real
  `β`: `‖∫ W_rect e^{−βE}‖ ≤ (2|β|P)^A e^{2|β|P}` with `A = R · min(T, l − T)` and `P` the number of plaquettes.
  The unnormalised expectation of the rectangular Wilson loop vanishes to the order of its area in `β`.

## What is not here

* That `rect l R T` is a closed path (`IsLoop`); the list is the boundary of the rectangle by inspection, and the
  statements here use only its pairing with integer functions on the links.
* The area law with a constant uniform in the volume (the constant here contains the number of plaquettes), and
  the division by the partition function.
* Rectangles in other planes or at other base points (the lattice law is invariant under translations and the
  axis permutations, which are not used here).
-/

set_option autoImplicit false

namespace YangMills

open scoped BigOperators

variable {g : GaugeGroup} {l : ℕ+}

/-! ### Pairings of lists -/

lemma linkPairing_append (k : Site l × Axis → ℤ) (γ δ : List (Step l)) :
    linkPairing k (γ ++ δ) = linkPairing k γ + linkPairing k δ := by
  simp [linkPairing, List.map_append, List.sum_append]

lemma linkPairing_reverse (k : Site l × Axis → ℤ) (γ : List (Step l)) :
    linkPairing k γ.reverse = linkPairing k γ := by
  simp [linkPairing, List.map_reverse, List.sum_reverse]

lemma linkPairing_map_range (k : Site l × Axis → ℤ) (s : ℕ → Step l) (n : ℕ) :
    linkPairing k ((List.range n).map s) = ∑ a ∈ Finset.range n, stepPairing k (s a) := by
  induction n with
  | zero => simp [linkPairing]
  | succ n ih =>
    rw [List.range_succ, List.map_append, linkPairing_append, ih, Finset.sum_range_succ]
    simp [linkPairing]

/-! ### The rectangle and the strips -/

/-- The site `(a, b, 0, 0)`. -/
def rectPt (l : ℕ+) (a b : ℕ) : Site l :=
  fun i => if i = 0 then (a : ZMod l.val) else if i = 1 then (b : ZMod l.val) else 0

/-- **The boundary of the `R × T` rectangle** in the plane of the axes `0` and `1`, from the origin: along the
bottom, up the right side, back along the top, down the left side. -/
def rect (l : ℕ+) (R T : ℕ) : List (Step l) :=
  (List.range R).map (fun a => (⟨rectPt l a 0, 0, true⟩ : Step l))
    ++ (List.range T).map (fun b => (⟨rectPt l R b, 1, true⟩ : Step l))
    ++ ((List.range R).map (fun a => (⟨rectPt l a T, 0, false⟩ : Step l))).reverse
    ++ ((List.range T).map (fun b => (⟨rectPt l 0 b, 1, false⟩ : Step l))).reverse

/-- **The strip** of the column `a₀` between the heights `c` and `d`: one on the links in the direction `0` at
`x₀ = a₀` with `c < x₁ ≤ d`. -/
def strip (l : ℕ+) (a0 c d : ℕ) : Site l × Axis → ℤ :=
  fun e => if e.2 = 0 ∧ e.1 0 = (a0 : ZMod l.val) ∧ c < (e.1 1).val ∧ (e.1 1).val ≤ d then 1 else 0

lemma strip_apply (a0 c d : ℕ) (y : Site l) (i : Axis) :
    strip l a0 c d (y, i)
      = if i = 0 ∧ y 0 = (a0 : ZMod l.val) ∧ c < (y 1).val ∧ (y 1).val ≤ d then 1 else 0 := rfl

lemma strip_of_ne (a0 c d : ℕ) (y : Site l) {i : Axis} (hi : i ≠ 0) : strip l a0 c d (y, i) = 0 := by
  rw [strip_apply, if_neg]
  rintro ⟨h, -⟩
  exact hi h

/-- **The loop crosses the strip once**, on its top side: `⟨k, γ⟩ = −1`. -/
theorem linkPairing_strip_rect {R T a0 c d : ℕ} (hR : R ≤ l.val) (hT : T < l.val) (ha : a0 < R) (hc : c < T)
    (hd : T ≤ d) : linkPairing (strip l a0 c d) (rect l R T) = -1 := by
  haveI : NeZero l.val := ⟨l.pos.ne'⟩
  have h10 : (1 : Axis) ≠ 0 := by decide
  unfold rect
  rw [linkPairing_append, linkPairing_append, linkPairing_append, linkPairing_reverse, linkPairing_reverse,
    linkPairing_map_range, linkPairing_map_range, linkPairing_map_range, linkPairing_map_range]
  -- the bottom side is below the strip
  have hb : ∑ a ∈ Finset.range R, stepPairing (strip l a0 c d) (⟨rectPt l a 0, 0, true⟩ : Step l) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    have e1 : rectPt l a 0 1 = 0 := by simp [rectPt, h10]
    simp only [stepPairing, Step.link, ↓reduceIte]
    rw [strip_apply, e1, ZMod.val_zero, if_neg]
    rintro ⟨-, -, h, -⟩
    exact Nat.not_lt_zero c h
  -- the two vertical sides run in the direction 1
  have hr : ∑ b ∈ Finset.range T, stepPairing (strip l a0 c d) (⟨rectPt l R b, 1, true⟩ : Step l) = 0 := by
    refine Finset.sum_eq_zero fun b _ => ?_
    simp only [stepPairing, Step.link, ↓reduceIte]
    exact strip_of_ne a0 c d _ h10
  have hl : ∑ b ∈ Finset.range T, stepPairing (strip l a0 c d) (⟨rectPt l 0 b, 1, false⟩ : Step l) = 0 := by
    refine Finset.sum_eq_zero fun b _ => ?_
    simp only [stepPairing, Step.link, Bool.false_eq_true, ↓reduceIte]
    rw [strip_of_ne a0 c d _ h10, neg_zero]
  -- the top side meets the strip at the column a0
  have hval : ((T : ℕ) : ZMod l.val).val = T := ZMod.val_natCast_of_lt hT
  have ht : ∑ a ∈ Finset.range R, stepPairing (strip l a0 c d) (⟨rectPt l a T, 0, false⟩ : Step l) = -1 := by
    have e : ∀ a ∈ Finset.range R, stepPairing (strip l a0 c d) (⟨rectPt l a T, 0, false⟩ : Step l)
        = -(if a = a0 then (1 : ℤ) else 0) := by
      intro a ha'
      have haR := Finset.mem_range.mp ha'
      have e0 : rectPt l a T 0 = (a : ZMod l.val) := by simp [rectPt]
      have e1 : rectPt l a T 1 = (T : ZMod l.val) := by simp [rectPt, h10]
      simp only [stepPairing, Step.link, Bool.false_eq_true, ↓reduceIte]
      rw [strip_apply, e0, e1, hval]
      congr 1
      refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨-, h, -, -⟩
        have h' := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h'
      · intro h
        exact ⟨rfl, by rw [h], hc, hd⟩
    rw [Finset.sum_congr rfl e, Finset.sum_neg_distrib,
      Finset.sum_ite_eq' (Finset.range R) a0 (fun _ => (1 : ℤ)), if_pos (Finset.mem_range.mpr ha)]
  rw [hb, hr, ht, hl]
  norm_num

/-- **The coboundary of a strip is supported on two columns of plaquettes**: off the plaquettes of the plane
`(0, 1)` over the column `a₀` at the heights `c` and `d`, it vanishes. -/
theorem plaqCoboundary_strip_eq_zero {a0 c d : ℕ} (hcd : c < d) (hd : d < l.val) (p : Site l × Directions)
    (hp : ¬(p.2.val = ((0 : Axis), (1 : Axis)) ∧ p.1 0 = (a0 : ZMod l.val)
      ∧ ((p.1 1).val = c ∨ (p.1 1).val = d))) :
    plaqCoboundary (strip l a0 c d) p = 0 := by
  haveI : NeZero l.val := ⟨l.pos.ne'⟩
  obtain ⟨x, ⟨⟨i, j⟩, hij⟩⟩ := p
  have hij' : i < j := hij
  have hj0 : j ≠ 0 := fun h => by
    rw [h] at hij'
    exact absurd hij' (Fin.not_lt_zero i)
  rw [plaqCoboundary_eq]
  show strip l a0 c d (x, i) + strip l a0 c d (x + Pi.single i 1, j)
    - strip l a0 c d (x + Pi.single j 1, i) - strip l a0 c d (x, j) = 0
  rw [strip_of_ne a0 c d _ hj0, strip_of_ne a0 c d _ hj0, add_zero, sub_zero, sub_eq_zero]
  by_cases hi : i = 0
  · subst hi
    have e0 : (x + Pi.single j (1 : ZMod l.val) : Site l) 0 = x 0 := by
      rw [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hj0), add_zero]
    by_cases hj : j = 1
    · subst hj
      have e1 : (x + Pi.single (1 : Axis) (1 : ZMod l.val) : Site l) 1 = x 1 + 1 := by
        rw [Pi.add_apply, Pi.single_eq_same]
      rw [strip_apply, strip_apply, e0, e1]
      by_cases hA : x 0 = (a0 : ZMod l.val)
      · have hy1 : (x 1).val ≠ c := fun h => hp ⟨rfl, hA, Or.inl h⟩
        have hy2 : (x 1).val ≠ d := fun h => hp ⟨rfl, hA, Or.inr h⟩
        have hlt : (x 1).val < l.val := ZMod.val_lt _
        have hv : (x 1 + 1).val = ((x 1).val + 1) % l.val := by
          rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
        refine if_congr ?_ rfl rfl
        rw [hv]
        rcases Nat.lt_or_ge ((x 1).val + 1) l.val with h | h
        · rw [Nat.mod_eq_of_lt h]
          constructor
          · rintro ⟨-, -, h3, h4⟩
            exact ⟨rfl, hA, by omega, by omega⟩
          · rintro ⟨-, -, h3, h4⟩
            exact ⟨rfl, hA, by omega, by omega⟩
        · have hl' : (x 1).val + 1 = l.val := by omega
          rw [hl', Nat.mod_self]
          constructor
          · rintro ⟨-, -, h3, h4⟩
            exfalso
            omega
          · rintro ⟨-, -, h3, -⟩
            exact absurd h3 (Nat.not_lt_zero c)
      · rw [if_neg (fun h => hA h.2.1), if_neg (fun h => hA h.2.1)]
    · have e1 : (x + Pi.single j (1 : ZMod l.val) : Site l) 1 = x 1 := by
        rw [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hj), add_zero]
      rw [strip_apply, strip_apply, e0, e1]
  · rw [strip_of_ne a0 c d _ hi, strip_of_ne a0 c d _ hi]

/-! ### The rectangle needs its area -/

/-- **A planar rectangle needs its area in plaquettes.** For `ω ≠ 1`, `R ≤ l` and `T < l`, every family of
fewer than `R · min(T, l − T)` plaquettes is missed by the coboundary of a strip that the loop crosses once. -/
theorem spans_rect {ω : ℂ} (hω : ω ≠ 1) {R T : ℕ} (hR : R ≤ l.val) (hT : T < l.val) :
    Spans (l := l) ω (rect l R T) (R * min T (l.val - T)) := by
  intro n hn f
  classical
  have hRpos : 0 < R := by
    rcases Nat.eq_zero_or_pos R with h | h
    · rw [h, zero_mul] at hn
      exact absurd hn (Nat.not_lt_zero _)
    · exact h
  have hmT : min T (l.val - T) ≤ T := min_le_left _ _
  have hmL : min T (l.val - T) ≤ l.val - T := min_le_right _ _
  -- the column of each plaquette of the family
  let col : Fin n → Fin R := fun i =>
    if h : ((f i).1 0).val < R then ⟨((f i).1 0).val, h⟩ else ⟨0, hRpos⟩
  have hcard : Fintype.card (Fin n) < Fintype.card (Fin R) * min T (l.val - T) := by
    simpa [Fintype.card_fin] using hn
  obtain ⟨a0, ha0⟩ := Fintype.exists_card_fiber_lt_of_card_lt_mul col hcard
  -- the heights the family uses in the column a0
  have hVcard : ((Finset.univ.filter fun i => col i = a0).image fun i => ((f i).1 1).val).card
      < min T (l.val - T) := lt_of_le_of_lt Finset.card_image_le ha0
  obtain ⟨c, hcT, hcV⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := (Finset.univ.filter fun i => col i = a0).image fun i => ((f i).1 1).val) (t := Finset.range T)
    (by rw [Finset.card_range]; omega)
  obtain ⟨d, hdI, hdV⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := (Finset.univ.filter fun i => col i = a0).image fun i => ((f i).1 1).val)
    (t := Finset.Ico T l.val) (by rw [Nat.card_Ico]; omega)
  rw [Finset.mem_range] at hcT
  rw [Finset.mem_Ico] at hdI
  refine ⟨strip l a0.val c d, ?_, fun i => ?_⟩
  · rw [linkPairing_strip_rect hR hT a0.isLt hcT hdI.1, zpow_neg_one]
    intro h
    exact hω (inv_eq_one.mp h)
  · refine plaqCoboundary_strip_eq_zero (by omega) hdI.2 (f i) ?_
    rintro ⟨-, h0, hy⟩
    have ha0l : a0.val < l.val := lt_of_lt_of_le a0.isLt hR
    have hval : ((f i).1 0).val = a0.val := by
      rw [h0]
      exact ZMod.val_natCast_of_lt ha0l
    have hcol : col i = a0 := by
      apply Fin.ext
      show (col i).val = a0.val
      simp only [col]
      rw [dif_pos (by rw [hval]; exact a0.isLt)]
      exact hval
    have hmem : ((f i).1 1).val
        ∈ (Finset.univ.filter fun i => col i = a0).image fun i => ((f i).1 1).val :=
      Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol⟩, rfl⟩
    rcases hy with hy | hy
    · exact hcV (hy ▸ hmem)
    · exact hdV (hy ▸ hmem)

/-- **The rectangular Wilson loop vanishes to the order of its area at strong coupling.** For a gauge group
with a scalar element `z = ω · 1`, `ω ≠ 1`, every real `β` and every lattice side `l`, with
`A = R · min(T, l − T)` and `P` the number of plaquettes:
`‖∫ W_rect e^{−βE}‖ ≤ (2|β|P)^A e^{2|β|P}`. -/
theorem norm_integral_wilsonLoop_rect_le (haar : MeasureTheory.Measure g.image)
    [MeasureTheory.IsProbabilityMeasure haar] [haar.IsMulLeftInvariant] {z : g.image} {ω : ℂ}
    (hz : IsScalar z ω) (hω : ω ≠ 1) {R T : ℕ} (hR : R ≤ l.val) (hT : T < l.val) (β : ℝ) :
    ‖∫ U : Configuration g l, wilsonLoop U (rect l R T) * Complex.exp (((-β * wilsonEnergy U : ℝ)) : ℂ)
        ∂(MeasureTheory.Measure.pi fun _ : Site l × Axis => haar)‖
      ≤ (2 * |β| * (Fintype.card (Site l × Directions) : ℝ)) ^ (R * min T (l.val - T))
        * Real.exp (2 * |β| * (Fintype.card (Site l × Directions) : ℝ)) :=
  norm_integral_wilsonLoop_mul_exp_le haar hz (rect l R T) (spans_rect hω hR hT) β

end YangMills
