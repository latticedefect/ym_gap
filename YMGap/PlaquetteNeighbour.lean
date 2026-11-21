import YMGap.LinkAdjoint

/-!
# Two spatial plaquettes that share one link, under the kinetic step: six letters and the adjoint letter (2026-11-21)

## Where this comes from

Tom, 2026-11-21, on the kinetic step of a plaquette and its neighbours: "Yes, neighbours"; then "deploy an agnet to
solve please opus run through it".

## What was already here

`LinkAdjoint`: the one-link step of two traces through one link in opposite directions
(`kinetic_trace_pair`, `kinetic_trace_pair_letter`, `kinetic_trace_pair_levels`), the adjoint numerator `IsAdjNum`,
`exists_adjNum` under `AdjointCommutant`, `isAdjNum_eq` (`c = adjLetter · linkZ` for `d ≥ 2`), and
`AdjointCommutant` for `SU(d)` and `U(d)`. Its header lists as not done: "The step of all seven links of two
plaquettes of their slice ... is not assembled". `PlaquetteLetter`: `kinetic_monomial` (the kinetic step of a product
of one-link functions is the product of the one-link steps), `loopTr`, `loopEntry`, `loopTr_expand`,
`kinetic_loopEntry`, `kinetic_loop` (one loop: `letter⁴`), `kinetic_plaquette`, `kin`, `kin_plaquette`. `LinkFusion`:
`integral_entry_mul_entry`, `integral_trace_mul_trace` (Haar, no weight).

## What is here

* **`kinetic_entry_pair`**: the one-link step of a product of an entry of `ρ(g)` and an entry of `ρ(g⁻¹)`:
  `∫ w(h g⁻¹) ρ(g)_{ij} ρ(g⁻¹)_{ab} dg = c ρ(h)_{ij} ρ(h⁻¹)_{ab} + ((linkZ − c)/d) [j = a ∧ i = b]`, from
  `kinetic_trace_pair` at matrix units. **`kinetic_entry_pair_haar`**: under `ScalarCommutant`, the last term is
  `(linkZ − c) ∫ ρ(g)_{ij} ρ(g⁻¹)_{ab} dg`: keep with weight `c`, forget (Haar average) with weight `linkZ − c`.
* **`kinetic_monomial_shared`**: the kinetic step of a product of one-link functions over a finset `S` in which every
  link but one, `l`, is an eigenfunction (eigenvalue `κ`) and `l` is "keep with `c`, forget with `linkZ − c`".
* `nbrLinks`, `pairEntry`, `pair_expand`: two loops `l₁ l₂ l⁻¹ l₄⁻¹` and `l m₂ m₃⁻¹ m₄⁻¹` on seven distinct links
  (`[l₁, l₂, l, l₄, m₂, m₃, m₄].Nodup`), sharing `l` (slot 3 of the first, `−`; slot 1 of the second, `+`): their
  product is a sum of monomials over the seven links, two entries on `l`.
* **`kinetic_neighbour`**: on a finite family of links, for `ScalarCommutant`, `β ≥ 0`, `IsAdjNum β c`,
  `∫ ∏ w(h_p Y_p⁻¹) · Φ(Y) dY = linkZ^{#ι} letter⁶ ((c/linkZ) Φ(h) + (1 − c/linkZ) ∫ Φ(update h l g) dg)`,
  `Φ = loopTr₁ · loopTr₂`.
* `joinTr`: the trace of the six-link loop `l₁ l₂ m₂ m₃⁻¹ m₄⁻¹ l₄⁻¹` (the two plaquettes with the shared link
  removed). **`integral_neighbour_update`**: `∫ Φ(update h l g) dg = joinTr(h)/d` (cyclicity and
  `integral_trace_mul_trace`). **`kinetic_neighbour_join`**: the step with this term.
* **`kinetic_neighbour_letter`** (`d ≥ 2`, `c = adjLetter · linkZ`):
  `linkZ^{#ι} letter⁶ (adjLetter · Φ(h) + (1 − adjLetter) · joinTr(h)/d)`; **`kinetic_neighbour_levels`**: with
  `0 < adjLetter`, `adjLetter = φ^{−κ_adj}`, `κ_adj = levelsPerStep adjLetter`.
* The slice. `tallLoop a X x s t`: the holonomy of the `1 × 2` rectangle made of the faces `(x, (s, t))` and
  `(x + t, (s, t))`; `trace_tallLoop_repaint`: it is gauge invariant. **`neighbour_tiles_nodup`**: on a torus of side
  `n > 2` the seven tiles of the two faces are distinct (`n > 2` is used once: `x ≠ x + 2t`).
  **`kinetic_neighbours`** (a fixed temporal gauge field `u`) and **`kin_neighbours`** (the kinetic kernel): for the
  two faces `(x, (s, t))` and `(x + t, (s, t))`, which share the tile `(x + t, s)` in opposite directions,
  `∫ K(X, Y) tr P_f(Y) tr P_{f'}(Y) dY = linkZ^{#tiles} letter⁶ ((c/linkZ) tr P_f(X) tr P_{f'}(X)
   + (1 − c/linkZ) tr(rectangle at X)/d)`. `kinetic_neighbours_letter`, **`kin_neighbours_letter`**,
  **`kin_neighbours_levels`**: the same with `adjLetter` and in levels.
* **`kin_neighbours_su`**, **`kin_neighbours_unitary`**: for `SU(d)`, `U(d)`, `d ≥ 2`, with no hypothesis.

## What it gives

The kinetic step of a plaquette and its neighbour across one link, exactly. Six links carry one letter each of the
defining representation; the shared link carries the adjoint letter. Relative to the vacuum, the pair of traces keeps
`letter⁶ · adjLetter`, and `letter⁶ · (1 − adjLetter)/d` goes to the trace of the `1 × 2` rectangle, the loop of the
two plaquettes with the shared link removed. Every number is set by the coupling `β`.

## What is not here

* The same-direction channel: two faces that traverse the shared tile in the same direction (`∫ w ρ ⊗ ρ`).
* The other neighbour geometries on the slice (the pair in the plane `(s, t)` shifted along `s`, and the pairs of
  faces in different planes meeting at a tile): the family theorem covers them once their seven tiles are shown
  distinct and the slot pattern is the one used here (`−` in the first, `+` in the second); this file writes out the
  shift along the second direction only.
* The sign and size of `adjLetter`; `0 < adjLetter` is a hypothesis of the statements in levels.
* The covariance of `SpatialFirstOrder`, the spatial coupling, the gap, and anything on `CubeSkeleton`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section

namespace YangMills.PlaquetteNeighbour

open MeasureTheory YM YangMills.LatticeLetter YangMills.LinkFusion YangMills.PlaquetteLetter
open YangMills.LinkAdjoint
open YangMills.GoldenCubeGap YangMills.BraidTime YangMills.PlaquetteLevels
open scoped BigOperators

variable (G : Gauge)

/-! ## Matrix identities -/

lemma trace_unitMat_mul (i j : Fin G.repDim) (M : G.Mat) : (unitMat G j i * M).trace = M i j := by
  simp [Matrix.trace, Matrix.mul_apply, unitMat, ite_and]

lemma trace_mul_unitMat (a b : Fin G.repDim) (M : G.Mat) : (M * unitMat G b a).trace = M a b := by
  simp [Matrix.trace, Matrix.mul_apply, unitMat, ite_and]

lemma trace_unitMat_mul_unitMat (i j a b : Fin G.repDim) :
    (unitMat G j i * unitMat G b a).trace = if j = a ∧ i = b then 1 else 0 := by
  simp [Matrix.trace, Matrix.mul_apply, unitMat, ite_and]
  by_cases h1 : j = a <;> by_cases h2 : i = b <;> simp [h1, h2, eq_comm]

lemma trace_four_a (P1 P2 S Q : G.Mat) : (P1 * P2 * S * Q).trace = (S * (Q * P1 * P2)).trace := by
  rw [show P1 * P2 * S * Q = (P1 * P2) * (S * Q) by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

lemma trace_four_b (g M2 M3 M4 : G.Mat) : (g * M2 * M3 * M4).trace = (M2 * M3 * M4 * g).trace := by
  rw [show g * M2 * M3 * M4 = g * (M2 * M3 * M4) by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]

lemma trace_six (P1 P2 P3 P4 P5 P6 : G.Mat) :
    (P3 * P4 * P5 * (P6 * P1 * P2)).trace = (P1 * P2 * P3 * P4 * P5 * P6).trace := by
  rw [Matrix.trace_mul_comm (P1 * P2 * P3 * P4 * P5) P6,
    Matrix.trace_mul_comm (P3 * P4 * P5) (P6 * P1 * P2)]
  simp only [Matrix.mul_assoc]

/-! ## One link: the entry form -/

variable {G}

/-- **The one-link step of an entry of `ρ(g)` times an entry of `ρ(g⁻¹)`**: the pair is kept with the adjoint
numerator `c`, and `(linkZ − c)/d` goes to the contraction `[j = a ∧ i = b]`. -/
theorem kinetic_entry_pair {β : ℝ} {c : ℂ} (hc : IsAdjNum G β c) (h : G.El) (i j a b : Fin G.repDim) :
    ∫ g, (linkWeight G β (h * g⁻¹) : ℂ) * (G.mat g i j * G.mat g⁻¹ a b) ∂G.probHaar
      = c * (G.mat h i j * G.mat h⁻¹ a b)
        + ((linkZ G β : ℂ) - c) / (G.repDim : ℂ) * (if j = a ∧ i = b then 1 else 0) := by
  have key := kinetic_trace_pair hc h (unitMat G j i) (unitMat G b a)
  rw [trace_unitMat_mul_unitMat] at key
  simp only [trace_unitMat_mul, trace_mul_unitMat] at key
  simp only [Gauge.mat_inv]
  exact key

/-- **Keep with weight `c`, forget with weight `linkZ − c`**: under `ScalarCommutant`, the contraction term of
`kinetic_entry_pair` is the Haar average of the same pair of entries. -/
theorem kinetic_entry_pair_haar (hirr : ScalarCommutant G) {β : ℝ} {c : ℂ} (hc : IsAdjNum G β c) (h : G.El)
    (i j a b : Fin G.repDim) :
    ∫ g, (linkWeight G β (h * g⁻¹) : ℂ) * (G.mat g i j * G.mat g⁻¹ a b) ∂G.probHaar
      = c * (G.mat h i j * G.mat h⁻¹ a b)
        + ((linkZ G β : ℂ) - c) * ∫ g, G.mat g i j * G.mat g⁻¹ a b ∂G.probHaar := by
  rw [kinetic_entry_pair hc]
  simp only [Gauge.mat_inv]
  rw [integral_entry_mul_entry G hirr]
  split_ifs <;> ring

/-! ## Many links: one shared link -/

section Family

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (G) in
/-- **The kinetic step of a monomial with one shared link.** Every link of `S` but `l` is an eigenfunction of its
one-link step with eigenvalue `κ`; on `l` the one-link step keeps with weight `c` and forgets with `linkZ − c`. -/
theorem kinetic_monomial_shared {β : ℝ} {κ c : ℂ} (S : Finset ι) {l : ι} (hl : l ∈ S) (v : ι → G.El → ℂ)
    (h : ι → G.El)
    (hv : ∀ p ∈ S, p ≠ l →
      ∫ g, (linkWeight G β (h p * g⁻¹) : ℂ) * v p g ∂G.probHaar = κ * v p (h p))
    (hvl : ∫ g, (linkWeight G β (h l * g⁻¹) : ℂ) * v l g ∂G.probHaar
        = c * v l (h l) + ((linkZ G β : ℂ) - c) * ∫ g, v l g ∂G.probHaar) :
    ∫ Y : ι → G.El, (∏ p, (linkWeight G β (h p * (Y p)⁻¹) : ℂ)) * ∏ p ∈ S, v p (Y p)
        ∂(Measure.pi fun _ : ι => G.probHaar) =
      (linkZ G β : ℂ) ^ (Fintype.card ι - S.card) * κ ^ (S.card - 1) *
        (c * ∏ p ∈ S, v p (h p)
          + ((linkZ G β : ℂ) - c) * ((∫ g, v l g ∂G.probHaar) * ∏ p ∈ S.erase l, v p (h p))) := by
  rw [kinetic_monomial G β S v h,
    ← Finset.mul_prod_erase S (fun p => ∫ g, (linkWeight G β (h p * g⁻¹) : ℂ) * v p g ∂G.probHaar) hl,
    ← Finset.mul_prod_erase S (fun p => v p (h p)) hl, hvl,
    Finset.prod_congr rfl (fun p hp => hv p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem hl]
  ring

omit [Fintype ι] in
lemma prod_update_erase {S : Finset ι} {l : ι} (hl : l ∈ S) (v : ι → G.El → ℂ) (h : ι → G.El) (g : G.El) :
    ∏ p ∈ S, v p (Function.update h l g p) = v l g * ∏ p ∈ S.erase l, v p (h p) := by
  rw [← Finset.mul_prod_erase S _ hl, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hp)]

omit [DecidableEq ι] in
variable (G) in
lemma integrable_kinetic (β : ℝ) (h : ι → G.El) (S : Finset ι) (v : ι → G.El → ℂ)
    (hv : ∀ p, Continuous (v p)) :
    Integrable (fun Y : ι → G.El => (∏ p, (linkWeight G β (h p * (Y p)⁻¹) : ℂ)) * ∏ p ∈ S, v p (Y p))
      (Measure.pi fun _ : ι => G.probHaar) := by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  exact (continuous_finsetProd _ fun p _ => Complex.continuous_ofReal.comp
      ((continuous_linkWeight G β).comp (continuous_const.mul (continuous_apply p).inv))).mul
    (continuous_finsetProd _ fun p _ => (hv p).comp (continuous_apply p))

/-! ### Two loops sharing one link -/

/-- The seven links of two loops `l₁ l₂ l⁻¹ l₄⁻¹` and `l m₂ m₃⁻¹ m₄⁻¹`. -/
def nbrLinks (l₁ l₂ l l₄ m₂ m₃ m₄ : ι) : Finset ι := {l₁, l₂, l, l₄, m₂, m₃, m₄}

/-- The matrix indices of one loop. -/
abbrev Idx (G : Gauge) := Fin G.repDim × Fin G.repDim × Fin G.repDim × Fin G.repDim

variable (G) in
/-- The one-link factor of the monomial of the product of the two loops, with indices `x` (first loop) and `y`
(second loop): the factor of each loop the link is in, `1` otherwise. -/
def pairEntry (l₁ l₂ l l₄ m₂ m₃ m₄ : ι) (x y : Idx G) (p : ι) (g : G.El) : ℂ :=
  (if p ∈ ({l₁, l₂, l, l₄} : Finset ι) then loopEntry G l₁ l₂ l x p g else 1) *
    (if p ∈ ({l, m₂, m₃, m₄} : Finset ι) then loopEntry G l m₂ m₃ y p g else 1)

variable {l₁ l₂ l l₄ m₂ m₃ m₄ : ι}

omit [Fintype ι] in
lemma continuous_pairEntry (x y : Idx G) (p : ι) :
    Continuous (pairEntry G l₁ l₂ l l₄ m₂ m₃ m₄ x y p) := by
  unfold pairEntry
  exact (continuous_if_const _ (fun _ => continuous_loopEntry G _ _ _ _ _) (fun _ => continuous_const)).mul
    (continuous_if_const _ (fun _ => continuous_loopEntry G _ _ _ _ _) (fun _ => continuous_const))

omit [Fintype ι] in
lemma mem_nbrLinks : l ∈ nbrLinks l₁ l₂ l l₄ m₂ m₃ m₄ := by simp [nbrLinks]

omit [Fintype ι] in
lemma card_nbrLinks (hnd : [l₁, l₂, l, l₄, m₂, m₃, m₄].Nodup) : (nbrLinks l₁ l₂ l l₄ m₂ m₃ m₄).card = 7 := by
  have e : nbrLinks l₁ l₂ l l₄ m₂ m₃ m₄ = [l₁, l₂, l, l₄, m₂, m₃, m₄].toFinset := by simp [nbrLinks]
  rw [e, List.toFinset_card_of_nodup hnd]
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- The seven links, pairwise distinct. -/
lemma nbr_ne (hnd : [l₁, l₂, l, l₄, m₂, m₃, m₄].Nodup) :
    (l₁ ≠ l₂ ∧ l₁ ≠ l ∧ l₁ ≠ l₄ ∧ l₁ ≠ m₂ ∧ l₁ ≠ m₃ ∧ l₁ ≠ m₄) ∧ (l₂ ≠ l ∧ l₂ ≠ l₄ ∧ l₂ ≠ m₂ ∧ l₂ ≠ m₃ ∧ l₂ ≠ m₄)
      ∧ (l ≠ l₄ ∧ l ≠ m₂ ∧ l ≠ m₃ ∧ l ≠ m₄) ∧ (l₄ ≠ m₂ ∧ l₄ ≠ m₃ ∧ l₄ ≠ m₄) ∧ (m₂ ≠ m₃ ∧ m₂ ≠ m₄)
      ∧ m₃ ≠ m₄ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true] at hnd
  exact hnd

set_option hygiene false in
/-- Decides the memberships and the branches of `loopEntry` for the seven distinct links. -/
local macro "nbr_simp" : tactic => `(tactic| simp only [pairEntry, Finset.mem_insert, Finset.mem_singleton,
  h12, h1l, h14, h1m2, h1m3, h1m4, h2l, h24, h2m2, h2m3, h2m4, hl4, hlm2, hlm3, hlm4, h4m2, h4m3, h4m4, hm23, hm24,
  hm34, Ne.symm h12, Ne.symm h1l, Ne.symm h14, Ne.symm h1m2, Ne.symm h1m3, Ne.symm h1m4, Ne.symm h2l, Ne.symm h24,
  Ne.symm h2m2, Ne.symm h2m3, Ne.symm h2m4, Ne.symm hl4, Ne.symm hlm2, Ne.symm hlm3, Ne.symm hlm4, Ne.symm h4m2,
  Ne.symm h4m3, Ne.symm h4m4, Ne.symm hm23, Ne.symm hm24, Ne.symm hm34, or_false, false_or, or_true, true_or,
  or_self, eq_self_iff_true, if_true, if_false, ↓reduceIte, mul_one, one_mul])

omit [Fintype ι] in
/-- **The product of the two loops is a sum of monomials over the seven links.** -/
theorem pair_expand (hnd : [l₁, l₂, l, l₄, m₂, m₃, m₄].Nodup) (Y : ι → G.El) :
    loopTr G l₁ l₂ l l₄ Y * loopTr G l m₂ m₃ m₄ Y =
      ∑ x : Idx G, ∑ y : Idx G,
        ∏ p ∈ nbrLinks l₁ l₂ l l₄ m₂ m₃ m₄, pairEntry G l₁ l₂ l l₄ m₂ m₃ m₄ x y p (Y p) := by
  obtain ⟨⟨h12, h1l, h14, h1m2, h1m3, h1m4⟩, ⟨h2l, h24, h2m2, h2m3, h2m4⟩, ⟨hl4, hlm2, hlm3, hlm4⟩,
    ⟨h4m2, h4m3, h4m4⟩, ⟨hm23, hm24⟩, hm34⟩ := nbr_ne hnd
  have hs1 : ({l₁, l₂, l, l₄} : Finset ι) ⊆ nbrLinks l₁ l₂ l l₄ m₂ m₃ m₄ := by
    intro p hp
    simp only [nbrLinks, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
    tauto
  have hs2 : ({l, m₂, m₃, m₄} : Finset ι) ⊆ nbrLinks l₁ l₂ l l₄ m₂ m₃ m₄ := by
    intro p hp
    simp only [nbrLinks, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
    tauto
  rw [loopTr_expand G h12 h1l h14 h2l h24 hl4, loopTr_expand G hlm2 hlm3 hlm4 hm23 hm24 hm34,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  unfold pairEntry
  rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.prod_ite_mem, Finset.inter_eq_right.mpr hs1,
    Finset.inter_eq_right.mpr hs2]

omit [Fintype ι] in
/-- The two factors on the shared link: an entry of `ρ(g)` and an entry of `ρ(g⁻¹)`. -/
lemma pairEntry_shared (hnd : [l₁, l₂, l, l₄, m₂, m₃, m₄].Nodup) (x y : Idx G) (g : G.El) :
    pairEntry G l₁ l₂ l l₄ m₂ m₃ m₄ x y l g = G.mat g y.1 y.2.2.2 * G.mat g⁻¹ x.2.2.1 x.2.1 := by
  obtain ⟨⟨h12, h1l, h14, h1m2, h1m3, h1m4⟩, ⟨h2l, h24, h2m2, h2m3, h2m4⟩, ⟨hl4, hlm2, hlm3, hlm4⟩,
    ⟨h4m2, h4m3, h4m4⟩, ⟨hm23, hm24⟩, hm34⟩ := nbr_ne hnd
  nbr_simp
  simp only [loopEntry, Ne.symm h1l, Ne.symm h2l, ↓reduceIte]
  ring

omit [Fintype ι] in
/-- Every link of the seven but the shared one carries one factor, an eigenfunction of its one-link step. -/
lemma kinetic_pairEntry_ne (hirr : ScalarCommutant G) {β : ℝ} (hβ : 0 ≤ β)
    (hnd : [l₁, l₂, l, l₄, m₂, m₃, m₄].Nodup) (x y : Idx G) (h : ι → G.El) :
    ∀ p ∈ nbrLinks l₁ l₂ l l₄ m₂ m₃ m₄, p ≠ l →
      ∫ g, (linkWeight G β (h p * g⁻¹) : ℂ) * pairEntry G l₁ l₂ l l₄ m₂ m₃ m₄ x y p g ∂G.probHaar =
        ((linkZ G β * letter G β : ℝ) : ℂ) * pairEntry G l₁ l₂ l l₄ m₂ m₃ m₄ x y p (h p) := by
  obtain ⟨⟨h12, h1l, h14, h1m2, h1m3, h1m4⟩, ⟨h2l, h24, h2m2, h2m3, h2m4⟩, ⟨hl4, hlm2, hlm3, hlm4⟩,
    ⟨h4m2, h4m3, h4m4⟩, ⟨hm23, hm24⟩, hm34⟩ := nbr_ne hnd
  intro p hp hpl
  simp only [nbrLinks, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · nbr_simp
    exact kinetic_loopEntry G hirr hβ _ _ _ _ _ _
  · nbr_simp
    exact kinetic_loopEntry G hirr hβ _ _ _ _ _ _
  · exact absurd rfl hpl
  · nbr_simp
    exact kinetic_loopEntry G hirr hβ _ _ _ _ _ _
  · nbr_simp
    exact kinetic_loopEntry G hirr hβ _ _ _ _ _ _
  · nbr_simp
    exact kinetic_loopEntry G hirr hβ _ _ _ _ _ _
  · nbr_simp
    exact kinetic_loopEntry G hirr hβ _ _ _ _ _ _

omit [Fintype ι] in
/-- The Haar average over the shared link, as a sum of monomials. -/
lemma integral_update_expand (hnd : [l₁, l₂, l, l₄, m₂, m₃, m₄].Nodup) (h : ι → G.El) :
    ∫ g, loopTr G l₁ l₂ l l₄ (Function.update h l g) * loopTr G l m₂ m₃ m₄ (Function.update h l g)
        ∂G.probHaar =
      ∑ x : Idx G, ∑ y : Idx G, (∫ g, pairEntry G l₁ l₂ l l₄ m₂ m₃ m₄ x y l g ∂G.probHaar) *
        ∏ p ∈ (nbrLinks l₁ l₂ l l₄ m₂ m₃ m₄).erase l, pairEntry G l₁ l₂ l l₄ m₂ m₃ m₄ x y p (h p) := by
  have hc : ∀ x y : Idx G, Continuous fun g => pairEntry G l₁ l₂ l l₄ m₂ m₃ m₄ x y l g *
      ∏ p ∈ (nbrLinks l₁ l₂ l l₄ m₂ m₃ m₄).erase l, pairEntry G l₁ l₂ l l₄ m₂ m₃ m₄ x y p (h p) :=
    fun x y => (continuous_pairEntry x y l).mul continuous_const
  simp_rw [pair_expand hnd, prod_update_erase mem_nbrLinks]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => integrable_of_continuousC G (hc x y)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => integrable_of_continuousC G (hc x y)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_mul_const]

/-- **The kinetic step of two loops sharing one link**, on a finite family of links: six letters of the defining
representation, and on the shared link "keep with `c`, forget with `linkZ − c`". -/
theorem kinetic_neighbour (hirr : ScalarCommutant G) {β : ℝ} (hβ : 0 ≤ β) {c : ℂ} (hc : IsAdjNum G β c)
    (hnd : [l₁, l₂, l, l₄, m₂, m₃, m₄].Nodup) (h : ι → G.El) :
    ∫ Y : ι → G.El, (∏ p, (linkWeight G β (h p * (Y p)⁻¹) : ℂ)) *
        (loopTr G l₁ l₂ l l₄ Y * loopTr G l m₂ m₃ m₄ Y) ∂(Measure.pi fun _ : ι => G.probHaar) =
      (linkZ G β : ℂ) ^ Fintype.card ι * (letter G β : ℂ) ^ 6 *
        (c / (linkZ G β : ℂ) * (loopTr G l₁ l₂ l l₄ h * loopTr G l m₂ m₃ m₄ h)
          + (1 - c / (linkZ G β : ℂ)) *
            ∫ g, loopTr G l₁ l₂ l l₄ (Function.update h l g) * loopTr G l m₂ m₃ m₄ (Function.update h l g)
              ∂G.probHaar) := by
  have hZ : (linkZ G β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (linkZ_pos G hβ).ne'
  have hcard := card_nbrLinks hnd
  have hle : 7 ≤ Fintype.card ι := hcard ▸ Finset.card_le_univ _
  have hpow : (linkZ G β : ℂ) ^ Fintype.card ι =
      (linkZ G β : ℂ) ^ (Fintype.card ι - 7) * (linkZ G β : ℂ) ^ 7 := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hvl : ∀ x y : Idx G,
      ∫ g, (linkWeight G β (h l * g⁻¹) : ℂ) * pairEntry G l₁ l₂ l l₄ m₂ m₃ m₄ x y l g ∂G.probHaar
        = c * pairEntry G l₁ l₂ l l₄ m₂ m₃ m₄ x y l (h l)
          + ((linkZ G β : ℂ) - c) * ∫ g, pairEntry G l₁ l₂ l l₄ m₂ m₃ m₄ x y l g ∂G.probHaar := by
    intro x y
    simp_rw [pairEntry_shared hnd]
    exact kinetic_entry_pair_haar hirr hc (h l) _ _ _ _
  have step1 : ∫ Y : ι → G.El, (∏ p, (linkWeight G β (h p * (Y p)⁻¹) : ℂ)) *
        (loopTr G l₁ l₂ l l₄ Y * loopTr G l m₂ m₃ m₄ Y) ∂(Measure.pi fun _ : ι => G.probHaar) =
      ∑ x : Idx G, ∑ y : Idx G, ∫ Y : ι → G.El, (∏ p, (linkWeight G β (h p * (Y p)⁻¹) : ℂ)) *
        ∏ p ∈ nbrLinks l₁ l₂ l l₄ m₂ m₃ m₄, pairEntry G l₁ l₂ l l₄ m₂ m₃ m₄ x y p (Y p)
          ∂(Measure.pi fun _ : ι => G.probHaar) := by
    simp_rw [pair_expand hnd, Finset.mul_sum]
    rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
      integrable_kinetic G β h _ _ (fun p => continuous_pairEntry x y p)]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact integral_finsetSum _ fun y _ => integrable_kinetic G β h _ _ (fun p => continuous_pairEntry x y p)
  rw [step1, integral_update_expand hnd h, pair_expand hnd h]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [kinetic_monomial_shared G _ mem_nbrLinks _ h (kinetic_pairEntry_ne hirr hβ hnd x y h) (hvl x y), hcard,
    hpow, show (7 - 1 : ℕ) = 6 from rfl]
  push_cast
  field_simp

variable (G) in
/-- The trace of the six-link loop `l₁ l₂ m₂ m₃⁻¹ m₄⁻¹ l₄⁻¹`: the two loops joined, the shared link removed. -/
def joinTr (l₁ l₂ l₄ m₂ m₃ m₄ : ι) (Y : ι → G.El) : ℂ :=
  (G.mat (Y l₁ * Y l₂ * Y m₂ * (Y m₃)⁻¹ * (Y m₄)⁻¹ * (Y l₄)⁻¹)).trace

omit [Fintype ι] in
/-- **The Haar average over the shared link joins the two loops**: `∫ Φ(update h l g) dg = joinTr(h)/d`. -/
theorem integral_neighbour_update (hirr : ScalarCommutant G) (hl1 : l₁ ≠ l) (hl2 : l₂ ≠ l) (hl4 : l₄ ≠ l)
    (hm2 : m₂ ≠ l) (hm3 : m₃ ≠ l) (hm4 : m₄ ≠ l) (h : ι → G.El) :
    ∫ g, loopTr G l₁ l₂ l l₄ (Function.update h l g) * loopTr G l m₂ m₃ m₄ (Function.update h l g)
        ∂G.probHaar = joinTr G l₁ l₂ l₄ m₂ m₃ m₄ h / (G.repDim : ℂ) := by
  have e : ∀ g : G.El,
      loopTr G l₁ l₂ l l₄ (Function.update h l g) * loopTr G l m₂ m₃ m₄ (Function.update h l g) =
        ((G.mat (h m₂) * star (G.mat (h m₃)) * star (G.mat (h m₄))) * G.mat g).trace *
          (star (G.mat g) * (star (G.mat (h l₄)) * G.mat (h l₁) * G.mat (h l₂))).trace := by
    intro g
    simp only [loopTr, Function.update_self, Function.update_of_ne hl1, Function.update_of_ne hl2,
      Function.update_of_ne hl4, Function.update_of_ne hm2, Function.update_of_ne hm3,
      Function.update_of_ne hm4, Gauge.mat_mul, Gauge.mat_inv]
    rw [trace_four_a G (G.mat (h l₁)) (G.mat (h l₂)) (star (G.mat g)) (star (G.mat (h l₄))),
      trace_four_b G (G.mat g) (G.mat (h m₂)) (star (G.mat (h m₃))) (star (G.mat (h m₄))), mul_comm]
  have hj : joinTr G l₁ l₂ l₄ m₂ m₃ m₄ h =
      ((G.mat (h m₂) * star (G.mat (h m₃)) * star (G.mat (h m₄)))
        * (star (G.mat (h l₄)) * G.mat (h l₁) * G.mat (h l₂))).trace := by
    simp only [joinTr, Gauge.mat_mul, Gauge.mat_inv]
    exact (trace_six G _ _ _ _ _ _).symm
  simp_rw [e]
  rw [integral_trace_mul_trace G hirr, hj]

/-- **The kinetic step of two loops sharing one link, with the joined loop**:
`linkZ^{#ι} letter⁶ ((c/linkZ) Φ(h) + (1 − c/linkZ) joinTr(h)/d)`. -/
theorem kinetic_neighbour_join (hirr : ScalarCommutant G) {β : ℝ} (hβ : 0 ≤ β) {c : ℂ} (hc : IsAdjNum G β c)
    (hnd : [l₁, l₂, l, l₄, m₂, m₃, m₄].Nodup) (h : ι → G.El) :
    ∫ Y : ι → G.El, (∏ p, (linkWeight G β (h p * (Y p)⁻¹) : ℂ)) *
        (loopTr G l₁ l₂ l l₄ Y * loopTr G l m₂ m₃ m₄ Y) ∂(Measure.pi fun _ : ι => G.probHaar) =
      (linkZ G β : ℂ) ^ Fintype.card ι * (letter G β : ℂ) ^ 6 *
        (c / (linkZ G β : ℂ) * (loopTr G l₁ l₂ l l₄ h * loopTr G l m₂ m₃ m₄ h)
          + (1 - c / (linkZ G β : ℂ)) * (joinTr G l₁ l₂ l₄ m₂ m₃ m₄ h / (G.repDim : ℂ))) := by
  obtain ⟨⟨h12, h1l, h14, h1m2, h1m3, h1m4⟩, ⟨h2l, h24, h2m2, h2m3, h2m4⟩, ⟨hl4, hlm2, hlm3, hlm4⟩,
    ⟨h4m2, h4m3, h4m4⟩, ⟨hm23, hm24⟩, hm34⟩ := nbr_ne hnd
  rw [kinetic_neighbour hirr hβ hc hnd h,
    integral_neighbour_update hirr h1l h2l (Ne.symm hl4) (Ne.symm hlm2) (Ne.symm hlm3) (Ne.symm hlm4) h]

/-- For `d ≥ 2` the adjoint numerator relative to the vacuum is the adjoint letter. -/
lemma adjNum_div (hd : 1 < G.repDim) {β : ℝ} (hβ : 0 ≤ β) {c : ℂ} (hc : IsAdjNum G β c) :
    c / (linkZ G β : ℂ) = (adjLetter G β : ℂ) := by
  have hZ : (linkZ G β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (linkZ_pos G hβ).ne'
  rw [isAdjNum_eq hd hβ hc, Complex.ofReal_mul, mul_div_assoc, div_self hZ, mul_one]

/-- **The same with the adjoint letter** (`d ≥ 2`): the pair keeps `letter⁶ · adjLetter`, and
`letter⁶ · (1 − adjLetter)/d` goes to the joined loop, relative to the vacuum. -/
theorem kinetic_neighbour_letter (hirr : ScalarCommutant G) (hd : 1 < G.repDim) {β : ℝ} (hβ : 0 ≤ β) {c : ℂ}
    (hc : IsAdjNum G β c) (hnd : [l₁, l₂, l, l₄, m₂, m₃, m₄].Nodup) (h : ι → G.El) :
    ∫ Y : ι → G.El, (∏ p, (linkWeight G β (h p * (Y p)⁻¹) : ℂ)) *
        (loopTr G l₁ l₂ l l₄ Y * loopTr G l m₂ m₃ m₄ Y) ∂(Measure.pi fun _ : ι => G.probHaar) =
      (linkZ G β : ℂ) ^ Fintype.card ι * (letter G β : ℂ) ^ 6 *
        ((adjLetter G β : ℂ) * (loopTr G l₁ l₂ l l₄ h * loopTr G l m₂ m₃ m₄ h)
          + (1 - (adjLetter G β : ℂ)) * (joinTr G l₁ l₂ l₄ m₂ m₃ m₄ h / (G.repDim : ℂ))) := by
  rw [kinetic_neighbour_join hirr hβ hc hnd h, adjNum_div hd hβ hc]

/-- **In levels**: when the adjoint letter is positive, it is `φ^{−κ_adj}`, `κ_adj = levelsPerStep adjLetter`. -/
theorem kinetic_neighbour_levels (hirr : ScalarCommutant G) (hd : 1 < G.repDim) {β : ℝ} (hβ : 0 ≤ β) {c : ℂ}
    (hc : IsAdjNum G β c) (hpos : 0 < adjLetter G β) (hnd : [l₁, l₂, l, l₄, m₂, m₃, m₄].Nodup)
    (h : ι → G.El) :
    ∫ Y : ι → G.El, (∏ p, (linkWeight G β (h p * (Y p)⁻¹) : ℂ)) *
        (loopTr G l₁ l₂ l l₄ Y * loopTr G l m₂ m₃ m₄ Y) ∂(Measure.pi fun _ : ι => G.probHaar) =
      (linkZ G β : ℂ) ^ Fintype.card ι * (letter G β : ℂ) ^ 6 *
        (((rungFactor (levelsPerStep (adjLetter G β)) : ℝ) : ℂ) * (loopTr G l₁ l₂ l l₄ h * loopTr G l m₂ m₃ m₄ h)
          + (1 - ((rungFactor (levelsPerStep (adjLetter G β)) : ℝ) : ℂ))
            * (joinTr G l₁ l₂ l₄ m₂ m₃ m₄ h / (G.repDim : ℂ))) := by
  rw [kinetic_neighbour_letter hirr hd hβ hc hnd h, ← eq_rungFactor_levels hpos]

end Family

/-! ## The slice: two faces sharing one tile -/

section Slice

open YM.Lattice YM.Slice

variable (G) {n : Side} (a : Axis)

/-- **The `1 × 2` rectangle** made of the faces `(x, (s, t))` and `(x + t, (s, t))`, from `x`: up `s`, two steps
along `t`, back `s`, two steps back along `t`. -/
def tallLoop (X : Leaf G a n) (x : Row a n) (s t : Flat a) : G.El :=
  X (x, s) * X (forward a x s, t) * X (forward a (forward a x t) s, t) * (X (forward a (forward a x t) t, s))⁻¹ *
    (X (forward a x t, t))⁻¹ * (X (x, t))⁻¹

lemma tallLoop_repaint (X : Leaf G a n) (u : Thread G a n) (x : Row a n) (s t : Flat a) :
    tallLoop G a (repaint a X u) x s t = u x * tallLoop G a X x s t * (u x)⁻¹ := by
  simp [tallLoop, repaint, PlaquetteLetter.forward_comm a x s t,
    PlaquetteLetter.forward_comm a (forward a x t) s t, mul_assoc]

/-- The trace of the rectangle is gauge invariant. -/
lemma trace_tallLoop_repaint (X : Leaf G a n) (u : Thread G a n) (x : Row a n) (s t : Flat a) :
    (G.mat (tallLoop G a (repaint a X u) x s t)).trace = (G.mat (tallLoop G a X x s t)).trace := by
  rw [tallLoop_repaint, Gauge.mat_mul, Gauge.mat_mul, Gauge.mat_inv, Matrix.trace_mul_cycle,
    Gauge.mat_star_mul, one_mul]

lemma forward_apply (v : Row a n) (p q : Flat a) : forward a v p q = v q + if q = p then 1 else 0 := by
  simp [forward, Pi.single_apply]

/-- **On a torus of side `n > 2` the seven tiles of two faces sharing a tile are distinct.** -/
theorem neighbour_tiles_nodup (hn : 2 < n.val) (x : Row a n) (s t : Flat a) (hst : s ≠ t) :
    [((x, s) : Tile a n), (forward a x s, t), (forward a x t, s), (x, t),
      (forward a (forward a x t) s, t), (forward a (forward a x t) t, s), (forward a x t, t)].Nodup := by
  haveI : Fact (1 < n.val) := ⟨by omega⟩
  have h11 : (1 : ZMod n.val) + 1 ≠ 0 := by
    rw [one_add_one_eq_two]
    intro h
    have h' : ((2 : ℕ) : ZMod n.val) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd two_pos h'
    omega
  have hts := hst.symm
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true]
  repeat' apply And.intro
  all_goals
    intro h
    first
    | exact hst (congr_arg Prod.snd h)
    | exact hts (congr_arg Prod.snd h)
    | (have := congr_fun (congr_arg Prod.fst h) s; simp [forward_apply, hst, hts, add_assoc] at this; done)
    | (have := congr_fun (congr_arg Prod.fst h) t; simp [forward_apply, hst, hts, add_assoc] at this <;>
        exact h11 this)

/-- **Two faces sharing one tile, under the kinetic step, for a fixed temporal gauge field.** On a torus of side
`n > 2`, the faces `f = (x, (s, t))` and `f' = (x + t, (s, t))` share the tile `(x + t, s)` in opposite directions,
and `∫ e^{−β·transition(X, Y, u)} tr P_f(Y) tr P_{f'}(Y) dY = linkZ^{#tiles} letter⁶ ((c/linkZ) tr P_f(X) tr P_{f'}(X)
+ (1 − c/linkZ) tr(rectangle at X)/d)`. -/
theorem kinetic_neighbours (hirr : ScalarCommutant G) {β : ℝ} (hβ : 0 ≤ β) {c : ℂ} (hc : IsAdjNum G β c)
    (hn : 2 < n.val) (X : Leaf G a n) (u : Thread G a n) (x : Row a n) (e : Pair a) :
    ∫ Y, (Real.exp (-β * transition a X Y u) : ℂ) *
        ((G.mat (smallLoop a Y (x, e))).trace * (G.mat (smallLoop a Y (forward a x e.val.2, e))).trace)
          ∂(trans n G a) =
      (linkZ G β : ℂ) ^ Fintype.card (Tile a n) * (letter G β : ℂ) ^ 6 *
        (c / (linkZ G β : ℂ) *
            ((G.mat (smallLoop a X (x, e))).trace * (G.mat (smallLoop a X (forward a x e.val.2, e))).trace)
          + (1 - c / (linkZ G β : ℂ)) *
            ((G.mat (tallLoop G a X x e.val.1 e.val.2)).trace / (G.repDim : ℂ))) := by
  obtain ⟨⟨s, t⟩, hst⟩ := e
  have hne : s ≠ t := by
    rintro rfl
    exact lt_irrefl _ hst
  have hnd := neighbour_tiles_nodup a hn x s t hne
  have key := kinetic_neighbour_join hirr hβ hc hnd (repaint a X u⁻¹)
  rw [← trace_smallLoop_repaint G a X u⁻¹ (x, ⟨(s, t), hst⟩),
    ← trace_smallLoop_repaint G a X u⁻¹ (forward a x t, ⟨(s, t), hst⟩),
    ← trace_tallLoop_repaint G a X u⁻¹ x s t]
  have e : ∀ Y : Leaf G a n,
      (Real.exp (-β * transition a X Y u) : ℂ) *
        ((G.mat (smallLoop a Y (x, ⟨(s, t), hst⟩))).trace *
          (G.mat (smallLoop a Y (forward a x t, ⟨(s, t), hst⟩))).trace) =
        (∏ p, (linkWeight G β (repaint a X u⁻¹ p * (Y p)⁻¹) : ℂ)) *
          (loopTr G ((x, s) : Tile a n) (forward a x s, t) (forward a x t, s) (x, t) Y *
            loopTr G ((forward a x t, s) : Tile a n) (forward a (forward a x t) s, t)
              (forward a (forward a x t) t, s) (forward a x t, t) Y) := fun Y => by
    rw [exp_transition, Complex.ofReal_prod]
    simp_rw [linkWeight_connect]
    rfl
  simp_rw [e]
  exact key

/-- The same with the adjoint letter, `d ≥ 2`. -/
theorem kinetic_neighbours_letter (hirr : ScalarCommutant G) (hd : 1 < G.repDim) {β : ℝ} (hβ : 0 ≤ β) {c : ℂ}
    (hc : IsAdjNum G β c) (hn : 2 < n.val) (X : Leaf G a n) (u : Thread G a n) (x : Row a n) (e : Pair a) :
    ∫ Y, (Real.exp (-β * transition a X Y u) : ℂ) *
        ((G.mat (smallLoop a Y (x, e))).trace * (G.mat (smallLoop a Y (forward a x e.val.2, e))).trace)
          ∂(trans n G a) =
      (linkZ G β : ℂ) ^ Fintype.card (Tile a n) * (letter G β : ℂ) ^ 6 *
        ((adjLetter G β : ℂ) *
            ((G.mat (smallLoop a X (x, e))).trace * (G.mat (smallLoop a X (forward a x e.val.2, e))).trace)
          + (1 - (adjLetter G β : ℂ)) *
            ((G.mat (tallLoop G a X x e.val.1 e.val.2)).trace / (G.repDim : ℂ))) := by
  rw [kinetic_neighbours G a hirr hβ hc hn, adjNum_div hd hβ hc]

/-- **Two faces sharing one tile, under the kinetic kernel** (the temporal gauge field integrated). -/
theorem kin_neighbours (hirr : ScalarCommutant G) {β : ℝ} (hβ : 0 ≤ β) {c : ℂ} (hc : IsAdjNum G β c)
    (hn : 2 < n.val) (X : Leaf G a n) (x : Row a n) (e : Pair a) :
    ∫ Y, kin G a β X Y *
        ((G.mat (smallLoop a Y (x, e))).trace * (G.mat (smallLoop a Y (forward a x e.val.2, e))).trace)
          ∂(trans n G a) =
      (linkZ G β : ℂ) ^ Fintype.card (Tile a n) * (letter G β : ℂ) ^ 6 *
        (c / (linkZ G β : ℂ) *
            ((G.mat (smallLoop a X (x, e))).trace * (G.mat (smallLoop a X (forward a x e.val.2, e))).trace)
          + (1 - c / (linkZ G β : ℂ)) *
            ((G.mat (tallLoop G a X x e.val.1 e.val.2)).trace / (G.repDim : ℂ))) := by
  have hT : Continuous fun p : Leaf G a n × Thread G a n => transition a X p.1 p.2 := by
    unfold transition connect
    fun_prop
  have hL : Continuous fun p : Leaf G a n × Thread G a n =>
      (G.mat (smallLoop a p.1 (x, e))).trace * (G.mat (smallLoop a p.1 (forward a x e.val.2, e))).trace :=
    (((G.continuous_mat.comp (small_con a (x, e))).matrix_trace).comp continuous_fst).mul
      (((G.continuous_mat.comp (small_con a (forward a x e.val.2, e))).matrix_trace).comp continuous_fst)
  have hc' : Continuous fun p : Leaf G a n × Thread G a n =>
      (Real.exp (-β * transition a X p.1 p.2) : ℂ) *
        ((G.mat (smallLoop a p.1 (x, e))).trace * (G.mat (smallLoop a p.1 (forward a x e.val.2, e))).trace) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul hT))).mul hL
  have hi : Integrable (Function.uncurry fun (Y : Leaf G a n) (u : Thread G a n) =>
      (Real.exp (-β * transition a X Y u) : ℂ) *
        ((G.mat (smallLoop a Y (x, e))).trace * (G.mat (smallLoop a Y (forward a x e.val.2, e))).trace))
      ((trans n G a).prod (threads n G a)) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact hc'
  calc ∫ Y, kin G a β X Y *
        ((G.mat (smallLoop a Y (x, e))).trace * (G.mat (smallLoop a Y (forward a x e.val.2, e))).trace)
          ∂(trans n G a)
      = ∫ Y, ∫ u, (Real.exp (-β * transition a X Y u) : ℂ) *
          ((G.mat (smallLoop a Y (x, e))).trace * (G.mat (smallLoop a Y (forward a x e.val.2, e))).trace)
          ∂(threads n G a) ∂(trans n G a) := by
        unfold kin
        simp_rw [← integral_mul_const]
    _ = ∫ u, ∫ Y, (Real.exp (-β * transition a X Y u) : ℂ) *
          ((G.mat (smallLoop a Y (x, e))).trace * (G.mat (smallLoop a Y (forward a x e.val.2, e))).trace)
          ∂(trans n G a) ∂(threads n G a) := integral_integral_swap hi
    _ = ∫ _u : Thread G a n, (linkZ G β : ℂ) ^ Fintype.card (Tile a n) * (letter G β : ℂ) ^ 6 *
          (c / (linkZ G β : ℂ) *
              ((G.mat (smallLoop a X (x, e))).trace * (G.mat (smallLoop a X (forward a x e.val.2, e))).trace)
            + (1 - c / (linkZ G β : ℂ)) *
              ((G.mat (tallLoop G a X x e.val.1 e.val.2)).trace / (G.repDim : ℂ))) ∂(threads n G a) := by
        apply integral_congr_ae
        filter_upwards with u
        exact kinetic_neighbours G a hirr hβ hc hn X u x e
    _ = _ := by simp

/-- **The kinetic kernel with the adjoint letter** (`d ≥ 2`): relative to the vacuum, the pair of faces keeps
`letter⁶ · adjLetter` and `letter⁶ · (1 − adjLetter)/d` goes to the rectangle. -/
theorem kin_neighbours_letter (hirr : ScalarCommutant G) (hd : 1 < G.repDim) {β : ℝ} (hβ : 0 ≤ β) {c : ℂ}
    (hc : IsAdjNum G β c) (hn : 2 < n.val) (X : Leaf G a n) (x : Row a n) (e : Pair a) :
    ∫ Y, kin G a β X Y *
        ((G.mat (smallLoop a Y (x, e))).trace * (G.mat (smallLoop a Y (forward a x e.val.2, e))).trace)
          ∂(trans n G a) =
      (linkZ G β : ℂ) ^ Fintype.card (Tile a n) * (letter G β : ℂ) ^ 6 *
        ((adjLetter G β : ℂ) *
            ((G.mat (smallLoop a X (x, e))).trace * (G.mat (smallLoop a X (forward a x e.val.2, e))).trace)
          + (1 - (adjLetter G β : ℂ)) *
            ((G.mat (tallLoop G a X x e.val.1 e.val.2)).trace / (G.repDim : ℂ))) := by
  rw [kin_neighbours G a hirr hβ hc hn, adjNum_div hd hβ hc]

/-- **In levels**: when the adjoint letter is positive, the pair keeps `letter⁶ · φ^{−κ_adj}`,
`κ_adj = levelsPerStep adjLetter`, and the rectangle receives `letter⁶ · (1 − φ^{−κ_adj})/d`. -/
theorem kin_neighbours_levels (hirr : ScalarCommutant G) (hd : 1 < G.repDim) {β : ℝ} (hβ : 0 ≤ β) {c : ℂ}
    (hc : IsAdjNum G β c) (hpos : 0 < adjLetter G β) (hn : 2 < n.val) (X : Leaf G a n) (x : Row a n)
    (e : Pair a) :
    ∫ Y, kin G a β X Y *
        ((G.mat (smallLoop a Y (x, e))).trace * (G.mat (smallLoop a Y (forward a x e.val.2, e))).trace)
          ∂(trans n G a) =
      (linkZ G β : ℂ) ^ Fintype.card (Tile a n) * (letter G β : ℂ) ^ 6 *
        (((rungFactor (levelsPerStep (adjLetter G β)) : ℝ) : ℂ) *
            ((G.mat (smallLoop a X (x, e))).trace * (G.mat (smallLoop a X (forward a x e.val.2, e))).trace)
          + (1 - ((rungFactor (levelsPerStep (adjLetter G β)) : ℝ) : ℂ)) *
            ((G.mat (tallLoop G a X x e.val.1 e.val.2)).trace / (G.repDim : ℂ))) := by
  rw [kin_neighbours_letter G a hirr hd hβ hc hn, ← eq_rungFactor_levels hpos]

/-! ## The groups: `SU(d)` and `U(d)`, with no hypothesis -/

open YangMills.UnitaryCommutant YangMills.SpecialUnitary

/-- **For `SU(d)`, `d ≥ 2`: two faces sharing one tile under the kinetic kernel**, with no hypothesis. -/
theorem kin_neighbours_su (N : ℕ) (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (hn : 2 < n.val)
    (X : Leaf (suGauge N) a n) (x : Row a n) (e : Pair a) :
    ∫ Y, kin (suGauge N) a β X Y *
        (((suGauge N).mat (smallLoop a Y (x, e))).trace
          * ((suGauge N).mat (smallLoop a Y (forward a x e.val.2, e))).trace) ∂(trans n (suGauge N) a) =
      (linkZ (suGauge N) β : ℂ) ^ Fintype.card (Tile a n) * (letter (suGauge N) β : ℂ) ^ 6 *
        ((adjLetter (suGauge N) β : ℂ) *
            (((suGauge N).mat (smallLoop a X (x, e))).trace
              * ((suGauge N).mat (smallLoop a X (forward a x e.val.2, e))).trace)
          + (1 - (adjLetter (suGauge N) β : ℂ)) *
            (((suGauge N).mat (tallLoop (suGauge N) a X x e.val.1 e.val.2)).trace
              / ((suGauge N).repDim : ℂ))) := by
  obtain ⟨c, hc⟩ := exists_adjNum (suGauge N) (adjointCommutant_suGauge N) β
  have hd : 1 < (suGauge N).repDim := by
    change 1 < N + 1
    omega
  exact kin_neighbours_letter (suGauge N) a (scalarCommutant_suGauge N) hd hβ hc hn X x e

/-- The same for `U(d)`, `d ≥ 2`. -/
theorem kin_neighbours_unitary (N : ℕ) (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (hn : 2 < n.val)
    (X : Leaf (unitaryGauge N) a n) (x : Row a n) (e : Pair a) :
    ∫ Y, kin (unitaryGauge N) a β X Y *
        (((unitaryGauge N).mat (smallLoop a Y (x, e))).trace
          * ((unitaryGauge N).mat (smallLoop a Y (forward a x e.val.2, e))).trace) ∂(trans n (unitaryGauge N) a) =
      (linkZ (unitaryGauge N) β : ℂ) ^ Fintype.card (Tile a n) * (letter (unitaryGauge N) β : ℂ) ^ 6 *
        ((adjLetter (unitaryGauge N) β : ℂ) *
            (((unitaryGauge N).mat (smallLoop a X (x, e))).trace
              * ((unitaryGauge N).mat (smallLoop a X (forward a x e.val.2, e))).trace)
          + (1 - (adjLetter (unitaryGauge N) β : ℂ)) *
            (((unitaryGauge N).mat (tallLoop (unitaryGauge N) a X x e.val.1 e.val.2)).trace
              / ((unitaryGauge N).repDim : ℂ))) := by
  obtain ⟨c, hc⟩ := exists_adjNum (unitaryGauge N) (adjointCommutant_unitaryGauge N) β
  have hd : 1 < (unitaryGauge N).repDim := by
    change 1 < N + 1
    omega
  exact kin_neighbours_letter (unitaryGauge N) a (scalarCommutant_unitaryGauge N) hd hβ hc hn X x e

end Slice

end YangMills.PlaquetteNeighbour
