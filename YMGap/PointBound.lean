import YMGap.ChessRoute
import YM.Extraction.Held

/-!
# Their chessboard bound on point functions, along the family and wherever the points are (2026-11-17)

Tom, 2026-11-17: "Yes, check it" (`FamilyChessBound` against their chessboard theorems).

`ChessRoute.FamilyChessBound` asks that the four-fold correlation `chess` of the smeared insertions stay bounded
along the family. `chess` is a sum, over the lattice positions of four copies of the smeared insertion, of lattice
point functions of the insertions. Two of the four copies sit half a period away from the other two, so the points
do not stay in a compact set as the volume grows, and their compact-set statement (`Extraction.Bound`, proved in
`Around.size_done`) does not apply as it stands.

The check: their proof of that statement does not use the compact set. `YM.Extraction.Around.fits_budget` bounds
the lattice point function of `n` insertions by `Aⁿ` whenever the points are separated by `r` in some coordinate,
modulo the period (`Gaps.someFine`); the compact set enters `size_done` only to produce that separation. And the
budgets it consumes (`Around.imageBudget`) follow from `Cells.CellHyp`, which every `Final` carries
(`Final.room.copies`).

## What is proved

* `expanding_of_cells`: from `CellHyp`, for every token, at every fine enough chamber level one constant bounds its
  centered chessboard norm at all large volumes and all fine lattices in each. (The second half of their
  `CenterPort.book`, which needs only the cells.)
* `budgets_of_cells`: the same for a finite family of tokens, with one constant; `imageBudget_of_cells`: so
  `Around.imageBudget` holds along the order.
* **`pointBound`**: for a family with their history and the cell hypothesis along an order: for every tuple of
  tokens and every `r > 0` there is `A` such that at all large volumes and, in each, all fine lattices, **every**
  lattice point function at points separated by `r` (in some coordinate, modulo the period) is at most `A` in
  absolute value. No compact set: the points may be anywhere on the torus.
* **`pointBound_of_final`**: the same from a `Final`.

## What this gives for `FamilyChessBound`, and what is not done

`chess` expands into point functions of `4 · (points of the tests)` insertions at the positions
`(θ r₁, r₂, θ r₃ + τ, r₄ + τ)`, `τ` half the time period, with the weights of the four copies of the tests. Where the
weights do not vanish the points are separated: within a pair by the supports of the tests (their
`Gaps.someGrows`), between the two pairs by about half the period. So each point function is at most `A` by
`pointBound`, and `chess` is at most `A` times the product of the four Riemann sums of the absolute values of the
tests, which are bounded. Not written in this file, **written since in `YMGap/ChessBound.lean`**:

* the expansion of `chess` into point functions (four blocks of insertions; the reflected copies through their
  `Banks.reflectedK`, the translated ones through `SlabPairs.seen_add`): `ChessBound.fac_eq`, `moment_ins_eq`;
* the separation of the combined configuration at every large volume: `ChessBound.sep_uT`;
* the bound on the Riemann sums of the tests: `ChessBound.weight_sum_le`.

No further estimate of their theory was needed: `YangMills.familyChessBound : FamilyChessBound` is a theorem.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.PointBound

open MeasureTheory Filter Function
open YM YM.Lattice YM.Wilson YM.Cells YM.Extraction YM.Extraction.Around YM.Extraction.Gaps
open scoped Topology

variable {G : YM.Gauge} {C : YM.Family G} {f : YM.Extraction.Order}

/-- **One token.** From the cell hypothesis: at every fine enough chamber level there is one constant that bounds
the centered chessboard norm of the token's insertions along the order. -/
lemma expanding_of_cells (h : CellHyp C f) (v : C.book.Token) :
    ∀ᶠ m in atTop, ∃ A : ℝ, 0 ≤ A ∧ f.late (centeredBudget C v A m) := by
  obtain ⟨d, v⟩ := v
  obtain ⟨m₀, H, A, hA, η⟩ := h.centered d 1 (‖v‖ + 1) (by norm_num) (by positivity)
  filter_upwards [eventually_ge_atTop m₀] with m hm
  refine ⟨_, add_nonneg (mul_nonneg hA (Real.rpow_nonneg (C.S.a_pos m).le (-(d : ℝ) - 1))) zero_le_one, ?_⟩
  exact (η m hm 1 (by norm_num)).mono fun i hi => hi.mono fun j hj => by
    obtain ⟨w, hj⟩ := hj
    exact ⟨w, H.trans (hm.trans w), fun o => hj v (by simp) _⟩

/-- **A finite family of tokens**, one constant. -/
lemma budgets_of_cells (h : CellHyp C f) {ι : Type*} [Fintype ι] (w : ι → C.book.Token) :
    ∀ᶠ m in atTop, ∃ A : ℝ, 0 ≤ A ∧ f.late fun N p => ∀ i, centeredBudget C (w i) A m N p := by
  filter_upwards [eventually_all.mpr fun i => expanding_of_cells h (w i)] with m hm
  choose A hA hlate using hm
  refine ⟨∑ i, A i, Finset.sum_nonneg fun i _ => hA i, ?_⟩
  have hle : ∀ i, A i ≤ ∑ j, A j := fun i =>
    Finset.single_le_sum (f := A) (fun j _ => hA j) (Finset.mem_univ i)
  have hall : f.late fun N p => ∀ i, centeredBudget C (w i) (A i) m N p := by
    unfold YM.Extraction.Order.late at hlate ⊢
    exact (eventually_all.mpr hlate).mono fun k hk => eventually_all.mpr hk
  unfold YM.Extraction.Order.late at hall ⊢
  exact hall.mono fun k hk => hk.mono fun j hj i => fixup C (hj i) (hle i)

/-- **The budgets of a tuple along the order**: `Around.imageBudget` from the cell hypothesis. -/
lemma imageBudget_of_cells (h : CellHyp C f) {n : ℕ} (v : Fin n → C.book.Token) :
    ∀ᶠ k in atTop, ∃ A : ℝ, 0 ≤ A ∧ f.late (imageBudget v A k) := by
  filter_upwards [budgets_of_cells h (fun i : Fin n × Spin.Frame => Spin.token C.book (v i.1) i.2)]
    with k hk
  obtain ⟨A, hA, hlate⟩ := hk
  refine ⟨A, hA, ?_⟩
  have hfit : ∀ᶠ j : ℕ in atTop, ∀ (i : Fin n × Spin.Frame) (p : ℕ),
      Fit (Spin.token C.book (v i.1) i.2) k (f.mesh j) p :=
    eventually_all.mpr fun i => fit (f := f) _ k
  have hge := f.mesh.cofinal.eventually (eventually_ge_atTop k)
  unfold YM.Extraction.Order.late at hlate ⊢
  refine hlate.mono fun q hq => ?_
  filter_upwards [hq, hfit, hge] with j hj hf hg
  exact ⟨hg, fun i b => ⟨hj (i, b), hf (i, b) _⟩⟩

/-- **Their chessboard bound on point functions, along the order and wherever the points are.** For a family with
their history and the cell hypothesis: for every tuple of tokens and every `r > 0` there is a constant that bounds,
at all large volumes and all fine lattices in each, every lattice point function of the tuple at points separated
by `r` in some coordinate modulo the period. -/
theorem pointBound (H : C.Makes) (h : CellHyp C f) {n : ℕ} (v : Fin n → C.book.Token) {r : ℝ} (hr : 0 < r) :
    ∃ A : ℝ, 0 ≤ A ∧ f.late fun N p => ∀ u : Fin n → Cover,
      someFine C.S p r (tag (C.S.a N) u) → ‖lifted C N p v u‖ ≤ A := by
  obtain ⟨m, hm⟩ := (C.S.shrinks.eventually (gt_mem_nhds hr)).exists
  have hroom : ∀ᶠ k in atTop, (n : ℝ) * (2 * (3 * C.S.a k)) < C.S.a m :=
    (show Tendsto (fun k => (n : ℝ) * (2 * (3 * C.S.a k))) atTop (𝓝 0) from by
      simpa only [mul_zero] using
        (((C.S.shrinks.const_mul (3 : ℝ)).const_mul (2 : ℝ)).const_mul (n : ℝ))).eventually
      (gt_mem_nhds (C.S.a_pos m))
  obtain ⟨k, ⟨A, hA, hlate⟩, hge, hw⟩ :=
    ((imageBudget_of_cells h v).and ((eventually_ge_atTop m).and hroom)).exists
  refine ⟨A ^ n, pow_nonneg hA n, ?_⟩
  unfold YM.Extraction.Order.late at hlate ⊢
  refine hlate.mono fun q hq => hq.mono fun j hj u hu => ?_
  exact fits_budget H v {x | someFine C.S (f.per q) r x} r (fun x hx => hx) A hm hge hw hj u hu

/-- **The same from a `Final`**: every `Final` carries the history and the cell hypothesis. -/
theorem pointBound_of_final {S : YM.Table C.book} (F : YM.Spec.Final C f S) {n : ℕ}
    (v : Fin n → C.book.Token) {r : ℝ} (hr : 0 < r) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ x in f.fuse, ∀ u : Fin n → Cover,
      someFine C.S x.2 r (tag (C.S.a x.1) u) → ‖lifted C x.1 x.2 v u‖ ≤ A := by
  obtain ⟨A, hA, hlate⟩ := pointBound F.room.cutoff F.room.copies v hr
  exact ⟨A, hA, (YM.Extraction.Order.fused f _).mpr hlate⟩

end YangMills.PointBound
