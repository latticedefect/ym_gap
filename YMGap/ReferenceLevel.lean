import YMGap.TheirTheorem
import YM.Next.MULTISOURCE.Journey
import YM.Extra.MULTISOURCE_BOUNDS.Root

/-!
# The open statement on the reference level of their renormalisation group (2026-11-15)

Tom: "we have other levels … the wilson lattice action are plaquette actions … what do you need to close and can we
break it down and find it"; "Yes, restate it".

The submission's library contains a block-spin renormalisation group (`YM/RG/`). For a family `C` with `C.Makes`
(which their final theorem `YangMills.constructed` returns and `TheirTheorem.lean` had discarded), `C.path` is a
`YM.RG.History` with `C.path.Selected`:

* `starts`: at the finest level `N` the density is the bare Wilson density at coupling `β N p N`;
* `steps` (`Transfer`): the density at level `m` is the push of the density at level `m + 1` through an exact
  probability kernel (`StepData.density`, `IsKernel`), and the coupling drops by the one-loop step up to a bounded
  drift;
* `represents`: bounds on the effective action at every level, uniform in the cutoff `N` and the volume `p`;
* `reaches`: at level `0`, the reference lattice of spacing one, the coupling is the fixed number `clock.bar`.

So for every cutoff the fine Wilson theory, blocked down to the reference lattice, is one lattice gauge theory at
unit spacing. This file puts that theory in Lean and states the open statement on it.

## What is here

* `StepData.lift`: the blocked observable of one step, the average of a coarse observable over the coarse field
  given the fine field. `lift_measurable`, `lift_abs_le` (it keeps the bound), and `integral_mul_push`: pairing a
  coarse observable with a pushed density equals pairing its lift with the fine density.
* `History.levelLaw N p m`: the law of the field at level `m` when the cutoff is `N`. It is a probability measure
  (`levelLaw_isProbabilityMeasure`), at the top level it is the Wilson law (`levelLaw_top`), and one step down is
  the image under the kernel (`integral_levelLaw_step`).
* **`History.exists_blocked`**: every expectation at level `m` is the Wilson expectation, at cutoff `N`, of a
  measurable observable with the same bound. The reference-level theory is the blocked Wilson theory.
* `History.reference_weak`: the reference coupling `bar` is greater than one and satisfies their small-field
  condition `(√bar)⁻¹ · exp((log log bar)²) ≤ 1`; the reference level is at weak coupling.
* `History.ReferenceClusters Δ`: exponential clustering in time, at rate `Δ`, of the reference-level laws, for
  bounded local observables, uniformly in the cutoff and the volume.
* **`ReferenceGap`** (physics; open): for every family with `Makes`, the reference-level theory clusters at some
  rate `Δ > 0`. This is a statement about one lattice theory at unit spacing. It does not mention a continuum limit.
* **`ReferenceBridge`** (their renormalisation group; not done): clustering of the reference-level theory gives
  uniform clustering of the family's own renormalised insertions. Their library has the transfer of the insertions
  through the levels (`Family.factory`, `TransferData`); the statement that decay carries over is not in it.
* **`jointExistenceWithGap_of_reference`**: `ReferenceGap → ReferenceBridge → JointExistenceWithGap`, through
  `constructedUniformClustering_of_reference` and the chain already proved.
* **The level step** (2026-11-15; Tom: "don't we have all levels grassmanian ad the level transfer").
  `History.cond`: the conditional expectation of a level-`(k + 1)` observable given the level-`k` field.
  `integral_levelLaw_cond` (the tower property) and **`covariance_step`**: the truncated two-point function at level
  `k + 1` is the one at level `k` of the conditional expectations plus the mean conditional covariance. That second
  term is the step's cross term. rh-lean has the level transfer for the Weil form in this shape: positivity at all
  levels is the Riemann hypothesis (`RH.Connections.allLevels_iff_rh`), the step from one level to the next holds
  exactly when a cross term is controlled (`RH.LevinsonStep.statPos_iff_cross`, `RH.Stitch.TransferStep`), and the
  Grassmann determinant at every level is `det(1 − W)` with its loop expansion
  (`plans_2026-11-15/wilson_cycles/GrassmannLoops.lean`). Those are statements about the Weil form's levels; the
  step here is the same construction for the levels of their renormalisation group. Not proved: that the cross term
  decays and that the conditional expectations stay near where the observables were, which is what `LevelTransfer`
  still needs.
* **The cross term** (2026-11-15, after "Yes, the cross term"). The kernel's finite range does not bound it. The
  kernel gives the coarse field given the fine one with finite range; the cross term is the covariance of the fine
  field given the coarse one, the fluctuation of one renormalisation-group step, and its decay is the analytic
  content of their estimates. Proved here instead: the kernel is strictly positive (`StepData.density_pos`) and so
  is the density at every level (`History.eval_pos`); the conditional expectation and the tower property for
  complex observables (`condC`, `condC_norm_le`, `integral_levelLaw_condC`); and
  **`YM.Source.TransferData.condC_readout`**: the conditional expectation of an insertion's readout at level
  `k + 1` is its readout at level `k`, exactly, up to the step's scaling factor. So for their insertions the first
  term of the level step needs no approximation, and what remains is the cross term alone.
* **The cross term matched to their grouped pushes** (2026-11-15, after "Yes, match it"). For their
  multi-insertion descent `YM.Multi.Rolling`: `YM.Multi.modeReadout` is the readout of a group of insertions
  (their `many … .part t` over the density); **`condC_modeReadout`**: every group passes the level step exactly
  (`Rolling.exacts` in the language of the step); `integral_cross`: the cross term is a difference of two means;
  **`cross_pair`**: for two groups, the cross term is the scaled mean of the connected readout
  `K = (pair) − (single)(single)` at the coarser level minus its mean at the finer level. So the cross term is the
  part of the joint density of the two groups created by that step. Hypotheses of `cross_pair`: the three readouts
  at the finer level are measurable and bounded.
* **The exact two-point formula** (2026-11-15, after "Yes, telescope it"). `modeReadout_top`: at the finest level
  the readout of a group is the product of its insertions (their `first_prepare`, `Single.cache_full`), so the
  connected readout vanishes there. `modeReadout_regular`: the readouts are measurable and bounded at every level,
  so the hypotheses of `cross_pair` hold. `integral_modeReadout_telescope`: the mean of a group's readout,
  telescoped over the steps. **`two_point_formula`**: for two disjoint groups of insertions, the truncated Wilson
  correlation of the two products of insertions, times the scaling factors, equals the truncated correlation at
  level `i` of the two groups' readouts plus the mean at level `i` of the connected readout. No hypothesis beyond
  their descent `Rolling`. Not done: the bound on the mean of the connected readout from their `Afield`; decay of
  the first term (that is clustering at level `i` for the readouts, which are local only up to tails); and the
  passage from this formula to `WilsonFamily.ClustersUniformly`.
* **The descent to any level, and the bridge on it** (2026-11-15, after "Yes, connect it"). `History.condDown`:
  the conditional expectation of an observable of the level-`(j + k)` field given the level-`j` field, any `j`
  including `0`; `integral_levelLaw_condDown` (tower property over any number of levels);
  **`History.covariance_descent`**: for bounded measurable observables, the truncated correlation equals the
  projected term at level `j` (`projectedTerm`: truncated correlation of the conditional expectations) plus the
  conditional term (`conditionalTerm`: mean conditional covariance). `YM.Multi.condDown_modeReadout`: for their
  insertions the conditional expectation of a readout is their readout further down. `YangMills.ProjectedDecay`,
  `ConditionalDecay`: the two decay statements, for the family's insertions at any sites of the finest lattice
  (neither proved). **`clustersUniformly_of_descent`**: both give `WilsonFamily.ClustersUniformly`.
  `sourceBridge_of_descent`: `SourceBridge` from `ProjectedInput` and `ConditionalInput`.
  `referenceBridge_of_descent`, `jointExistenceWithGap_of_descent`: the whole bridge, and the terminal, from
  `ReferenceGap`, `ProjectedInputRef` and `ConditionalInput`, with no separate `LevelTransfer`. The reason for the
  general descent: their `Rolling` needs the points on the lattice of the level where it stops, and uniform
  clustering is asked at every site of the finest lattice. Not done: either decay statement. The projected one
  contains the locality, up to tails, of a conditional expectation given the coarser field; the conditional one is
  the fluctuation between the level and the cutoff.
* **The positivity descent** (2026-11-15, after "Elser–Sloane descent", "Yes, prove positivity"). `condC_sq_le`:
  Jensen's inequality for one step of their kernel, at every coarse configuration (the squared norm of the
  conditional expectation is at most the conditional expectation of the squared norm).
  `integral_norm_sq_condDown_le`: the descent contracts the mean square over any number of levels.
  **`variance_descent`**: the variance at the finer level is `projectedVar + conditionalVar`;
  **`projectedVar_nonneg`**, **`conditionalVar_nonneg`**: both parts are nonnegative, at every level `j`, `0`
  included; `projectedVar_le`: the projected variance never exceeds the variance at the finer level.
  `projectedTerm_conj`, `conditionalTerm_conj`: these are the two terms of `covariance_descent` on an observable
  and its conjugate. This is the Elser–Sloane positivity descent for the renormalisation-group levels. It gives no
  decay: `ProjectedDecay` and `ConditionalDecay` stay open.
* **Where separation enters their bounds** (2026-11-15, after "Yes, the Afield bound"). Read: their `Afield`,
  `Credit`, `fare`, `burn`, `Banked`, `many`/`composeAt`, `coverNumber`, `Corona.extent`. The exported bound
  (`Rolling.accepts`) has no dependence on the distance between the insertion points; the dependence is in their
  proof, in the price `earned` of a group of two or more insertions, through `fare = exp(−r · coverNumber B X)`.
  Proved: `YM.Multi.fare_le_of_separation`, `fare_group_le`, **`earned_le_of_separation`**: that price is
  exponentially small in the distance between any two points of the group.
* **Their descent with the fare kept** (2026-11-15, after "Yes, keep the fare"). `Afield.balance_keep`,
  `move_book_keep`: their two lemmas with the prices of the groups of two or more insertions kept in the
  conclusion (their proofs, one clause added). `FareRolling`: their `Rolling` with one family of prices for all
  levels and the statement that below the top level the price of such a group is `earned`. **`fareRolling`**:
  their `rolling`, same hypotheses, rerun with it. **`FareRolling.price_le`**: the price of a group is at most the
  scaling factors times `exp(−2 (dist − 2B)/(4B + 2))` times the prices one level up. Not done: items (2) and (3)
  in the docstring of `YangMills.ConditionalDecay`; that statement is still open.
* **The connected readout, split** (2026-11-15, after "Yes, split it"). On their marker polynomials
  (`YM.Marker.Poly`, product rule `Poly.part_mul`): `cutTo a P` (the part of `P` on the sub-modes of `a`),
  `part_mul_cutTo`, `WithinMode.mul`, `part_mul_within`, and **`connected_split`**: for a product `X * Y` and
  disjoint groups `a`, `b`, `(part at ab) − (part at a)(part at b)` is a term in which `X` is replaced by
  `X − cutTo a X * cutTo b X` plus a term in which `Y` is replaced by `Y − cutTo a Y * cutTo b Y`.
  `many_eq_bulk_gas`: their grouped density is the exponential weight times `bulkPoly` (truncated exponential of
  the bulk parts of the pulses) times `gasPoly` (their polymer sum). **`many_connected_split`**: the connected
  readout is a bulk term, where a group joins the two clusters in the bulk factor, plus a polymer term, the
  truncated correlation of the polymer sum. No bound on either term is proved here.
* **The bulk part of a joined pulse** (2026-11-15, after "Yes, bound the bulk"). `Banked.norm_le`: a banked
  function is bounded by its budget at every configuration. `Credit.bulk_norm_le`: a credit on a set of two or
  more sites bounds the bulk part of the pulse by its price. **`FareRolling.bulk_pulse_le`**: in the descent with
  the fare kept, the bulk part of the pulse of a group of two or more insertions is at most the scaling factors
  times `exp(−2 (dist − 2B)/(4B + 2))` times the prices one level up, for any two points of the group and every
  field configuration. Not done: the bound of the bulk term of `many_connected_split` itself.
* **Their bounds on the marked logarithm** (2026-11-15, after "can you look please for things to help us",
  "Yes, read them"). Read in `YM/Extra/MULTISOURCE_BOUNDS`: the headers of all 23 files and the main statements.
  Their estimates for the terms of the marked logarithm are exported as `Rooted` budgets weighted by
  `exp(a · coverNumber)`. Proved: **`YM.Extra.Multi.Rooted.term_le_of_separation`**: every term of a rooted
  budget is at most the budget times `exp(−a (dist − 2M)/(4M + 2))` for two sites of its support. What that folder
  does not contain is recorded in the docstring of `YangMills.ConditionalDecay`.
* **The bulk factor as a product** (2026-11-15, after "okay try it"). `pass_lit_eq_prod`, **`bulkPoly_eq_prod`**:
  the bulk factor is the product over the groups of insertions of `1 +` the bulk part of the group's pulse (their
  `pass_sum_send`). The marked logarithm identity for the polymer sum was tried and is not obtained; the reason is
  in the docstring of `YangMills.ConditionalDecay`.
* **The joined part of the bulk factor** (2026-11-15, after "Yes, bound it"). Restriction to the sub-modes of a
  group is a ring map on their marker polynomials: `cutTo_mul`, `cutTo_one`, `cutTo_add`, `cutTo_send`,
  `cutTo_prod`. `groupProd`, `joinProd`, `cutTo_groupProd`, `groupProd_joined`, and **`bulkPoly_joined`**: for
  disjoint groups `a`, `b`, the bulk factor minus the product of its restrictions to `a` and to `b` equals that
  product times `(joinProd a b − 1)`, where `joinProd` is the product, over the groups of insertions inside neither
  `a` nor `b`, of `1 +` the bulk part of the group's pulse. Exact.
* **The bulk term, bounded** (2026-11-15, after "Yes, the inequality"). `markSize` (their `Poly.price` with unit
  weights: the sum of the norms of the parts), `markSize_mul_le`, `markSize_prod_sub_one_le`, and
  **`bulk_term_le`**: the bulk term of `many_connected_split` is at most
  `markSize (cutTo a bulk) · markSize (cutTo b bulk) · markSize (gasUnit) · (∏ (1 + κ T) − 1)`, the product over
  the groups `T` inside neither `a` nor `b`, for any bounds `κ T` on the bulk parts of their pulses. The three
  sizes are not bounded here, and the groups inside neither cluster include those not contained in `a ∪ b`.
* **The decay statements restated on the level lattice** (2026-11-15, after "Restate on the lattice").
  `YangMills.OnLevel`: a site of the finest lattice reached from a level-`j` site by the embeddings of the steps
  (the form of the points in their `rolling`). `connected_moment_eq_descent`: the connected moment of two groups
  is the projected term plus the conditional term, at any sites. `ProjectedDecayOn`, `ConditionalDecayOn`: the
  two decay statements for insertions on the lattice of level `j`, for every level from some `j₀` on, with one
  constant (neither proved). `ClustersOnLevels`, **`clustersOnLevels_of_descent`**: both give uniform clustering
  for insertions on the level lattices. Not done: from `ClustersOnLevels` to the terminal (see the docstring of
  `clustersOnLevels_of_descent`).
* **The bridge in two parts** (2026-11-15, after "Yes, the bridge"). `History.LevelClusters m Δ`: clustering at
  level `m` in physical units. `LevelTransfer`: clustering at level `0` gives clustering at every level.
  `SourceBridge`: clustering at the levels `C.ref d`, where their library reads the insertions, gives uniform
  clustering of the insertions. `referenceBridge_of_parts : LevelTransfer → SourceBridge → ReferenceBridge`.
  Neither part is proved. What their library has for the second: the exact push of one insertion
  (`YM.Source.TransferData.Based`, `integral_marked`) and the descent for several
  (`YM.Multi.Rolling`, `rolling`), on about seventy files of `YM/Next/MULTISOURCE/`.

## What this is not

`ReferenceGap` is not proved, and the reference level is at weak coupling, where the cluster bound of
`PlaquetteWeightClustering.lean` (coupling below `0.0039`) does not apply. What is missing is the levels below the
reference level, on coarser lattices, down to that threshold; their method needs small fields at every step and stops
at level `0`. `ReferenceBridge` is stated as the implication it is; it is not proved here. `Challenge.lean` was
not changed by this file: its one `sorry` was `OneScaleInequality` then (see that file for its current form). This file gives a second route to the terminal with two
named hypotheses and no `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace YM.RG

open MeasureTheory Wilson Lattice Filter
open scoped ENNReal Topology

variable {G : Gauge}

namespace StepData

variable {c f : Side} (S : StepData c f)

/-- **The blocked observable.** The average of the coarse observable `Φ` over the coarse field, given the fine
field `U`: `∫ Φ(V) · density(U, V) dV`. -/
def lift (β : ℝ) (Φ : Config G c → ℝ) (U : Config G f) : ℝ :=
  ∫ V, Φ V • S.density β U V ∂prior G c

theorem lift_measurable {β : ℝ} (h : S.IsKernel β G) {Φ : Config G c → ℝ} (hΦ : Measurable Φ) :
    Measurable (S.lift (G := G) β Φ) := by
  have hm : Measurable fun p : Config G f × Config G c => Φ p.2 • S.density β p.1 p.2 :=
    (hΦ.comp measurable_snd).smul h.meas
  exact (hm.stronglyMeasurable.integral_prod_right').measurable

theorem lift_integrand_integrable {β : ℝ} (h : S.IsKernel β G) {Φ : Config G c → ℝ}
    (hΦ : Measurable Φ) {M : ℝ} (hM : ∀ V, |Φ V| ≤ M) (U : Config G f) :
    Integrable (fun V => Φ V • S.density β U V) (prior G c) :=
  (h.integrable U).bdd_smul M hΦ.aestronglyMeasurable
    (Eventually.of_forall fun V => by simpa [Real.norm_eq_abs] using hM V)

/-- The blocked observable has the bound of the coarse one. -/
theorem lift_abs_le {β : ℝ} (h : S.IsKernel β G) {Φ : Config G c → ℝ} (hΦ : Measurable Φ) {M : ℝ}
    (hM : ∀ V, |Φ V| ≤ M) (U : Config G f) : |S.lift β Φ U| ≤ M := by
  have hi := S.lift_integrand_integrable h hΦ hM U
  have h1 : |S.lift β Φ U| ≤ ∫ V, ‖Φ V • S.density β U V‖ ∂prior G c := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_integral_norm _
  have h2 : ∫ V, ‖Φ V • S.density β U V‖ ∂prior G c ≤ ∫ V, M * S.density β U V ∂prior G c := by
    apply integral_mono hi.norm ((h.integrable U).const_mul M)
    intro V
    show ‖Φ V • S.density β U V‖ ≤ M * S.density β U V
    rw [smul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (h.positive U V)]
    exact mul_le_mul_of_nonneg_right (hM V) (h.positive U V)
  have h3 : ∫ V, M * S.density β U V ∂prior G c = M := by
    rw [integral_const_mul, h.total, mul_one]
  linarith

/-- **Pairing with a pushed density.** A coarse observable against the push of a fine density equals its lift
against the fine density. -/
theorem integral_mul_push {β : ℝ} (h : S.IsKernel β G) {Φ : Config G c → ℝ} (hΦ : Measurable Φ) {M : ℝ}
    (hM : ∀ V, |Φ V| ≤ M) (F : Config G f → ℝ) (hF : Integrable F (prior G f)) :
    ∫ V, Φ V * S.push β F V ∂prior G c = ∫ U, S.lift β Φ U * F U ∂prior G f := by
  have hk : Integrable
      (Function.uncurry fun (U : Config G f) (V : Config G c) => Φ V • (S.density β U V • F U))
      ((prior G f).prod (prior G c)) :=
    (push_integrand h F hF).bdd_smul M (hΦ.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hM p.2)
  have e1 : ∫ V, Φ V * S.push β F V ∂prior G c
      = ∫ V, ∫ U, Φ V • (S.density β U V • F U) ∂prior G f ∂prior G c := by
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    show Φ V * S.push β F V = ∫ U, Φ V • (S.density β U V • F U) ∂prior G f
    unfold push
    rw [integral_smul, smul_eq_mul]
  have e2 : ∫ U, S.lift β Φ U * F U ∂prior G f
      = ∫ U, ∫ V, Φ V • (S.density β U V • F U) ∂prior G c ∂prior G f := by
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    show S.lift β Φ U * F U = ∫ V, Φ V • (S.density β U V • F U) ∂prior G c
    unfold lift
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    show Φ V • S.density β U V * F U = Φ V • (S.density β U V • F U)
    simp only [smul_eq_mul]
    ring
  rw [e1, e2]
  exact (integral_integral_swap hk).symm

theorem push_measurable {β : ℝ} (h : S.IsKernel β G) {F : Config G f → ℝ} (hF : Measurable F) :
    Measurable (S.push (G := G) β F) := by
  have hm : Measurable fun p : Config G f × Config G c => S.density β p.1 p.2 • F p.1 :=
    h.meas.smul (hF.comp measurable_fst)
  exact (hm.stronglyMeasurable.integral_prod_left').measurable

theorem push_measurableC {β : ℝ} (h : S.IsKernel β G) {F : Config G f → ℂ} (hF : Measurable F) :
    Measurable (S.push (G := G) β F) := by
  have hm : Measurable fun p : Config G f × Config G c => S.density β p.1 p.2 • F p.1 :=
    h.meas.smul (hF.comp measurable_fst)
  exact (hm.stronglyMeasurable.integral_prod_left').measurable

/-- The push of a bounded multiple of a nonnegative density is bounded by the push of the density. -/
theorem push_mul_abs_le {β : ℝ} (h : S.IsKernel β G) {Φ : Config G f → ℝ} (hΦ : Measurable Φ) {M : ℝ}
    (hM : ∀ U, |Φ U| ≤ M) {F : Config G f → ℝ} (hF : Integrable F (prior G f)) (hF0 : ∀ U, 0 ≤ F U)
    (V : Config G c) : |S.push β (fun U => Φ U * F U) V| ≤ M * S.push β F V := by
  have hΦF : Integrable (fun U => Φ U * F U) (prior G f) :=
    hF.bdd_smul M hΦ.aestronglyMeasurable
      (Eventually.of_forall fun U => by simpa [Real.norm_eq_abs] using hM U)
  have h1 := push_slice h V (fun U => Φ U * F U) hΦF
  have h2 := push_slice h V F hF
  have e1 : |S.push β (fun U => Φ U * F U) V|
      ≤ ∫ U, ‖S.density β U V • (Φ U * F U)‖ ∂prior G f := by
    unfold push
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_integral_norm _
  have e2 : ∫ U, ‖S.density β U V • (Φ U * F U)‖ ∂prior G f
      ≤ ∫ U, M * (S.density β U V • F U) ∂prior G f := by
    apply integral_mono h1.norm (h2.const_mul M)
    intro U
    show ‖S.density β U V • (Φ U * F U)‖ ≤ M * (S.density β U V • F U)
    rw [smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (h.positive U V), abs_of_nonneg (hF0 U)]
    calc S.density β U V * (|Φ U| * F U) = |Φ U| * (S.density β U V * F U) := by ring
      _ ≤ M * (S.density β U V * F U) :=
          mul_le_mul_of_nonneg_right (hM U) (mul_nonneg (h.positive U V) (hF0 U))
  have e3 : ∫ U, M * (S.density β U V • F U) ∂prior G f = M * S.push β F V := by
    unfold push
    rw [integral_const_mul]
  linarith

/-- **The blocking kernel is strictly positive.** Every coarse configuration has positive density given every
fine one: the noise around the predicted coarse links is an exponential, and the choices have total mass one. -/
theorem density_pos (hB : S.patch.Branches S.kernel G) (β : ℝ) (U : Config G f) (V : Config G c) :
    0 < S.density β U V := by
  have hsum := S.chosen hB U
  have hnoise : ∀ Q : Config G c, 0 < S.noise β Q V := fun Q => by
    unfold noise
    refine Finset.prod_pos fun b _ => mul_pos (inv_pos.2 (S.penaltyZ_pos _)) ?_
    unfold penaltyWeight
    exact Real.exp_pos _
  have hex : ∃ t, 0 < S.likelihood U t := by
    by_contra hcon
    have h0 : ∀ t, S.likelihood U t = 0 := fun t =>
      le_antisymm (not_lt.mp fun ht => hcon ⟨t, ht⟩) (S.likelihood_pos U t)
    rw [Finset.sum_eq_zero fun t _ => h0 t] at hsum
    exact zero_ne_one hsum
  obtain ⟨t, ht⟩ := hex
  unfold density
  exact Finset.sum_pos' (fun t _ => mul_nonneg (S.likelihood_pos U t) (hnoise _).le)
    ⟨t, Finset.mem_univ t, mul_pos ht (hnoise _)⟩

/-- The push of a complex multiple of a nonnegative density, bounded in norm by the push of the density. -/
theorem push_mul_norm_le {β : ℝ} (h : S.IsKernel β G) {Φ : Config G f → ℂ} (hΦ : Measurable Φ) {M : ℝ}
    (hM : ∀ U, ‖Φ U‖ ≤ M) {F : Config G f → ℝ} (hF : Integrable F (prior G f)) (hF0 : ∀ U, 0 ≤ F U)
    (V : Config G c) : ‖S.push β (fun U => Φ U * (F U : ℂ)) V‖ ≤ M * S.push β F V := by
  have hΦF : Integrable (fun U => Φ U * (F U : ℂ)) (prior G f) :=
    hF.ofReal.bdd_smul M hΦ.aestronglyMeasurable (Eventually.of_forall hM)
  have h1 := push_slice h V (fun U => Φ U * (F U : ℂ)) hΦF
  have h2 := push_slice h V F hF
  have e1 : ‖S.push β (fun U => Φ U * (F U : ℂ)) V‖
      ≤ ∫ U, ‖S.density β U V • (Φ U * (F U : ℂ))‖ ∂prior G f := by
    unfold push
    exact norm_integral_le_integral_norm _
  have e2 : ∫ U, ‖S.density β U V • (Φ U * (F U : ℂ))‖ ∂prior G f
      ≤ ∫ U, M * (S.density β U V • F U) ∂prior G f := by
    apply integral_mono h1.norm (h2.const_mul M)
    intro U
    show ‖S.density β U V • (Φ U * (F U : ℂ))‖ ≤ M * (S.density β U V • F U)
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (h.positive U V), abs_of_nonneg (hF0 U), smul_eq_mul]
    calc S.density β U V * (‖Φ U‖ * F U) = ‖Φ U‖ * (S.density β U V * F U) := by ring
      _ ≤ M * (S.density β U V * F U) :=
          mul_le_mul_of_nonneg_right (hM U) (mul_nonneg (h.positive U V) (hF0 U))
  have e3 : ∫ U, M * (S.density β U V • F U) ∂prior G f = M * S.push β F V := by
    unfold push
    rw [integral_const_mul]
  linarith

end StepData

namespace History

variable (A : History G)

theorem eval_measurable {h : A.Selected} {N p m : ℕ} (hm : m ≤ N) :
    Measurable (A.rep N p m).eval :=
  ((A.rep N p m).envelope (h.represents N p m hm).good).meas

theorem eval_integrable (h : A.Selected) {N p m : ℕ} (hm : m ≤ N) :
    Integrable (A.rep N p m).eval (prior G (A.S.side m p)) :=
  ((A.rep N p m).envelope (h.represents N p m hm).good).integrable _

/-- The density at every level is nonnegative: it is a push of the bare Wilson density. -/
theorem eval_nonneg (h : A.Selected) (N p : ℕ) {m : ℕ} (hm : m ≤ N) :
    ∀ V : Config G (A.S.side m p), 0 ≤ (A.rep N p m).eval V := by
  induction hm using Nat.decreasingInduction with
  | self =>
    intro V
    rw [(h.starts N p).2]
    exact (bare_pos _ _).le
  | of_succ k hk H =>
    intro V
    rw [(h.steps N p k hk).1]
    exact integral_nonneg fun U => smul_nonneg (StepData.density_positive _ _ U V) (H U)

/-- The density of the level-`m` field against Haar, at cutoff `N`. -/
def levelWeight (N p m : ℕ) (V : Config G (A.S.side m p)) : ℝ≥0∞ :=
  ENNReal.ofReal ((A.rep N p m).eval V / partition G (A.S.side N p) (A.β N p N))

/-- **The law of the field at level `m`**, when the cutoff is `N` and the volume is `p`. At `m = 0` this is the
reference-level theory. -/
def levelLaw (N p m : ℕ) : Measure (Config G (A.S.side m p)) :=
  (prior G (A.S.side m p)).withDensity (A.levelWeight N p m)

theorem levelWeight_measurable (h : A.Selected) {N p m : ℕ} (hm : m ≤ N) :
    Measurable (A.levelWeight N p m) :=
  ((A.eval_measurable (h := h) hm).div_const _).ennreal_ofReal

theorem levelLaw_isProbabilityMeasure (h : A.Selected) {N p m : ℕ} (hm : m ≤ N) :
    IsProbabilityMeasure (A.levelLaw N p m) where
  measure_univ := by
    have hfin : Integrable
        (fun V => (A.rep N p m).eval V / partition G (A.S.side N p) (A.β N p N))
        (prior G (A.S.side m p)) := (A.eval_integrable h hm).div_const _
    rw [levelLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    unfold levelWeight
    rw [← ofReal_integral_eq_lintegral_ofReal hfin]
    · rw [integral_div, A.partition_eq h N p m hm, div_self (partition_pos _).ne', ENNReal.ofReal_one]
    exact Eventually.of_forall fun V => div_nonneg (A.eval_nonneg h N p hm V) (partition_pos _).le

/-- Expectations at level `m` in terms of the density. -/
theorem integral_levelLaw (h : A.Selected) {N p m : ℕ} (hm : m ≤ N)
    (Φ : Config G (A.S.side m p) → ℝ) :
    ∫ V, Φ V ∂A.levelLaw N p m
      = (partition G (A.S.side N p) (A.β N p N))⁻¹
        * ∫ V, Φ V * (A.rep N p m).eval V ∂prior G (A.S.side m p) := by
  unfold levelLaw
  rw [integral_withDensity_eq_integral_toReal_smul (A.levelWeight_measurable h hm)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  show (A.levelWeight N p m V).toReal • Φ V = _
  unfold levelWeight
  rw [ENNReal.toReal_ofReal (div_nonneg (A.eval_nonneg h N p hm V) (partition_pos _).le),
    smul_eq_mul, div_eq_mul_inv]
  ring

/-- At the top level the law is the Wilson law. -/
theorem levelLaw_top (h : A.Selected) (N p : ℕ) :
    A.levelLaw N p N = law G (A.S.side N p) (A.β N p N) := by
  unfold levelLaw law
  congr 1
  funext V
  unfold levelWeight weight
  rw [(h.starts N p).2]

/-- **One step down is the image under the blocking kernel.** -/
theorem integral_levelLaw_step (h : A.Selected) {N p k : ℕ} (hk : k < N)
    {Φ : Config G (A.S.side k p) → ℝ} (hΦ : Measurable Φ) {M : ℝ} (hM : ∀ V, |Φ V| ≤ M) :
    ∫ V, Φ V ∂A.levelLaw N p k
      = ∫ U, (A.levels.clock.op k p).lift (A.β N p (k + 1)) Φ U ∂A.levelLaw N p (k + 1) := by
  have hker := A.levels.transition_mass k p (A.β N p (k + 1))
  rw [A.integral_levelLaw h hk.le, A.integral_levelLaw h (Nat.succ_le_of_lt hk), (h.steps N p k hk).1,
    StepData.integral_mul_push _ hker hΦ hM _ (A.eval_integrable h (Nat.succ_le_of_lt hk))]

/-- **The reference-level theory is the blocked Wilson theory.** Every expectation at level `m` is the Wilson
expectation, at cutoff `N`, of a measurable observable with the same bound. -/
theorem exists_blocked (h : A.Selected) (N p : ℕ) {m : ℕ} (hm : m ≤ N) (M : ℝ) :
    ∀ Φ : Config G (A.S.side m p) → ℝ, Measurable Φ → (∀ V, |Φ V| ≤ M) →
      ∃ Ψ : Config G (A.S.side N p) → ℝ, Measurable Ψ ∧ (∀ U, |Ψ U| ≤ M) ∧
        ∫ V, Φ V ∂A.levelLaw N p m = ∫ U, Ψ U ∂law G (A.S.side N p) (A.β N p N) := by
  induction hm using Nat.decreasingInduction with
  | self =>
    intro Φ hΦ hM
    exact ⟨Φ, hΦ, hM, by rw [A.levelLaw_top h]⟩
  | of_succ k hk H =>
    intro Φ hΦ hM
    have hker := A.levels.transition_mass k p (A.β N p (k + 1))
    obtain ⟨Ψ, hΨ, hΨM, hΨe⟩ := H _ ((A.levels.clock.op k p).lift_measurable hker hΦ)
      ((A.levels.clock.op k p).lift_abs_le hker hΦ hM)
    exact ⟨Ψ, hΨ, hΨM, by rw [A.integral_levelLaw_step h hk hΦ hM, hΨe]⟩

/-- **The reference level is at weak coupling.** The reference coupling `bar` is greater than one and satisfies
the small-field condition of their renormalisation group. -/
theorem reference_weak :
    1 < A.levels.clock.bar ∧
      (Real.sqrt A.levels.clock.bar)⁻¹ * Real.exp ((Real.log (Real.log A.levels.clock.bar)) ^ 2) ≤ 1 := by
  have h1 := A.levels.fits.delayed 0
  have h2 := A.levels.fits.smallField 0
  simp only [Calendar.threshold, Calendar.hatCoupling, Calendar.monitor, Calendar.hatBeta,
    Schedule.scale_zero, mul_zero, add_zero] at h1 h2
  exact ⟨h1, h2⟩

/-- The coupling at the reference level is `bar`, for every cutoff and every volume. -/
theorem reference_coupling (h : A.Selected) (N p : ℕ) : A.β N p 0 = A.levels.clock.bar :=
  h.reaches N p

/-- **The conditional expectation one level down.** For an observable `Φ` of the level-`(k + 1)` field, its
mean given the level-`k` field: the push of `Φ` times the fine density, over the coarse density. -/
def cond (N p k : ℕ) (Φ : Config G (A.S.side (k + 1) p) → ℝ) (V : Config G (A.S.side k p)) : ℝ :=
  (A.levels.clock.op k p).push (A.β N p (k + 1)) (fun U => Φ U * (A.rep N p (k + 1)).eval U) V
    / (A.rep N p k).eval V

theorem cond_mul_eval (h : A.Selected) {N p k : ℕ} (hk : k < N)
    {Φ : Config G (A.S.side (k + 1) p) → ℝ} (hΦ : Measurable Φ) {M : ℝ} (hM : ∀ U, |Φ U| ≤ M)
    (V : Config G (A.S.side k p)) :
    A.cond N p k Φ V * (A.rep N p k).eval V
      = (A.levels.clock.op k p).push (A.β N p (k + 1))
          (fun U => Φ U * (A.rep N p (k + 1)).eval U) V := by
  have hker := A.levels.transition_mass k p (A.β N p (k + 1))
  have hstep : (A.rep N p k).eval V
      = (A.levels.clock.op k p).push (A.β N p (k + 1)) (A.rep N p (k + 1)).eval V :=
    congrFun (h.steps N p k hk).1 V
  unfold cond
  by_cases h0 : (A.rep N p k).eval V = 0
  · have hb := StepData.push_mul_abs_le _ hker hΦ hM
      (A.eval_integrable h (Nat.succ_le_of_lt hk)) (A.eval_nonneg h N p (Nat.succ_le_of_lt hk)) V
    rw [← hstep, h0, mul_zero] at hb
    rw [h0, abs_nonpos_iff.mp hb]
    simp
  · exact div_mul_cancel₀ _ h0

theorem cond_abs_le (h : A.Selected) {N p k : ℕ} (hk : k < N)
    {Φ : Config G (A.S.side (k + 1) p) → ℝ} (hΦ : Measurable Φ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ U, |Φ U| ≤ M) (V : Config G (A.S.side k p)) : |A.cond N p k Φ V| ≤ M := by
  have hker := A.levels.transition_mass k p (A.β N p (k + 1))
  have hstep : (A.rep N p k).eval V
      = (A.levels.clock.op k p).push (A.β N p (k + 1)) (A.rep N p (k + 1)).eval V :=
    congrFun (h.steps N p k hk).1 V
  have hb := StepData.push_mul_abs_le _ hker hΦ hM
    (A.eval_integrable h (Nat.succ_le_of_lt hk)) (A.eval_nonneg h N p (Nat.succ_le_of_lt hk)) V
  rw [← hstep] at hb
  unfold cond
  rcases (A.eval_nonneg h N p hk.le V).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero, abs_zero]
    exact hM0
  · rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    exact hb

theorem cond_measurable (h : A.Selected) {N p k : ℕ} (hk : k < N)
    {Φ : Config G (A.S.side (k + 1) p) → ℝ} (hΦ : Measurable Φ) : Measurable (A.cond N p k Φ) := by
  have hker := A.levels.transition_mass k p (A.β N p (k + 1))
  exact ((A.levels.clock.op k p).push_measurable hker
    (hΦ.mul (A.eval_measurable (h := h) (Nat.succ_le_of_lt hk)))).div
      (A.eval_measurable (h := h) hk.le)

/-- **The tower property.** The mean of `Φ` at level `k + 1` is the mean of its conditional expectation at
level `k`. -/
theorem integral_levelLaw_cond (h : A.Selected) {N p k : ℕ} (hk : k < N)
    {Φ : Config G (A.S.side (k + 1) p) → ℝ} (hΦ : Measurable Φ) {M : ℝ} (hM : ∀ U, |Φ U| ≤ M) :
    ∫ U, Φ U ∂A.levelLaw N p (k + 1) = ∫ V, A.cond N p k Φ V ∂A.levelLaw N p k := by
  have hker := A.levels.transition_mass k p (A.β N p (k + 1))
  have hint := A.eval_integrable h (p := p) (Nat.succ_le_of_lt hk)
  have hΦe : Integrable (fun U => Φ U * (A.rep N p (k + 1)).eval U)
      (prior G (A.S.side (k + 1) p)) :=
    hint.bdd_smul M hΦ.aestronglyMeasurable
      (Eventually.of_forall fun U => by simpa [Real.norm_eq_abs] using hM U)
  rw [A.integral_levelLaw h (Nat.succ_le_of_lt hk), A.integral_levelLaw h hk.le]
  congr 1
  calc ∫ U, Φ U * (A.rep N p (k + 1)).eval U ∂prior G (A.S.side (k + 1) p)
      = ∫ V, (A.levels.clock.op k p).push (A.β N p (k + 1))
          (fun U => Φ U * (A.rep N p (k + 1)).eval U) V ∂prior G (A.S.side k p) :=
        (StepData.push_integral hker _ hΦe).symm
    _ = ∫ V, A.cond N p k Φ V * (A.rep N p k).eval V ∂prior G (A.S.side k p) :=
        integral_congr_ae (Eventually.of_forall fun V => (A.cond_mul_eval h hk hΦ hM V).symm)

/-- **The level step.** The truncated two-point function at level `k + 1` is the truncated two-point function
at level `k` of the conditional expectations, plus the mean conditional covariance. The second term is the
cross term of the step: it is what the fluctuations between the two levels contribute. rh-lean's level step for
the Weil form has this shape (`RH.LevinsonStep.statPos_iff_cross`, `RH.Stitch.TransferStep`): the next level
holds exactly when a cross term is controlled. -/
theorem covariance_step (h : A.Selected) {N p k : ℕ} (hk : k < N)
    {Φ Ψ : Config G (A.S.side (k + 1) p) → ℝ} (hΦ : Measurable Φ) (hΨ : Measurable Ψ)
    {M₁ M₂ : ℝ} (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂) (h1 : ∀ U, |Φ U| ≤ M₁) (h2 : ∀ U, |Ψ U| ≤ M₂) :
    ∫ U, Φ U * Ψ U ∂A.levelLaw N p (k + 1)
        - (∫ U, Φ U ∂A.levelLaw N p (k + 1)) * ∫ U, Ψ U ∂A.levelLaw N p (k + 1)
      = (∫ V, A.cond N p k Φ V * A.cond N p k Ψ V ∂A.levelLaw N p k
          - (∫ V, A.cond N p k Φ V ∂A.levelLaw N p k) * ∫ V, A.cond N p k Ψ V ∂A.levelLaw N p k)
        + ∫ V, (A.cond N p k (fun U => Φ U * Ψ U) V - A.cond N p k Φ V * A.cond N p k Ψ V)
            ∂A.levelLaw N p k := by
  haveI := A.levelLaw_isProbabilityMeasure h (p := p) hk.le
  have h12 : ∀ U, |Φ U * Ψ U| ≤ M₁ * M₂ := fun U => by
    rw [abs_mul]
    exact mul_le_mul (h1 U) (h2 U) (abs_nonneg _) hM1
  have hΦΨ : Measurable fun U => Φ U * Ψ U := hΦ.mul hΨ
  have hc1 := A.cond_measurable h hk (p := p) (N := N) hΦ
  have hc2 := A.cond_measurable h hk (p := p) (N := N) hΨ
  have hc12 := A.cond_measurable h hk (p := p) (N := N) hΦΨ
  have i12 : Integrable (A.cond N p k fun U => Φ U * Ψ U) (A.levelLaw N p k) :=
    Integrable.of_bound hc12.aestronglyMeasurable (M₁ * M₂)
      (Eventually.of_forall fun V => by
        rw [Real.norm_eq_abs]
        exact A.cond_abs_le h hk hΦΨ (mul_nonneg hM1 hM2) h12 V)
  have ip : Integrable (fun V => A.cond N p k Φ V * A.cond N p k Ψ V) (A.levelLaw N p k) :=
    Integrable.of_bound (hc1.mul hc2).aestronglyMeasurable (M₁ * M₂)
      (Eventually.of_forall fun V => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (A.cond_abs_le h hk hΦ hM1 h1 V) (A.cond_abs_le h hk hΨ hM2 h2 V)
          (abs_nonneg _) hM1)
  rw [A.integral_levelLaw_cond h hk hΦΨ h12, A.integral_levelLaw_cond h hk hΦ h1,
    A.integral_levelLaw_cond h hk hΨ h2, integral_sub i12 ip]
  ring

/-- **The density at every level is strictly positive.** -/
theorem eval_pos (h : A.Selected) (N p : ℕ) {m : ℕ} (hm : m ≤ N) :
    ∀ V : Config G (A.S.side m p), 0 < (A.rep N p m).eval V := by
  induction hm using Nat.decreasingInduction with
  | self =>
    intro V
    rw [(h.starts N p).2]
    exact bare_pos _ _
  | of_succ k hk H =>
    intro V
    have hker := A.levels.transition_mass k p (A.β N p (k + 1))
    have hB := (A.levels.blocks k p).branches
    have hint := StepData.push_slice hker V (A.rep N p (k + 1)).eval
      (A.eval_integrable h (Nat.succ_le_of_lt hk))
    rw [(h.steps N p k hk).1]
    unfold StepData.push
    rw [integral_pos_iff_support_of_nonneg
      (fun U => smul_nonneg (StepData.density_positive _ _ U V) (H U).le) hint]
    have hs : Function.support (fun U => (A.levels.clock.op k p).density (A.β N p (k + 1)) U V •
        (A.rep N p (k + 1)).eval U) = Set.univ :=
      Set.eq_univ_of_forall fun U =>
        (smul_pos ((A.levels.clock.op k p).density_pos hB _ U V) (H U)).ne'
    rw [hs]
    simp

/-- Expectations of a complex observable at level `m` in terms of the density. -/
theorem integral_levelLawC (h : A.Selected) {N p m : ℕ} (hm : m ≤ N)
    (Φ : Config G (A.S.side m p) → ℂ) :
    ∫ V, Φ V ∂A.levelLaw N p m
      = (partition G (A.S.side N p) (A.β N p N) : ℂ)⁻¹
        * ∫ V, Φ V * ((A.rep N p m).eval V : ℂ) ∂prior G (A.S.side m p) := by
  unfold levelLaw
  rw [integral_withDensity_eq_integral_toReal_smul (A.levelWeight_measurable h hm)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  show (A.levelWeight N p m V).toReal • Φ V = _
  unfold levelWeight
  rw [ENNReal.toReal_ofReal (div_nonneg (A.eval_nonneg h N p hm V) (partition_pos _).le),
    Complex.real_smul, Complex.ofReal_div, div_eq_mul_inv]
  ring

/-- The conditional expectation one level down, for a complex observable. -/
def condC (N p k : ℕ) (Φ : Config G (A.S.side (k + 1) p) → ℂ) (V : Config G (A.S.side k p)) : ℂ :=
  (A.levels.clock.op k p).push (A.β N p (k + 1))
      (fun U => Φ U * ((A.rep N p (k + 1)).eval U : ℂ)) V
    / ((A.rep N p k).eval V : ℂ)

theorem condC_mul_eval (h : A.Selected) {N p k : ℕ} (hk : k < N)
    (Φ : Config G (A.S.side (k + 1) p) → ℂ) (V : Config G (A.S.side k p)) :
    A.condC N p k Φ V * ((A.rep N p k).eval V : ℂ)
      = (A.levels.clock.op k p).push (A.β N p (k + 1))
          (fun U => Φ U * ((A.rep N p (k + 1)).eval U : ℂ)) V := by
  unfold condC
  exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (A.eval_pos h N p hk.le V).ne')

/-- The conditional expectation keeps the bound. -/
theorem condC_norm_le (h : A.Selected) {N p k : ℕ} (hk : k < N)
    {Φ : Config G (A.S.side (k + 1) p) → ℂ} (hΦ : Measurable Φ) {M : ℝ} (hM : ∀ U, ‖Φ U‖ ≤ M)
    (V : Config G (A.S.side k p)) : ‖A.condC N p k Φ V‖ ≤ M := by
  have hker := A.levels.transition_mass k p (A.β N p (k + 1))
  have hpos := A.eval_pos h N p hk.le V
  have hstep : (A.rep N p k).eval V
      = (A.levels.clock.op k p).push (A.β N p (k + 1)) (A.rep N p (k + 1)).eval V :=
    congrFun (h.steps N p k hk).1 V
  have hb := StepData.push_mul_norm_le _ hker hΦ hM
    (A.eval_integrable h (Nat.succ_le_of_lt hk)) (A.eval_nonneg h N p (Nat.succ_le_of_lt hk)) V
  rw [← hstep] at hb
  unfold condC
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, div_le_iff₀ hpos]
  exact hb

/-- **The tower property for complex observables.** -/
theorem integral_levelLaw_condC (h : A.Selected) {N p k : ℕ} (hk : k < N)
    {Φ : Config G (A.S.side (k + 1) p) → ℂ} (hΦ : Measurable Φ) {M : ℝ} (hM : ∀ U, ‖Φ U‖ ≤ M) :
    ∫ U, Φ U ∂A.levelLaw N p (k + 1) = ∫ V, A.condC N p k Φ V ∂A.levelLaw N p k := by
  have hker := A.levels.transition_mass k p (A.β N p (k + 1))
  have hint := A.eval_integrable h (p := p) (Nat.succ_le_of_lt hk)
  have hΦe : Integrable (fun U => Φ U * ((A.rep N p (k + 1)).eval U : ℂ))
      (prior G (A.S.side (k + 1) p)) :=
    hint.ofReal.bdd_smul M hΦ.aestronglyMeasurable (Eventually.of_forall hM)
  rw [A.integral_levelLawC h (Nat.succ_le_of_lt hk), A.integral_levelLawC h hk.le]
  congr 1
  calc ∫ U, Φ U * ((A.rep N p (k + 1)).eval U : ℂ) ∂prior G (A.S.side (k + 1) p)
      = ∫ V, (A.levels.clock.op k p).push (A.β N p (k + 1))
          (fun U => Φ U * ((A.rep N p (k + 1)).eval U : ℂ)) V ∂prior G (A.S.side k p) :=
        (StepData.push_integral hker _ hΦe).symm
    _ = ∫ V, A.condC N p k Φ V * ((A.rep N p k).eval V : ℂ) ∂prior G (A.S.side k p) :=
        integral_congr_ae (Eventually.of_forall fun V => (A.condC_mul_eval h hk Φ V).symm)

theorem condC_measurable (h : A.Selected) {N p k : ℕ} (hk : k < N)
    {Φ : Config G (A.S.side (k + 1) p) → ℂ} (hΦ : Measurable Φ) : Measurable (A.condC N p k Φ) := by
  have hker := A.levels.transition_mass k p (A.β N p (k + 1))
  have he1 : Measurable fun U => ((A.rep N p (k + 1)).eval U : ℂ) :=
    Complex.continuous_ofReal.measurable.comp (A.eval_measurable (h := h) (Nat.succ_le_of_lt hk))
  have he0 : Measurable fun V => ((A.rep N p k).eval V : ℂ) :=
    Complex.continuous_ofReal.measurable.comp (A.eval_measurable (h := h) hk.le)
  exact ((A.levels.clock.op k p).push_measurableC hker (hΦ.mul he1)).div he0

/-- **The cross term as a difference of two means.** The mean conditional covariance of `Φ` and `Ψ` across the
step is the mean of `Φ Ψ` at the finer level minus the mean, at the coarser level, of the product of their
conditional expectations. -/
theorem integral_cross (h : A.Selected) {N p k : ℕ} (hk : k < N)
    {Φ Ψ : Config G (A.S.side (k + 1) p) → ℂ} (hΦ : Measurable Φ) (hΨ : Measurable Ψ)
    {M₁ M₂ : ℝ} (hM1 : 0 ≤ M₁) (h1 : ∀ U, ‖Φ U‖ ≤ M₁) (h2 : ∀ U, ‖Ψ U‖ ≤ M₂) :
    ∫ V, (A.condC N p k (fun U => Φ U * Ψ U) V - A.condC N p k Φ V * A.condC N p k Ψ V)
        ∂A.levelLaw N p k
      = ∫ U, Φ U * Ψ U ∂A.levelLaw N p (k + 1)
        - ∫ V, A.condC N p k Φ V * A.condC N p k Ψ V ∂A.levelLaw N p k := by
  haveI := A.levelLaw_isProbabilityMeasure h (p := p) hk.le
  have h12 : ∀ U, ‖Φ U * Ψ U‖ ≤ M₁ * M₂ := fun U => by
    rw [norm_mul]
    exact mul_le_mul (h1 U) (h2 U) (norm_nonneg _) hM1
  have hΦΨ : Measurable fun U => Φ U * Ψ U := hΦ.mul hΨ
  have i12 : Integrable (A.condC N p k fun U => Φ U * Ψ U) (A.levelLaw N p k) :=
    Integrable.of_bound (A.condC_measurable h hk hΦΨ).aestronglyMeasurable (M₁ * M₂)
      (Eventually.of_forall fun V => A.condC_norm_le h hk hΦΨ h12 V)
  have ip : Integrable (fun V => A.condC N p k Φ V * A.condC N p k Ψ V) (A.levelLaw N p k) :=
    Integrable.of_bound
      ((A.condC_measurable h hk hΦ).mul (A.condC_measurable h hk hΨ)).aestronglyMeasurable (M₁ * M₂)
      (Eventually.of_forall fun V => by
        rw [norm_mul]
        exact mul_le_mul (A.condC_norm_le h hk hΦ h1 V) (A.condC_norm_le h hk hΨ h2 V)
          (norm_nonneg _) hM1)
  rw [integral_sub i12 ip, ← A.integral_levelLaw_condC h hk hΦΨ h12]

/-- The level step for complex observables. -/
theorem covariance_stepC (h : A.Selected) {N p k : ℕ} (hk : k < N)
    {Φ Ψ : Config G (A.S.side (k + 1) p) → ℂ} (hΦ : Measurable Φ) (hΨ : Measurable Ψ)
    {M₁ M₂ : ℝ} (hM1 : 0 ≤ M₁) (h1 : ∀ U, ‖Φ U‖ ≤ M₁) (h2 : ∀ U, ‖Ψ U‖ ≤ M₂) :
    ∫ U, Φ U * Ψ U ∂A.levelLaw N p (k + 1)
        - (∫ U, Φ U ∂A.levelLaw N p (k + 1)) * ∫ U, Ψ U ∂A.levelLaw N p (k + 1)
      = (∫ V, A.condC N p k Φ V * A.condC N p k Ψ V ∂A.levelLaw N p k
          - (∫ V, A.condC N p k Φ V ∂A.levelLaw N p k) * ∫ V, A.condC N p k Ψ V ∂A.levelLaw N p k)
        + ∫ V, (A.condC N p k (fun U => Φ U * Ψ U) V - A.condC N p k Φ V * A.condC N p k Ψ V)
            ∂A.levelLaw N p k := by
  rw [A.integral_cross h hk hΦ hΨ hM1 h1 h2, A.integral_levelLaw_condC h hk hΦ h1,
    A.integral_levelLaw_condC h hk hΨ h2]
  ring

/-- Two sets of sites of the periodic lattice are at least `t` apart in time. -/
def TimeApart {n : Side} (X Y : Finset (Site n)) (t : ℕ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, t ≤ (lift (x - y) YM.timeAxis).natAbs

/-- **Clustering of the reference-level theory.** For bounded measurable observables of the level-`0` field that
read the links on finite sets of sites `X`, `Y` at time distance at least `t`, the truncated two-point function
under the reference-level law is at most `K θ^{|X| + |Y|} e^{−Δ t}`, with `K`, `θ` independent of the cutoff `N`
and the volume `p`. -/
def ReferenceClusters (Δ : ℝ) : Prop :=
  ∃ K θ : ℝ, ∀ (N p : ℕ) (X Y : Finset (Site (A.S.side 0 p))) (t : ℕ)
    (Φ Ψ : Config G (A.S.side 0 p) → ℝ),
    Measurable Φ → Measurable Ψ → (∀ V, |Φ V| ≤ 1) → (∀ V, |Ψ V| ≤ 1) →
    LocalOn (X : Set (Site (A.S.side 0 p))) Φ → LocalOn (Y : Set (Site (A.S.side 0 p))) Ψ →
    TimeApart X Y t →
    |∫ V, Φ V * Ψ V ∂A.levelLaw N p 0
        - (∫ V, Φ V ∂A.levelLaw N p 0) * ∫ V, Ψ V ∂A.levelLaw N p 0|
      ≤ K * θ ^ (X.card + Y.card) * Real.exp (-Δ * t)

/-- **Clustering at level `m`, in physical units.** As `ReferenceClusters`, for the law of the level-`m` field,
with the time distance `t` in level-`m` lattice steps counted as the physical distance `a m · t`, uniformly in the
cutoff `N ≥ m` and the volume. -/
def LevelClusters (m : ℕ) (Δ : ℝ) : Prop :=
  ∃ K θ : ℝ, ∀ (N p : ℕ), m ≤ N → ∀ (X Y : Finset (Site (A.S.side m p))) (t : ℕ)
    (Φ Ψ : Config G (A.S.side m p) → ℝ),
    Measurable Φ → Measurable Ψ → (∀ V, |Φ V| ≤ 1) → (∀ V, |Ψ V| ≤ 1) →
    LocalOn (X : Set (Site (A.S.side m p))) Φ → LocalOn (Y : Set (Site (A.S.side m p))) Ψ →
    TimeApart X Y t →
    |∫ V, Φ V * Ψ V ∂A.levelLaw N p m
        - (∫ V, Φ V ∂A.levelLaw N p m) * ∫ V, Ψ V ∂A.levelLaw N p m|
      ≤ K * θ ^ (X.card + Y.card) * Real.exp (-Δ * (A.S.a m * t))

/-- The reference level is level `0`, where the spacing is one. -/
theorem referenceClusters_iff_level_zero (Δ : ℝ) : A.ReferenceClusters Δ ↔ A.LevelClusters 0 Δ := by
  constructor
  · rintro ⟨K, θ, h⟩
    refine ⟨K, θ, fun N p _ X Y t Φ Ψ h1 h2 h3 h4 h5 h6 h7 => ?_⟩
    simpa using h N p X Y t Φ Ψ h1 h2 h3 h4 h5 h6 h7
  · rintro ⟨K, θ, h⟩
    refine ⟨K, θ, fun N p X Y t Φ Ψ h1 h2 h3 h4 h5 h6 h7 => ?_⟩
    simpa using h N p (Nat.zero_le N) X Y t Φ Ψ h1 h2 h3 h4 h5 h6 h7

end History

end YM.RG

namespace YM.Source.TransferData

open MeasureTheory RG Wilson Lattice Labels

variable {G : Gauge} {d : ℕ} {F : Frame G d} {H : RG.History G} {N p : ℕ}
  (T : TransferData F H N p)

/-- **The readout of an insertion at level `m`**: the density carrying one insertion at the origin, over the
density without it. It is the conditional expectation of the insertion given the level-`m` field, up to the
factor `a_m^d` of their normalisation. -/
def readout (C : SectionData F) (m : ℕ) (v : F.Coeff) (U : Config G (H.S.side m p)) : ℂ :=
  (T.entries m v).density 0 C (H.rep N p m) U / ((H.rep N p m).eval U : ℂ)

/-- **Their insertions pass the level step exactly.** The conditional expectation, one level down, of the readout
of an insertion at level `k + 1` is the readout at level `k`, up to the scaling factor of the step. So in
`covariance_step` an insertion contributes no approximation in the first term; only the cross term is left.
This is their exact push of the one-insertion density (`Based.unnormalized`) in the language of the step. -/
theorem condC_readout {A : Hol G} {C : SectionData F} {r : ℕ} (hc : H.Selected) (hb : T.Based A C r)
    {k : ℕ} (hr : r ≤ k) (hk : k < N) (v : F.Coeff) (V : Config G (H.S.side k p)) :
    H.condC N p k (T.readout C (k + 1) v) V
      = (((H.S.block k).val : ℂ) ^ d)⁻¹ * T.readout C k v V := by
  have hpos := H.eval_pos hc N p (Nat.succ_le_of_lt hk)
  have hfun : (fun U => T.readout C (k + 1) v U * ((H.rep N p (k + 1)).eval U : ℂ))
      = (T.entries (k + 1) v).density 0 C (H.rep N p (k + 1)) := by
    funext U
    unfold readout
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hpos U).ne')
  have hun := congrFun (hb.unnormalized k hr hk v) V
  have hek : ((H.rep N p k).eval V : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (H.eval_pos hc N p hk.le V).ne'
  have hbne : (((H.S.block k).val : ℂ) ^ d) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (H.S.block k).property.ne')
  unfold RG.History.condC
  rw [hfun]
  unfold readout
  rw [hun, Pi.smul_apply, smul_eq_mul]
  field_simp

end YM.Source.TransferData

namespace YM.RG.History

open MeasureTheory Wilson Lattice Filter

variable {G : Gauge} (A : History G)

/-- The conditional expectation is linear in a constant factor. -/
theorem condC_const_mul (N p k : ℕ) (c : ℂ) (Φ : Config G (A.S.side (k + 1) p) → ℂ)
    (V : Config G (A.S.side k p)) :
    A.condC N p k (fun U => c * Φ U) V = c * A.condC N p k Φ V := by
  have e : (A.levels.clock.op k p).push (A.β N p (k + 1))
        (fun U => c * Φ U * ((A.rep N p (k + 1)).eval U : ℂ)) V
      = c * (A.levels.clock.op k p).push (A.β N p (k + 1))
        (fun U => Φ U * ((A.rep N p (k + 1)).eval U : ℂ)) V := by
    unfold StepData.push
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    show _ • (c * Φ U * _) = c * (_ • (Φ U * _))
    rw [mul_assoc]
    exact (mul_smul_comm _ _ _).symm
  show (A.levels.clock.op k p).push (A.β N p (k + 1))
        (fun U => c * Φ U * ((A.rep N p (k + 1)).eval U : ℂ)) V / ((A.rep N p k).eval V : ℂ)
      = c * ((A.levels.clock.op k p).push (A.β N p (k + 1))
        (fun U => Φ U * ((A.rep N p (k + 1)).eval U : ℂ)) V / ((A.rep N p k).eval V : ℂ))
  rw [e, mul_div_assoc]

/-- **The descent.** The conditional expectation of an observable of the level-`(j + k)` field given the level-`j`
field: `k` steps of `condC`. With `j = 0` it reaches the reference level. -/
def condDown (N p j : ℕ) :
    (k : ℕ) → (Config G (A.S.side (j + k) p) → ℂ) → Config G (A.S.side j p) → ℂ
  | 0, Φ => Φ
  | k + 1, Φ => condDown N p j k (A.condC N p (j + k) Φ)

theorem condDown_succ (N p j k : ℕ) (Φ : Config G (A.S.side (j + (k + 1)) p) → ℂ) :
    A.condDown N p j (k + 1) Φ = A.condDown N p j k (A.condC N p (j + k) Φ) := rfl

theorem condDown_measurable (h : A.Selected) {N p j : ℕ} (k : ℕ) (hk : j + k ≤ N)
    {Φ : Config G (A.S.side (j + k) p) → ℂ} (hΦ : Measurable Φ) :
    Measurable (A.condDown N p j k Φ) := by
  induction k with
  | zero => exact hΦ
  | succ k ih =>
    rw [A.condDown_succ]
    exact ih (by omega) (A.condC_measurable h (show j + k < N by omega) hΦ)

theorem condDown_norm_le (h : A.Selected) {N p j : ℕ} (k : ℕ) (hk : j + k ≤ N)
    {Φ : Config G (A.S.side (j + k) p) → ℂ} (hΦ : Measurable Φ) {M : ℝ} (hM : ∀ U, ‖Φ U‖ ≤ M)
    (V : Config G (A.S.side j p)) : ‖A.condDown N p j k Φ V‖ ≤ M := by
  induction k with
  | zero => exact hM V
  | succ k ih =>
    rw [A.condDown_succ]
    exact ih (by omega) (A.condC_measurable h (show j + k < N by omega) hΦ)
      (fun W => A.condC_norm_le h (show j + k < N by omega) hΦ hM W)

/-- **The tower property over any number of levels.** -/
theorem integral_levelLaw_condDown (h : A.Selected) {N p j : ℕ} (k : ℕ) (hk : j + k ≤ N)
    {Φ : Config G (A.S.side (j + k) p) → ℂ} (hΦ : Measurable Φ) {M : ℝ} (hM : ∀ U, ‖Φ U‖ ≤ M) :
    ∫ U, Φ U ∂A.levelLaw N p (j + k) = ∫ V, A.condDown N p j k Φ V ∂A.levelLaw N p j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [A.condDown_succ]
    exact (A.integral_levelLaw_condC h (show j + k < N by omega) hΦ hM).trans
      (ih (by omega) (A.condC_measurable h (show j + k < N by omega) hΦ)
        (fun W => A.condC_norm_le h (show j + k < N by omega) hΦ hM W))

theorem condDown_const_mul (N p j : ℕ) (c : ℂ) (k : ℕ) (Φ : Config G (A.S.side (j + k) p) → ℂ) :
    A.condDown N p j k (fun U => c * Φ U) = fun V => c * A.condDown N p j k Φ V := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [A.condDown_succ, A.condDown_succ]
    have e : (A.condC N p (j + k) fun U => c * Φ U) = fun V => c * A.condC N p (j + k) Φ V :=
      funext (A.condC_const_mul N p (j + k) c Φ)
    exact (congrArg (A.condDown N p j k) e).trans (ih _)

/-- The projected term of the descent to level `j`: the truncated correlation, in the level-`j` theory, of the
conditional expectations of the two observables. -/
def projectedTerm (N p j k : ℕ) (Φ Ψ : Config G (A.S.side (j + k) p) → ℂ) : ℂ :=
  ∫ V, A.condDown N p j k Φ V * A.condDown N p j k Ψ V ∂A.levelLaw N p j
    - (∫ V, A.condDown N p j k Φ V ∂A.levelLaw N p j) * ∫ V, A.condDown N p j k Ψ V ∂A.levelLaw N p j

/-- The conditional term of the descent to level `j`: the mean over the level-`j` field of the covariance of the
two observables given that field. -/
def conditionalTerm (N p j k : ℕ) (Φ Ψ : Config G (A.S.side (j + k) p) → ℂ) : ℂ :=
  ∫ V, (A.condDown N p j k (fun U => Φ U * Ψ U) V - A.condDown N p j k Φ V * A.condDown N p j k Ψ V)
    ∂A.levelLaw N p j

/-- **The two-point function descends to any level, exactly.** For bounded measurable observables of the
level-`(j + k)` field, the truncated correlation equals the truncated correlation at level `j` of their conditional
expectations plus the mean conditional covariance. No hypothesis on the observables beyond boundedness, and `j`
may be `0`.

This has the shape of the Elser–Sloane positivity descent (Tom, 2026-11-15: "we have the descent already in rh
lean", "Elser–Sloane descent"; thesis receipt `experiments/sage/ch13_engagements/129_elser_sloane_positivity_descent.sage`
§3, §7; rh-lean `intake/raw/plans_2026-11-01/e8fold/E8Fold.lean`: `proj_idem`, `Bf_proj_left`, `proj_add`,
`Bf_proj_self`): one positive form and two complementary projections that are self-adjoint for it, so that the form
of a vector is the sum of the forms of its two projections and each projected form is positive. Here the form is
the covariance at the finer level, the first projection is the conditional expectation given the level-`j` field
and the second is the fluctuation about it. This theorem is the sum rule. The positivity of the two parts, which
is what that descent asserts at every step, is proved below: on an observable and its conjugate the two terms are
the projected variance and the conditional variance (`projectedTerm_conj`, `conditionalTerm_conj`), both are
nonnegative (`projectedVar_nonneg`, `conditionalVar_nonneg`) and they add up to the variance (`variance_descent`).
Positivity carries bounds from the finer level to the coarser one; it does not give the decay asked in
`ProjectedDecay` and `ConditionalDecay`. -/
theorem covariance_descent (h : A.Selected) {N p j k : ℕ} (hk : j + k ≤ N)
    {Φ Ψ : Config G (A.S.side (j + k) p) → ℂ} (hΦ : Measurable Φ) (hΨ : Measurable Ψ)
    {M₁ M₂ : ℝ} (h1 : ∀ U, ‖Φ U‖ ≤ M₁) (h2 : ∀ U, ‖Ψ U‖ ≤ M₂) :
    ∫ U, Φ U * Ψ U ∂A.levelLaw N p (j + k)
        - (∫ U, Φ U ∂A.levelLaw N p (j + k)) * ∫ U, Ψ U ∂A.levelLaw N p (j + k)
      = A.projectedTerm N p j k Φ Ψ + A.conditionalTerm N p j k Φ Ψ := by
  haveI := A.levelLaw_isProbabilityMeasure h (p := p) (show j ≤ N by omega)
  have hΦΨ : Measurable fun U => Φ U * Ψ U := hΦ.mul hΨ
  have hb : ∀ U, ‖Φ U * Ψ U‖ ≤ M₁ * M₂ := fun U => by
    rw [norm_mul]
    exact mul_le_mul (h1 U) (h2 U) (norm_nonneg _) ((norm_nonneg _).trans (h1 U))
  have i1 : Integrable (A.condDown N p j k fun U => Φ U * Ψ U) (A.levelLaw N p j) :=
    Integrable.of_bound (A.condDown_measurable h k hk hΦΨ).aestronglyMeasurable (M₁ * M₂)
      (Eventually.of_forall (A.condDown_norm_le h k hk hΦΨ hb))
  have i2 : Integrable (fun V => A.condDown N p j k Φ V * A.condDown N p j k Ψ V)
      (A.levelLaw N p j) :=
    Integrable.of_bound
      ((A.condDown_measurable h k hk hΦ).mul (A.condDown_measurable h k hk hΨ)).aestronglyMeasurable
      (M₁ * M₂) (Eventually.of_forall fun V => by
        rw [norm_mul]
        exact mul_le_mul (A.condDown_norm_le h k hk hΦ h1 V) (A.condDown_norm_le h k hk hΨ h2 V)
          (norm_nonneg _) ((norm_nonneg _).trans (A.condDown_norm_le h k hk hΦ h1 V)))
  have e1 := A.integral_levelLaw_condDown h k hk hΦ h1
  have e2 := A.integral_levelLaw_condDown h k hk hΨ h2
  have e3 := A.integral_levelLaw_condDown h k hk hΦΨ hb
  unfold projectedTerm conditionalTerm
  rw [integral_sub i1 i2, e1, e2, e3]
  ring

end YM.RG.History

namespace YM.RG.History

open MeasureTheory Wilson Lattice Filter

variable {G : Gauge} (A : History G)

/-- Jensen's inequality for the squared norm: a bounded measurable function and a probability measure. -/
theorem norm_sq_integral_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → ℂ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) :
    ‖∫ x, f x ∂μ‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hfi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable M (Eventually.of_forall hM)
  have hgi : Integrable (fun x => ‖f x‖ ^ 2) μ :=
    Integrable.of_bound (hf.norm.pow_const 2).aestronglyMeasurable (M ^ 2)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hM x) 2)
  have hconv : ConvexOn ℝ Set.univ (fun z : ℂ => ‖z‖ ^ 2) :=
    (convexOn_norm convex_univ).pow (fun _ _ => norm_nonneg _) 2
  exact hconv.map_integral_le (continuous_norm.pow 2).continuousOn isClosed_univ
    (Eventually.of_forall fun _ => Set.mem_univ _) hfi hgi

/-- Jensen's inequality for a nonnegative weight of total mass one. -/
theorem norm_sq_weighted_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {w : α → ℝ}
    (hw0 : ∀ x, 0 ≤ w x) (hwi : Integrable w μ) (hw1 : ∫ x, w x ∂μ = 1) {f : α → ℂ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) :
    ‖∫ x, w x • f x ∂μ‖ ^ 2 ≤ ∫ x, w x * ‖f x‖ ^ 2 ∂μ := by
  obtain ⟨ν, hν⟩ : ∃ ν : Measure α, ν = μ.withDensity fun x => ENNReal.ofReal (w x) := ⟨_, rfl⟩
  have hae : AEMeasurable (fun x => ENNReal.ofReal (w x)) μ := hwi.aemeasurable.ennreal_ofReal
  haveI : IsProbabilityMeasure ν := ⟨by
    rw [hν, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hwi (Eventually.of_forall hw0), hw1, ENNReal.ofReal_one]⟩
  have c1 : ∫ x, f x ∂ν = ∫ x, w x • f x ∂μ := by
    rw [hν, integral_withDensity_eq_integral_toReal_smul₀ hae
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show (ENNReal.ofReal (w x)).toReal • f x = w x • f x
    rw [ENNReal.toReal_ofReal (hw0 x)]
  have c2 : ∫ x, ‖f x‖ ^ 2 ∂ν = ∫ x, w x * ‖f x‖ ^ 2 ∂μ := by
    rw [hν, integral_withDensity_eq_integral_toReal_smul₀ hae
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show (ENNReal.ofReal (w x)).toReal • ‖f x‖ ^ 2 = w x * ‖f x‖ ^ 2
    rw [ENNReal.toReal_ofReal (hw0 x), smul_eq_mul]
  rw [← c1, ← c2]
  exact norm_sq_integral_le ν hf hM

/-- **Jensen's inequality for one step of the renormalisation group.** The squared norm of the conditional
expectation is at most the conditional expectation of the squared norm, at every coarse configuration. -/
theorem condC_sq_le (h : A.Selected) {N p k : ℕ} (hk : k < N)
    {Φ : Config G (A.S.side (k + 1) p) → ℂ} (hΦ : Measurable Φ) {M : ℝ} (hM : ∀ U, ‖Φ U‖ ≤ M)
    (V : Config G (A.S.side k p)) :
    ‖A.condC N p k Φ V‖ ^ 2 ≤ A.cond N p k (fun U => ‖Φ U‖ ^ 2) V := by
  have hker := A.levels.transition_mass k p (A.β N p (k + 1))
  have hpos := A.eval_pos h N p hk.le V
  have hint := A.eval_integrable h (p := p) (Nat.succ_le_of_lt hk)
  have hnn := A.eval_nonneg h N p (Nat.succ_le_of_lt hk)
  have hstep : (A.rep N p k).eval V
      = (A.levels.clock.op k p).push (A.β N p (k + 1)) (A.rep N p (k + 1)).eval V :=
    congrFun (h.steps N p k hk).1 V
  obtain ⟨w, hw⟩ : ∃ w : Config G (A.S.side (k + 1) p) → ℝ, ∀ U, w U =
      (A.levels.clock.op k p).density (A.β N p (k + 1)) U V * (A.rep N p (k + 1)).eval U
        / (A.rep N p k).eval V := ⟨_, fun _ => rfl⟩
  have hw0 : ∀ U, 0 ≤ w U := fun U => by
    rw [hw]
    exact div_nonneg (mul_nonneg (hker.positive U V) (hnn U)) hpos.le
  have hslice : Integrable (fun U => (A.levels.clock.op k p).density (A.β N p (k + 1)) U V
      • (A.rep N p (k + 1)).eval U) (prior G (A.S.side (k + 1) p)) :=
    StepData.push_slice hker V _ hint
  have hwi : Integrable w (prior G (A.S.side (k + 1) p)) := by
    rw [show w = fun U => (A.levels.clock.op k p).density (A.β N p (k + 1)) U V
        * (A.rep N p (k + 1)).eval U / (A.rep N p k).eval V from funext hw]
    exact hslice.div_const _
  have hw1 : ∫ U, w U ∂prior G (A.S.side (k + 1) p) = 1 := by
    simp_rw [hw]
    rw [integral_div]
    show (A.levels.clock.op k p).push (A.β N p (k + 1)) (A.rep N p (k + 1)).eval V
      / (A.rep N p k).eval V = 1
    rw [← hstep, div_self hpos.ne']
  have e1 : A.condC N p k Φ V = ∫ U, w U • Φ U ∂prior G (A.S.side (k + 1) p) := by
    show (∫ U, (A.levels.clock.op k p).density (A.β N p (k + 1)) U V
        • (Φ U * ((A.rep N p (k + 1)).eval U : ℂ)) ∂prior G (A.S.side (k + 1) p))
        / ((A.rep N p k).eval V : ℂ) = _
    rw [← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    show _ • (Φ U * _) / _ = w U • Φ U
    rw [hw, Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  have e2 : A.cond N p k (fun U => ‖Φ U‖ ^ 2) V
      = ∫ U, w U * ‖Φ U‖ ^ 2 ∂prior G (A.S.side (k + 1) p) := by
    show (∫ U, (A.levels.clock.op k p).density (A.β N p (k + 1)) U V
        • (‖Φ U‖ ^ 2 * (A.rep N p (k + 1)).eval U) ∂prior G (A.S.side (k + 1) p))
        / (A.rep N p k).eval V = _
    rw [← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    show _ • (‖Φ U‖ ^ 2 * _) / _ = w U * ‖Φ U‖ ^ 2
    rw [hw, smul_eq_mul]
    ring
  rw [e1, e2]
  exact norm_sq_weighted_le _ hw0 hwi hw1 hΦ hM

/-- One step contracts the mean square. -/
theorem integral_norm_sq_condC_le (h : A.Selected) {N p k : ℕ} (hk : k < N)
    {Φ : Config G (A.S.side (k + 1) p) → ℂ} (hΦ : Measurable Φ) {M : ℝ} (hM : ∀ U, ‖Φ U‖ ≤ M) :
    ∫ V, ‖A.condC N p k Φ V‖ ^ 2 ∂A.levelLaw N p k ≤ ∫ U, ‖Φ U‖ ^ 2 ∂A.levelLaw N p (k + 1) := by
  haveI := A.levelLaw_isProbabilityMeasure h (p := p) hk.le
  have hsq : Measurable fun U => ‖Φ U‖ ^ 2 := hΦ.norm.pow_const 2
  have hsqb : ∀ U, |‖Φ U‖ ^ 2| ≤ M ^ 2 := fun U => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM U) 2
  rw [A.integral_levelLaw_cond h hk hsq hsqb]
  refine integral_mono ?_ ?_ (fun V => A.condC_sq_le h hk hΦ hM V)
  · exact Integrable.of_bound ((A.condC_measurable h hk hΦ).norm.pow_const 2).aestronglyMeasurable
      (M ^ 2) (Eventually.of_forall fun V => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (A.condC_norm_le h hk hΦ hM V) 2)
  · exact Integrable.of_bound (A.cond_measurable h hk hsq).aestronglyMeasurable (M ^ 2)
      (Eventually.of_forall fun V => by
        rw [Real.norm_eq_abs]
        exact A.cond_abs_le h hk hsq (sq_nonneg M) hsqb V)

/-- **The descent contracts the mean square**, over any number of levels. -/
theorem integral_norm_sq_condDown_le (h : A.Selected) {N p j : ℕ} (k : ℕ) (hk : j + k ≤ N)
    {Φ : Config G (A.S.side (j + k) p) → ℂ} (hΦ : Measurable Φ) {M : ℝ} (hM : ∀ U, ‖Φ U‖ ≤ M) :
    ∫ V, ‖A.condDown N p j k Φ V‖ ^ 2 ∂A.levelLaw N p j
      ≤ ∫ U, ‖Φ U‖ ^ 2 ∂A.levelLaw N p (j + k) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [A.condDown_succ]
    exact (ih (by omega) (A.condC_measurable h (show j + k < N by omega) hΦ)
      (fun W => A.condC_norm_le h (show j + k < N by omega) hΦ hM W)).trans
      (A.integral_norm_sq_condC_le h (show j + k < N by omega) hΦ hM)

/-- The conditional expectation commutes with complex conjugation: the kernel and the densities are real. -/
theorem condC_conj (N p k : ℕ) (Φ : Config G (A.S.side (k + 1) p) → ℂ) (V : Config G (A.S.side k p)) :
    A.condC N p k (fun U => (starRingEnd ℂ) (Φ U)) V = (starRingEnd ℂ) (A.condC N p k Φ V) := by
  show (A.levels.clock.op k p).push (A.β N p (k + 1))
        (fun U => (starRingEnd ℂ) (Φ U) * ((A.rep N p (k + 1)).eval U : ℂ)) V / ((A.rep N p k).eval V : ℂ)
      = (starRingEnd ℂ) ((A.levels.clock.op k p).push (A.β N p (k + 1))
        (fun U => Φ U * ((A.rep N p (k + 1)).eval U : ℂ)) V / ((A.rep N p k).eval V : ℂ))
  rw [map_div₀, Complex.conj_ofReal]
  congr 1
  unfold StepData.push
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  show _ • ((starRingEnd ℂ) (Φ U) * _) = (starRingEnd ℂ) (_ • (Φ U * _))
  rw [Complex.real_smul, Complex.real_smul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]

theorem condDown_conj (N p j : ℕ) (k : ℕ) (Φ : Config G (A.S.side (j + k) p) → ℂ) :
    A.condDown N p j k (fun U => (starRingEnd ℂ) (Φ U))
      = fun V => (starRingEnd ℂ) (A.condDown N p j k Φ V) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [A.condDown_succ, A.condDown_succ]
    have e : (A.condC N p (j + k) fun U => (starRingEnd ℂ) (Φ U))
        = fun V => (starRingEnd ℂ) (A.condC N p (j + k) Φ V) := funext (A.condC_conj N p (j + k) Φ)
    exact (congrArg (A.condDown N p j k) e).trans (ih _)

/-- The projected variance: the variance, in the level-`j` theory, of the conditional expectation. -/
def projectedVar (N p j k : ℕ) (Φ : Config G (A.S.side (j + k) p) → ℂ) : ℝ :=
  ∫ V, ‖A.condDown N p j k Φ V‖ ^ 2 ∂A.levelLaw N p j
    - ‖∫ V, A.condDown N p j k Φ V ∂A.levelLaw N p j‖ ^ 2

/-- The conditional variance: the mean square lost by the conditional expectation. -/
def conditionalVar (N p j k : ℕ) (Φ : Config G (A.S.side (j + k) p) → ℂ) : ℝ :=
  ∫ U, ‖Φ U‖ ^ 2 ∂A.levelLaw N p (j + k) - ∫ V, ‖A.condDown N p j k Φ V‖ ^ 2 ∂A.levelLaw N p j

/-- **The projected part is positive.** -/
theorem projectedVar_nonneg (h : A.Selected) {N p j : ℕ} (k : ℕ) (hk : j + k ≤ N)
    {Φ : Config G (A.S.side (j + k) p) → ℂ} (hΦ : Measurable Φ) {M : ℝ} (hM : ∀ U, ‖Φ U‖ ≤ M) :
    0 ≤ A.projectedVar N p j k Φ := by
  haveI := A.levelLaw_isProbabilityMeasure h (p := p) (show j ≤ N by omega)
  exact sub_nonneg.mpr
    (norm_sq_integral_le _ (A.condDown_measurable h k hk hΦ) (A.condDown_norm_le h k hk hΦ hM))

/-- **The conditional part is positive.** -/
theorem conditionalVar_nonneg (h : A.Selected) {N p j : ℕ} (k : ℕ) (hk : j + k ≤ N)
    {Φ : Config G (A.S.side (j + k) p) → ℂ} (hΦ : Measurable Φ) {M : ℝ} (hM : ∀ U, ‖Φ U‖ ≤ M) :
    0 ≤ A.conditionalVar N p j k Φ :=
  sub_nonneg.mpr (A.integral_norm_sq_condDown_le h k hk hΦ hM)

/-- **The positivity descent.** The variance of an observable of the level-`(j + k)` field is the sum of its
projected variance and its conditional variance, and both are nonnegative
(`projectedVar_nonneg`, `conditionalVar_nonneg`). -/
theorem variance_descent (h : A.Selected) {N p j : ℕ} (k : ℕ) (hk : j + k ≤ N)
    {Φ : Config G (A.S.side (j + k) p) → ℂ} (hΦ : Measurable Φ) {M : ℝ} (hM : ∀ U, ‖Φ U‖ ≤ M) :
    ∫ U, ‖Φ U‖ ^ 2 ∂A.levelLaw N p (j + k) - ‖∫ U, Φ U ∂A.levelLaw N p (j + k)‖ ^ 2
      = A.projectedVar N p j k Φ + A.conditionalVar N p j k Φ := by
  unfold projectedVar conditionalVar
  rw [A.integral_levelLaw_condDown h k hk hΦ hM]
  ring

/-- The projected variance never exceeds the variance at the finer level. -/
theorem projectedVar_le (h : A.Selected) {N p j : ℕ} (k : ℕ) (hk : j + k ≤ N)
    {Φ : Config G (A.S.side (j + k) p) → ℂ} (hΦ : Measurable Φ) {M : ℝ} (hM : ∀ U, ‖Φ U‖ ≤ M) :
    A.projectedVar N p j k Φ
      ≤ ∫ U, ‖Φ U‖ ^ 2 ∂A.levelLaw N p (j + k) - ‖∫ U, Φ U ∂A.levelLaw N p (j + k)‖ ^ 2 := by
  rw [A.variance_descent h k hk hΦ hM]
  exact le_add_of_nonneg_right (A.conditionalVar_nonneg h k hk hΦ hM)

/-- The projected term of the descent, on an observable and its conjugate, is the projected variance. -/
theorem projectedTerm_conj (N p j k : ℕ) (Φ : Config G (A.S.side (j + k) p) → ℂ) :
    A.projectedTerm N p j k Φ (fun U => (starRingEnd ℂ) (Φ U)) = ((A.projectedVar N p j k Φ : ℝ) : ℂ) := by
  have e1 : ∫ V, A.condDown N p j k Φ V * (starRingEnd ℂ) (A.condDown N p j k Φ V) ∂A.levelLaw N p j
      = ((∫ V, ‖A.condDown N p j k Φ V‖ ^ 2 ∂A.levelLaw N p j : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    show A.condDown N p j k Φ V * (starRingEnd ℂ) (A.condDown N p j k Φ V)
      = ((‖A.condDown N p j k Φ V‖ ^ 2 : ℝ) : ℂ)
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold projectedTerm projectedVar
  simp only [A.condDown_conj]
  rw [e1, integral_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact (Complex.ofReal_sub _ _).symm

/-- The conditional term of the descent, on an observable and its conjugate, is the conditional variance. -/
theorem conditionalTerm_conj (h : A.Selected) {N p j : ℕ} (k : ℕ) (hk : j + k ≤ N)
    {Φ : Config G (A.S.side (j + k) p) → ℂ} (hΦ : Measurable Φ) {M : ℝ} (hM : ∀ U, ‖Φ U‖ ≤ M) :
    A.conditionalTerm N p j k Φ (fun U => (starRingEnd ℂ) (Φ U))
      = ((A.conditionalVar N p j k Φ : ℝ) : ℂ) := by
  have hconj : Measurable fun U => (starRingEnd ℂ) (Φ U) := Complex.continuous_conj.measurable.comp hΦ
  have hMc : ∀ U, ‖(starRingEnd ℂ) (Φ U)‖ ≤ M := fun U => by
    rw [RCLike.norm_conj]
    exact hM U
  have hd := A.covariance_descent h hk hΦ hconj hM hMc
  have eN : ∫ U, Φ U * (starRingEnd ℂ) (Φ U) ∂A.levelLaw N p (j + k)
      = ((∫ U, ‖Φ U‖ ^ 2 ∂A.levelLaw N p (j + k) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    show Φ U * (starRingEnd ℂ) (Φ U) = ((‖Φ U‖ ^ 2 : ℝ) : ℂ)
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [A.projectedTerm_conj, eN, integral_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hd
  have hv := A.variance_descent h k hk hΦ hM
  have hc : A.conditionalTerm N p j k Φ (fun U => (starRingEnd ℂ) (Φ U))
      = ((∫ U, ‖Φ U‖ ^ 2 ∂A.levelLaw N p (j + k) : ℝ) : ℂ)
        - ((‖∫ U, Φ U ∂A.levelLaw N p (j + k)‖ ^ 2 : ℝ) : ℂ) - ((A.projectedVar N p j k Φ : ℝ) : ℂ) := by
    rw [hd]
    ring
  rw [hc, ← Complex.ofReal_sub, ← Complex.ofReal_sub, hv]
  congr 1
  ring

end YM.RG.History

namespace YM.Multi

open RG Wilson Lattice Marker MeasureTheory Filter

variable {G : Gauge} {V : Type} [Fintype V] [DecidableEq V] {R : Census V} {C : Family G}
  {d p k i N : ℕ} {v : V → C.label d} {o : ∀ j, V → Site (C.side j p)} {D : ∀ j, Roll C R p j}

/-- **The readout of a group of insertions at level `j`**: the density carrying the insertions of the group `t`
(their `many … .part t`), over the density without insertions. -/
def modeReadout (C : Family G) (R : Census V) (D : ∀ j, Roll C R p j) (N j : ℕ) (t : R.Mode)
    (U : Config G (C.side j p)) : ℂ :=
  (many (C.path.rep N p j) R (D j) U).part t / ((C.path.rep N p j).eval U : ℂ)

/-- **Every group of insertions passes the level step exactly.** For their multi-insertion descent
(`Rolling`), the conditional expectation of the readout of a group at level `j + 1` is its readout at level `j`,
up to the step's scaling factor to the power of the size of the group. This is `Rolling.exacts` in the language
of the step. -/
theorem condC_modeReadout (hc : C.path.Selected) (hY : Rolling C R v o k i N D) {j : ℕ}
    (hij : i ≤ j) (hj : j < N) (t : R.Mode) (W : Config G (C.side j p)) :
    C.path.condC N p j (modeReadout C R D N (j + 1) t) W
      = (((touch C d j : ℝ) : ℂ) ^ t.val.card)⁻¹ * modeReadout C R D N j t W := by
  have hpos := C.path.eval_pos hc N p (Nat.succ_le_of_lt hj)
  have hfun : (fun U => modeReadout C R D N (j + 1) t U * ((C.path.rep N p (j + 1)).eval U : ℂ))
      = fun U => (many (C.path.rep N p (j + 1)) R (D (j + 1)) U).part t := by
    funext U
    unfold modeReadout
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hpos U).ne')
  have hun := congrFun (hY.exacts j hij hj t) W
  have hek : ((C.path.rep N p j).eval W : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (C.path.eval_pos hc N p hj.le W).ne'
  have htne : (((touch C d j : ℝ) : ℂ) ^ t.val.card) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (touch_pos C d j).ne')
  unfold RG.History.condC
  rw [hfun]
  unfold modeReadout
  rw [hun, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- The readout at the coarser level as the scaled conditional expectation of the readout at the finer one. -/
theorem modeReadout_eq (hc : C.path.Selected) (hY : Rolling C R v o k i N D) {j : ℕ}
    (hij : i ≤ j) (hj : j < N) (t : R.Mode) :
    modeReadout C R D N j t = fun W => ((touch C d j : ℝ) : ℂ) ^ t.val.card
      * C.path.condC N p j (modeReadout C R D N (j + 1) t) W := by
  funext W
  have htne : (((touch C d j : ℝ) : ℂ) ^ t.val.card) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (touch_pos C d j).ne')
  rw [condC_modeReadout hc hY hij hj t W, ← mul_assoc, mul_inv_cancel₀ htne, one_mul]

/-- The mean of the readout of a group across one step. -/
theorem integral_modeReadout_step (hc : C.path.Selected) (hY : Rolling C R v o k i N D) {j : ℕ}
    (hij : i ≤ j) (hj : j < N) (t : R.Mode)
    (hm : Measurable (modeReadout C R D N (j + 1) t)) {M : ℝ}
    (hM : ∀ U, ‖modeReadout C R D N (j + 1) t U‖ ≤ M) :
    ∫ U, modeReadout C R D N (j + 1) t U ∂C.path.levelLaw N p (j + 1)
      = (((touch C d j : ℝ) : ℂ) ^ t.val.card)⁻¹
        * ∫ W, modeReadout C R D N j t W ∂C.path.levelLaw N p j := by
  rw [C.path.integral_levelLaw_condC hc hj hm hM, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun W => condC_modeReadout hc hY hij hj t W)

/-- **The cross term is the change of the mean connected readout.** For two groups `a`, `b` of insertions and
their union `ab`, write `K = (readout of ab) − (readout of a)(readout of b)` for the connected readout. The cross
term of the level step for the readouts of `a` and `b` is the scaled mean of `K` at the coarser level minus the
mean of `K` at the finer level: the part of the joint density of the two groups that is created by this step. The
hypotheses are that the three readouts at the finer level are measurable and bounded. -/
theorem cross_pair (hc : C.path.Selected) (hY : Rolling C R v o k i N D) {j : ℕ}
    (hij : i ≤ j) (hj : j < N) (a b ab : R.Mode) (hcard : ab.val.card = a.val.card + b.val.card)
    (hma : Measurable (modeReadout C R D N (j + 1) a))
    (hmb : Measurable (modeReadout C R D N (j + 1) b))
    (hmab : Measurable (modeReadout C R D N (j + 1) ab))
    {Ma Mb Mab : ℝ} (hMa0 : 0 ≤ Ma) (hMa : ∀ U, ‖modeReadout C R D N (j + 1) a U‖ ≤ Ma)
    (hMb : ∀ U, ‖modeReadout C R D N (j + 1) b U‖ ≤ Mb)
    (hMab : ∀ U, ‖modeReadout C R D N (j + 1) ab U‖ ≤ Mab) :
    ∫ W, (C.path.condC N p j
            (fun U => modeReadout C R D N (j + 1) a U * modeReadout C R D N (j + 1) b U) W
          - C.path.condC N p j (modeReadout C R D N (j + 1) a) W
            * C.path.condC N p j (modeReadout C R D N (j + 1) b) W) ∂C.path.levelLaw N p j
      = (((touch C d j : ℝ) : ℂ) ^ ab.val.card)⁻¹
          * ∫ W, (modeReadout C R D N j ab W - modeReadout C R D N j a W * modeReadout C R D N j b W)
              ∂C.path.levelLaw N p j
        - ∫ U, (modeReadout C R D N (j + 1) ab U
              - modeReadout C R D N (j + 1) a U * modeReadout C R D N (j + 1) b U)
            ∂C.path.levelLaw N p (j + 1) := by
  haveI := C.path.levelLaw_isProbabilityMeasure hc (p := p) hj.le
  haveI := C.path.levelLaw_isProbabilityMeasure hc (p := p) (Nat.succ_le_of_lt hj)
  have hMb0 : 0 ≤ Mb := (norm_nonneg _).trans (hMb fun _ => 1)
  -- integrability at the finer level
  have iAB' : Integrable (modeReadout C R D N (j + 1) ab) (C.path.levelLaw N p (j + 1)) :=
    Integrable.of_bound hmab.aestronglyMeasurable Mab (Eventually.of_forall hMab)
  have iP' : Integrable
      (fun U => modeReadout C R D N (j + 1) a U * modeReadout C R D N (j + 1) b U)
      (C.path.levelLaw N p (j + 1)) :=
    Integrable.of_bound (hma.mul hmb).aestronglyMeasurable (Ma * Mb)
      (Eventually.of_forall fun U => by
        rw [norm_mul]
        exact mul_le_mul (hMa U) (hMb U) (norm_nonneg _) hMa0)
  -- the readouts at the coarser level
  have ea := modeReadout_eq hc hY hij hj a
  have eb := modeReadout_eq hc hY hij hj b
  have eab := modeReadout_eq hc hY hij hj ab
  have ca := C.path.condC_measurable hc hj hma
  have cb := C.path.condC_measurable hc hj hmb
  have cab := C.path.condC_measurable hc hj hmab
  have iAB : Integrable (modeReadout C R D N j ab) (C.path.levelLaw N p j) := by
    rw [eab]
    exact (Integrable.of_bound cab.aestronglyMeasurable Mab
      (Eventually.of_forall fun W => C.path.condC_norm_le hc hj hmab hMab W)).const_mul _
  have iP : Integrable (fun W => modeReadout C R D N j a W * modeReadout C R D N j b W)
      (C.path.levelLaw N p j) := by
    rw [ea, eb]
    have hprod : Integrable (fun W => C.path.condC N p j (modeReadout C R D N (j + 1) a) W
        * C.path.condC N p j (modeReadout C R D N (j + 1) b) W) (C.path.levelLaw N p j) :=
      Integrable.of_bound (ca.mul cb).aestronglyMeasurable (Ma * Mb)
        (Eventually.of_forall fun W => by
          rw [norm_mul]
          exact mul_le_mul (C.path.condC_norm_le hc hj hma hMa W)
            (C.path.condC_norm_le hc hj hmb hMb W) (norm_nonneg _) hMa0)
    have hc2 := hprod.const_mul
      (((touch C d j : ℝ) : ℂ) ^ a.val.card * ((touch C d j : ℝ) : ℂ) ^ b.val.card)
    refine hc2.congr (Eventually.of_forall fun W => ?_)
    show _ = _
    ring
  have e1 := C.path.integral_cross hc hj hma hmb hMa0 hMa hMb
  have e2 : ∫ W, C.path.condC N p j (modeReadout C R D N (j + 1) a) W
        * C.path.condC N p j (modeReadout C R D N (j + 1) b) W ∂C.path.levelLaw N p j
      = (((touch C d j : ℝ) : ℂ) ^ ab.val.card)⁻¹
        * ∫ W, modeReadout C R D N j a W * modeReadout C R D N j b W ∂C.path.levelLaw N p j := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun W => ?_)
    show C.path.condC N p j (modeReadout C R D N (j + 1) a) W
        * C.path.condC N p j (modeReadout C R D N (j + 1) b) W
      = (((touch C d j : ℝ) : ℂ) ^ ab.val.card)⁻¹
        * (modeReadout C R D N j a W * modeReadout C R D N j b W)
    rw [condC_modeReadout hc hY hij hj a W, condC_modeReadout hc hY hij hj b W, hcard, pow_add,
      mul_inv]
    ring
  have e3 := integral_modeReadout_step hc hY hij hj ab hmab hMab
  rw [e1, e2, integral_sub iAB iP, integral_sub iAB' iP', e3]
  ring

/-- **At the finest level the readout of a group is the product of its insertions**, each with the factor
`a_N^d` of their normalisation. This is their `first_prepare` and `Single.cache_full`. -/
theorem modeReadout_top (H : C.Makes) (hY : Rolling C R v o k i N D) (hx : C.ref d ≤ N) (s : R.Mode)
    (U : Config G (C.side N p)) :
    modeReadout C R D N N s U = ∏ x ∈ s.val, ((C.S.a N : ℂ) ^ d * C.O N p (v x) (o N x) U) := by
  have hne : ((C.path.rep N p N).eval U : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (C.path.eval_pos H.wilson N p le_rfl U).ne'
  unfold modeReadout
  rw [hY.starts, first_prepare (C.path.rep N p N) (fun x => Single.cache C (v x) (o N x))
    (H.wilson.represents N p N le_rfl).good.labels
    (fun x => Single.cache_weight H (o N x) (v x)) R s U, mul_div_cancel_left₀ _ hne]
  exact Finset.prod_congr rfl fun x _ => Single.cache_full H (o N x) hx (v x) U

/-- The readouts are measurable and bounded at every level of the descent. -/
theorem modeReadout_regular (H : C.Makes) (hY : Rolling C R v o k i N D) (hx : C.ref d ≤ N)
    (t : R.Mode) {j : ℕ} (hj : j ≤ N) :
    i ≤ j → Measurable (modeReadout C R D N j t) ∧
      ∃ M : ℝ, ∀ U, ‖modeReadout C R D N j t U‖ ≤ M := by
  induction hj using Nat.decreasingInduction with
  | self =>
    intro _
    have hcont : Continuous fun U : Config G (C.side N p) =>
        ∏ x ∈ t.val, ((C.S.a N : ℂ) ^ d * C.O N p (v x) (o N x) U) :=
      continuous_finsetProd _ fun x _ => continuous_const.mul (C.continuousO N p d (v x) (o N x))
    have he : modeReadout C R D N N t
        = fun U => ∏ x ∈ t.val, ((C.S.a N : ℂ) ^ d * C.O N p (v x) (o N x) U) :=
      funext (modeReadout_top H hY hx t)
    rw [he]
    obtain ⟨M, hM⟩ := (isCompact_range hcont.norm).bddAbove
    exact ⟨hcont.measurable, M, fun U => hM (Set.mem_range_self U)⟩
  | of_succ j hj ih =>
    intro hij
    obtain ⟨hm, M, hM⟩ := ih (hij.trans (Nat.le_succ j))
    rw [modeReadout_eq H.wilson hY hij hj t]
    refine ⟨(C.path.condC_measurable H.wilson hj hm).const_mul _,
      ‖((touch C d j : ℝ) : ℂ) ^ t.val.card‖ * M, fun W => ?_⟩
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (C.path.condC_norm_le H.wilson hj hm hM W) (norm_nonneg _)

/-- The product of the scaling factors of the steps from level `i` up to level `N`. -/
def scaleTo (C : Family G) (d i N : ℕ) : ℂ := ∏ j ∈ Finset.Ico i N, ((touch C d j : ℝ) : ℂ)

/-- **The mean of the readout of a group, telescoped.** At level `j` it is the mean at the finest level times
the scaling factors of the steps between, to the power of the size of the group. -/
theorem integral_modeReadout_telescope (H : C.Makes) (hY : Rolling C R v o k i N D)
    (hx : C.ref d ≤ N) (t : R.Mode) {j : ℕ} (hj : j ≤ N) :
    i ≤ j → ∫ W, modeReadout C R D N j t W ∂C.path.levelLaw N p j
      = scaleTo C d j N ^ t.val.card * ∫ U, modeReadout C R D N N t U ∂C.path.levelLaw N p N := by
  induction hj using Nat.decreasingInduction with
  | self =>
    intro _
    simp [scaleTo]
  | of_succ j hj ih =>
    intro hij
    obtain ⟨hm, M, hM⟩ := modeReadout_regular H hY hx t (Nat.succ_le_of_lt hj)
      (hij.trans (Nat.le_succ j))
    have hstep := integral_modeReadout_step H.wilson hY hij hj t hm hM
    have htne : (((touch C d j : ℝ) : ℂ) ^ t.val.card) ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (touch_pos C d j).ne')
    have e : ∫ W, modeReadout C R D N j t W ∂C.path.levelLaw N p j
        = ((touch C d j : ℝ) : ℂ) ^ t.val.card
          * ∫ U, modeReadout C R D N (j + 1) t U ∂C.path.levelLaw N p (j + 1) := by
      rw [hstep, ← mul_assoc, mul_inv_cancel₀ htne, one_mul]
    rw [e, ih (hij.trans (Nat.le_succ j))]
    unfold scaleTo
    rw [Finset.prod_eq_prod_Ico_succ_bot hj, mul_pow]
    ring

/-- **The exact two-point formula.** For their multi-insertion descent from the finest level `N` down to a level
`i`, and two disjoint groups `a`, `b` of insertions with union `ab`: the truncated Wilson correlation of the two
products of insertions, times the scaling factors, is the truncated correlation at level `i` of the two groups'
readouts plus the mean at level `i` of the connected readout `(readout of ab) − (readout of a)(readout of b)`.
The first term is a correlation in the level-`i` theory of two functionals, one for each group. The second is
everything the steps between the two levels created jointly. No hypothesis beyond their descent. -/
theorem two_point_formula (H : C.Makes) (hY : Rolling C R v o k i N D) (hx : C.ref d ≤ N)
    (hiN : i ≤ N) (a b ab : R.Mode) (hab : ab.val = a.val ∪ b.val) (hdisj : Disjoint a.val b.val) :
    ((C.S.a N : ℂ) ^ d * scaleTo C d i N) ^ ab.val.card *
        (∫ U, (∏ x ∈ a.val, C.O N p (v x) (o N x) U) * (∏ x ∈ b.val, C.O N p (v x) (o N x) U)
            ∂law G (C.side N p) (C.beta N p)
          - (∫ U, ∏ x ∈ a.val, C.O N p (v x) (o N x) U ∂law G (C.side N p) (C.beta N p))
            * ∫ U, ∏ x ∈ b.val, C.O N p (v x) (o N x) U ∂law G (C.side N p) (C.beta N p))
      = (∫ W, modeReadout C R D N i a W * modeReadout C R D N i b W ∂C.path.levelLaw N p i
          - (∫ W, modeReadout C R D N i a W ∂C.path.levelLaw N p i)
            * ∫ W, modeReadout C R D N i b W ∂C.path.levelLaw N p i)
        + ∫ W, (modeReadout C R D N i ab W - modeReadout C R D N i a W * modeReadout C R D N i b W)
            ∂C.path.levelLaw N p i := by
  haveI := C.path.levelLaw_isProbabilityMeasure H.wilson (p := p) hiN
  have hca : ab.val.card = a.val.card + b.val.card := by
    rw [hab, Finset.card_union_of_disjoint hdisj]
  obtain ⟨hma, Ma, hMa⟩ := modeReadout_regular H hY hx a hiN le_rfl
  obtain ⟨hmb, Mb, hMb⟩ := modeReadout_regular H hY hx b hiN le_rfl
  obtain ⟨hmab, Mab, hMab⟩ := modeReadout_regular H hY hx ab hiN le_rfl
  have ta := integral_modeReadout_telescope H hY hx a hiN le_rfl
  have tb := integral_modeReadout_telescope H hY hx b hiN le_rfl
  have tab := integral_modeReadout_telescope H hY hx ab hiN le_rfl
  have top : ∀ t : R.Mode, ∫ U, modeReadout C R D N N t U ∂C.path.levelLaw N p N
      = ((C.S.a N : ℂ) ^ d) ^ t.val.card
        * ∫ U, ∏ x ∈ t.val, C.O N p (v x) (o N x) U ∂law G (C.side N p) (C.beta N p) := by
    intro t
    rw [C.path.levelLaw_top H.wilson, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    show modeReadout C R D N N t U = _
    rw [modeReadout_top H hY hx t U, Finset.prod_mul_distrib, Finset.prod_const]
  have hW : ∫ U, ∏ x ∈ ab.val, C.O N p (v x) (o N x) U ∂law G (C.side N p) (C.beta N p)
      = ∫ U, (∏ x ∈ a.val, C.O N p (v x) (o N x) U) * (∏ x ∈ b.val, C.O N p (v x) (o N x) U)
          ∂law G (C.side N p) (C.beta N p) :=
    integral_congr_ae (Eventually.of_forall fun U => by
      show ∏ x ∈ ab.val, C.O N p (v x) (o N x) U = _
      rw [hab, Finset.prod_union hdisj])
  have iAB : Integrable (modeReadout C R D N i ab) (C.path.levelLaw N p i) :=
    Integrable.of_bound hmab.aestronglyMeasurable Mab (Eventually.of_forall hMab)
  have iP : Integrable (fun W => modeReadout C R D N i a W * modeReadout C R D N i b W)
      (C.path.levelLaw N p i) :=
    Integrable.of_bound (hma.mul hmb).aestronglyMeasurable (Ma * Mb)
      (Eventually.of_forall fun W => by
        rw [norm_mul]
        exact mul_le_mul (hMa W) (hMb W) (norm_nonneg _) ((norm_nonneg _).trans (hMa W)))
  rw [integral_sub iAB iP, tab, ta, tb, top ab, top a, top b, hW, hca]
  ring

/-- **The descent of a readout.** For their multi-insertion descent, the conditional expectation of the readout of
a group at level `j + r` given the level-`j` field is its readout at level `j`, divided by the scaling factors of
the steps between. So for their insertions the general descent `History.condDown` is computed by their grouped
pushes, down to the level where their descent stops. -/
theorem condDown_modeReadout (hc : C.path.Selected) (hY : Rolling C R v o k i N D) (t : R.Mode) {j : ℕ}
    (hij : i ≤ j) (r : ℕ) (hr : j + r ≤ N) :
    C.path.condDown N p j r (modeReadout C R D N (j + r) t)
      = fun W => (scaleTo C d j (j + r) ^ t.val.card)⁻¹ * modeReadout C R D N j t W := by
  induction r with
  | zero =>
    funext W
    show modeReadout C R D N j t W = (scaleTo C d j j ^ t.val.card)⁻¹ * modeReadout C R D N j t W
    simp [scaleTo]
  | succ r ih =>
    have hstep : C.path.condC N p (j + r) (modeReadout C R D N (j + (r + 1)) t)
        = fun W => (((touch C d (j + r) : ℝ) : ℂ) ^ t.val.card)⁻¹ * modeReadout C R D N (j + r) t W :=
      funext (condC_modeReadout hc hY (show i ≤ j + r by omega) (show j + r < N by omega) t)
    have hsc : scaleTo C d j (j + (r + 1)) = scaleTo C d j (j + r) * ((touch C d (j + r) : ℝ) : ℂ) := by
      unfold scaleTo
      exact Finset.prod_Ico_succ_top (Nat.le_add_right j r) _
    rw [C.path.condDown_succ]
    refine (congrArg (C.path.condDown N p j r) hstep).trans ?_
    rw [C.path.condDown_const_mul, ih (by omega), hsc, mul_pow, mul_inv]
    funext W
    beta_reduce
    ring

end YM.Multi

namespace YM.Multi

open RG Wilson Lattice Marker MeasureTheory Filter

/-- **Where separation enters their estimates.** Their `fare` of a set of sites, `exp(−r · coverNumber B X)` with
`coverNumber` the least number of `B`-balls with connected union covering `X`, is exponentially small in the
distance between any two points of the set (their `Corona.extent`). -/
theorem fare_le_of_separation (P : BudgetPoint) {r : ℝ} (hr : 0 ≤ r) {n : Side} (X : Support n)
    {x y : Site n} (hx : x ∈ X) (hy : y ∈ X) :
    fare P r X ≤ Real.exp (-r * (((separation x y : ℝ) - 2 * P.B) / (4 * P.B + 2))) := by
  unfold fare
  apply Real.exp_le_exp.mpr
  have h' : (separation x y : ℝ) ≤ coverNumber P.B X * (4 * (P.B : ℝ) + 2) + 2 * P.B := by
    exact_mod_cast Corona.extent X P.B hx hy
  have hpos : (0 : ℝ) < 4 * (P.B : ℝ) + 2 := by positivity
  have hdiv : ((separation x y : ℝ) - 2 * P.B) / (4 * P.B + 2) ≤ coverNumber P.B X := by
    rw [div_le_iff₀ hpos]
    linarith
  have := mul_le_mul_of_nonneg_left hdiv hr
  linarith

variable {V : Type} [Fintype V] [DecidableEq V] {R : Census V}

omit [Fintype V] in
/-- The fare of a group of insertions is exponentially small in the distance between any two of its points. -/
theorem fare_group_le (P : BudgetPoint) {r : ℝ} (hr : 0 ≤ r) {n : Side} (o : V → Site n) (x : Hot R)
    {u v : V} (hu : u ∈ x.sites) (hv : v ∈ x.sites) :
    fare P r (x.sites.image o)
      ≤ Real.exp (-r * (((separation (o u) (o v) : ℝ) - 2 * P.B) / (4 * P.B + 2))) :=
  fare_le_of_separation P hr _ (Finset.mem_image_of_mem o hu) (Finset.mem_image_of_mem o hv)

omit [Fintype V] in
/-- **The price their proof gives a group of two or more insertions decays with the distance between its
points.** `earned` is the price of a group in their `unblock` (the step of their descent that prices the groups
joined at a level); it contains the fare of the group's sites. -/
theorem earned_le_of_separation (P : BudgetPoint) {n : Side} (o : V → Site n) {L b : ℝ} (hL : 0 ≤ L * b)
    {k : Hot R → ℝ} (hk : ∀ i, 0 ≤ k i) (x : Hot R) {u v : V} (hu : u ∈ x.sites) (hv : v ∈ x.sites) :
    earned P o L b k x
      ≤ (L * b) ^ x.sites.card
        * Real.exp (-2 * (((separation (o u) (o v) : ℝ) - 2 * P.B) / (4 * P.B + 2)))
        * ∑ T ∈ blocksOf R x, ∏ i ∈ T.sites, k i := by
  unfold earned
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (fare_group_le P (by norm_num : (0 : ℝ) ≤ 2) o x hu hv) (pow_nonneg hL _))
    (Finset.sum_nonneg fun T _ => Finset.prod_nonneg fun i _ => hk i)

end YM.Multi

namespace YM.Multi
open RG Wilson Lattice Marker Function Filter Finset MeasureTheory Source Labels Mix
open scoped Topology Matrix.Norms.Frobenius BigOperators Classical

section KeepBalance
variable {V : Type} [Fintype V] [DecidableEq V] {R : Census V}
variable {G : Gauge} {c f : Side}

/-- Their `Afield.balance`, with the prices of the groups of two or more insertions kept in the conclusion.
The proof is theirs (`YM/Next/MULTISOURCE/Accrue.lean`); only the last clause is new, and it is a step of their
proof. -/
lemma Afield.balance_keep (P : BudgetPoint) (κ : ℝ) (o : V → Site c) (D : Hot R → Pulse G c) (w : ℝ)
    (p : V→ℝ) (k : Hot R→ℝ)
    (h : ∀ i, Credit P 0 κ {o i} (D (Hot.one R i)) (p i))
    (hh : ∀ i, w * p i ≤ 1/8)
    (ht : ∀ x : Hot R, 2 ≤ x.sites.card → Credit P 0 κ (x.sites.image o) (D x) (k x))
    (hx : ∀ i,(∑ t∈partners R i, current w k t) ≤ 1/8) :
    ∃ g : Hot R → ℝ, (∀ i : V, g (Hot.one R i)=p i) ∧ Afield P κ o D g w ∧
      ∀ x : Hot R, 2 ≤ x.sites.card → g x = k x := by
  let g (x : Hot R) := if h : ∃ i, Hot.one R i=x then p h.choose else k x
  have he (i) : g (Hot.one R i)=p i := by
    unfold g; split <;> rename_i h
    · rw [(Hot.one_inj _ _).mp h.choose_spec]
    exact False.elim (h ⟨_,rfl⟩)
  have hA (x : Hot R) (hv : 2 ≤ x.sites.card) : g x = k x := by
    unfold g; split
    · rename_i h; obtain ⟨v,hv'⟩ := h; simp [← hv'] at hv
    rfl
  refine ⟨g,he,⟨fun i => ?_,fun i => ?_⟩,hA⟩
  · by_cases H : 2 ≤ i.sites.card
    · rw [hA _ H]; exact ht i H
    have hf : 0 < i.sites.card := Finset.card_pos.mpr i.property
    obtain ⟨x,rfl⟩ := Hot.one_of_card (show i.sites.card=1 by omega)
    rw [he,Hot.sites_one,image_singleton]; exact h x
  have hs : (rootAt R i).erase (Hot.one R i)=partners R i := by
    ext p; simp only [partners,mem_erase, mem_filter,mem_rootAt]; constructor
    · rintro ⟨h,hx⟩; refine ⟨hx,?_⟩
      by_contra hh
      have hf : 0 < p.sites.card := card_pos.mpr p.property
      obtain ⟨a,rfl⟩ := Hot.one_of_card (show p.sites.card=1 by omega)
      simp only [Hot.sites_one, mem_singleton] at hx; exact h (hx ▸ rfl)
    rintro ⟨hx,h⟩; refine ⟨?_,hx⟩; intro e; rw [e] at h; simp at h
  rw [← add_sum_erase _ _ (by simp : Hot.one R i ∈ rootAt R i), hs]
  change _*g _+_≤_
  rw [Hot.sites_one, card_singleton,pow_one,he,Finset.sum_congr rfl (g:=current w k) (fun i hi => by
    unfold current; rw [hA _ (mem_filter.mp hi).2])]
  exact (add_le_add (hh i) (hx i)).trans (by norm_num)

/-- Their `move_book`, with the prices of the groups of two or more insertions kept: at the coarser level the
price of such a group is `earned`, which contains the fare of the group's sites. The proof is theirs. -/
lemma move_book_keep {S : StepData c f} {P : Rep G c} {Q : Rep G f}
    (o : V → Site c) (D : Hot R → Pulse G f) (k : Hot R → ℝ) (L w r b κ K : ℝ)
    (F : V → Pulse G c) (p : V→ℝ)
    {δ σ C Λ μ rho v : ℝ} (h : P.activities.Valid P.p δ rho) (hh : Q.Lawful σ C Λ μ v)
    (hb : S.IsKernel Q.beta G) (hv : P.eval=S.push Q.beta Q.eval)
    (hs : Spaced o P.p.B) (HE : Spot P.p) (hL : 0 < L) (hx : 0 ≤ b) (hr : 0 < r) (hw : 0 < w) (hy : 0 < κ)
    (HL : w*L*b/r ≤ Real.exp (P.p.B/64 : ℝ))
    (HI : ∀ i, w*p i ≤ 1/8 ∧ Credit P.p 0 κ {o i} (F i) (p i))
    (HP : Afield Q.p K (S.ratio.embed ∘ o) D k r)
    (HT : ∀ i : V,tangent P (F i)=(L:ℂ) • (S.push Q.beta (tangent Q (D (Hot.one R i)))))
    (HR : ∃ Z : Hot (parts R) → Pulse G c,
      (∀ i : V,(L:ℂ) • Z (Hot.one _ (Hot.one R i))=F i) ∧
      ∀ t : Hot (parts R), 2 ≤ (unionOfHot t).sites.card → Raw S P Q Z D b κ k o t) :
    ∃ (D' : Hot R → Pulse G c) (k' : Hot R → ℝ), (∀ i, D' (Hot.one R i)=F i ∧ k' (Hot.one R i)=p i) ∧
      Afield P.p κ o D' k' w ∧ (∀ t : R.Mode,(fun U => (many P R D' U).part t)=
        ((L:ℂ)^t.val.card) • S.push Q.beta (fun U => (many Q R D U).part t)) ∧
      ∀ x : Hot R, 2 ≤ x.sites.card → k' x = earned P.p o L b k x := by
  obtain ⟨Z,H,hZ⟩ := HR
  let Y := ampl (fun _ => (L:ℂ)) (foldRows Z)
  have HJ i : Y (Hot.one R i)=F i := by
    unfold Y ampl
    rw [foldRows,Hot.sites_one, Finset.prod_singleton,singleton_blocks, sum_singleton]
    exact H _
  obtain ⟨Hq,Ht⟩ := unblock P.p o k L b r w κ Z hs HE hL.le hx hr hw hy
    (fun i => (HP.present i).2.2.2.1) HP.paid (fun i hh => (hZ i hh).2) HL
  obtain ⟨g,hg,hT,hkeep⟩ := Afield.balance_keep P.p κ o Y w p _ (fun i => by rw [HJ]; exact (HI i).2)
    (fun i => (HI i).1) Hq Ht
  refine ⟨Y,g,fun i => ⟨HJ i,hg i⟩,hT,fun t => ?_,hkeep⟩
  have hV (i : V) : tangent P (Z (Hot.one _ (Hot.one R i)))=S.push Q.beta (tangent Q (D (Hot.one R i))) := by
    have ht := HT i; rw [← H, tangent_scale] at ht
    exact (smul_right_injective _ (by exact_mod_cast hL.ne')) ht
  have ht := account_lives S P Q Z D t k _ _ _ h hh HP.present hb hv hV fun i hi => (hZ i hi).1
  rw [← ht]; funext U
  unfold Y; rw [← amplify,dilation_part, prod_const]; rfl

end KeepBalance

section KeepRolling
variable {G : Gauge}
variable {V : Type} [Fintype V] [DecidableEq V] {R : Census V} (C : Family G)
variable {d N i p m k j : ℕ} {b : ℝ}

/-- **Their descent with the fare kept.** `Rolling`, together with one family of prices for all the levels, and
the statement that below the top level the price of a group of two or more insertions is `earned`: the product of
the scaling factors, the fare `exp(−2 · coverNumber B X)` of the group's sites, and the prices one level up. -/
structure FareRolling {d p : ℕ} (C : Family G) (R : Census V) (v : V→C.label d)
    (o : ∀ j,V→Site (C.side j p)) (k i N : ℕ) (D : ∀ j, Roll C R p j) (f : ℕ → Hot R → ℝ) : Prop where
  rolling : Rolling C R v o k i N D
  accepts (j : ℕ) : i ≤ j → j ≤ N →
    (∀ x, D j (Hot.one R x) = Single.one C N (d:=d) (p:=p) (j:=j) (v x) (o j x) ∧
      f j (Hot.one R x) = Single.tariff C N p j (d:=d) (v x)) ∧
    Afield (C.path.rep N p j).p (money C.path.levels j) (o j) (D j) (f j) (width C 1 k j)
  fare (j : ℕ) : i ≤ j → j < N → ∀ x : Hot R, 2 ≤ x.sites.card →
    f j x = earned (C.path.rep N p j).p (o j) (touch C d j) (neighboring C j) (f (j + 1)) x

section
variable {C} (R : Census V) (H : C.Makes) {p : ℕ} (o : ∀ j,V→Site (C.side j p)) (v : V→C.label d)
    (hT : ∀ i,(C.labels.level d).coeffSize (v i)≤b)
include H hT

/-- **Their `rolling`, rerun with the fare kept.** Same hypotheses as their theorem; the induction is theirs, with
`move_book_keep` in place of `move_book`. -/
theorem fareRolling (hF : C.ref d ≤ i) (hi : i ≤ N) (he : ∀ m, i ≤ m → m ≤ N → Locale C d k b m)
    (ht : Mint (C.path.rep N p N) 2 (money C.path.levels N))
    (hh : ∀ m, i ≤ m → m ≤ N → Spaced (o m) (C.path.levels.clock.coverSize m))
    (hz : ∀ m : ℕ, i ≤ m → m < N → ∀ x,
      (C.path.levels.clock.op m p).ratio.embed (o m x)=o (m+1) x) :
    ∃ D f, FareRolling C R v o k i N D f := by
  induction hi using Nat.decreasingInduction with
  | self =>
    obtain ⟨D, hD⟩ := breaks R H o v hT hF (he _ le_rfl le_rfl) (hh _ le_rfl le_rfl) ht
    obtain ⟨g, hg, hH⟩ := hD.accepts N le_rfl le_rfl
    refine ⟨D, fun _ => g, ⟨hD, fun j hj hj' => ?_, fun j hj hj' => absurd hj' (by omega)⟩⟩
    obtain rfl := le_antisymm hj' hj
    exact ⟨hg, hH⟩
  | of_succ i hi ih =>
    obtain ⟨Y, Fp, hY⟩ := ih (hF.trans (by omega)) (fun m hm => he m (by omega)) (fun m hm => hh m (by omega))
      (fun m hm => hz m (by omega))
    obtain ⟨hg, hP⟩ := hY.accepts (i+1) le_rfl hi
    let A := C.path.levels
    let S := A.clock.op i p
    let P := C.path.rep N p i
    let Q := C.path.rep N p (i+1)
    let f (x) := Single.one C N (v x) (p:=p) (j:=i) (o i x)
    let p' (x) := Single.tariff C N p i (d:=d) (v x)
    have hf := (H.wilson.represents N p i hi.le)
    have hQ := (H.wilson.represents N p (i+1) hi)
    have hI : i ≤ i := le_rfl
    have hL := he i hI hi.le
    have hU := hh i hI hi.le
    have hB : P.p=A.budget i := hf.vac
    have ht : Spot P.p := hB.symm ▸ hL.adept
    have hM : Spaced (o i) P.p.B := hB.symm ▸ hU
    have hop : S.ratio.embed ∘ o i=o (i+1) := funext (hz i hI hi)
    have hA : Afield Q.p (money A (i+1)) (S.ratio.embed ∘ o i) (Y (i+1)) (Fp (i+1)) _ := hop.symm ▸ hP
    have hJ x : tangent P (f x)=(touch C d i:ℂ) • S.push Q.beta (tangent Q (Y (i+1) (Hot.one R x))) := by
      rw [(hg x).1, ← congr_fun hop x]
      have he := Single.higher H (v x) (o i x) hi hF
      unfold touch
      push_cast; exact he
    have hG := hL.adjacent N p hi V R (o i) hU v (Y (i+1)) (Fp (i+1)) hA.present
      (fun x => ⟨(hg x).1.trans (congrArg (Single.one C (p:=p) N (v x) (j:=i+1)) (congrFun hop x).symm), (hg x).2⟩)
    obtain ⟨D',k',hK,hW,hv',hkeep⟩ := move_book_keep (o i) (Y (i+1)) (Fp (i+1)) (touch C d i) (width C 1 k i)
      (width C 1 k (i+1)) (neighboring C i) (money A i) (money A (i+1)) f p' hf.good.labels hQ.good
      (A.transition_mass ..) ((H.wilson.steps N p i hi).1) hM ht (touch_pos ..) (Real.exp_pos _).le
      (Wage.width_positive C (i+1) k) (Wage.width_positive C i k) (money_accepted ..).1
      (show width C 1 k i * touch C d i * neighboring C i / width C 1 k (i+1) ≤ Real.exp (P.p.B / 64 : ℝ) by rw [hB]; exact hL.price)
      (fun x => ⟨hL.budget N p (by omega) (v x) (hT x), Single.one_credit H (v x) (o i x) hi hF hL.reservation⟩) hA
      hJ hG
    refine ⟨Function.update Y i D', Function.update Fp i k', ⟨⟨?_,?_,?_⟩,?_,?_⟩⟩
    · intro j hj he; rcases eq_or_lt_of_le hj with h|h
      · subst j; simp only [Function.update_self]; exact ⟨k',hK,hW⟩
      rw [Function.update_of_ne (Ne.symm h.ne)]; exact hY.rolling.accepts _ h he
    · rw [Function.update_of_ne (Ne.symm hi.ne)]; exact hY.rolling.starts
    · intro j hj hl v
      rcases eq_or_lt_of_le hj with h|h
      · subst j; rw [Function.update_self,Function.update_of_ne (show i+1≠i by omega)]
        exact hv' v
      rw [Function.update_of_ne (Ne.symm h.ne),Function.update_of_ne (show j+1≠i by omega)]; exact hY.rolling.exacts _ h hl v
    · intro j hj he; rcases eq_or_lt_of_le hj with h|h
      · subst j; simp only [Function.update_self]; exact ⟨hK,hW⟩
      rw [Function.update_of_ne (Ne.symm h.ne), Function.update_of_ne (Ne.symm h.ne)]; exact hY.accepts _ h he
    · intro j hj hl x hx; rcases eq_or_lt_of_le hj with h|h
      · subst j; rw [Function.update_self,Function.update_of_ne (show i+1≠i by omega)]
        exact hkeep x hx
      rw [Function.update_of_ne (Ne.symm h.ne),Function.update_of_ne (show j+1≠i by omega)]; exact hY.fare _ h hl x hx
end

end KeepRolling

end YM.Multi

namespace YM.Multi
open RG Wilson Lattice Marker Function Filter Finset MeasureTheory Source Labels Mix
open scoped Topology Matrix.Norms.Frobenius BigOperators Classical

variable {G : Gauge} {V : Type} [Fintype V] [DecidableEq V] {R : Census V} {C : Family G}
  {d p k i N : ℕ} {v : V → C.label d} {o : ∀ j, V → Site (C.side j p)} {D : ∀ j, Roll C R p j}
  {f : ℕ → Hot R → ℝ}

/-- **The bound of the descent, depending on the distance.** In their descent with the fare kept, at every level
below the top the price of a group of two or more insertions is at most the scaling factors, times
`exp(−2 (dist − 2B)/(4B + 2))` for the distance between any two points of the group, times the prices one level
up. `B` is the block size of the level. -/
theorem FareRolling.price_le (hY : FareRolling C R v o k i N D f) {j : ℕ} (hij : i ≤ j) (hjN : j < N)
    (x : Hot R) (hx : 2 ≤ x.sites.card) {u w : V} (hu : u ∈ x.sites) (hw : w ∈ x.sites) :
    f j x ≤ (touch C d j * neighboring C j) ^ x.sites.card
      * Real.exp (-2 * (((separation (o j u) (o j w) : ℝ) - 2 * (C.path.rep N p j).p.B)
          / (4 * (C.path.rep N p j).p.B + 2)))
      * ∑ T ∈ blocksOf R x, ∏ t ∈ T.sites, f (j + 1) t := by
  rw [hY.fare j hij hjN x hx]
  exact earned_le_of_separation _ (o j) (mul_nonneg (touch_pos C d j).le (Real.exp_pos _).le)
    (fun t => ((hY.accepts (j + 1) (by omega) (by omega)).2.present t).2.2.2.1) x hu hw

end YM.Multi

namespace YM.Multi
open Marker RG Wilson Lattice Finset
open scoped BigOperators

section SplitGeneral
variable {V : Type*} [DecidableEq V] {R : Census V}

/-- A marker polynomial with no part outside the sub-modes of `a`. -/
def WithinMode (a : R.Mode) (P : Poly R) : Prop := ∀ x : R.Mode, ¬ x.val ⊆ a.val → P.part x = 0

/-- The restriction of a marker polynomial to the sub-modes of `a`: the part that involves only the insertions
of `a`. -/
def cutTo (a : R.Mode) (P : Poly R) : Poly R := Poly.inject fun x => if x.val ⊆ a.val then P.part x else 0

theorem cutTo_part (a : R.Mode) (P : Poly R) (x : R.Mode) :
    (cutTo a P).part x = if x.val ⊆ a.val then P.part x else 0 := rfl

theorem cutTo_within (a : R.Mode) (P : Poly R) : WithinMode a (cutTo a P) := fun x hx => by
  rw [cutTo_part, if_neg hx]

theorem WithinMode.mul {a : R.Mode} {P Q : Poly R} (hP : WithinMode a P) (hQ : WithinMode a Q) : WithinMode a (P * Q) := by
  intro z hz
  rw [Poly.part_mul]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  split_ifs with h
  · obtain ⟨-, hu⟩ : Disjoint x.val y.val ∧ x.val ∪ y.val = z.val := h
    by_cases hx : x.val ⊆ a.val
    · have hy : ¬ y.val ⊆ a.val := fun hy => hz (by rw [← hu]; exact Finset.union_subset hx hy)
      rw [hQ y hy, mul_zero]
    · rw [hP x hx, zero_mul]
  · rfl

/-- The part of a product at `a` sees only the sub-modes of `a`. -/
theorem part_mul_cutTo (a : R.Mode) (P Q : Poly R) : (cutTo a P * cutTo a Q).part a = (P * Q).part a := by
  rw [Poly.part_mul, Poly.part_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs with h
  · obtain ⟨-, hu⟩ : Disjoint x.val y.val ∧ x.val ∪ y.val = a.val := h
    rw [cutTo_part, cutTo_part, if_pos (hu ▸ Finset.subset_union_left), if_pos (hu ▸ Finset.subset_union_right)]
  · rfl

/-- For disjoint `a`, `b` with union `ab`: the part at `ab` of a product of a polynomial within `a` and one within
`b` is the product of their parts at `a` and at `b`. -/
theorem part_mul_within {a b ab : R.Mode} {P Q : Poly R} (hP : WithinMode a P) (hQ : WithinMode b Q)
    (hab : Poly.merges a b ab) : (P * Q).part ab = P.part a * Q.part b := by
  obtain ⟨hd, hu⟩ : Disjoint a.val b.val ∧ a.val ∪ b.val = ab.val := hab
  rw [Poly.part_mul, Finset.sum_eq_single a, Finset.sum_eq_single b]
  · rw [if_pos (show Poly.merges a b ab from ⟨hd, hu⟩)]
  · intro y _ hy
    split_ifs with h
    · obtain ⟨-, hu'⟩ : Disjoint a.val y.val ∧ a.val ∪ y.val = ab.val := h
      by_cases hyb : y.val ⊆ b.val
      · exfalso
        apply hy
        apply Subtype.ext
        refine Finset.Subset.antisymm hyb fun t ht => ?_
        have hm : t ∈ a.val ∪ y.val := by
          rw [hu', ← hu]
          exact Finset.mem_union_right _ ht
        rcases Finset.mem_union.mp hm with h1 | h1
        · exact absurd ht (Finset.disjoint_left.mp hd h1)
        · exact h1
      · rw [hQ y hyb, mul_zero]
    · rfl
  · intro h
    exact absurd (Finset.mem_univ b) h
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    split_ifs with h
    · obtain ⟨-, hu'⟩ : Disjoint x.val y.val ∧ x.val ∪ y.val = ab.val := h
      by_cases hxa : x.val ⊆ a.val
      · by_cases hyb : y.val ⊆ b.val
        · exfalso
          apply hx
          apply Subtype.ext
          refine Finset.Subset.antisymm hxa fun t ht => ?_
          have hm : t ∈ x.val ∪ y.val := by
            rw [hu', ← hu]
            exact Finset.mem_union_left _ ht
          rcases Finset.mem_union.mp hm with h1 | h1
          · exact h1
          · exact absurd (hyb h1) (Finset.disjoint_left.mp hd ht)
        · rw [hQ y hyb, mul_zero]
      · rw [hP x hxa, zero_mul]
    · rfl
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- **The split of a connected part.** For a product `X * Y` of marker polynomials and disjoint groups `a`, `b`
with union `ab`: the part at `ab` minus the product of the parts at `a` and at `b` is the sum of two terms. In
the first, `X` is replaced by `X` minus the product of its restrictions to `a` and to `b`: what in `X` joins the
two groups. In the second, the same for `Y`. -/
theorem connected_split {a b ab : R.Mode} (hab : Poly.merges a b ab) (X Y : Poly R) :
    (X * Y).part ab - (X * Y).part a * (X * Y).part b
      = ((X - cutTo a X * cutTo b X) * Y).part ab
        + ((cutTo a X * cutTo b X) * (Y - cutTo a Y * cutTo b Y)).part ab := by
  have h1 : (X * Y).part a * (X * Y).part b
      = ((cutTo a X * cutTo a Y) * (cutTo b X * cutTo b Y)).part ab := by
    rw [part_mul_within ((cutTo_within a X).mul (cutTo_within a Y)) ((cutTo_within b X).mul (cutTo_within b Y)) hab,
      part_mul_cutTo, part_mul_cutTo]
  have key : X * Y - (cutTo a X * cutTo a Y) * (cutTo b X * cutTo b Y)
      = (X - cutTo a X * cutTo b X) * Y + (cutTo a X * cutTo b X) * (Y - cutTo a Y * cutTo b Y) := by ring
  rw [h1]
  show (X * Y - (cutTo a X * cutTo a Y) * (cutTo b X * cutTo b Y)).part ab = _
  rw [key]
  rfl

end SplitGeneral

section SplitMany
variable {V : Type*} [Fintype V] [DecidableEq V] {R : Census V} {n : Side} {G : Gauge}

/-- The bulk factor of their grouped density: the truncated exponential of the bulk parts of the pulses. -/
def bulkPoly (R : Census V) (D : Hot R → Pulse G n) (U : Config G n) : Poly R :=
  Poly.pass (lit R fun i => (D i).1 U)

/-- The polymer sum of their grouped density: the sum over compatible families of polymers, each polymer
carrying its activity plus the parts of the pulses attached to it. -/
def gasPoly (P : Rep G n) (R : Census V) (D : Hot R → Pulse G n) (U : Config G n) : Poly R :=
  ∑ A ∈ Pack.clears (flags P.p.threshold U), ∏ q ∈ A,
    (Poly.send R.quiet (incumbent P U q) + lit R fun i => (D i).2 q U)

/-- The polymer sum divided by its value with no insertion. -/
def gasUnit (P : Rep G n) (R : Census V) (D : Hot R → Pulse G n) (U : Config G n) : Poly R :=
  ((gasPoly P R D U).part R.quiet)⁻¹ • gasPoly P R D U

/-- Their grouped density is the exponential weight times the bulk factor times the polymer sum. -/
theorem many_eq_bulk_gas (P : Rep G n) (D : Hot R → Pulse G n) (U : Config G n) :
    many P R D U = (Real.exp (P.exponent U) : ℂ) • (bulkPoly R D U * gasPoly P R D U) := rfl

/-- **The connected readout, split.** For their grouped density, the readout of a group is its part divided by
the part with no insertion. For disjoint groups `a`, `b` with union `ab`, the connected readout
`(readout of ab) − (readout of a)(readout of b)` is the sum of a bulk term, in which a group of insertions joins
`a` and `b` in the bulk factor, and a polymer term, the truncated correlation of the polymer sum. -/
theorem many_connected_split (P : Rep G n) (D : Hot R → Pulse G n) (U : Config G n) {a b ab : R.Mode}
    (hab : Poly.merges a b ab) :
    (many P R D U).part ab / (many P R D U).part R.quiet
        - (many P R D U).part a / (many P R D U).part R.quiet
          * ((many P R D U).part b / (many P R D U).part R.quiet)
      = ((bulkPoly R D U - cutTo a (bulkPoly R D U) * cutTo b (bulkPoly R D U)) * gasUnit P R D U).part ab
        + ((cutTo a (bulkPoly R D U) * cutTo b (bulkPoly R D U))
            * (gasUnit P R D U - cutTo a (gasUnit P R D U) * cutTo b (gasUnit P R D U))).part ab := by
  have hb : (bulkPoly R D U).part R.quiet = 1 := Poly.pass_part _ (part_lit_quiet _)
  have hE : (Real.exp (P.exponent U) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have e1 : ∀ s, (many P R D U).part s
      = (Real.exp (P.exponent U) : ℂ) * (bulkPoly R D U * gasPoly P R D U).part s := fun s => rfl
  have hpart : ∀ t, (many P R D U).part t / (many P R D U).part R.quiet
      = (bulkPoly R D U * gasUnit P R D U).part t := by
    intro t
    rw [e1 t, e1 R.quiet, Poly.quiet_mul, hb, one_mul, mul_div_mul_left _ _ hE]
    unfold gasUnit
    rw [mul_smul_comm, Poly.part_smul, div_eq_inv_mul]
  rw [hpart ab, hpart a, hpart b]
  exact connected_split hab _ _

end SplitMany

end YM.Multi

namespace YM.Multi
open RG Wilson Lattice Marker MeasureTheory Filter Finset

section BulkBound
variable {n : Side} {G : Gauge}

/-- A banked function is bounded by its budget, at every configuration. -/
theorem Banked.norm_le {P : BudgetPoint} {r : ℝ} {X : Support n} {F : Config G n → ℂ} {c : ℝ}
    (h : Banked P r X F c) (hr : 0 ≤ r) (hX : X.Nonempty) (U : Config G n) : ‖F U‖ ≤ c := by
  obtain ⟨T, H, b, hall, hSB, hF⟩ := h
  obtain ⟨-, hsum, hle⟩ := hSB
  obtain ⟨j, hj⟩ := hX
  have hb : ∀ i, ‖masked P.threshold (T i) (H i) U‖ ≤ burn P r (T i) * b i := by
    intro i
    obtain ⟨-, -, hbi, hsup⟩ := hall i
    have h1 : ‖masked P.threshold (T i) (H i) U‖ ≤ b i := by
      by_cases hU : Healthy P.threshold (T i) U
      · rw [masked_eq _ _ _ _ hU]
        exact (hsup j hj).2 U hU [] (Nat.zero_le _) (by simp)
      · rw [masked_ne _ _ _ _ hU, norm_zero]
        exact hbi
    calc ‖masked P.threshold (T i) (H i) U‖ ≤ b i := h1
      _ = 1 * b i := (one_mul _).symm
      _ ≤ burn P r (T i) * b i := mul_le_mul_of_nonneg_right (burn_ge P hr (T i)) hbi
  have hs : Summable fun i => ‖masked P.threshold (T i) (H i) U‖ :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) hb hsum
  rw [hF U]
  calc ‖∑' i, masked P.threshold (T i) (H i) U‖ ≤ ∑' i, ‖masked P.threshold (T i) (H i) U‖ :=
        norm_tsum_le_tsum_norm hs
    _ ≤ ∑' i, burn P r (T i) * b i := Summable.tsum_le_tsum hb hs hsum
    _ ≤ c := hle

/-- **A credit on a set of two or more sites bounds the bulk part of the pulse by its price**, at every
configuration. -/
theorem Credit.bulk_norm_le {P : BudgetPoint} {r κ : ℝ} {X : Support n} {D : Pulse G n} {c : ℝ}
    (h : Credit P r κ X D c) (hX : 2 ≤ X.card) (U : Config G n) : ‖D.1 U‖ ≤ c := by
  obtain ⟨hne, hr, -, -, ⟨i, F, hD, hi, -, hB⟩, -⟩ := h
  rw [hD]
  show ‖i + F U‖ ≤ c
  rw [hi hX, zero_add]
  exact hB.norm_le hr hne U

end BulkBound

end YM.Multi

namespace YM.Multi
open RG Wilson Lattice Marker Function Filter Finset MeasureTheory Source Labels Mix
open scoped Topology Matrix.Norms.Frobenius BigOperators Classical

variable {G : Gauge} {V : Type} [Fintype V] [DecidableEq V] {R : Census V} {C : Family G}
  {d p k i N : ℕ} {v : V → C.label d} {o : ∀ j, V → Site (C.side j p)} {D : ∀ j, Roll C R p j}
  {f : ℕ → Hot R → ℝ}

/-- **The bulk part of the pulse of a joined group is exponentially small in the distance, at every field
configuration.** In their descent with the fare kept, at every level below the top, for a group of two or more
insertions and any two of its points: the bulk part of the group's pulse is at most the scaling factors, times
`exp(−2 (dist − 2B)/(4B + 2))`, times the prices one level up. -/
theorem FareRolling.bulk_pulse_le (hY : FareRolling C R v o k i N D f) {j : ℕ} (hij : i ≤ j) (hjN : j < N)
    (hinj : Function.Injective (o j)) (x : Hot R) (hx : 2 ≤ x.sites.card) {u w : V} (hu : u ∈ x.sites)
    (hw : w ∈ x.sites) (U : Config G (C.side j p)) :
    ‖(D j x).1 U‖ ≤ (touch C d j * neighboring C j) ^ x.sites.card
      * Real.exp (-2 * (((separation (o j u) (o j w) : ℝ) - 2 * (C.path.rep N p j).p.B)
          / (4 * (C.path.rep N p j).p.B + 2)))
      * ∑ T ∈ blocksOf R x, ∏ t ∈ T.sites, f (j + 1) t := by
  have hc := (hY.accepts j hij hjN.le).2.present x
  have hcard : 2 ≤ (x.sites.image (o j)).card := by
    rw [Finset.card_image_of_injective _ hinj]
    exact hx
  exact (hc.bulk_norm_le hcard U).trans (hY.price_le hij hjN x hx hu hw)

end YM.Multi

namespace YM.Extra.Multi
open Filter Function Lattice RG Wilson Marker Finset
open scoped Topology BigOperators Classical

/-- **A rooted budget makes every term exponentially small in the distance between two sites of its support.**
Their `Rooted` budget bounds, for each marker, the sum over the terms carrying it of
`exp(a · coverNumber M (support)) · (weight)`. So each weight is at most the budget times
`exp(−a (dist − 2M)/(4M + 2))` for any two sites of the term's support (their `Corona.extent`). This is the form in
which their estimates for the terms of the marked logarithm (`LogTerms.estimates`, `Layers.logs`,
`Scheme.raw_cost`) carry the dependence on the separation. -/
theorem Rooted.term_le_of_separation {V ι : Type*} {n : Side} {mode : ι → Finset V} {X : ι → Support n}
    {M : ℕ} {a c : ℝ} {f : ι → ℝ} (h : Rooted mode X M a f c) (ha : 0 ≤ a) {s : V} {i : ι}
    (hs : s ∈ mode i) {x y : Site n} (hx : x ∈ X i) (hy : y ∈ X i) :
    f i ≤ c * Real.exp (-a * (((separation x y : ℝ) - 2 * M) / (4 * M + 2))) := by
  have hcap := h.cap s {i} (fun j hj => by rw [Finset.mem_singleton.mp hj]; exact hs)
  rw [Finset.sum_singleton] at hcap
  have hc : 0 ≤ c := (tsum_nonneg (h s).1).trans (h s).2.2
  have hE : 0 < Real.exp (a * coverNumber M (X i)) := Real.exp_pos _
  have h1 : f i ≤ c * Real.exp (-(a * coverNumber M (X i))) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hE]
    linarith [mul_comm (f i) (Real.exp (a * coverNumber M (X i)))]
  have h' : (separation x y : ℝ) ≤ coverNumber M (X i) * (4 * (M : ℝ) + 2) + 2 * M := by
    exact_mod_cast Corona.extent (X i) M hx hy
  have hpos : (0 : ℝ) < 4 * (M : ℝ) + 2 := by positivity
  have hdiv : ((separation x y : ℝ) - 2 * M) / (4 * M + 2) ≤ coverNumber M (X i) := by
    rw [div_le_iff₀ hpos]
    linarith
  have hexp : Real.exp (-(a * coverNumber M (X i)))
      ≤ Real.exp (-a * (((separation x y : ℝ) - 2 * M) / (4 * M + 2))) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hdiv ha
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_left hexp hc)

end YM.Extra.Multi

namespace YM.Multi
open Marker RG Wilson Lattice Finset
open scoped BigOperators

section BulkProduct
variable {V : Type*} [Fintype V] [DecidableEq V] {R : Census V} {n : Side} {G : Gauge}

/-- The truncated exponential of a sum over groups is the product, over the groups, of `1 +` the group's term
(their `pass_sum_send`, `YM/Next/MULTISOURCE/Formal.lean`). -/
theorem pass_lit_eq_prod (a : Hot R → ℂ) :
    Poly.pass (lit R a) = ∏ T : Hot R, (1 + Poly.send T.val (a T)) := by
  unfold lit
  exact pass_sum_send Finset.univ (fun T : Hot R => T) a

/-- **The bulk factor is a product over the groups of insertions**: each group contributes `1 +` the bulk part of
its pulse, marked by the group. Expanding the product gives the sum over families of disjoint groups. This is the
exact marked identity for the bulk factor. -/
theorem bulkPoly_eq_prod (D : Hot R → Pulse G n) (U : Config G n) :
    bulkPoly R D U = ∏ T : Hot R, (1 + Poly.send T.val ((D T).1 U)) := by
  unfold bulkPoly
  exact pass_lit_eq_prod _

end BulkProduct

end YM.Multi

namespace YM.Multi
open Marker RG Wilson Lattice Finset
open scoped BigOperators

section CutAlgebra
variable {V : Type*} [DecidableEq V] {R : Census V}

/-- Restriction to the sub-modes of `a` is multiplicative. -/
theorem cutTo_mul (a : R.Mode) (P Q : Poly R) : cutTo a (P * Q) = cutTo a P * cutTo a Q := by
  apply Marker.Poly.ext
  intro z
  by_cases hz : z.val ⊆ a.val
  · rw [cutTo_part, if_pos hz, Poly.part_mul, Poly.part_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs with h
    · obtain ⟨-, hu⟩ : Disjoint x.val y.val ∧ x.val ∪ y.val = z.val := h
      rw [cutTo_part, cutTo_part, if_pos ((hu ▸ Finset.subset_union_left).trans hz),
        if_pos ((hu ▸ Finset.subset_union_right).trans hz)]
    · rfl
  · rw [cutTo_part, if_neg hz]
    exact (((cutTo_within a P).mul (cutTo_within a Q)) z hz).symm

theorem cutTo_one (a : R.Mode) : cutTo a (1 : Poly R) = 1 := by
  apply Marker.Poly.ext
  intro z
  rw [cutTo_part, Poly.one_part]
  by_cases h : z = R.quiet
  · rw [if_pos h, if_pos]
    rw [h]
    exact Finset.empty_subset _
  · rw [if_neg h, ite_self]

theorem cutTo_add (a : R.Mode) (P Q : Poly R) : cutTo a (P + Q) = cutTo a P + cutTo a Q := by
  apply Marker.Poly.ext
  intro z
  show (if z.val ⊆ a.val then P.part z + Q.part z else 0)
    = (if z.val ⊆ a.val then P.part z else 0) + (if z.val ⊆ a.val then Q.part z else 0)
  split_ifs <;> simp

theorem cutTo_send (a x : R.Mode) (c : ℂ) :
    cutTo a (Poly.send x c) = if x.val ⊆ a.val then Poly.send x c else 0 := by
  apply Marker.Poly.ext
  intro z
  rw [cutTo_part, Poly.part_send]
  by_cases hx : x.val ⊆ a.val
  · rw [if_pos hx, Poly.part_send]
    by_cases hz : z = x
    · rw [if_pos hz, if_pos (by rw [hz]; exact hx)]
    · rw [if_neg hz, ite_self]
  · rw [if_neg hx]
    by_cases hz : z = x
    · rw [if_neg (by rw [hz]; exact hx)]
      rfl
    · rw [if_neg hz, ite_self]
      rfl

theorem cutTo_prod {ι : Type*} (a : R.Mode) (s : Finset ι) (f : ι → Poly R) :
    cutTo a (∏ i ∈ s, f i) = ∏ i ∈ s, cutTo a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cutTo_one]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, cutTo_mul, ih]

/-- The product over all groups of `1 +` the group's term. -/
def groupProd (c : Hot R → ℂ) : Poly R := ∏ T : Hot R, (1 + Poly.send T.val (c T))

/-- The same product over the groups that lie inside neither `a` nor `b`. -/
def joinProd (a b : R.Mode) (c : Hot R → ℂ) : Poly R :=
  ∏ T ∈ Finset.univ.filter (fun T : Hot R => ¬ T.val.val ⊆ a.val ∧ ¬ T.val.val ⊆ b.val),
    (1 + Poly.send T.val (c T))

/-- Restricting the product to the sub-modes of `a` keeps the groups inside `a`. -/
theorem cutTo_groupProd (a : R.Mode) (c : Hot R → ℂ) :
    cutTo a (groupProd c)
      = ∏ T ∈ Finset.univ.filter (fun T : Hot R => T.val.val ⊆ a.val), (1 + Poly.send T.val (c T)) := by
  unfold groupProd
  rw [cutTo_prod, Finset.prod_filter]
  refine Finset.prod_congr rfl fun T _ => ?_
  rw [cutTo_add, cutTo_one, cutTo_send]
  by_cases h : T.val.val ⊆ a.val
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, add_zero]

/-- **The joined part of a product over groups.** For disjoint `a`, `b`: the product over all groups, minus the
product of its restrictions to `a` and to `b`, is that product of restrictions times
`(product over the groups inside neither a nor b) − 1`. Every term of the last factor contains the term of a
group that lies inside neither cluster. -/
theorem groupProd_joined {a b : R.Mode} (hd : Disjoint a.val b.val) (c : Hot R → ℂ) :
    groupProd c - cutTo a (groupProd c) * cutTo b (groupProd c)
      = cutTo a (groupProd c) * cutTo b (groupProd c) * (joinProd a b c - 1) := by
  have hsplit : groupProd c
      = (∏ T ∈ Finset.univ.filter (fun T : Hot R => T.val.val ⊆ a.val), (1 + Poly.send T.val (c T)))
        * ((∏ T ∈ Finset.univ.filter (fun T : Hot R => T.val.val ⊆ b.val), (1 + Poly.send T.val (c T)))
          * joinProd a b c) := by
    unfold groupProd joinProd
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun T : Hot R => T.val.val ⊆ a.val)]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not
      (Finset.univ.filter fun T : Hot R => ¬ T.val.val ⊆ a.val) (fun T : Hot R => T.val.val ⊆ b.val)]
    congr 1
    · refine Finset.prod_congr ?_ fun _ _ => rfl
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨-, h⟩
        exact h
      · intro h
        refine ⟨fun ha => ?_, h⟩
        obtain ⟨t, ht⟩ := T.property
        exact Finset.disjoint_left.mp hd (ha ht) (h ht)
    · refine Finset.prod_congr ?_ fun _ _ => rfl
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [cutTo_groupProd a c, cutTo_groupProd b c]
  rw [hsplit]
  ring

end CutAlgebra

section BulkJoined
variable {V : Type*} [Fintype V] [DecidableEq V] {R : Census V} {n : Side} {G : Gauge}

theorem bulkPoly_eq_groupProd (D : Hot R → Pulse G n) (U : Config G n) :
    bulkPoly R D U = groupProd fun T => (D T).1 U := bulkPoly_eq_prod D U

/-- **The joined part of the bulk factor.** For disjoint groups `a`, `b`, the bulk factor minus the product of its
restrictions to `a` and to `b`, which is the first factor of the bulk term of `many_connected_split`, is the
product of the restrictions times `(product over the groups of insertions inside neither a nor b of 1 + the bulk
part of the group's pulse) − 1`. -/
theorem bulkPoly_joined (D : Hot R → Pulse G n) (U : Config G n) {a b : R.Mode}
    (hd : Disjoint a.val b.val) :
    bulkPoly R D U - cutTo a (bulkPoly R D U) * cutTo b (bulkPoly R D U)
      = cutTo a (bulkPoly R D U) * cutTo b (bulkPoly R D U)
        * (joinProd a b (fun T => (D T).1 U) - 1) := by
  rw [bulkPoly_eq_groupProd]
  exact groupProd_joined hd _

end BulkJoined

end YM.Multi

namespace YM.Multi
open Marker RG Wilson Lattice Finset
open scoped BigOperators

section MarkSize
variable {V : Type*} [DecidableEq V] {R : Census V}

/-- The size of a marker polynomial: the sum of the norms of its parts (their `Poly.price` with unit weights). -/
def markSize (P : Poly R) : ℝ := Poly.price (fun _ : V => (1 : ℝ)) P

theorem markSize_nonneg (P : Poly R) : 0 ≤ markSize P := by
  unfold markSize
  exact Poly.nonnegative (w := fun _ : V => (1 : ℝ)) (fun _ => one_pos) P

theorem norm_part_le_markSize (P : Poly R) (x : R.Mode) : ‖P.part x‖ ≤ markSize P := by
  have h := Poly.member (w := fun _ : V => (1 : ℝ)) (fun _ => one_pos) x P
  have ht : Poly.toll (fun _ : V => (1 : ℝ)) x = 1 := by
    unfold Poly.toll
    exact Finset.prod_const_one
  rw [ht, one_mul] at h
  exact h

theorem markSize_mul_le (P Q : Poly R) : markSize (P * Q) ≤ markSize P * markSize Q := by
  unfold markSize
  exact Poly.multiplication (w := fun _ : V => (1 : ℝ)) (fun _ => one_pos) P Q

theorem markSize_add_le (P Q : Poly R) : markSize (P + Q) ≤ markSize P + markSize Q := by
  unfold markSize
  exact Poly.addition (w := fun _ : V => (1 : ℝ)) (fun _ => one_pos) P Q

theorem markSize_one : markSize (1 : Poly R) = 1 := by
  unfold markSize
  exact Poly.one_price

theorem markSize_zero : markSize (0 : Poly R) = 0 := by
  unfold markSize
  exact Poly.zero_price

theorem markSize_send (x : R.Mode) (c : ℂ) : markSize (Poly.send x c) = ‖c‖ := by
  unfold markSize
  rw [Poly.solo]
  unfold Poly.toll
  rw [Finset.prod_const_one, one_mul]

/-- A product of factors `1 +` (a marked term), minus one, has size at most the product of `1 +` (bounds on the
terms), minus one; and the product itself has size at most the product of the bounds. -/
theorem markSize_prod_sub_one_le {ι : Type*} (S : Finset ι) (x : ι → R.Mode) (c : ι → ℂ) (κ : ι → ℝ)
    (h : ∀ i ∈ S, ‖c i‖ ≤ κ i) :
    markSize (∏ i ∈ S, (1 + Poly.send (x i) (c i)) - 1) ≤ ∏ i ∈ S, (1 + κ i) - 1 ∧
      markSize (∏ i ∈ S, (1 + Poly.send (x i) (c i))) ≤ ∏ i ∈ S, (1 + κ i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    constructor
    · rw [Finset.prod_empty, Finset.prod_empty, sub_self, sub_self, markSize_zero]
    · rw [Finset.prod_empty, Finset.prod_empty, markSize_one]
  | insert i S hi ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hk := h i (Finset.mem_insert_self i S)
    have hk0 : 0 ≤ κ i := (norm_nonneg _).trans hk
    have hP0 := markSize_nonneg (∏ j ∈ S, (1 + Poly.send (x j) (c j)))
    have hs : markSize (Poly.send (x i) (c i)) = ‖c i‖ := markSize_send _ _
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    constructor
    · have e : (1 + Poly.send (x i) (c i)) * ∏ j ∈ S, (1 + Poly.send (x j) (c j)) - 1
          = (∏ j ∈ S, (1 + Poly.send (x j) (c j)) - 1)
            + Poly.send (x i) (c i) * ∏ j ∈ S, (1 + Poly.send (x j) (c j)) := by ring
      rw [e]
      have h1 := markSize_add_le (∏ j ∈ S, (1 + Poly.send (x j) (c j)) - 1)
        (Poly.send (x i) (c i) * ∏ j ∈ S, (1 + Poly.send (x j) (c j)))
      have h2 := markSize_mul_le (Poly.send (x i) (c i)) (∏ j ∈ S, (1 + Poly.send (x j) (c j)))
      rw [hs] at h2
      have h3 := mul_le_mul hk ih2 hP0 hk0
      linarith
    · have h1 := markSize_mul_le (1 + Poly.send (x i) (c i)) (∏ j ∈ S, (1 + Poly.send (x j) (c j)))
      have h3 := markSize_add_le (1 : Poly R) (Poly.send (x i) (c i))
      rw [markSize_one, hs] at h3
      exact h1.trans (mul_le_mul (h3.trans (by linarith)) ih2 hP0 (by linarith))

theorem norm_part_mul4_le (A B E Y : Poly R) (x : R.Mode) :
    ‖(A * B * E * Y).part x‖ ≤ markSize A * markSize B * markSize E * markSize Y := by
  have h1 := norm_part_le_markSize (A * B * E * Y) x
  have h2 := markSize_mul_le (A * B * E) Y
  have h3 := markSize_mul_le (A * B) E
  have h4 := markSize_mul_le A B
  have hY := markSize_nonneg Y
  have hE := markSize_nonneg E
  calc ‖(A * B * E * Y).part x‖ ≤ markSize (A * B * E * Y) := h1
    _ ≤ markSize (A * B * E) * markSize Y := h2
    _ ≤ markSize (A * B) * markSize E * markSize Y := mul_le_mul_of_nonneg_right h3 hY
    _ ≤ markSize A * markSize B * markSize E * markSize Y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hE) hY

end MarkSize

section BulkTerm
variable {V : Type*} [Fintype V] [DecidableEq V] {R : Census V} {n : Side} {G : Gauge}

/-- **The bulk term, bounded.** For disjoint groups `a`, `b` with union `ab` and any bounds `κ T` on the bulk
parts of the pulses of the groups `T` of insertions that lie inside neither `a` nor `b`: the bulk term of
`many_connected_split` is at most the sizes of the two restrictions of the bulk factor and of the normalised
polymer sum, times `∏ (1 + κ T) − 1` over those groups. The last factor is small when every such `κ T` is. -/
theorem bulk_term_le (P : Rep G n) (D : Hot R → Pulse G n) (U : Config G n) {a b : R.Mode} (ab : R.Mode)
    (hd : Disjoint a.val b.val) (κ : Hot R → ℝ)
    (hκ : ∀ T : Hot R, ¬ T.val.val ⊆ a.val → ¬ T.val.val ⊆ b.val → ‖(D T).1 U‖ ≤ κ T) :
    ‖((bulkPoly R D U - cutTo a (bulkPoly R D U) * cutTo b (bulkPoly R D U)) * gasUnit P R D U).part ab‖
      ≤ markSize (cutTo a (bulkPoly R D U)) * markSize (cutTo b (bulkPoly R D U))
          * markSize (gasUnit P R D U)
        * (∏ T ∈ Finset.univ.filter (fun T : Hot R => ¬ T.val.val ⊆ a.val ∧ ¬ T.val.val ⊆ b.val),
            (1 + κ T) - 1) := by
  rw [bulkPoly_joined D U hd]
  have hJ : markSize (joinProd a b (fun T => (D T).1 U) - 1)
      ≤ ∏ T ∈ Finset.univ.filter (fun T : Hot R => ¬ T.val.val ⊆ a.val ∧ ¬ T.val.val ⊆ b.val),
          (1 + κ T) - 1 := by
    unfold joinProd
    exact (markSize_prod_sub_one_le _ (fun T : Hot R => T.val) (fun T => (D T).1 U) κ
      (fun T hT => hκ T (Finset.mem_filter.mp hT).2.1 (Finset.mem_filter.mp hT).2.2)).1
  have h := norm_part_mul4_le (cutTo a (bulkPoly R D U)) (cutTo b (bulkPoly R D U))
    (joinProd a b (fun T => (D T).1 U) - 1) (gasUnit P R D U) ab
  have hA := markSize_nonneg (cutTo a (bulkPoly R D U))
  have hB := markSize_nonneg (cutTo b (bulkPoly R D U))
  have hY := markSize_nonneg (gasUnit P R D U)
  have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ (mul_nonneg hA hB)) hY
  calc _ ≤ markSize (cutTo a (bulkPoly R D U)) * markSize (cutTo b (bulkPoly R D U))
          * markSize (joinProd a b (fun T => (D T).1 U) - 1) * markSize (gasUnit P R D U) := h
    _ ≤ _ := h5
    _ = _ := by ring

end BulkTerm

end YM.Multi

namespace YangMills

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary

/-- **The gap of the reference-level theory (physics; open).** For every family carrying their renormalisation
group history (`Makes`), the theory at the reference level, one lattice gauge theory at unit spacing obtained by
blocking the Wilson measures, clusters exponentially in time at some rate `Δ > 0`, uniformly in the cutoff and the
volume. No continuum limit appears. The reference coupling is large (`YM.RG.History.reference_weak`), so this is a
weak-coupling statement on the lattice. -/
def ReferenceGap : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∃ Δ : ℝ, 0 < Δ ∧ C.path.ReferenceClusters Δ

/-- **Decay at the reference level carries to the family's insertions (their renormalisation group; not done).**
If the reference-level theory clusters, the family's renormalised insertions cluster uniformly in physical units.
Their library transfers each insertion through the levels (`YM.Family.factory`); the statement that the transfer
keeps exponential decay is not in it. -/
def ReferenceBridge : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ Δ : ℝ, 0 < Δ → C.path.ReferenceClusters Δ →
      ∃ Δ' : ℝ, 0 < Δ' ∧ (wilsonFamily C).ClustersUniformly Δ'

/-- **First part of the bridge: decay passes from the reference level to the finer levels (not done).** If the
level-`0` theory clusters, so does the theory at every level `m`, at a rate in physical units that does not depend
on `m`. The finer field given the coarser one is a fluctuation field of short range; their renormalisation group
has this in its bounds on the effective action (`History.Selected.represents`) and not as a statement about
truncated correlations. -/
def LevelTransfer : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ Δ : ℝ, 0 < Δ → C.path.ReferenceClusters Δ → ∃ Δ' : ℝ, 0 < Δ' ∧ ∀ m : ℕ, C.path.LevelClusters m Δ'

/-- **Second part of the bridge: from the level where the insertions are read to the insertions (not done).**
Their library reads an insertion of dimension `d` at the level `C.ref d` and finer, never at level `0`
(`YM.Source.TransferData.Based`: the density with one insertion is pushed exactly, `unnormalized`, with bounds,
`cap`, for the levels `m ≥ C.ref d`). For several insertions at separated points it has the descent
`YM.Multi.Rolling` (`YM/Next/MULTISOURCE/Journey.lean`): at every level from `C.ref d` up, the density with all
the insertions is a sum over groupings of them, each group pushed exactly (`exacts`) and bounded (`accepts`), when
the points are spaced by the level's cover size (`rolling`). The statement here: if the theory at the levels
`C.ref d` clusters, the family's renormalised insertions cluster uniformly. In that sum the groups that join the
two clusters of points are what their bounds control, and the rest is a truncated correlation at level `C.ref d`
of two functionals, each near one cluster. -/
def SourceBridge : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ Δ : ℝ, 0 < Δ → (∀ d : ℕ, C.path.LevelClusters (C.ref d) Δ) →
      ∃ Δ' : ℝ, 0 < Δ' ∧ (wilsonFamily C).ClustersUniformly Δ'

/-- The bridge from its two parts. -/
theorem referenceBridge_of_parts (h1 : LevelTransfer) (h2 : SourceBridge) : ReferenceBridge := by
  intro g hg C hm Δ hΔ hcl
  obtain ⟨Δ', hΔ', hall⟩ := h1 g hg C hm Δ hΔ hcl
  exact h2 g hg C hm Δ' hΔ' fun d => hall (C.ref d)

/-- Their theorem, keeping the renormalisation group history it returns, with the two reference-level
statements. -/
theorem constructedUniformClustering_of_reference (hA : ReferenceGap) (hB : ReferenceBridge) :
    ConstructedUniformClustering := by
  intro g hg
  obtain ⟨C, -, hmakes, hreg, orders⟩ := YangMills.constructed.{0, 0} g hg 1 zero_lt_one
  obtain ⟨Δ, hΔ, hcl⟩ := hA g hg C hmakes
  obtain ⟨Δ', hΔ', hcl'⟩ := hB g hg C hmakes Δ hΔ hcl
  refine ⟨C, hreg, Δ', hΔ', hcl', fun p hp => ?_⟩
  obtain ⟨q, S, F, L, Q, M, X, core, -⟩ := orders ⟨.full, ⟨p, hp⟩⟩
  exact ⟨q.per, q.per.monotone, _, S, F, Q, core⟩

/-- **The terminal from the reference level.** The gap of the reference-level theory and the bridge give the
existence statement with the mass gap. -/
theorem jointExistenceWithGap_of_reference (hA : ReferenceGap) (hB : ReferenceBridge) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_uniformClustering (constructedUniformClustering_of_reference hA hB)

/-- **The terminal from the reference-level gap and the two parts of the bridge.** -/
theorem jointExistenceWithGap_of_reference_parts (hA : ReferenceGap) (h1 : LevelTransfer)
    (h2 : SourceBridge) : JointExistenceWithGap :=
  jointExistenceWithGap_of_reference hA (referenceBridge_of_parts h1 h2)

end YangMills

namespace YangMills

variable {g : GaugeGroup}

/-- The product of a group of insertions of the constructed family, as an observable of the Wilson field. -/
def groupObs (C : YM.Family g.core) (N p : ℕ) {n : ℕ} (v : Fin n → C.book.Token)
    (x : Fin n → YM.Lattice.Site (C.side N p)) : YM.Wilson.Config g.core (C.side N p) → ℂ :=
  fun U => ∏ i, C.seen (v i) (x i) U

theorem groupObs_regular (C : YM.Family g.core) (N p : ℕ) {n : ℕ} (v : Fin n → C.book.Token)
    (x : Fin n → YM.Lattice.Site (C.side N p)) :
    Measurable (groupObs C N p v x) ∧ ∃ M : ℝ, ∀ U, ‖groupObs C N p v x U‖ ≤ M := by
  have hcont : Continuous (groupObs C N p v x) := by
    unfold groupObs
    exact continuous_finsetProd _ fun i _ => C.continuousO N p (v i).1 (v i).2 (x i)
  obtain ⟨M, hM⟩ := (isCompact_range hcont.norm).bddAbove
  exact ⟨hcont.measurable, M, fun U => hM (Set.mem_range_self U)⟩

theorem finiteMoment_eq_groupObs (C : YM.Family g.core) (N p : ℕ) {n : ℕ} (v : Fin n → C.book.Token)
    (x : Fin n → YM.Lattice.Site (C.side N p)) :
    (wilsonFamily C).finiteMoment N p v x
      = ∫ U, groupObs C N p v x U ∂YM.Wilson.law g.core (C.side N p) (C.beta N p) :=
  (moment_eq C N p v x).trans (C.num v x)

theorem groupObs_append (C : YM.Family g.core) (N p : ℕ) {n m : ℕ} (v : Fin n → C.book.Token)
    (w : Fin m → C.book.Token) (x : Fin n → YM.Lattice.Site (C.side N p))
    (y : Fin m → YM.Lattice.Site (C.side N p)) (U : YM.Wilson.Config g.core (C.side N p)) :
    groupObs C N p (Fin.append v w) (Fin.append x y) U = groupObs C N p v x U * groupObs C N p w y U := by
  unfold groupObs
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- **First decay statement (not proved): the projected term.** For two groups of insertions of given shapes there
is a level `j` at which the truncated correlation, in the level-`j` theory, of the conditional expectations of the
two products of insertions given the level-`j` field decays exponentially in the physical distance, uniformly in
the cutoff `j + k` and the volume. The conditional expectation of a local observable given the coarser field is
not local; this statement contains its locality up to exponentially small tails together with clustering of the
level-`j` theory. For insertions at points of the level-`j` lattice their library computes these conditional
expectations (`YM.Multi.condDown_modeReadout`). -/
def ProjectedDecay (C : YM.Family g.core) (Δ : ℝ) : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (v : Fin n → C.book.Token) (w : Fin m → C.book.Token) (M η : ℝ),
    0 ≤ M → 0 < η →
    ∃ (j : ℕ) (K : ℝ), ∀ᶠ p : ℕ in Filter.atTop, ∀ᶠ k : ℕ in Filter.atTop,
      ∀ (x : Fin n → Site ((wilsonFamily C).period p * (wilsonFamily C).denominator (j + k)))
        (y : Fin m → Site ((wilsonFamily C).period p * (wilsonFamily C).denominator (j + k)))
        (o : Site ((wilsonFamily C).period p * (wilsonFamily C).denominator (j + k))),
        (wilsonFamily C).Shaped (j + k) p M η 0 x → (wilsonFamily C).Shaped (j + k) p M η o y →
        2 * M + η ≤ ‖(wilsonFamily C).place (j + k) p o‖ →
        ‖C.path.projectedTerm (j + k) p j k (groupObs C (j + k) p v x) (groupObs C (j + k) p w y)‖
          ≤ K * Real.exp (-Δ * ‖(wilsonFamily C).place (j + k) p o‖)

/-- **Second decay statement (not proved): the conditional term.** At every level `j`, the mean over the level-`j`
field of the covariance of the two products of insertions given that field decays exponentially in the physical
distance, uniformly in the cutoff and the volume. This is what the steps between level `j` and the cutoff create
jointly; for insertions at points of the level-`j` lattice it is the mean of the connected readout of
`YM.Multi.two_point_formula`.

What their library has for it (read 2026-11-15: `YM/Next/MULTISOURCE/Accrue.lean`, `Collateral.lean`, `Bulk.lean`,
`Evaluate.lean`, `YM/Lattice/Support.lean`, `YM/Corona/Fit.lean`). The bound their descent exports,
`Rolling.accepts` (`Afield`), prices every group of insertions at rate `0` (`Credit P 0 κ`) and keeps only a sum
over the groups through a point (`Afield.paid`): it does not depend on the distance between the points. The
dependence is inside their proof: `unblock` prices a group of two or more insertions with `earned`, which contains
`fare P 2 X = exp(−2 · coverNumber B X)`, and `YM.Multi.earned_le_of_separation` shows that this is exponentially
small in the distance between any two points of the group, at rate `2 / (4B + 2)` per lattice step of the level.
Done: (1) their `rolling` rerun with the fare kept in the exported bound (`YM.Multi.fareRolling`,
`FareRolling.price_le`); the split of the connected readout into a bulk term and a polymer term
(`YM.Multi.many_connected_split`); the bulk part of the pulse of a joined group is exponentially small in the
distance at every field configuration (`Credit.bulk_norm_le`, `FareRolling.bulk_pulse_le`). Not done, and needed
for this statement: the bound of the bulk term itself (it needs the bulk factor written as a sum over partitions
into groups, and a bound on the parts of the normalised polymer sum);
(2) a bound on the truncated correlations of their polymer sum (`composeAt`: two groups attached to different
polymers are correlated through the sum over compatible families of polymers, with no group joining them);
(3) the mean over the level-`j` field.

On (2), corrected 2026-11-15 after reading `YM/Extra/MULTISOURCE_BOUNDS` (headers of all 23 files; the statements
of `LogTerms.estimates`, `Layers.logs`, `Scheme.raw_cost`; the definitions `Rooted`, `Ac.Hit`, `Pool`; the proofs
were not read). Their library has estimates for the terms of the marked logarithm of an overlap sum, exported as
rooted budgets with the cover exponent: `LogTerms.estimates` turns a rooted budget at exponent `a + 2` and a hit
budget with `8 (2B + 1)⁴ γ ≤ 1` for the input terms into a rooted budget at exponent `a` for the terms of the
logarithm; `Ursell.tree_estimate` is the tree bound behind it. `YM.Extra.Multi.Rooted.term_le_of_separation`
(proved here) shows that a rooted budget makes each term exponentially small in the distance between two sites of
its support. So (2) is not a new expansion for the combinatorics or for the weights. Their headers state what that
folder does not contain: no logarithm identity ("No logarithm identity itself proved", "Assert no
formal-to-analytic log identity"), and no claim that the data of the renormalisation-group map satisfy its
hypotheses (`Scheme`: "It is NOT claimed that the physical RG map has data obeying this model"; `Trajectory`:
`Skeleton` and `Unbilled` are inputs). Still needed for (2): the identity writing the truncated correlation of
their polymer sum as a sum of such terms, the input budgets for the actual activities with insertions, and that a
term joining the two clusters has both in its support.

The identity, found 2026-11-15 (read: the headers of the 18 files of `AnalyticNext/CONNECTED_LOG_IDENTITY`, the
statements of `Exponential.lean` and of `Covered.unforce`, `Covered.exclusion`, and the header and main statement
of `Push/ABSOLUTE_SUMS/Log.lean`; proofs not read). For a hard-core gas with real weights their library proves
the logarithm identity: `price_log` (`YM/Push/ABSOLUTE_SUMS/Log.lean`) gives, under the convergence criterion
`Ready X B ‖w‖ a γ δ q`, `Real.exp (logSum R w) = total R w`, `0 < total R w` and
`Real.log (total R w) = logSum R w`, where `total` is the sum over finite families and `logSum` the sum over
clusters of `coefficient · ∏ w / (n + 1)!`, with budgets for both series. `Exponential.mayer` and
`Exponential.exponential` are the exponential side. For a gas with forced polymers, `Covered.exclusion` writes
the full sum as `exp (logSum of the unforced gas)` times a residual sum over the forced families; its header
states that the logarithm of the covered sum is not claimed to be the cluster series. Not found in what was read:
the identity for the marked polymer sum `gasPoly` at a fixed field, with weights in the marker polynomials. The
real identity is for unmarked real weights ("No claim here about complex/analytic branches"); the parts of the
marked identity would be its mixed derivatives in real parameters, which is not in Lean. And at a field with
large-field flags `gasPoly` is a covered sum, to which only `Covered.exclusion` applies.

Tried 2026-11-15 (Tom: "okay try it"), for fields with no large-field region. Their real identity is proved by
an ordinary differential equation on a real interval (`FiniteLog.lean`: "Evaluate the discrete coefficient
recurrence as an ODE on a real interval"); there is no version over a general commutative ring, so the marked
identity for the polymer sum cannot be obtained from it by substitution. It needs their cluster series
differentiated term by term in real parameters, with the budgets of `price_log` uniform near the base point. Not
done. What is exact and proved for the marked objects: the bulk factor (`YM.Multi.bulkPoly_eq_prod`, from their
`pass_sum_send`). -/
def ConditionalDecay (C : YM.Family g.core) (Δ : ℝ) : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (v : Fin n → C.book.Token) (w : Fin m → C.book.Token) (M η : ℝ),
    0 ≤ M → 0 < η → ∀ j : ℕ,
    ∃ K : ℝ, ∀ᶠ p : ℕ in Filter.atTop, ∀ᶠ k : ℕ in Filter.atTop,
      ∀ (x : Fin n → Site ((wilsonFamily C).period p * (wilsonFamily C).denominator (j + k)))
        (y : Fin m → Site ((wilsonFamily C).period p * (wilsonFamily C).denominator (j + k)))
        (o : Site ((wilsonFamily C).period p * (wilsonFamily C).denominator (j + k))),
        (wilsonFamily C).Shaped (j + k) p M η 0 x → (wilsonFamily C).Shaped (j + k) p M η o y →
        2 * M + η ≤ ‖(wilsonFamily C).place (j + k) p o‖ →
        ‖C.path.conditionalTerm (j + k) p j k (groupObs C (j + k) p v x) (groupObs C (j + k) p w y)‖
          ≤ K * Real.exp (-Δ * ‖(wilsonFamily C).place (j + k) p o‖)

private theorem sum_decay_le {a b K₁ K₂ Δ₁ Δ₂ r : ℝ} (hr : 0 ≤ r) (ha : a ≤ K₁ * Real.exp (-Δ₁ * r))
    (hb : b ≤ K₂ * Real.exp (-Δ₂ * r)) : a + b ≤ (|K₁| + |K₂|) * Real.exp (-(min Δ₁ Δ₂) * r) := by
  have b1 : K₁ * Real.exp (-Δ₁ * r) ≤ |K₁| * Real.exp (-(min Δ₁ Δ₂) * r) :=
    mul_le_mul (le_abs_self K₁)
      (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr (min_le_left Δ₁ Δ₂)) hr]))
      (Real.exp_pos _).le (abs_nonneg _)
  have b2 : K₂ * Real.exp (-Δ₂ * r) ≤ |K₂| * Real.exp (-(min Δ₁ Δ₂) * r) :=
    mul_le_mul (le_abs_self K₂)
      (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr (min_le_right Δ₁ Δ₂)) hr]))
      (Real.exp_pos _).le (abs_nonneg _)
  linarith

/-- **Uniform clustering of the insertions from the two decay statements.** By the exact descent of the
two-point function (`History.covariance_descent`) the connected Wilson expectation of two groups of insertions is
the projected term plus the conditional term at any level; if both decay, the family clusters uniformly. The
insertions may sit at any sites of the finest lattice. -/
theorem clustersUniformly_of_descent {C : YM.Family g.core} (H : C.Makes) {Δ₁ Δ₂ : ℝ}
    (h1 : ProjectedDecay C Δ₁) (h2 : ConditionalDecay C Δ₂) :
    (wilsonFamily C).ClustersUniformly (min Δ₁ Δ₂) := by
  intro n m hn hm v w M η hM hη
  obtain ⟨j, K₁, hK₁⟩ := h1 n m hn hm v w M η hM hη
  obtain ⟨K₂, hK₂⟩ := h2 n m hn hm v w M η hM hη j
  refine ⟨|K₁| + |K₂|, ?_⟩
  filter_upwards [hK₁, hK₂] with p hp1 hp2
  obtain ⟨k₁, hk₁⟩ := Filter.eventually_atTop.mp hp1
  obtain ⟨k₂, hk₂⟩ := Filter.eventually_atTop.mp hp2
  refine Filter.eventually_atTop.mpr ⟨j + max k₁ k₂, fun N hN => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right j _).trans hN)
  have hk1 := hk₁ k (by have := le_max_left k₁ k₂; omega)
  have hk2 := hk₂ k (by have := le_max_right k₁ k₂; omega)
  intro x y o hx hy hsep
  have e1 := hk1 x y o hx hy hsep
  have e2 := hk2 x y o hx hy hsep
  obtain ⟨hFm, MF, hFb⟩ := groupObs_regular C (j + k) p v x
  obtain ⟨hGm, MG, hGb⟩ := groupObs_regular C (j + k) p w y
  have hdesc : (∫ U, groupObs C (j + k) p v x U * groupObs C (j + k) p w y U
          ∂YM.Wilson.law g.core (C.side (j + k) p) (C.beta (j + k) p))
        - (∫ U, groupObs C (j + k) p v x U ∂YM.Wilson.law g.core (C.side (j + k) p) (C.beta (j + k) p))
          * ∫ U, groupObs C (j + k) p w y U ∂YM.Wilson.law g.core (C.side (j + k) p) (C.beta (j + k) p)
      = C.path.projectedTerm (j + k) p j k (groupObs C (j + k) p v x) (groupObs C (j + k) p w y)
        + C.path.conditionalTerm (j + k) p j k (groupObs C (j + k) p v x) (groupObs C (j + k) p w y) := by
    have h0 := C.path.covariance_descent H.wilson (le_refl (j + k)) hFm hGm hFb hGb
    rw [C.path.levelLaw_top H.wilson] at h0
    exact h0
  have hAB : (wilsonFamily C).finiteMoment (j + k) p (Fin.append v w) (Fin.append x y)
      = ∫ U, groupObs C (j + k) p v x U * groupObs C (j + k) p w y U
          ∂YM.Wilson.law g.core (C.side (j + k) p) (C.beta (j + k) p) :=
    (finiteMoment_eq_groupObs C (j + k) p (Fin.append v w) (Fin.append x y)).trans
      (MeasureTheory.integral_congr_ae
        (Filter.Eventually.of_forall fun U => groupObs_append C (j + k) p v w x y U))
  have hA := finiteMoment_eq_groupObs C (j + k) p v x
  have hB := finiteMoment_eq_groupObs C (j + k) p w y
  rw [hAB, hA, hB, hdesc]
  exact (norm_add_le _ _).trans (sum_decay_le (norm_nonneg _) e1 e2)

/-- **The projected input, from the levels where the insertions are read (not proved).** If the theory at the
levels `C.ref d` clusters, the projected term decays. -/
def ProjectedInput : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ Δ : ℝ, 0 < Δ → (∀ d : ℕ, C.path.LevelClusters (C.ref d) Δ) →
      ∃ Δ' : ℝ, 0 < Δ' ∧ ProjectedDecay C Δ'

/-- **The projected input, from the reference level (not proved).** If the reference-level theory clusters, the
projected term decays; the level in `ProjectedDecay` may be taken to be `0`. -/
def ProjectedInputRef : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ Δ : ℝ, 0 < Δ → C.path.ReferenceClusters Δ → ∃ Δ' : ℝ, 0 < Δ' ∧ ProjectedDecay C Δ'

/-- **The conditional input (not proved).** The conditional term decays at every level. -/
def ConditionalInput : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∃ Δ' : ℝ, 0 < Δ' ∧ ConditionalDecay C Δ'

/-- **The second part of the bridge from the two decay statements.** -/
theorem sourceBridge_of_descent (h1 : ProjectedInput) (h2 : ConditionalInput) : SourceBridge := by
  intro g hg C hm Δ hΔ hcl
  obtain ⟨Δ₁, hΔ₁, hp⟩ := h1 g hg C hm Δ hΔ hcl
  obtain ⟨Δ₂, hΔ₂, hc⟩ := h2 g hg C hm
  exact ⟨min Δ₁ Δ₂, lt_min hΔ₁ hΔ₂, clustersUniformly_of_descent hm hp hc⟩

/-- **The whole bridge from the two decay statements at the reference level**, with no separate level transfer:
the descent reaches level `0`. -/
theorem referenceBridge_of_descent (h1 : ProjectedInputRef) (h2 : ConditionalInput) : ReferenceBridge := by
  intro g hg C hm Δ hΔ hcl
  obtain ⟨Δ₁, hΔ₁, hp⟩ := h1 g hg C hm Δ hΔ hcl
  obtain ⟨Δ₂, hΔ₂, hc⟩ := h2 g hg C hm
  exact ⟨min Δ₁ Δ₂, lt_min hΔ₁ hΔ₂, clustersUniformly_of_descent hm hp hc⟩

/-- **The terminal from the reference-level gap and the two decay statements.** -/
theorem jointExistenceWithGap_of_descent (hA : ReferenceGap) (h1 : ProjectedInputRef)
    (h2 : ConditionalInput) : JointExistenceWithGap :=
  jointExistenceWithGap_of_reference hA (referenceBridge_of_descent h1 h2)

end YangMills

namespace YangMills

variable {g : GaugeGroup}

/-- **A site of the finest lattice that lies on the lattice of level `j`**: it is reached from a level-`j` site by
the embeddings of the steps from level `j` to the cutoff `j + k`. This is the form in which their descent
`YM.Multi.rolling` takes its points (its hypothesis on the family `o`). -/
def OnLevel (C : YM.Family g.core) (p j k : ℕ) (x : YM.Lattice.Site (C.side (j + k) p)) : Prop :=
  ∃ o : ∀ m : ℕ, YM.Lattice.Site (C.side m p),
    (∀ m, j ≤ m → m < j + k → (C.path.levels.clock.op m p).ratio.embed (o m) = o (m + 1)) ∧
      o (j + k) = x

/-- **The connected moment of two groups of insertions, descended to level `j`**: the projected term plus the
conditional term, exactly, at any sites of the finest lattice. -/
theorem connected_moment_eq_descent {C : YM.Family g.core} (H : C.Makes) (j k p : ℕ) {n m : ℕ}
    (v : Fin n → C.book.Token) (w : Fin m → C.book.Token)
    (x : Fin n → YM.Lattice.Site (C.side (j + k) p)) (y : Fin m → YM.Lattice.Site (C.side (j + k) p)) :
    (wilsonFamily C).finiteMoment (j + k) p (Fin.append v w) (Fin.append x y)
        - (wilsonFamily C).finiteMoment (j + k) p v x * (wilsonFamily C).finiteMoment (j + k) p w y
      = C.path.projectedTerm (j + k) p j k (groupObs C (j + k) p v x) (groupObs C (j + k) p w y)
        + C.path.conditionalTerm (j + k) p j k (groupObs C (j + k) p v x) (groupObs C (j + k) p w y) := by
  obtain ⟨hFm, MF, hFb⟩ := groupObs_regular C (j + k) p v x
  obtain ⟨hGm, MG, hGb⟩ := groupObs_regular C (j + k) p w y
  have hdesc : (∫ U, groupObs C (j + k) p v x U * groupObs C (j + k) p w y U
          ∂YM.Wilson.law g.core (C.side (j + k) p) (C.beta (j + k) p))
        - (∫ U, groupObs C (j + k) p v x U ∂YM.Wilson.law g.core (C.side (j + k) p) (C.beta (j + k) p))
          * ∫ U, groupObs C (j + k) p w y U ∂YM.Wilson.law g.core (C.side (j + k) p) (C.beta (j + k) p)
      = C.path.projectedTerm (j + k) p j k (groupObs C (j + k) p v x) (groupObs C (j + k) p w y)
        + C.path.conditionalTerm (j + k) p j k (groupObs C (j + k) p v x) (groupObs C (j + k) p w y) := by
    have h0 := C.path.covariance_descent H.wilson (le_refl (j + k)) hFm hGm hFb hGb
    rw [C.path.levelLaw_top H.wilson] at h0
    exact h0
  have hAB : (wilsonFamily C).finiteMoment (j + k) p (Fin.append v w) (Fin.append x y)
      = ∫ U, groupObs C (j + k) p v x U * groupObs C (j + k) p w y U
          ∂YM.Wilson.law g.core (C.side (j + k) p) (C.beta (j + k) p) :=
    (finiteMoment_eq_groupObs C (j + k) p (Fin.append v w) (Fin.append x y)).trans
      (MeasureTheory.integral_congr_ae
        (Filter.Eventually.of_forall fun U => groupObs_append C (j + k) p v w x y U))
  have hA := finiteMoment_eq_groupObs C (j + k) p v x
  have hB := finiteMoment_eq_groupObs C (j + k) p w y
  rw [hAB, hA, hB, hdesc]

/-- **The projected term decays, for insertions on the level lattice (not proved).** `ProjectedDecay` restated for
the points their descent covers: from some level on, at every level `j`, for insertions at sites on the lattice of
level `j`, with one constant for all those levels. -/
def ProjectedDecayOn (C : YM.Family g.core) (Δ : ℝ) : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (v : Fin n → C.book.Token) (w : Fin m → C.book.Token) (M η : ℝ),
    0 ≤ M → 0 < η →
    ∃ (j₀ : ℕ) (K : ℝ), ∀ j : ℕ, j₀ ≤ j → ∀ᶠ p : ℕ in Filter.atTop, ∀ᶠ k : ℕ in Filter.atTop,
      ∀ (x : Fin n → Site ((wilsonFamily C).period p * (wilsonFamily C).denominator (j + k)))
        (y : Fin m → Site ((wilsonFamily C).period p * (wilsonFamily C).denominator (j + k)))
        (o : Site ((wilsonFamily C).period p * (wilsonFamily C).denominator (j + k))),
        (∀ i, OnLevel C p j k (x i)) → (∀ i, OnLevel C p j k (y i)) →
        (wilsonFamily C).Shaped (j + k) p M η 0 x → (wilsonFamily C).Shaped (j + k) p M η o y →
        2 * M + η ≤ ‖(wilsonFamily C).place (j + k) p o‖ →
        ‖C.path.projectedTerm (j + k) p j k (groupObs C (j + k) p v x) (groupObs C (j + k) p w y)‖
          ≤ K * Real.exp (-Δ * ‖(wilsonFamily C).place (j + k) p o‖)

/-- **The conditional term decays, for insertions on the level lattice (not proved).** `ConditionalDecay` restated
in the same way. For these points their descent applies: the conditional term is the mean of the connected readout
of `YM.Multi.many_connected_split`. -/
def ConditionalDecayOn (C : YM.Family g.core) (Δ : ℝ) : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (v : Fin n → C.book.Token) (w : Fin m → C.book.Token) (M η : ℝ),
    0 ≤ M → 0 < η →
    ∃ (j₀ : ℕ) (K : ℝ), ∀ j : ℕ, j₀ ≤ j → ∀ᶠ p : ℕ in Filter.atTop, ∀ᶠ k : ℕ in Filter.atTop,
      ∀ (x : Fin n → Site ((wilsonFamily C).period p * (wilsonFamily C).denominator (j + k)))
        (y : Fin m → Site ((wilsonFamily C).period p * (wilsonFamily C).denominator (j + k)))
        (o : Site ((wilsonFamily C).period p * (wilsonFamily C).denominator (j + k))),
        (∀ i, OnLevel C p j k (x i)) → (∀ i, OnLevel C p j k (y i)) →
        (wilsonFamily C).Shaped (j + k) p M η 0 x → (wilsonFamily C).Shaped (j + k) p M η o y →
        2 * M + η ≤ ‖(wilsonFamily C).place (j + k) p o‖ →
        ‖C.path.conditionalTerm (j + k) p j k (groupObs C (j + k) p v x) (groupObs C (j + k) p w y)‖
          ≤ K * Real.exp (-Δ * ‖(wilsonFamily C).place (j + k) p o‖)

/-- **Uniform exponential clustering for insertions on the level lattices.** `WilsonFamily.ClustersUniformly`
with the insertion sites restricted to the lattice of a level `j`, for every level from some `j₀` on, with a
constant that does not depend on the level. -/
def ClustersOnLevels (C : YM.Family g.core) (Δ : ℝ) : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (v : Fin n → C.book.Token) (w : Fin m → C.book.Token) (M η : ℝ),
    0 ≤ M → 0 < η →
    ∃ (j₀ : ℕ) (K : ℝ), ∀ j : ℕ, j₀ ≤ j → ∀ᶠ p : ℕ in Filter.atTop, ∀ᶠ k : ℕ in Filter.atTop,
      ∀ (x : Fin n → Site ((wilsonFamily C).period p * (wilsonFamily C).denominator (j + k)))
        (y : Fin m → Site ((wilsonFamily C).period p * (wilsonFamily C).denominator (j + k)))
        (o : Site ((wilsonFamily C).period p * (wilsonFamily C).denominator (j + k))),
        (∀ i, OnLevel C p j k (x i)) → (∀ i, OnLevel C p j k (y i)) →
        (wilsonFamily C).Shaped (j + k) p M η 0 x → (wilsonFamily C).Shaped (j + k) p M η o y →
        2 * M + η ≤ ‖(wilsonFamily C).place (j + k) p o‖ →
        ‖(wilsonFamily C).finiteMoment (j + k) p (Fin.append v w) (Fin.append x y)
            - (wilsonFamily C).finiteMoment (j + k) p v x * (wilsonFamily C).finiteMoment (j + k) p w y‖
          ≤ K * Real.exp (-Δ * ‖(wilsonFamily C).place (j + k) p o‖)

theorem decay_sum_le {a b K₁ K₂ Δ₁ Δ₂ r : ℝ} (hr : 0 ≤ r) (ha : a ≤ K₁ * Real.exp (-Δ₁ * r))
    (hb : b ≤ K₂ * Real.exp (-Δ₂ * r)) : a + b ≤ (|K₁| + |K₂|) * Real.exp (-(min Δ₁ Δ₂) * r) := by
  have b1 : K₁ * Real.exp (-Δ₁ * r) ≤ |K₁| * Real.exp (-(min Δ₁ Δ₂) * r) :=
    mul_le_mul (le_abs_self K₁)
      (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr (min_le_left Δ₁ Δ₂)) hr]))
      (Real.exp_pos _).le (abs_nonneg _)
  have b2 : K₂ * Real.exp (-Δ₂ * r) ≤ |K₂| * Real.exp (-(min Δ₁ Δ₂) * r) :=
    mul_le_mul (le_abs_self K₂)
      (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr (min_le_right Δ₁ Δ₂)) hr]))
      (Real.exp_pos _).le (abs_nonneg _)
  linarith

/-- **Clustering on the level lattices from the two restated decay statements.**

Not done: the passage from `ClustersOnLevels` to the terminal. The proved transfer to the continuum
(`hierarchy_timeClusters` in `ConstructedTransfer.lean`) takes `WilsonFamily.ClustersUniformly` and uses it at the
lattice points just below arbitrary continuum points (`mesh_step`), which do not lie on a level lattice. It would
have to be proved again with approximants on the level lattices and the continuity of the limit correlations at
separated points (their `smooth_read`). Until then the route to the terminal still goes through `ProjectedDecay`
and `ConditionalDecay`, which ask for every site.

Checked 2026-11-15 (Tom: "Yes, check the transfer"; read: `mesh_step` in `ConstructedTransfer.lean`, their
`Meshes`, `VolumePoints` in `YM/Extraction/Limits.lean`, `embed` in `YM/Lattice/Subdivision.lean`): the transfer
can run on level-lattice points. (1) Their embedding of a coarse site is `wrap (count • lift x)`, the same
physical point (`embeds_place : S.place (r.embed x) = S.place x` in `YM/Lattice/Scale.lean`), so a point of the
level-`j` lattice is an on-level site of every finer lattice. (2) `Meshes.onK` gives convergence of the lattice moments to the fixed-period table
uniformly over all lattice tuples whose configuration lies in a compact set of configurations with no coordinate
ties; it is not tied to the floor points that `mesh_step` uses. So at a fixed level and period the cutoff limit
can be taken at a fixed tie-free configuration on the level lattice. (3) The volume limit is `VolumePoints`, at a
fixed level; the order level, period, cutoff is the order of the quantifiers of `ClustersOnLevels`. (4) The
level lattices for all levels from `j₀` on are dense, the constant of `ClustersOnLevels` does not depend on the
level, and the limit correlations are continuous at separated points (`Meshes.continuous`, `smooth_read`), so the
bound extends to all configurations, with the shape conditions strict at the target as in `mesh_step`. None of
(1)–(4) is written in Lean here: it is a rerun of `mesh_step` and `hierarchy_timeClusters` with exact on-level
configurations in place of the floor points, plus the density step. Not read: lines 262–470 of
`ConstructedTransfer.lean`. -/
theorem clustersOnLevels_of_descent {C : YM.Family g.core} (H : C.Makes) {Δ₁ Δ₂ : ℝ}
    (h1 : ProjectedDecayOn C Δ₁) (h2 : ConditionalDecayOn C Δ₂) : ClustersOnLevels C (min Δ₁ Δ₂) := by
  intro n m hn hm v w M η hM hη
  obtain ⟨j₁, K₁, hK₁⟩ := h1 n m hn hm v w M η hM hη
  obtain ⟨j₂, K₂, hK₂⟩ := h2 n m hn hm v w M η hM hη
  refine ⟨max j₁ j₂, |K₁| + |K₂|, fun j hj => ?_⟩
  filter_upwards [hK₁ j ((le_max_left _ _).trans hj), hK₂ j ((le_max_right _ _).trans hj)] with p hp1 hp2
  filter_upwards [hp1, hp2] with k hk1 hk2
  intro x y o hxL hyL hx hy hsep
  have e1 := hk1 x y o hxL hyL hx hy hsep
  have e2 := hk2 x y o hxL hyL hx hy hsep
  have key : (wilsonFamily C).finiteMoment (j + k) p (Fin.append v w) (Fin.append x y)
        - (wilsonFamily C).finiteMoment (j + k) p v x * (wilsonFamily C).finiteMoment (j + k) p w y
      = C.path.projectedTerm (j + k) p j k (groupObs C (j + k) p v x) (groupObs C (j + k) p w y)
        + C.path.conditionalTerm (j + k) p j k (groupObs C (j + k) p v x) (groupObs C (j + k) p w y) :=
    connected_moment_eq_descent H j k p v w x y
  rw [key]
  exact (norm_add_le _ _).trans (decay_sum_le (norm_nonneg _) e1 e2)

end YangMills
