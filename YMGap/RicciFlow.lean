import YMGap.ReferenceCoupling

/-!
# The submission's running coupling as a Ricci flow of the gauge group (2026-11-17)

Tom, on the spectral-triple files (`SpectralTriple`, `TripleRatio`, `TripleJoin`): "it gives us a hint on what is
going on meaning gravity dilation and the fields are being ricci flowed"; "Yes, write it".

## Where this comes from

Read for this: `PLAN.md` Γ3 (curvature: "the gauge group is on the sphere side (`SU(2) = S³`, `Ric = 2`)"), Γ10
(curvature summed along the flow; thesis Ch4 §4.6.7, Lemma B and Theorem P), track E (Bakry–Émery and
Shen–Zhu–Zhu, not formalised), the mechanisms note §3.1 item 4 and the paragraph "Entropy gives a gap, and it adds
over volume"; and the submission's `YM/Gauge/Colors.lean`, `YM/Gauge/Casimir.lean`, `YM/RG/History.lean`,
`YM/Lattice/Scale.lean`.

Their library contains, as definitions and one theorem, the three facts that make the sentence exact for the
leading term of the running.

* `Gauge.trace_adjoint`: for a simple group, minus the Killing form is `casimir` times their colour inner product.
* `Gauge.slopeConstant = 11 · casimir / (24π²)` and `Calendar.hatBeta m = bar + slopeConstant · scale m`, with
  `scale m` the logarithm of the product of the blocks (`Schedule.scale`, `scale_succ`): the logarithm of the
  dilation from the reference lattice to the lattice of the level `m`.
* `History.Transfer`: the coupling of a history changes from one level to the next by
  `slopeConstant · log (block)` up to the drift of the stage.

## What is here

**1. The group is an Einstein manifold, in Milnor's form.** `ricci G = casimir / 4`. `ricciForm G x =
¼ Σ_i ‖[x, b_i]‖²`, the Ricci form of a bi-invariant metric on a compact group in an orthonormal basis `b`
(Milnor's formula). **`ricciForm_eq`**: `ricciForm G x = ricci G · ‖x‖²` for a simple group, from their
`minusKilling_sq` and `trace_adjoint`. `ricciForm_scale`: the form computed in the metric `β⟨·,·⟩` is the same
(the Ricci tensor does not change when the metric is scaled). `ricci_pos`.

**2. The clock is the homothetic Ricci flow.** `slope_eq`: `slopeConstant = 11/(6π²) · ricci`.
`flow β₀ ρ t = β₀ − 2ρt`: the size of the metric `β g₀` under `∂_t g = −2 Ric` when `Ric(g₀) = ρ g₀`
(`flow_hasDerivAt`). `flowTime σ = 11/(12π²) · σ`: the flow time of a dilation by `e^σ`.
**`hatBeta_coarse`**: `hatBeta m = flow (hatBeta (m+1)) (ricci G) (flowTime (log block m))`: one block step toward
the coarser lattice is the Ricci flow of the group's metric for the time `11/(12π²) · log (block)`.
`hatBeta_succ`, `hatBeta_eq_flow`.

**3. Their coupling follows it.** **`transfer_ricci`**: their `Transfer` in this form,
`|β_{m+1} − β_m − 11/(6π²) · ricci · log (block m)| ≤ drift`. `running_ricci`: their `Running` in this form.

**4. The end of the flow.** `extinction S = bar / slopeConstant`: the logarithm of the dilation, toward coarser
lattices from the reference level, at which the linear flow reaches zero. `flow_flowTime`, **`flow_extinction`**,
`flow_pos_iff`, `extinction_eq` (`6π²/11 · bar / ricci`). **`extinction_gt`**: for every family their theorem
delivers, it exceeds `650000 / slopeConstant` (`ReferenceCoupling.final_bar_gt`).

**5. The curvature of the field space along the levels.** `curvature S m = ricci G / hatBeta m`: the Ricci
curvature of the group in the metric of the action at the level `m`, per link, whatever the volume.
`hatBeta_pos`, `hatBeta_mono`, `curvature_anti`: it decreases toward the fine lattices and increases toward the
coarse ones. **`accumulated`**: `6π²/11 · log (hatBeta M / bar) ≤ Σ_{m<M} curvature m · log (block m)`;
**`accumulated_tendsto`**: the curvature summed along the levels, each weighted by the logarithm of its block, is
unbounded as the cutoff is removed. (The sum of Γ10, for the Ricci term alone.)

## What this is and is not

Exact: the statements above, about their definitions. `ricciForm` is Milnor's formula taken as the definition;
that it is the Ricci tensor of the bi-invariant metric is the standard fact and is not in Lean (there is no
Riemannian geometry of the group at the pin). The coefficient `11` is the one-loop coefficient of the gauge theory
and is not a geometric constant of the group: what is geometric is that the rate is proportional to the Ricci
curvature and that the flow only rescales the metric.

Not here. The flow is that of the leading term `hatBeta`; the coupling of a history is within the drift of it
(`transfer_ricci`), not equal to it. Their proof follows the flow only above the reference level, where
`bar > 6.5·10⁵`; `extinction` is where the linear flow would end if continued below it, which is the stretch the
plan's Line B is about, and nothing here continues it. The curvature of part 5 is one of the two terms of a
Bakry–Émery bound; the other, the Hessian of minus the logarithm of the vacuum's density, is not bounded here, so
no Poincaré inequality and no gap follow. Not on a route.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.RicciFlow

open YM YM.RG Filter
open scoped Topology

variable {G : YM.Gauge}

/-! ## 1. The group is an Einstein manifold, in Milnor's form -/

/-- The Einstein constant of the gauge group in the submission's colour metric: `casimir / 4`. -/
def ricci (G : YM.Gauge) : ℝ := G.casimir / 4

/-- The Ricci form of a bi-invariant metric in an orthonormal basis (Milnor's formula): `¼ Σ_i ‖[x, b_i]‖²`. -/
def ricciForm (G : YM.Gauge) (x : G.Color) : ℝ :=
  1 / 4 * ∑ i, ‖G.ad x (EuclideanSpace.basisFun G.ColorIndex ℝ i)‖ ^ 2

/-- **The group is Einstein**: the Ricci form is `ricci G` times the colour metric. -/
theorem ricciForm_eq (h : G.Simple) (x : G.Color) : ricciForm G x = ricci G * ‖x‖ ^ 2 := by
  have h1 := YM.Gauge.minusKilling_sq x (EuclideanSpace.basisFun G.ColorIndex ℝ)
  have h2 := YM.Gauge.trace_adjoint h x x
  have h3 : G.minusKilling x x = -LinearMap.trace ℝ G.Color (G.ad x * G.ad x) := rfl
  unfold ricciForm ricci
  rw [← h1, h3, h2, real_inner_self_eq_norm_sq]
  ring

/-- The Ricci form computed in the metric `β⟨·,·⟩` (orthonormal basis `b_i/√β`, norm squared `β‖·‖²`) is the
same: the Ricci tensor does not change when the metric is scaled. -/
theorem ricciForm_scale (x : G.Color) {β : ℝ} (hβ : 0 < β) :
    1 / 4 * ∑ i, β * ‖G.ad x ((Real.sqrt β)⁻¹ • EuclideanSpace.basisFun G.ColorIndex ℝ i)‖ ^ 2 =
      ricciForm G x := by
  unfold ricciForm
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hβ.le]
  field_simp

theorem ricci_pos (h : G.Simple) : 0 < ricci G := by
  have := YM.Gauge.casimir_pos h
  unfold ricci
  positivity

/-! ## 2. The clock is the homothetic Ricci flow -/

/-- The slope of the running coupling is `11/(6π²)` times the Ricci curvature of the group. -/
theorem slope_eq : G.slopeConstant = 11 / (6 * Real.pi ^ 2) * ricci G := by
  unfold YM.Gauge.slopeConstant ricci
  ring

theorem slope_pos (h : G.Simple) : 0 < G.slopeConstant := by
  rw [slope_eq]
  have := ricci_pos h
  positivity

/-- The size of the metric `β g₀` under the Ricci flow `∂_t g = −2 Ric(g)` when `Ric(g₀) = ρ g₀`: the Ricci
tensor is that of `g₀` at every time, so `β(t) = β₀ − 2ρt`. -/
def flow (β₀ ρ t : ℝ) : ℝ := β₀ - 2 * ρ * t

theorem flow_hasDerivAt (β₀ ρ t : ℝ) : HasDerivAt (flow β₀ ρ) (-(2 * ρ)) t := by
  have h := ((hasDerivAt_id' t).const_mul (2 * ρ)).const_sub β₀
  rw [mul_one] at h
  exact h

/-- The flow time of a dilation by `e^σ`. -/
def flowTime (σ : ℝ) : ℝ := 11 / (12 * Real.pi ^ 2) * σ

variable (S : Calendar G)

/-- The step of the clock from a level to the next finer one. -/
theorem hatBeta_succ (m : ℕ) :
    S.hatBeta (m + 1) - S.hatBeta m =
      11 / (6 * Real.pi ^ 2) * ricci G * Real.log (S.schedule.block m).val := by
  unfold Calendar.hatBeta
  rw [YM.Schedule.scale_succ, slope_eq]
  ring

/-- **One block step toward the coarser lattice is the Ricci flow of the group's metric** for the time
`11/(12π²) · log (block)`. -/
theorem hatBeta_coarse (m : ℕ) :
    S.hatBeta m = flow (S.hatBeta (m + 1)) (ricci G) (flowTime (Real.log (S.schedule.block m).val)) := by
  have h := hatBeta_succ S m
  unfold flow flowTime
  have hπ : (Real.pi ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have e : 2 * ricci G * (11 / (12 * Real.pi ^ 2) * Real.log (S.schedule.block m).val) =
      11 / (6 * Real.pi ^ 2) * ricci G * Real.log (S.schedule.block m).val := by
    field_simp
    ring
  rw [e]
  linarith

/-- The clock at the level `m` is the flow from the reference level run backwards for the time of the dilation. -/
theorem hatBeta_eq_flow (m : ℕ) :
    S.hatBeta m = flow S.bar (ricci G) (-(flowTime (S.schedule.scale m))) := by
  unfold Calendar.hatBeta flow flowTime
  rw [slope_eq]
  have hπ : (Real.pi ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  field_simp
  ring

/-! ## 3. Their coupling follows it -/

/-- **Their transfer, in Ricci form**: the coupling of a history changes from a level to the next finer one by
`11/(6π²) · ricci · log (block)`, up to the drift of the stage. -/
theorem transfer_ricci (A : History G) {N p m : ℕ} (h : A.Transfer N p m) :
    |A.β N p (m + 1) - A.β N p m - 11 / (6 * Real.pi ^ 2) * ricci G * Real.log (A.S.block m).val| ≤
      (A.levels.clock.params (m + 1)).drift := by
  have h2 := h.2
  rw [slope_eq] at h2
  exact h2

/-- Their running, in Ricci form. -/
theorem running_ricci (A : History G) (h : A.Running) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ N p, m ≤ N →
      |A.β N p m - flow A.levels.clock.bar (ricci G) (-(flowTime (A.S.scale m)))| ≤ ε * A.S.scale m := by
  filter_upwards [h ε hε] with m hm N p hmN
  have h1 := hm N p hmN
  rw [hatBeta_eq_flow] at h1
  exact h1

/-! ## 4. The end of the flow -/

/-- The logarithm of the dilation, toward coarser lattices from the reference level, at which the linear flow
reaches zero. -/
def extinction (S : Calendar G) : ℝ := S.bar / G.slopeConstant

/-- The flow from the reference level, forwards, after a dilation by `e^σ`. -/
theorem flow_flowTime (σ : ℝ) : flow S.bar (ricci G) (flowTime σ) = S.bar - G.slopeConstant * σ := by
  unfold flow flowTime
  rw [slope_eq]
  have hπ : (Real.pi ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  field_simp
  ring

/-- **The linear flow ends at `extinction`.** -/
theorem flow_extinction (h : G.Simple) : flow S.bar (ricci G) (flowTime (extinction S)) = 0 := by
  have hs := (slope_pos h).ne'
  have e : G.slopeConstant * (S.bar / G.slopeConstant) = S.bar := by field_simp
  rw [flow_flowTime, extinction, e, sub_self]

/-- The metric is positive exactly before `extinction`. -/
theorem flow_pos_iff (h : G.Simple) (σ : ℝ) :
    0 < flow S.bar (ricci G) (flowTime σ) ↔ σ < extinction S := by
  rw [flow_flowTime, extinction, lt_div_iff₀ (slope_pos h), sub_pos, mul_comm]

theorem extinction_eq (h : G.Simple) : extinction S = 6 * Real.pi ^ 2 / 11 * (S.bar / ricci G) := by
  unfold extinction
  rw [slope_eq]
  have hπ : (Real.pi ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have hr := (ricci_pos h).ne'
  field_simp

/-- **For every family their theorem delivers, the flow has more than `650000 / slopeConstant` to run** below the
reference level. -/
theorem extinction_gt (h : G.Simple) {C : YM.Family G} {f : YM.Extraction.Order} {T : YM.Table C.book}
    (F : YM.Spec.Final C f T) : 650000 / G.slopeConstant < extinction C.path.levels.clock := by
  unfold extinction
  exact div_lt_div_of_pos_right (ReferenceCoupling.final_bar_gt F) (slope_pos h)

/-! ## 5. The curvature of the field space along the levels -/

/-- The Ricci curvature of the group in the metric of the action at the level `m`: `ricci / hatBeta m`, per link. -/
def curvature (S : Calendar G) (m : ℕ) : ℝ := ricci G / S.hatBeta m

theorem block_log_nonneg (m : ℕ) : 0 ≤ Real.log (S.schedule.block m).val := by
  have h := S.schedule.block_large m
  have h1 : (1 : ℝ) ≤ ((S.schedule.block m).val : ℝ) := by exact_mod_cast (by omega : 1 ≤ (S.schedule.block m).val)
  exact Real.log_nonneg h1

theorem scale_nonneg (m : ℕ) : 0 ≤ S.schedule.scale m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [YM.Schedule.scale_succ]
    have := block_log_nonneg S m
    linarith

theorem hatBeta_pos (h : G.Simple) (m : ℕ) : 0 < S.hatBeta m := by
  unfold Calendar.hatBeta
  have := mul_nonneg (slope_pos h).le (scale_nonneg S m)
  linarith [S.bar_pos]

theorem hatBeta_mono (h : G.Simple) (m : ℕ) : S.hatBeta m ≤ S.hatBeta (m + 1) := by
  have h1 := hatBeta_succ S m
  have h2 : 0 ≤ 11 / (6 * Real.pi ^ 2) * ricci G * Real.log (S.schedule.block m).val :=
    mul_nonneg (mul_nonneg (by positivity) (ricci_pos h).le) (block_log_nonneg S m)
  linarith

/-- The curvature decreases toward the fine lattices: it increases along the flow. -/
theorem curvature_anti (h : G.Simple) (m : ℕ) : curvature S (m + 1) ≤ curvature S m := by
  unfold curvature
  exact div_le_div_of_nonneg_left (ricci_pos h).le (hatBeta_pos S h m) (hatBeta_mono S h m)

/-- **The curvature summed along the levels**, each level weighted by the logarithm of its block, is at least
`6π²/11 · log (hatBeta M / bar)`. -/
theorem accumulated (h : G.Simple) (M : ℕ) :
    6 * Real.pi ^ 2 / 11 * Real.log (S.hatBeta M / S.bar) ≤
      ∑ m ∈ Finset.range M, curvature S m * Real.log (S.schedule.block m).val := by
  have hstep : ∀ m, Real.log (S.hatBeta (m + 1)) - Real.log (S.hatBeta m) ≤
      11 / (6 * Real.pi ^ 2) * (curvature S m * Real.log (S.schedule.block m).val) := by
    intro m
    have hp := hatBeta_pos S h m
    have hp1 := hatBeta_pos S h (m + 1)
    rw [← Real.log_div hp1.ne' hp.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hp1 hp)
    have e : S.hatBeta (m + 1) / S.hatBeta m - 1 =
        11 / (6 * Real.pi ^ 2) * (curvature S m * Real.log (S.schedule.block m).val) := by
      rw [div_sub_one hp.ne', hatBeta_succ]
      unfold curvature
      ring
    linarith
  have hsum := Finset.sum_le_sum fun m (_ : m ∈ Finset.range M) => hstep m
  rw [Finset.sum_range_sub (fun m => Real.log (S.hatBeta m)), ← Finset.mul_sum] at hsum
  have h0 : S.hatBeta 0 = S.bar := by
    unfold Calendar.hatBeta
    simp
  rw [h0, ← Real.log_div (hatBeta_pos S h M).ne' S.bar_pos.ne'] at hsum
  have hπ : (0 : ℝ) < Real.pi ^ 2 := by positivity
  have h5 := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 6 * Real.pi ^ 2 / 11)
  have e : 6 * Real.pi ^ 2 / 11 * (11 / (6 * Real.pi ^ 2) *
      ∑ m ∈ Finset.range M, curvature S m * Real.log (S.schedule.block m).val) =
      ∑ m ∈ Finset.range M, curvature S m * Real.log (S.schedule.block m).val := by
    field_simp
  rw [e] at h5
  exact h5

/-- **The curvature summed along the levels is unbounded** as the cutoff is removed. -/
theorem accumulated_tendsto (h : G.Simple) :
    Tendsto (fun M => ∑ m ∈ Finset.range M, curvature S m * Real.log (S.schedule.block m).val)
      atTop atTop := by
  have h1 : Tendsto (fun M => S.hatBeta M) atTop atTop := by
    unfold Calendar.hatBeta
    exact tendsto_atTop_add_const_left _ _ ((S.schedule.divergent).const_mul_atTop (slope_pos h))
  have h2 : Tendsto (fun M => S.hatBeta M / S.bar) atTop atTop := h1.atTop_div_const S.bar_pos
  have h3 : Tendsto (fun M => Real.log (S.hatBeta M / S.bar)) atTop atTop :=
    Real.tendsto_log_atTop.comp h2
  have h4 : Tendsto (fun M => 6 * Real.pi ^ 2 / 11 * Real.log (S.hatBeta M / S.bar)) atTop atTop :=
    h3.const_mul_atTop (by positivity)
  exact tendsto_atTop_mono (fun M => accumulated S h M) h4

end YangMills.RicciFlow

#print axioms YangMills.RicciFlow.ricciForm_eq
#print axioms YangMills.RicciFlow.hatBeta_coarse
#print axioms YangMills.RicciFlow.transfer_ricci
#print axioms YangMills.RicciFlow.running_ricci
#print axioms YangMills.RicciFlow.flow_extinction
#print axioms YangMills.RicciFlow.extinction_gt
#print axioms YangMills.RicciFlow.curvature_anti
#print axioms YangMills.RicciFlow.accumulated
#print axioms YangMills.RicciFlow.accumulated_tendsto
