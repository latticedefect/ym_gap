import YMGap.WilsonDoubling
import YMGap.TwistedTrace

/-!
# The vortex merge: Kanazawa's Lemma 1 with an observable inserted, and the doubling with a vortex (2026-11-18)

Tom, 2026-11-18: "Build the vortex merge". In Kanazawa's proof of the Tomboulis–Yaffe inequality (arXiv:0808.3442,
Lemma 1, (11)–(14); `TomboulisYaffe.lean`) the vortex projection `F^{[m]}[V]` is carried through each doubling:
reflection positivity turns `F^{[m]}[V]` into `F^{[m]}[V] · F^{[m]}[θV]`, and Lemma 1 merges the two vortices back
into one. This file proves that merge on the public lattice, with a Wilson loop (or any observable the change of
variables leaves alone) inserted, and the doubling step with the vortex carried through.

## What is here

* `twistCost`, **`vortexObs`** (`O[n] = exp(−β (E_n − E))`, Kanazawa's `O^{[k]}[V]` for `n = k · V`),
  `integral_vortexObs_mul` (`E[O[n] X] = Z⁻¹ ∫ e^{−β E_n} X`), `norm_vortexObs_le`.
* **`integral_vortexObs_coboundary`**: twisting the links by `z^k` adds `δk` to the vortex,
  `E[O[n + δk] · (X ∘ twist)] = E[O[n] · X]` (from `TwistedTrace.twistedEnergy_linkTwist` and the invariance of Haar).
* `vortexObs_add` (disjoint vortices multiply), `vortexObs_smul_congr` (the multiplicity counts modulo `q` when
  `ω^q = 1`), `plaqCoboundary_add`, `plaqCoboundary_smul`.
* **`electricObs`** (`F^{[m]}[n] = (1/q) Σ_k χ(m k) O[k n]`), `integral_electric_mul`,
  **`integral_electric_coboundary`** (moving the vortex past an observable the change of variables leaves alone), and
  **`integral_electric_mul_electric`**, the merge: for `n' = n + δμ` with no plaquette in common with `n`,
  `E[F^{[m]}[n] · F^{[m']}[n'] · X] = δ_{m m'} E[F^{[m]}[n] · X]` (Lemma 1, (11)–(14), with `X` inserted; the
  character sum is `AddChar.sum_mulShift`).
* The vortex of the plane (`i`, time): `sheet i s₁ c` (the plaquettes at `xᵢ = s₁`, time `c`), `slab`, `slabs`;
  **`sheet_succ`**, **`sheet_move`** (moving the sheet `m` steps in time adds the coboundary of the `i`-links it
  crosses); `sheet_disjoint`.
* The reflection: `reflectTwist`, **`twistedEnergy_reflectConfig`** (the twisted energy of `θU` is that of `U` with the
  reflected twist, the sign reversed on the plaquettes with a time direction), `reflectTwist_sheet` (the sheet at time
  `c` goes to the sheet at time `−c − 1`, sign reversed), **`conj_electricObs_reflect`**:
  `conj (F^{[m]}[sheet c] ∘ θ) = F^{[m]}[sheet (−c − 1)]`.
* `halfLocal_vortexObs`, `halfLocal_electricObs`, `sheet_half`: a sheet at time `a < L` reads only shared and positive
  links.
* `rect_linkTwist`, **`doubled_avoids_slabs`**: the doubled rectangle (times `−T` to `T`) uses none of the `i`-links at
  the times `−a, …, a` between the sheet at `a` and its reflection at `−a − 1`.
* **`vortex_doubling_step`**: for the rectangle `R × T` in the plane (`i`, time), corner at time `0`, `T ≤ L`, and the
  vortex at time `a < T`:
  `|E[F^{[m]}[V] · W(R × T)]|² ≤ Re E[F^{[m]}[V] · W(R × 2T)]`.

## What is not here

* The chain. Iterating `vortex_doubling_step` needs the translation of a vortex (the corner of the doubled rectangle is
  at time `−T`; translating it back moves the sheet to `a + T`, still inside the next rectangle) and, for the space
  direction, the axis permutation of a vortex (the sheet's plaquettes keep their plane, with the orientation reversed).
  Neither is written; `WilsonDoubling` has both for the bare loop.
* The closing (`WilsonDoubling.TYFilled`): at the end of the chain the loop is the filled-plane commutator
  `(1/d) tr(Q P Q⁻¹ P⁻¹)` with `F^{[m]}[V]` inserted, against `⟨F^{[m]}[V]⟩`.
* Moving the vortex across the loop, which Kanazawa uses to pass from `⟨F^{[0]} W⟩` to `⟨F^{[±N(R)]} W⟩`: that is
  `integral_vortexObs_coboundary` with `X = W` and the phase of `TwistedTrace.wilsonLoop_linkTwist`, not stated here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.VortexMerge

open MeasureTheory YangMills.FluxSectors
open scoped BigOperators ComplexConjugate

variable {g : GaugeGroup} {l : ℕ+}

/-! ## Vortex observables -/

/-- The cost of the twist `n`: the twisted energy minus the energy. -/
def twistCost (ω : ℂ) (n : Site l × Directions → ℤ) (U : Configuration g l) : ℝ :=
  twistedEnergy ω n U - wilsonEnergy U

lemma twistCost_eq (ω : ℂ) (n : Site l × Directions → ℤ) (U : Configuration g l) :
    twistCost ω n U = ∑ p : Site l × Directions,
      ((wilsonLoop U (square p.1 p.2.val.1 p.2.val.2)).re
        - (ω ^ (n p) * wilsonLoop U (square p.1 p.2.val.1 p.2.val.2)).re) := by
  unfold twistCost twistedEnergy
  rw [wilsonEnergy_eq_sum_wilsonLoop, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- **The vortex observable** `O[n] = exp(−β (E_n − E))`: inserted in an expectation, it turns the action into the
action twisted by `n` (`integral_vortexObs_mul`). For `n` the plaquettes of a vortex `V`, times `k`, it is Kanazawa's
`O^{[k]}[V]`. -/
def vortexObs (β : ℝ) (ω : ℂ) (n : Site l × Directions → ℤ) (U : Configuration g l) : ℂ :=
  ((Real.exp (-β * twistCost ω n U) : ℝ) : ℂ)

lemma continuous_twistCost (ω : ℂ) (n : Site l × Directions → ℤ) :
    Continuous (twistCost (g := g) (l := l) ω n) :=
  (continuous_twistedEnergy ω n).sub continuous_wilsonEnergy

lemma continuous_vortexObs (β : ℝ) (ω : ℂ) (n : Site l × Directions → ℤ) :
    Continuous (vortexObs (g := g) (l := l) β ω n) :=
  Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul (continuous_twistCost ω n)))

lemma abs_twistCost_le {ω : ℂ} (hω : ‖ω‖ = 1) (n : Site l × Directions → ℤ) (U : Configuration g l) :
    |twistCost ω n U| ≤ 2 * (Fintype.card (Site l × Directions) : ℝ) := by
  rw [twistCost_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _p : Site l × Directions, (2 : ℝ) := Finset.sum_le_sum fun p _ => by
        have h1 := Complex.abs_re_le_norm (wilsonLoop U (square p.1 p.2.val.1 p.2.val.2))
        have h2 := Complex.abs_re_le_norm (ω ^ (n p) * wilsonLoop U (square p.1 p.2.val.1 p.2.val.2))
        rw [norm_mul, norm_zpow, hω, one_zpow, one_mul] at h2
        have h3 := norm_wilsonLoop_le_one U (square p.1 p.2.val.1 p.2.val.2)
        linarith [abs_sub (wilsonLoop U (square p.1 p.2.val.1 p.2.val.2)).re
          (ω ^ (n p) * wilsonLoop U (square p.1 p.2.val.1 p.2.val.2)).re]
    _ = 2 * (Fintype.card (Site l × Directions) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- The bound of every vortex observable. -/
def vortexBound (l : ℕ+) (β : ℝ) : ℝ := Real.exp (|β| * (2 * (Fintype.card (Site l × Directions) : ℝ)))

lemma norm_vortexObs_le {ω : ℂ} (hω : ‖ω‖ = 1) (β : ℝ) (n : Site l × Directions → ℤ) (U : Configuration g l) :
    ‖vortexObs β ω n U‖ ≤ vortexBound l β := by
  unfold vortexObs vortexBound
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  calc -β * twistCost ω n U ≤ |-β * twistCost ω n U| := le_abs_self _
    _ = |β| * |twistCost ω n U| := by rw [abs_mul, abs_neg]
    _ ≤ _ := mul_le_mul_of_nonneg_left (abs_twistCost_le hω n U) (abs_nonneg β)

/-- **The vortex in an expectation**: `E[O[n] · X] = Z⁻¹ ∫ e^{−β E_n} X`, against the product measure. -/
lemma integral_vortexObs_mul (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] (ω : ℂ)
    (n : Site l × Directions → ℤ) (X : Configuration g l → ℂ) :
    ∫ U, vortexObs β ω n U * X U ∂wilsonLaw g l β haar
      = (((wilsonZ l β haar)⁻¹ : ℝ) : ℂ)
        * ∫ U, ((Real.exp (-β * twistedEnergy ω n U) : ℝ) : ℂ) * X U
            ∂(Measure.pi fun _ : Site l × Axis => haar) := by
  rw [integral_wilsonLaw_eq]
  show ∫ U, ((Real.exp (-β * wilsonEnergy U) / wilsonZ l β haar : ℝ) : ℂ) * (vortexObs β ω n U * X U)
      ∂(Measure.pi fun _ : Site l × Axis => haar) = _
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  have he : Real.exp (-β * wilsonEnergy U) / wilsonZ l β haar
      * Real.exp (-β * (twistedEnergy ω n U - wilsonEnergy U))
      = (wilsonZ l β haar)⁻¹ * Real.exp (-β * twistedEnergy ω n U) := by
    rw [div_mul_eq_mul_div, ← Real.exp_add, div_eq_inv_mul]
    congr 2
    ring
  unfold vortexObs twistCost
  calc ((Real.exp (-β * wilsonEnergy U) / wilsonZ l β haar : ℝ) : ℂ)
        * (((Real.exp (-β * (twistedEnergy ω n U - wilsonEnergy U)) : ℝ) : ℂ) * X U)
      = ((Real.exp (-β * wilsonEnergy U) / wilsonZ l β haar
          * Real.exp (-β * (twistedEnergy ω n U - wilsonEnergy U)) : ℝ) : ℂ) * X U := by
        push_cast; ring
    _ = _ := by rw [he]; push_cast; ring

/-- **The change of variables, with an observable inserted** (Lemma 1's mechanism): twisting the links by `z^k`
adds the coboundary of `k` to the vortex, `E[O[n + δk] · (X ∘ twist)] = E[O[n] · X]`. -/
theorem integral_vortexObs_coboundary (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] {z : g.image} {ω : ℂ} (hz : IsScalar z ω) (n : Site l × Directions → ℤ)
    (k : Site l × Axis → ℤ) (X : Configuration g l → ℂ) (hX : Measurable X) :
    ∫ U, vortexObs β ω (n + plaqCoboundary k) U * X (linkTwist z k U) ∂wilsonLaw g l β haar
      = ∫ U, vortexObs β ω n U * X U ∂wilsonLaw g l β haar := by
  rw [integral_vortexObs_mul, integral_vortexObs_mul]
  congr 1
  have hT := measurePreserving_linkTwist (l := l) haar z k
  have hmeas : Measurable fun U : Configuration g l =>
      ((Real.exp (-β * twistedEnergy ω n U) : ℝ) : ℂ) * X U :=
    (Complex.measurable_ofReal.comp (measurable_twistedWeight β ω n)).mul hX
  have hmap := integral_map (μ := Measure.pi fun _ : Site l × Axis => haar) hT.measurable.aemeasurable
    hmeas.aestronglyMeasurable
  rw [hT.map_eq] at hmap
  rw [hmap]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  show _ = ((Real.exp (-β * twistedEnergy ω n (linkTwist z k U)) : ℝ) : ℂ) * X (linkTwist z k U)
  rw [twistedEnergy_linkTwist hz]

/-- **Two vortices with disjoint plaquettes multiply** into the vortex of the sum. -/
lemma vortexObs_add (β : ℝ) (ω : ℂ) (n n' : Site l × Directions → ℤ) (h : ∀ p, n p = 0 ∨ n' p = 0)
    (U : Configuration g l) :
    vortexObs β ω (n + n') U = vortexObs β ω n U * vortexObs β ω n' U := by
  have hc : twistCost ω (n + n') U = twistCost ω n U + twistCost ω n' U := by
    rw [twistCost_eq, twistCost_eq, twistCost_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases h p with h | h <;> simp [Pi.add_apply, h]
  unfold vortexObs
  rw [hc, mul_add, Real.exp_add]
  push_cast
  ring

lemma zpow_congr_of_dvd {ω : ℂ} {q : ℕ} (hω0 : ω ≠ 0) (hωq : ω ^ q = 1) {a b : ℤ} (h : (q : ℤ) ∣ a - b) :
    ω ^ a = ω ^ b := by
  obtain ⟨c, hc⟩ := h
  have : a = b + q * c := by linarith
  rw [this, zpow_add₀ hω0, zpow_mul, zpow_natCast, hωq, one_zpow, mul_one]

/-- **The vortex depends on its multiplicity only modulo `q`**, when `ω^q = 1`. -/
lemma vortexObs_smul_congr {ω : ℂ} {q : ℕ} (hω0 : ω ≠ 0) (hωq : ω ^ q = 1) (β : ℝ)
    (n : Site l × Directions → ℤ) {a b : ℤ} (h : (q : ℤ) ∣ a - b) :
    vortexObs (g := g) β ω (a • n) = vortexObs β ω (b • n) := by
  funext U
  unfold vortexObs twistCost twistedEnergy
  congr 4
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [zpow_congr_of_dvd hω0 hωq (show (q : ℤ) ∣ a * n p - b * n p by
    rw [← sub_mul]; exact h.mul_right _)]

/-! ## The coboundary is linear -/

lemma plaqCoboundary_add (k k' : Site l × Axis → ℤ) :
    plaqCoboundary (k + k') = plaqCoboundary k + plaqCoboundary k' := by
  funext p
  simp only [Pi.add_apply, plaqCoboundary_eq]
  ring

lemma plaqCoboundary_smul (c : ℤ) (k : Site l × Axis → ℤ) :
    plaqCoboundary (c • k) = c • plaqCoboundary k := by
  funext p
  simp only [Pi.smul_apply, smul_eq_mul, plaqCoboundary_eq]
  ring

lemma plaqCoboundary_zero : plaqCoboundary (0 : Site l × Axis → ℤ) = 0 := by
  funext p
  simp [plaqCoboundary_eq]

/-! ## The electric projections and the merge -/

/-- **The electric flux projection** `F^{[m]}[n] = (1/q) Σ_k χ(m k) O[k n]`. -/
def electricObs (β : ℝ) (ω : ℂ) (q : ℕ) [NeZero q] (n : Site l × Directions → ℤ) (m : ZMod q)
    (U : Configuration g l) : ℂ :=
  (q : ℂ)⁻¹ * ∑ k : ZMod q, chi q (m * k) * vortexObs β ω ((k.val : ℤ) • n) U

lemma continuous_electricObs (β : ℝ) (ω : ℂ) (q : ℕ) [NeZero q] (n : Site l × Directions → ℤ) (m : ZMod q) :
    Continuous (electricObs (g := g) (l := l) β ω q n m) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_vortexObs _ _ _))

lemma norm_electricObs_le {ω : ℂ} (hω : ‖ω‖ = 1) (β : ℝ) (q : ℕ) [NeZero q] (n : Site l × Directions → ℤ)
    (m : ZMod q) (U : Configuration g l) : ‖electricObs β ω q n m U‖ ≤ vortexBound l β := by
  unfold electricObs
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [inv_mul_le_iff₀ hq]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k : ZMod q, ‖chi q (m * k) * vortexObs β ω ((k.val : ℤ) • n) U‖
      ≤ ∑ _k : ZMod q, vortexBound l β := Finset.sum_le_sum fun k _ => by
        rw [norm_mul, norm_chi, one_mul]
        exact norm_vortexObs_le hω β _ U
    _ = q * vortexBound l β := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

lemma integrable_of_bound (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ)
    {F : Configuration g l → ℂ} (hF : Measurable F) {C : ℝ} (hC : ∀ U, ‖F U‖ ≤ C) :
    Integrable F (wilsonLaw g l β haar) := by
  haveI := isProbabilityMeasure_wilsonLaw (l := l) β haar
  exact Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ hC)

/-- Orthogonality of the characters. -/
lemma sum_chi_mul {q : ℕ} [NeZero q] (a : ZMod q) :
    ∑ k : ZMod q, chi q (a * k) = if a = 0 then (q : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (ψ := chi q) a (ZMod.isPrimitive_stdAddChar q)
  rw [ZMod.card] at h
  rw [show (fun k : ZMod q => chi q (a * k)) = fun k => chi q (k * a) from funext fun k => by ring_nf, h]
  split_ifs <;> simp

/-- The expectation of an electric projection, as the average of the vortices. -/
lemma integral_electric_mul (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] {ω : ℂ}
    (hω : ‖ω‖ = 1) (q : ℕ) [NeZero q] (n : Site l × Directions → ℤ) (X : Configuration g l → ℂ)
    (hX : Measurable X) {C : ℝ} (hXC : ∀ U, ‖X U‖ ≤ C) (m : ZMod q) :
    ∫ U, electricObs β ω q n m U * X U ∂wilsonLaw g l β haar
      = (q : ℂ)⁻¹ * ∑ k : ZMod q, chi q (m * k)
          * ∫ U, vortexObs β ω ((k.val : ℤ) • n) U * X U ∂wilsonLaw g l β haar := by
  have hint : ∀ k : ZMod q,
      Integrable (fun U => vortexObs β ω ((k.val : ℤ) • n) U * X U) (wilsonLaw g l β haar) :=
    fun k => integrable_of_bound haar β ((continuous_vortexObs β ω _).measurable.mul hX)
      (C := vortexBound l β * |C|) fun U => by
        rw [norm_mul]
        exact mul_le_mul (norm_vortexObs_le hω β _ U) ((hXC U).trans (le_abs_self C)) (norm_nonneg _)
          (Real.exp_pos _).le
  have hpt : ∀ U, electricObs β ω q n m U * X U
      = (q : ℂ)⁻¹ * ∑ k : ZMod q, chi q (m * k) * (vortexObs β ω ((k.val : ℤ) • n) U * X U) := fun U => by
    unfold electricObs
    rw [mul_assoc, Finset.sum_mul]
    simp only [mul_assoc]
  rw [integral_congr_ae (ae_of_all _ hpt), integral_const_mul,
    integral_finsetSum _ fun k _ => (hint k).const_mul _]
  simp_rw [integral_const_mul]

/-- **Moving the vortex, with an observable inserted**: `E[F^{[m]}[n + δμ] · X] = E[F^{[m]}[n] · X]` when the
change of variables by every power of `z^μ` leaves `X` alone. -/
theorem integral_electric_coboundary (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] {z : g.image} {ω : ℂ} (hz : IsScalar z ω) (q : ℕ) [NeZero q]
    (n : Site l × Directions → ℤ) (μ : Site l × Axis → ℤ) (X : Configuration g l → ℂ) (hX : Measurable X)
    {C : ℝ} (hXC : ∀ U, ‖X U‖ ≤ C) (hinv : ∀ (j : ℤ) (U : Configuration g l), X (linkTwist z (j • μ) U) = X U)
    (m : ZMod q) :
    ∫ U, electricObs β ω q (n + plaqCoboundary μ) m U * X U ∂wilsonLaw g l β haar
      = ∫ U, electricObs β ω q n m U * X U ∂wilsonLaw g l β haar := by
  have hω := hz.norm_eq_one
  have hexp := fun n' => integral_electric_mul β haar hω q n' X hX hXC m
  rw [hexp, hexp]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have hsplit : ((k.val : ℤ) • (n + plaqCoboundary μ)) = (k.val : ℤ) • n + plaqCoboundary ((k.val : ℤ) • μ) := by
    rw [smul_add, plaqCoboundary_smul]
  rw [hsplit]
  have h := integral_vortexObs_coboundary β haar hz ((k.val : ℤ) • n) ((k.val : ℤ) • μ) X hX
  simp_rw [hinv] at h
  exact h

/-- **The merge** (Lemma 1, (11)–(14), with an observable inserted). For vortices `n` and `n' = n + δμ` with no
plaquette in common, and `X` left alone by the change of variables by every power of `z^μ`:
`E[F^{[m]}[n] · F^{[m']}[n'] · X] = E[F^{[m]}[n] · X]` if `m = m'`, and `0` otherwise. -/
theorem integral_electric_mul_electric (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] {z : g.image} {ω : ℂ} (hz : IsScalar z ω) {q : ℕ} [NeZero q] (hωq : ω ^ q = 1)
    (n : Site l × Directions → ℤ) (μ : Site l × Axis → ℤ) (hdisj : ∀ p, n p = 0 ∨ (n + plaqCoboundary μ) p = 0)
    (X : Configuration g l → ℂ) (hX : Measurable X) {C : ℝ} (hXC : ∀ U, ‖X U‖ ≤ C)
    (hinv : ∀ (j : ℤ) (U : Configuration g l), X (linkTwist z (j • μ) U) = X U) (m m' : ZMod q) :
    ∫ U, electricObs β ω q n m U * electricObs β ω q (n + plaqCoboundary μ) m' U * X U ∂wilsonLaw g l β haar
      = if m = m' then ∫ U, electricObs β ω q n m U * X U ∂wilsonLaw g l β haar else 0 := by
  have hω := hz.norm_eq_one
  have hω0 := hz.ne_zero
  set n' := n + plaqCoboundary μ with hn'
  set Gj : ZMod q → ℂ := fun j => ∫ U, vortexObs β ω ((j.val : ℤ) • n) U * X U ∂wilsonLaw g l β haar with hGj
  have hB0 : 0 ≤ vortexBound l β := (Real.exp_pos _).le
  -- one term of the double sum
  have hterm : ∀ k k' : ZMod q,
      ∫ U, vortexObs β ω ((k.val : ℤ) • n) U * vortexObs β ω ((k'.val : ℤ) • n') U * X U ∂wilsonLaw g l β haar
        = Gj (k + k') := fun k k' => by
    have hd : ∀ p, ((k.val : ℤ) • n) p = 0 ∨ ((k'.val : ℤ) • n') p = 0 := fun p => by
      rcases hdisj p with h | h
      · left; simp [h]
      · right; simp [h]
    simp_rw [← vortexObs_add β ω _ _ hd]
    have hs : (k.val : ℤ) • n + (k'.val : ℤ) • n'
        = ((k.val : ℤ) + k'.val) • n + plaqCoboundary ((k'.val : ℤ) • μ) := by
      rw [hn', smul_add, plaqCoboundary_smul, add_smul]
      abel
    rw [hs]
    have h := integral_vortexObs_coboundary β haar hz (((k.val : ℤ) + k'.val) • n) ((k'.val : ℤ) • μ) X hX
    simp_rw [hinv] at h
    rw [h, hGj]
    simp only
    rw [vortexObs_smul_congr hω0 hωq β n (a := (k.val : ℤ) + k'.val) (b := ((k + k').val : ℤ)) ?_]
    rw [ZMod.val_add]
    push_cast
    exact Dvd.intro (((k.val : ℤ) + k'.val) / q) (by linarith [Int.mul_ediv_add_emod ((k.val : ℤ) + k'.val) (q : ℤ)])
  -- expand the left side
  have hint2 : ∀ k k' : ZMod q, Integrable (fun U => chi q (m * k) * chi q (m' * k')
      * (vortexObs β ω ((k.val : ℤ) • n) U * vortexObs β ω ((k'.val : ℤ) • n') U * X U))
      (wilsonLaw g l β haar) := fun k k' =>
    integrable_of_bound haar β (measurable_const.mul
      ((((continuous_vortexObs β ω _).measurable).mul (continuous_vortexObs β ω _).measurable).mul hX))
      (C := vortexBound l β * vortexBound l β * |C|) fun U => by
        rw [norm_mul, norm_mul, norm_chi, norm_chi, one_mul, one_mul, norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul (norm_vortexObs_le hω β _ U) (norm_vortexObs_le hω β _ U)
          (norm_nonneg _) hB0) ((hXC U).trans (le_abs_self C)) (norm_nonneg _) (mul_nonneg hB0 hB0)
  have hL : ∫ U, electricObs β ω q n m U * electricObs β ω q n' m' U * X U ∂wilsonLaw g l β haar
      = (q : ℂ)⁻¹ * (q : ℂ)⁻¹ * ∑ k : ZMod q, ∑ k' : ZMod q, chi q (m * k) * chi q (m' * k') * Gj (k + k') := by
    have hpt : ∀ U, electricObs β ω q n m U * electricObs β ω q n' m' U * X U
        = (q : ℂ)⁻¹ * (q : ℂ)⁻¹ * ∑ k : ZMod q, ∑ k' : ZMod q, chi q (m * k) * chi q (m' * k')
            * (vortexObs β ω ((k.val : ℤ) • n) U * vortexObs β ω ((k'.val : ℤ) • n') U * X U) := fun U => by
      unfold electricObs
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
      ring
    rw [integral_congr_ae (ae_of_all _ hpt), integral_const_mul]
    congr 1
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun k' _ => hint2 k k']
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun k' _ => hint2 k k']
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [integral_const_mul, hterm]
  -- the character sum
  have hchar : ∑ k : ZMod q, ∑ k' : ZMod q, chi q (m * k) * chi q (m' * k') * Gj (k + k')
      = (if m = m' then (q : ℂ) else 0) * ∑ j : ZMod q, chi q (m' * j) * Gj j := by
    have h1 : ∀ k : ZMod q, ∑ k' : ZMod q, chi q (m * k) * chi q (m' * k') * Gj (k + k')
        = ∑ j : ZMod q, chi q ((m - m') * k) * (chi q (m' * j) * Gj j) := fun k => by
      rw [← Equiv.sum_comp (Equiv.addLeft k) (fun j => chi q ((m - m') * k) * (chi q (m' * j) * Gj j))]
      refine Finset.sum_congr rfl fun k' _ => ?_
      simp only [Equiv.coe_addLeft]
      rw [← AddChar.map_add_eq_mul, ← mul_assoc, ← AddChar.map_add_eq_mul]
      congr 2
      ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sum_chi_mul, sub_eq_zero]
    rw [← Finset.mul_sum]
  rw [hL, hchar, integral_electric_mul β haar hω q n X hX hXC m]
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  split_ifs with hmm
  · obtain rfl := hmm
    simp only [hGj]
    field_simp
  · simp

/-! ## The sheet in the plane (`i`, time) and its moves -/

variable {L : ℕ}

/-- **The sheet** at `xᵢ = s₁` and time `c`: the plaquettes of the plane (`i`, time) based there, one for each value of
the two other coordinates. Its electric projection is Kanazawa's `F^{[m]}[V]` for the vortex `V` that pierces the
plane (`i`, time) at the plaquette `(s₁, c)`. -/
def sheet (i : Axis) (s₁ c : ZMod l.val) (p : Site l × Directions) : ℤ :=
  if p.2.val = (i, timeAxis) ∧ p.1 i = s₁ ∧ p.1 timeAxis = c then 1 else 0

/-- The `i`-links at `xᵢ = s₁` and time `c`. -/
def slab (i : Axis) (s₁ c : ZMod l.val) (e : Site l × Axis) : ℤ :=
  if e.2 = i ∧ e.1 i = s₁ ∧ e.1 timeAxis = c then 1 else 0

/-- **One step in time**: the sheet at time `c + 1` is the sheet at `c` plus the coboundary of the slab of `i`-links at
time `c + 1`. -/
lemma sheet_succ {i : Axis} (hi : i ≠ timeAxis) (s₁ c : ZMod l.val) :
    sheet (l := l) i s₁ (c + 1) = sheet i s₁ c + plaqCoboundary (slab i s₁ (c + 1)) := by
  funext ⟨y, ⟨⟨d₁, d₂⟩, hd⟩⟩
  rw [Pi.add_apply, plaqCoboundary_eq]
  simp only [sheet, slab]
  have hd₁ : d₁ ≠ timeAxis := ne_of_lt (lt_of_lt_of_le hd (Fin.le_last _))
  have hd₁₂ : d₁ ≠ d₂ := ne_of_lt hd
  by_cases h₁ : d₁ = i
  · subst h₁
    by_cases h₂ : d₂ = timeAxis
    · subst h₂
      have e1 : (y + Pi.single timeAxis 1 : Site l) d₁ = y d₁ := by simp [hi]
      have e2 : (y + Pi.single timeAxis 1 : Site l) timeAxis = y timeAxis + 1 := by simp
      simp only [e1, e2, add_left_inj, true_and, Ne.symm hi, false_and, if_false]
      split_ifs <;> simp_all
    · have e1 : (y + Pi.single d₂ 1 : Site l) d₁ = y d₁ := by simp [hd₁₂]
      have e2 : (y + Pi.single d₂ 1 : Site l) timeAxis = y timeAxis := by simp [Ne.symm h₂]
      have h3 : (d₁, d₂) ≠ (d₁, timeAxis) := by simp [h₂]
      simp only [e1, e2, h3, Ne.symm hd₁₂, false_and, if_false, true_and]
      ring
  · by_cases h₂ : d₂ = i
    · subst h₂
      have e1 : (y + Pi.single d₁ 1 : Site l) d₂ = y d₂ := by simp [Ne.symm hd₁₂]
      have e2 : (y + Pi.single d₁ 1 : Site l) timeAxis = y timeAxis := by simp [Ne.symm hd₁]
      have h3 : (d₁, d₂) ≠ (d₂, timeAxis) := by simp [h₁]
      simp only [e1, e2, h3, h₁, false_and, if_false, true_and]
      ring
    · have h3 : (d₁, d₂) ≠ (i, timeAxis) := by simp [h₁]
      simp [h3, h₁, h₂]

/-- The slabs of `i`-links at the `m` times `c + 1, …, c + m`. -/
def slabs (i : Axis) (s₁ c : ZMod l.val) (m : ℕ) : Site l × Axis → ℤ :=
  ∑ j ∈ Finset.range m, slab i s₁ (c + ((j + 1 : ℕ) : ZMod l.val))

/-- **Moving the sheet `m` steps in time** adds the coboundary of the slabs it crosses. -/
lemma sheet_move {i : Axis} (hi : i ≠ timeAxis) (s₁ c : ZMod l.val) (m : ℕ) :
    sheet (l := l) i s₁ (c + m) = sheet i s₁ c + plaqCoboundary (slabs i s₁ c m) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, add_zero, slabs, Finset.range_zero, Finset.sum_empty, plaqCoboundary_zero]
  | succ m ih =>
    have hc : c + ((m + 1 : ℕ) : ZMod l.val) = (c + m) + 1 := by push_cast; ring
    have hs : slabs i s₁ c (m + 1) = slabs i s₁ c m + slab i s₁ (c + m + 1) := by
      rw [slabs, Finset.sum_range_succ, hc]
      rfl
    rw [hc, sheet_succ hi, ih, hs, plaqCoboundary_add, add_assoc]

lemma slabs_eq_zero {i : Axis} {s₁ c : ZMod l.val} {m : ℕ} {e : Site l × Axis}
    (h : e.2 ≠ i ∨ ∀ j < m, e.1 timeAxis ≠ c + ((j + 1 : ℕ) : ZMod l.val)) : slabs i s₁ c m e = 0 := by
  unfold slabs
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  unfold slab
  rw [if_neg]
  rintro ⟨h1, -, h3⟩
  rcases h with h | h
  · exact h h1
  · exact h j (Finset.mem_range.mp hj) h3

/-- Two sheets at different times have no plaquette in common. -/
lemma sheet_disjoint {i : Axis} {s₁ c c' : ZMod l.val} (h : c ≠ c') (p : Site l × Directions) :
    sheet i s₁ c p = 0 ∨ sheet i s₁ c' p = 0 := by
  unfold sheet
  by_cases hp : p.1 timeAxis = c
  · right
    rw [if_neg]
    rintro ⟨-, -, h'⟩
    exact h (hp.symm.trans h')
  · left
    rw [if_neg]
    rintro ⟨-, -, h'⟩
    exact hp h'

/-! ## The reflection of a vortex -/

lemma wilsonLoop_square_reflect_time (U : Configuration g l) (x : Site l) {i : Axis} (hi : i ≠ timeAxis) :
    wilsonLoop (reflectConfig U) (square x i timeAxis)
      = conj (wilsonLoop U (square (reflectSite x - timeStep l) i timeAxis)) := by
  rw [wilsonLoop_square, wilsonLoop_square, plaquette_reflect_time U x hi]
  have h : (U (reflectSite x - timeStep l, timeAxis))⁻¹ * (plaquette U (reflectSite x - timeStep l) i timeAxis)⁻¹
        * U (reflectSite x - timeStep l, timeAxis)
      = (U (reflectSite x - timeStep l, timeAxis))⁻¹ * (plaquette U (reflectSite x - timeStep l) i timeAxis)⁻¹
        * ((U (reflectSite x - timeStep l, timeAxis))⁻¹)⁻¹ := by rw [inv_inv]
  rw [h, trace_conj, trace_inv, map_div₀, Complex.conj_natCast]

lemma wilsonLoop_square_reflect_spatial (U : Configuration g l) (x : Site l) {i j : Axis}
    (hi : i ≠ timeAxis) (hj : j ≠ timeAxis) :
    wilsonLoop (reflectConfig U) (square x i j) = wilsonLoop U (square (reflectSite x) i j) := by
  rw [wilsonLoop_square, wilsonLoop_square, plaquette_reflect_spatial U x hi hj]

lemma re_zpow_mul_conj {ω : ℂ} (hω : ‖ω‖ = 1) (k : ℤ) (w : ℂ) :
    (ω ^ k * conj w).re = (ω ^ (-k) * w).re := by
  rw [← Complex.conj_re, map_mul, Complex.conj_conj, map_zpow₀, ← Complex.inv_eq_conj hω, inv_zpow']

/-- The twist seen by the reflected configuration: the reflected plaquettes, with the sign of the plaquettes in a
time direction reversed (the reflection reverses their orientation). -/
def reflectTwist (n : Site l × Directions → ℤ) (p : Site l × Directions) : ℤ :=
  if p.2.val.2 = timeAxis then -n (reflectPlaquette p) else n (reflectPlaquette p)

/-- **The twisted energy of the reflected configuration.** -/
theorem twistedEnergy_reflectConfig {ω : ℂ} (hω : ‖ω‖ = 1) (n : Site l × Directions → ℤ)
    (U : Configuration g l) :
    twistedEnergy ω n (reflectConfig U) = twistedEnergy ω (reflectTwist n) U := by
  unfold twistedEnergy
  rw [← Equiv.sum_comp (Function.Involutive.toPerm _ reflectPlaquette_involutive)]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Function.Involutive.coe_toPerm]
  obtain ⟨y, d⟩ := p
  have hd1 := Directions.fst_ne_time d
  by_cases h : d.val.2 = timeAxis
  · have hp : reflectPlaquette (y, d) = (reflectSite y - timeStep l, d) := by simp [reflectPlaquette, h]
    have ht : reflectTwist n (y, d) = -n (reflectSite y - timeStep l, d) := by
      simp [reflectTwist, h, hp]
    rw [hp, ht]
    show 1 - (ω ^ n (reflectSite y - timeStep l, d)
        * wilsonLoop (reflectConfig U) (square (reflectSite y - timeStep l) d.val.1 d.val.2)).re
      = 1 - (ω ^ (-n (reflectSite y - timeStep l, d)) * wilsonLoop U (square y d.val.1 d.val.2)).re
    rw [h, wilsonLoop_square_reflect_time U _ hd1, reflectSite_sub_timeStep, reflectSite_involutive,
      add_sub_cancel_right, re_zpow_mul_conj hω]
  · have hp : reflectPlaquette (y, d) = (reflectSite y, d) := by simp [reflectPlaquette, h]
    have ht : reflectTwist n (y, d) = n (reflectSite y, d) := by simp [reflectTwist, h, hp]
    rw [hp, ht]
    show 1 - (ω ^ n (reflectSite y, d) * wilsonLoop (reflectConfig U) (square (reflectSite y) d.val.1 d.val.2)).re
      = 1 - (ω ^ n (reflectSite y, d) * wilsonLoop U (square y d.val.1 d.val.2)).re
    rw [wilsonLoop_square_reflect_spatial U _ hd1 h, reflectSite_involutive]

lemma vortexObs_reflectConfig {ω : ℂ} (hω : ‖ω‖ = 1) (β : ℝ) (n : Site l × Directions → ℤ)
    (U : Configuration g l) :
    vortexObs β ω n (reflectConfig U) = vortexObs β ω (reflectTwist n) U := by
  unfold vortexObs twistCost
  rw [twistedEnergy_reflectConfig hω, wilsonEnergy_reflectConfig]

/-- **The reflection of the sheet at time `c`** is the sheet at time `−c − 1`, with the opposite sign. -/
lemma reflectTwist_sheet {i : Axis} (hi : i ≠ timeAxis) (s₁ c : ZMod l.val) (k : ℤ) :
    reflectTwist (k • sheet (l := l) i s₁ c) = (-k) • sheet i s₁ (-c - 1) := by
  funext ⟨y, d⟩
  by_cases h : d.val.2 = timeAxis
  · have hp : reflectPlaquette (y, d) = (reflectSite y - timeStep l, d) := by simp [reflectPlaquette, h]
    simp only [reflectTwist, h, if_true, hp, Pi.smul_apply, smul_eq_mul, sheet]
    have e1 : (reflectSite y - timeStep l) i = y i := by
      simp [reflectSite_of_ne y hi, timeStep, hi]
    have e2 : (reflectSite y - timeStep l) timeAxis = -y timeAxis - 1 := by
      simp [reflectSite_time, timeStep]
    have e3 : (-y timeAxis - 1 = c) ↔ (y timeAxis = -c - 1) := by
      constructor
      · intro h'; rw [← h']; ring
      · intro h'; rw [h']; ring
    simp only [e1, e2, e3]
    ring
  · have hp : reflectPlaquette (y, d) = (reflectSite y, d) := by simp [reflectPlaquette, h]
    have hd : d.val ≠ (i, timeAxis) := fun h' => h (by rw [h'])
    simp [reflectTwist, h, hp, sheet, hd]

/-- `−(−k).val ≡ k.val` modulo `q`. -/
lemma dvd_neg_val {q : ℕ} [NeZero q] (k : ZMod q) : (q : ℤ) ∣ (-((-k).val : ℤ)) - (k.val : ℤ) := by
  have h : ((-k).val + k.val) % q = 0 := by
    rw [← ZMod.val_add, neg_add_cancel, ZMod.val_zero]
  have h' : (q : ℤ) ∣ (((-k).val + k.val : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h)
  push_cast at h'
  have := h'.neg_right
  rwa [neg_add] at this

lemma conj_vortexObs (β : ℝ) (ω : ℂ) (n : Site l × Directions → ℤ) (U : Configuration g l) :
    conj (vortexObs β ω n U) = vortexObs β ω n U := by
  unfold vortexObs
  exact Complex.conj_ofReal _

/-- **The reflected electric projection**: `conj (F^{[m]}[sheet c] ∘ θ) = F^{[m]}[sheet (−c − 1)]`. -/
lemma conj_electricObs_reflect {ω : ℂ} (hω : ‖ω‖ = 1) (hω0 : ω ≠ 0) {q : ℕ} [NeZero q] (hωq : ω ^ q = 1)
    (β : ℝ) {i : Axis} (hi : i ≠ timeAxis) (s₁ c : ZMod l.val) (m : ZMod q) (U : Configuration g l) :
    conj (electricObs β ω q (sheet i s₁ c) m (reflectConfig U)) = electricObs β ω q (sheet i s₁ (-c - 1)) m U := by
  unfold electricObs
  simp_rw [vortexObs_reflectConfig hω, reflectTwist_sheet hi]
  rw [map_mul, map_inv₀, Complex.conj_natCast, map_sum]
  congr 1
  rw [← Equiv.sum_comp (Equiv.neg (ZMod q))]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Equiv.neg_apply]
  rw [map_mul, conj_vortexObs, show (starRingEnd ℂ) (chi q (m * -k)) = chi q (-(m * -k)) from chi_star _]
  congr 1
  · congr 1; ring
  · exact congrFun (vortexObs_smul_congr (g := g) hω0 hωq β (sheet (l := l) i s₁ (-c - 1)) (dvd_neg_val k)) U

/-! ## Locality of a vortex -/

/-- A vortex on plaquettes that sit in the positive half reads only the shared and positive links. -/
lemma halfLocal_vortexObs (hL : l.val = 2 * L) (β : ℝ) (ω : ℂ) (n : Site l × Directions → ℤ)
    (hn : ∀ p, n p ≠ 0 → IsPosLink L (plaqLink p) ∨ IsFixedLink L (plaqLink p)) :
    HalfLocal L (vortexObs (g := g) β ω n) := by
  intro U V h
  have hc : twistCost ω n U = twistCost ω n V := by
    rw [twistCost_eq, twistCost_eq]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : n p = 0
    · simp [hp]
    · obtain ⟨h1, h2, h3, h4⟩ := links_of_pos_or_fixed hL p (hn p hp)
      have hW : wilsonLoop U (square p.1 p.2.val.1 p.2.val.2) = wilsonLoop V (square p.1 p.2.val.1 p.2.val.2) := by
        rw [wilsonLoop_square, wilsonLoop_square]
        unfold plaquette
        rw [h _ h1, h _ h2, h _ h3, h _ h4]
      rw [hW]
  unfold vortexObs
  rw [hc]

lemma halfLocal_electricObs (hL : l.val = 2 * L) (β : ℝ) (ω : ℂ) (q : ℕ) [NeZero q]
    (n : Site l × Directions → ℤ)
    (hn : ∀ p, n p ≠ 0 → IsPosLink L (plaqLink p) ∨ IsFixedLink L (plaqLink p)) (m : ZMod q) :
    HalfLocal L (electricObs (g := g) β ω q n m) := by
  intro U V h
  have hk : ∀ k : ZMod q, vortexObs β ω ((k.val : ℤ) • n) U = vortexObs β ω ((k.val : ℤ) • n) V := fun k =>
    halfLocal_vortexObs hL β ω ((k.val : ℤ) • n) (fun p hp => hn p fun h0 => hp (by simp [h0])) U V h
  unfold electricObs
  simp_rw [hk]

/-- The sheet at time `a < L` sits in the positive half. -/
lemma sheet_half (hL : l.val = 2 * L) (i : Axis) (s₁ : ZMod l.val) {a : ℕ} (ha : a < L)
    (p : Site l × Directions) (hp : sheet i s₁ (a : ZMod l.val) p ≠ 0) :
    IsPosLink L (plaqLink p) ∨ IsFixedLink L (plaqLink p) := by
  left
  unfold sheet at hp
  split_ifs at hp with h
  · obtain ⟨hd, -, ht⟩ := h
    have hl : a < l.val := by omega
    have hpl : plaqLink p = (p.1, timeAxis) := by
      unfold plaqLink
      rw [hd]
    rw [hpl, isPosLink_time, YangMills.WilsonDoubling.timeVal_of_coord _ a hl ht]
    exact ha
  · exact absurd rfl hp

/-! ## The doubling with the vortex merged -/

open YangMills.WilsonDoubling

/-- A Wilson rectangle that reads no link where `k` is nonzero is left alone by the twist of the links by `z^k`. -/
lemma rect_linkTwist (z : g.image) (k : Site l × Axis → ℤ) (U : Configuration g l) (x : Site l) (μ ν : Axis)
    (R T : ℕ) (h : ∀ e ∈ usedLinks x (YangMills.TomboulisYaffe.rectWalk μ ν R T), k e = 0) :
    rect (linkTwist z k U) x μ ν R T = rect U x μ ν R T := by
  unfold rect YangMills.TomboulisYaffe.wilsonRect
  rw [travel_congr (K := g.core.El) (U := linkTwist z k U) (V := U) x _ fun e he => by
    show z ^ (k e) * U e = U e
    rw [h e he, zpow_zero, one_mul]]

lemma zmod_ne_zero_of_lt {u : ℤ} (h0 : 0 < u) (hl : u < (l.val : ℤ)) : ((u : ℤ) : ZMod l.val) ≠ 0 := by
  intro h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  have := Int.le_of_dvd h0 h
  omega

/-- **The doubled rectangle crosses none of the slabs** between the vortex at time `a` and its reflection at time
`−a − 1`: those slabs are at the times `−a, …, a`, and the doubled rectangle's legs in the direction `i` are at the
times `±T`, with `a < T ≤ L`. -/
lemma doubled_avoids_slabs {L : ℕ} (hL : l.val = 2 * L) {i : Axis} (hi : i ≠ timeAxis) {x : Site l}
    (hx : x timeAxis = 0) (R T a : ℕ) (haT : a < T) (hT : T ≤ L) (s₁ : ZMod l.val) :
    ∀ e ∈ usedLinks (x - T • YM.Lattice.step timeAxis)
        (YangMills.TomboulisYaffe.rectWalk i timeAxis R (2 * T)),
      slabs i s₁ (-(a : ZMod l.val) - 1) (2 * a + 1) e = 0 := by
  intro e he
  simp only [YangMills.TomboulisYaffe.rectWalk, usedLinks_append, List.mem_append, YM.Lattice.stop_append,
    stop_replicate] at he
  apply slabs_eq_zero
  rcases he with ((he | he) | he) | he
  · -- forward `R` at time `−T`
    obtain ⟨k, -, rfl⟩ := mem_usedLinks_replicate he
    right
    intro j hj heq
    rw [used_pos] at heq
    dsimp only at heq
    have ht : (x - T • YM.Lattice.step timeAxis + k • (YM.Lattice.posDir i).vec : Site l) timeAxis
        = -(T : ZMod l.val) := by
      simp [hx, Ne.symm hi]
    rw [ht] at heq
    apply zmod_ne_zero_of_lt (l := l) (u := (j : ℤ) + T - a) (by omega) (by omega)
    push_cast at heq ⊢
    linear_combination -heq
  · -- up `2T`: time links
    obtain ⟨k, -, rfl⟩ := mem_usedLinks_replicate he
    left
    rw [used_pos]
    exact fun h => hi h.symm
  · -- back `R` at time `T`
    obtain ⟨k, -, rfl⟩ := mem_usedLinks_replicate he
    right
    intro j hj heq
    rw [used_neg] at heq
    dsimp only at heq
    have ht : (x - T • YM.Lattice.step timeAxis + R • (YM.Lattice.posDir i).vec + (2 * T) • (YM.Lattice.posDir timeAxis).vec
        + k • (YM.Lattice.negDir i).vec - YM.Lattice.step i : Site l) timeAxis = (T : ZMod l.val) := by
      simp [hx, Ne.symm hi]
      ring
    rw [ht] at heq
    apply zmod_ne_zero_of_lt (l := l) (u := (T : ℤ) + a - j) (by omega) (by omega)
    push_cast at heq ⊢
    linear_combination heq
  · -- down `2T`: time links
    obtain ⟨k, -, rfl⟩ := mem_usedLinks_replicate he
    left
    rw [used_neg]
    exact fun h => hi h.symm

/-- **The Tomboulis–Yaffe doubling step with the vortex carried through.** On the public lattice of side `2 L`, for a
rectangle `R × T` in the plane (`i`, time) with its corner `x` at time `0`, `T ≤ L`, and the vortex `V` of the plane
(`i`, time) at the time `a < T` (any `xᵢ = s₁`):
`|E[F^{[m]}[V] · W(R × T)]|² ≤ Re E[F^{[m]}[V] · W(R × 2T)]`, the doubled rectangle running from time `−T` to `T`.
Reflection positivity gives `F^{[m]}[V] · F^{[m]}[θV]` (`doubling_step`, `conj_electricObs_reflect`), and the merge
(`integral_electric_mul_electric`) joins the two vortices back into one, since the doubled rectangle crosses none of
the links between them (`doubled_avoids_slabs`). -/
theorem vortex_doubling_step {L : ℕ} (hL : l.val = 2 * L) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsInvInvariant] [haar.IsMulLeftInvariant] (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω)
    {q : ℕ} [NeZero q] (hωq : ω ^ q = 1) {i : Axis} (hi : i ≠ timeAxis) {x : Site l} (hx : x timeAxis = 0)
    (R T a : ℕ) (haT : a < T) (hT : T ≤ L) (s₁ : ZMod l.val) (m : ZMod q) :
    ‖∫ U, electricObs β ω q (sheet i s₁ (a : ZMod l.val)) m U * rect U x i timeAxis R T
        ∂wilsonLaw g l β haar‖ ^ 2
      ≤ (∫ U, electricObs β ω q (sheet i s₁ (a : ZMod l.val)) m U
          * rect U (x - T • YM.Lattice.step timeAxis) i timeAxis R (2 * T) ∂wilsonLaw g l β haar).re := by
  have hω := hz.norm_eq_one
  have hω0 := hz.ne_zero
  have haL : a < L := lt_of_lt_of_le haT hT
  set V := sheet (l := l) i s₁ (a : ZMod l.val) with hV
  set V' := sheet (l := l) i s₁ (-(a : ZMod l.val) - 1) with hV'
  set μ := slabs (l := l) i s₁ (-(a : ZMod l.val) - 1) (2 * a + 1) with hμ
  have hmove : V = V' + plaqCoboundary μ := by
    rw [hV, hV', hμ, ← sheet_move hi]
    congr 1
    push_cast
    ring
  have hS := doubling_step hL haar β hi hx R T hT (electricObs β ω q V m)
    (halfLocal_electricObs hL β ω q V (sheet_half hL i s₁ haL) m) (continuous_electricObs β ω q V m).measurable
    (vortexBound l β) (norm_electricObs_le hω β q V m)
  have hconj : ∀ U : Configuration g l,
      conj (electricObs β ω q V m (reflectConfig U)) = electricObs β ω q V' m U := fun U =>
    conj_electricObs_reflect hω hω0 hωq β hi s₁ (a : ZMod l.val) m U
  simp_rw [hconj] at hS
  have hXm : Measurable fun U : Configuration g l =>
      rect U (x - T • YM.Lattice.step timeAxis) i timeAxis R (2 * T) := (continuous_rect _ _ _ _ _).measurable
  have hinv : ∀ (j : ℤ) (U : Configuration g l),
      rect (linkTwist z (j • μ) U) (x - T • YM.Lattice.step timeAxis) i timeAxis R (2 * T)
        = rect U (x - T • YM.Lattice.step timeAxis) i timeAxis R (2 * T) := fun j U =>
    rect_linkTwist z (j • μ) U _ _ _ _ _ fun e he => by
      rw [Pi.smul_apply, hμ, doubled_avoids_slabs hL hi hx R T a haT hT s₁ e he, smul_zero]
  have hdisj : ∀ p, V' p = 0 ∨ (V' + plaqCoboundary μ) p = 0 := by
    rw [← hmove]
    intro p
    refine sheet_disjoint ?_ p
    intro h
    apply zmod_ne_zero_of_lt (l := l) (u := 2 * (a : ℤ) + 1) (by omega) (by omega)
    push_cast
    linear_combination -h
  have hmerge := integral_electric_mul_electric β haar hz hωq V' μ hdisj
    (fun U => rect U (x - T • YM.Lattice.step timeAxis) i timeAxis R (2 * T)) hXm
    (fun U => norm_rect_le_one U _ _ _ _ _) hinv m m
  rw [if_pos rfl, ← hmove] at hmerge
  have hback := integral_electric_coboundary β haar hz q V' μ
    (fun U => rect U (x - T • YM.Lattice.step timeAxis) i timeAxis R (2 * T)) hXm
    (fun U => norm_rect_le_one U _ _ _ _ _) hinv m
  rw [← hmove] at hback
  have hcomm : ∫ U, electricObs β ω q V m U * electricObs β ω q V' m U
        * rect U (x - T • YM.Lattice.step timeAxis) i timeAxis R (2 * T) ∂wilsonLaw g l β haar
      = ∫ U, electricObs β ω q V' m U * electricObs β ω q V m U
        * rect U (x - T • YM.Lattice.step timeAxis) i timeAxis R (2 * T) ∂wilsonLaw g l β haar := by
    congr 1
    funext U
    ring
  calc _ ≤ _ := hS
    _ = _ := by rw [hcomm, hmerge, ← hback]

end YangMills.VortexMerge
