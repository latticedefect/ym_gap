import YMGap.PlaquetteTree
import YMGap.KreinPencil

/-!
# The transfer step as a Hecke step (2026-11-15)

The thesis (Ch9 §9.1) identifies the gauge theory with the Hecke operator `T_q` on the Brandt module, one prime per
force: `q = 2` (electromagnetism), `q = 3` (Yang–Mills), `q = 5` (weak), `q = 7` (gravity). `T_q` has the photon
eigenvalue `q + 1` and, off the photon, norm at most `2√q` (Deligne). So one step of `T_q`, normalised to fix the
photon, contracts everything else by

  `heckeFactor q = 2√q/(q + 1)`,   `0.943, 0.866, 0.745, 0.661` at `q = 2, 3, 5, 7`,

and the gap floor is `(q + 1)(1 − heckeFactor q) = (√q − 1)²`. None of these is zero: the thesis has no
weak-coupling limit, it has four fixed operators.

This file states that identification for the transfer step of the submission's theory, proves what follows from it,
and proves it where it can be proved today.

## What is here

* `heckeFactor`, `heckeFactor_lt_one`, `gap_floor`: the numbers above.
* **`IsHeckeStep V ℓ q`**: the transfer step over the time `ℓ`, multiplied by `q + 1`, has norm at most `2√q` off
  the vacuum. With `isHeckeStep_omega` (it has the eigenvalue `q + 1` on the vacuum) this says: `(q + 1) e^{−ℓH}`
  is a Hecke operator at `q`, with the vacuum as the photon. `isHeckeStep_iff_contractsAt`: it is the one-scale
  inequality with `w = heckeFactor q`.
* `contractsAt_of_intertwiner`: a linear map `J` from the states into a space carrying an operator `T` with the
  bound `2√q` on a set `cusp`, sending the states off the vacuum into `cusp` without increasing norms, and with
  `(q + 1)‖e^{−ℓH}u‖ ≤ ‖T (J u)‖`, gives `IsHeckeStep`. This is the shape of "the Hecke step dominates the transfer
  step". **As an existence statement it has no content**: the identity map with `T = (q + 1) e^{−ℓH}` is such a
  `J` whenever the conclusion holds. Content can only come from a particular `J`, built from the lattice.
* **Strong coupling: a particular comparison exists.** `PlaquetteTree.lean` bounds the Wilson plaquette action by
  the tree kernel with weight `63 (e^{4|β|} − 1)` per step. `heckeCoupling q` is the coupling at which that weight
  is `heckeFactor q`. **`hecke_plaquette_gap`**: at or below it, the transfer operator of the infinite-volume limit
  of the plaquette action has norm at most `heckeFactor q` in every channel. For `q = 3` that is `|β| ≤ 0.0034`.
  So the submission's lattice measure is dominated by the Hecke step at `q = 3` there. That is strong coupling.
* **Putting the prime in.** `exists_isHeckeStep_of_contractsAt`, `isHeckeStep_change`,
  **`exists_isHeckeStep_iff`**: a transfer step with any gap is a Hecke step at every `q`, at the time
  `ℓ_q = log((q + 1)/(2√q))/Δ`; a Hecke step at one prime gives the others at rescaled times. So "the transfer step
  is a Hecke step at `q`, at some time" is exactly "there is a gap", for every `q`. The prime fixes the unit of
  time and nothing else; the identification with `T_q` says more than a gap only through the rest of the spectrum
  of `T_q`, which this file does not use.
* **`ConstructedHeckeStep q`** (the thesis's identification for the continuum family; open),
  **`jointExistenceWithGap_of_heckeStep`**: the terminal from it, and `hasMassGap_of_heckeStep`: the gap is
  `log((q + 1)/(2√q))/ℓ`, which at `q = 3` is `log(2/√3)/ℓ ≈ 0.144/ℓ`.

## What is not here

`ConstructedHeckeStep 3` is not proved. It is the one-scale inequality with a particular number, so it is at least
as strong as the open statement of `Challenge.lean`. The comparison that works at strong coupling is the cluster
expansion; along the continuum family the coupling tends to infinity and that comparison gives nothing. No map from
the states of the Wilson theory to the Brandt module is constructed here or in the thesis.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary
open Function Set MeasureTheory Filter
open scoped Topology NNReal InnerProductSpace Matrix.Norms.Frobenius ComplexConjugate

/-! ### The Hecke factor -/

/-- The contraction of one Hecke step at `q` off the photon, normalised to fix the photon: `2√q/(q + 1)`. -/
def heckeFactor (q : ℝ) : ℝ := 2 * Real.sqrt q / (q + 1)

lemma heckeFactor_pos {q : ℝ} (hq : 0 < q) : 0 < heckeFactor q := by
  unfold heckeFactor
  have := Real.sqrt_pos.mpr hq
  positivity

/-- `2√q < q + 1` for `q ≠ 1`: the Hecke step contracts strictly off the photon. -/
lemma heckeFactor_lt_one {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) : heckeFactor q < 1 := by
  unfold heckeFactor
  have hs : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
  have hne : Real.sqrt q - 1 ≠ 0 := by
    intro h
    apply hq1
    have h1 : Real.sqrt q = 1 := by linarith
    rw [← hs, h1]
    norm_num
  have hpos : 0 < (Real.sqrt q - 1) ^ 2 := by positivity
  rw [div_lt_one (by linarith)]
  nlinarith

/-- **The gap floor.** `(q + 1)(1 − 2√q/(q + 1)) = (√q − 1)²`, the thesis's `Δ(q)`. -/
lemma gap_floor {q : ℝ} (hq : 0 < q) : (q + 1) * (1 - heckeFactor q) = (Real.sqrt q - 1) ^ 2 := by
  unfold heckeFactor
  have hs : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
  have hq1 : q + 1 ≠ 0 := by linarith
  field_simp
  nlinarith

/-! ### The transfer step as a Hecke step -/

section chamber

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book} {V : YM.OS.Chamber S YM.timeAxis}

/-- **The transfer step is a Hecke step at `q`.** Multiplied by `q + 1`, the transfer step over the time `ℓ` has
norm at most `2√q` on the vectors orthogonal to the vacuum: Ramanujan at `q`, with the vacuum as the photon. -/
def IsHeckeStep (V : YM.OS.Chamber S YM.timeAxis) (ℓ : ℝ≥0) (q : ℝ) : Prop :=
  ∀ u : V.H, inner ℂ V.omega u = 0 → (q + 1) * ‖V.flow.E ℓ u‖ ≤ 2 * Real.sqrt q * ‖u‖

/-- The photon law: the rescaled transfer step has the eigenvalue `q + 1` on the vacuum. -/
lemma isHeckeStep_omega (ℓ : ℝ≥0) (q : ℝ) :
    ((q + 1 : ℝ) : ℂ) • V.flow.E ℓ V.omega = ((q + 1 : ℝ) : ℂ) • V.omega := by
  rw [E_omega]

/-- **The Hecke step at `q` is the one-scale inequality with `w = 2√q/(q + 1)`.** -/
theorem isHeckeStep_iff_contractsAt {ℓ : ℝ≥0} {q : ℝ} (hq : 0 < q) :
    IsHeckeStep V ℓ q ↔ ContractsAt V ℓ (heckeFactor q) := by
  have hq1 : 0 < q + 1 := by linarith
  constructor
  · intro h u hu
    have h1 := h u hu
    unfold heckeFactor
    rw [div_mul_eq_mul_div, le_div_iff₀ hq1]
    linarith
  · intro h u hu
    have h1 := h u hu
    unfold heckeFactor at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hq1] at h1
    linarith

/-- **Domination by a Hecke step gives the Hecke step.** A linear map `J` into a space with an operator `T` bounded
by `2√q` on a set `cusp`, taking the states off the vacuum into `cusp` without increasing norms, under which
`T ∘ J` dominates `q + 1` times the transfer step. As a statement that some `J` exists this is equivalent to its
conclusion (take the identity and `T = (q + 1) e^{−ℓH}`); it is for a particular `J`. -/
theorem isHeckeStep_of_intertwiner {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {ℓ : ℝ≥0} {q : ℝ}
    (T : K →L[ℂ] K) (J : V.H →ₗ[ℂ] K) (cusp : Set K)
    (hT : ∀ x ∈ cusp, ‖T x‖ ≤ 2 * Real.sqrt q * ‖x‖)
    (hJ : ∀ u : V.H, inner ℂ V.omega u = 0 → J u ∈ cusp ∧ ‖J u‖ ≤ ‖u‖)
    (hdom : ∀ u : V.H, inner ℂ V.omega u = 0 → (q + 1) * ‖V.flow.E ℓ u‖ ≤ ‖T (J u)‖) :
    IsHeckeStep V ℓ q := by
  intro u hu
  obtain ⟨hc, hn⟩ := hJ u hu
  calc (q + 1) * ‖V.flow.E ℓ u‖ ≤ ‖T (J u)‖ := hdom u hu
    _ ≤ 2 * Real.sqrt q * ‖J u‖ := hT _ hc
    _ ≤ 2 * Real.sqrt q * ‖u‖ := mul_le_mul_of_nonneg_left hn (by positivity)

theorem contractsAt_of_intertwiner {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {ℓ : ℝ≥0} {q : ℝ}
    (hq : 0 < q) (T : K →L[ℂ] K) (J : V.H →ₗ[ℂ] K) (cusp : Set K)
    (hT : ∀ x ∈ cusp, ‖T x‖ ≤ 2 * Real.sqrt q * ‖x‖)
    (hJ : ∀ u : V.H, inner ℂ V.omega u = 0 → J u ∈ cusp ∧ ‖J u‖ ≤ ‖u‖)
    (hdom : ∀ u : V.H, inner ℂ V.omega u = 0 → (q + 1) * ‖V.flow.E ℓ u‖ ≤ ‖T (J u)‖) :
    ContractsAt V ℓ (heckeFactor q) :=
  (isHeckeStep_iff_contractsAt hq).1 (isHeckeStep_of_intertwiner T J cusp hT hJ hdom)

/-! ### Putting the prime in: what the number `q` fixes -/

/-- **A gap gives the Hecke step at every `q`, at its own time.** If the transfer step over the time `ℓ` contracts by
`w < 1` off the vacuum, then over the time `ℓ' = ℓ · log(2√q/(q+1))/log w` it is a Hecke step at `q`. -/
theorem exists_isHeckeStep_of_contractsAt {ℓ : ℝ≥0} {w q : ℝ} (hc : ContractsAt V ℓ w) (hℓ : 0 < ℓ)
    (hw0 : 0 < w) (hw1 : w < 1) (hq : 0 < q) (hq1 : q ≠ 1) :
    ∃ ℓ' : ℝ≥0, 0 < ℓ' ∧ (ℓ' : ℝ) = ℓ * (Real.log (heckeFactor q) / Real.log w) ∧ IsHeckeStep V ℓ' q := by
  have hf0 := heckeFactor_pos hq
  have hf1 := heckeFactor_lt_one hq hq1
  have hl : Real.log w < 0 := Real.log_neg hw0 hw1
  have hl' : Real.log (heckeFactor q) < 0 := Real.log_neg hf0 hf1
  have hℓr : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hx : 0 < (ℓ : ℝ) * (Real.log (heckeFactor q) / Real.log w) := mul_pos hℓr (div_pos_of_neg_of_neg hl' hl)
  obtain ⟨ℓ', hℓ'⟩ : ∃ ℓ' : ℝ≥0, (ℓ' : ℝ) = ℓ * (Real.log (heckeFactor q) / Real.log w) := ⟨⟨_, hx.le⟩, rfl⟩
  refine ⟨ℓ', NNReal.coe_pos.mp (by rw [hℓ']; exact hx), hℓ', ?_⟩
  have h := contractsAt_level hc hℓ hw0 hw1 ℓ'
  have e : -(-Real.log w / ℓ) * (ℓ' : ℝ) = Real.log (heckeFactor q) := by
    rw [hℓ']
    have h1 : Real.log w ≠ 0 := hl.ne
    have h2 : (ℓ : ℝ) ≠ 0 := hℓr.ne'
    field_simp
  rw [e, Real.exp_log hf0] at h
  exact (isHeckeStep_iff_contractsAt hq).2 h

/-- **The Hecke step at one prime gives it at every other, at a rescaled time.** The time scales as
`log(2√q/(q+1))`: the four primes of the thesis are four step lengths of one semigroup. -/
theorem isHeckeStep_change {ℓ : ℝ≥0} {q q' : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (hq' : 0 < q') (hq1' : q' ≠ 1)
    (hℓ : 0 < ℓ) (h : IsHeckeStep V ℓ q) :
    ∃ ℓ' : ℝ≥0, 0 < ℓ' ∧ (ℓ' : ℝ) = ℓ * (Real.log (heckeFactor q') / Real.log (heckeFactor q)) ∧
      IsHeckeStep V ℓ' q' :=
  exists_isHeckeStep_of_contractsAt ((isHeckeStep_iff_contractsAt hq).1 h) hℓ (heckeFactor_pos hq)
    (heckeFactor_lt_one hq hq1) hq' hq1'

/-- **Being a Hecke step at `q`, at some time, is having a gap.** The prime does not select a theory; it selects
the unit of time. -/
theorem exists_isHeckeStep_iff {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) :
    (∃ ℓ : ℝ≥0, 0 < ℓ ∧ IsHeckeStep V ℓ q) ↔
      ∃ (ℓ : ℝ≥0) (w : ℝ), 0 < ℓ ∧ 0 < w ∧ w < 1 ∧ ContractsAt V ℓ w := by
  constructor
  · rintro ⟨ℓ, hℓ, h⟩
    exact ⟨ℓ, heckeFactor q, hℓ, heckeFactor_pos hq, heckeFactor_lt_one hq hq1,
      (isHeckeStep_iff_contractsAt hq).1 h⟩
  · rintro ⟨ℓ, w, hℓ, hw0, hw1, hc⟩
    obtain ⟨ℓ', hℓ', -, h⟩ := exists_isHeckeStep_of_contractsAt hc hℓ hw0 hw1 hq hq1
    exact ⟨ℓ', hℓ', h⟩

end chamber

/-! ### Strong coupling: the plaquette action is dominated by the Hecke step -/

/-- The coupling at which the plaquette weight per step is the Hecke factor at `q`:
`63 (e^{4β} − 1) = 2√q/(q + 1)`. -/
def heckeCoupling (q : ℝ) : ℝ := Real.log (1 + heckeFactor q / 63) / 4

lemma heckeCoupling_pos {q : ℝ} (hq : 0 < q) : 0 < heckeCoupling q := by
  have h : 0 < heckeFactor q / 63 := div_pos (heckeFactor_pos hq) (by norm_num)
  unfold heckeCoupling
  exact div_pos (Real.log_pos (by linarith)) (by norm_num)

lemma plaquetteWeight_heckeCoupling {q : ℝ} (hq : 0 < q) :
    plaquetteWeight (heckeCoupling q) = heckeFactor q := by
  have h : 0 < 1 + heckeFactor q / 63 := by
    have := heckeFactor_pos hq
    positivity
  rw [plaquetteWeight, abs_of_pos (heckeCoupling_pos hq), heckeCoupling,
    mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0), Real.exp_log h]
  ring

lemma plaquetteWeight_le_hecke {q β : ℝ} (hq : 0 < q) (hβ : |β| ≤ heckeCoupling q) :
    plaquetteWeight β ≤ heckeFactor q := by
  rw [← plaquetteWeight_heckeCoupling hq]
  exact plaquetteWeight_mono (by rwa [abs_of_pos (heckeCoupling_pos hq)])

/-- **At or below the Hecke coupling the transfer operator of the infinite-volume limit of the plaquette action
has norm at most the Hecke factor at `q`**, in the channel of every bounded observable of a box. The comparison is
the tree recursion of the cluster expansion (`time_clustering_tree`). -/
theorem hecke_plaquette_gap {g : GaugeGroup} (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsInvInvariant] {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) {β : ℝ} (hβ : |β| ≤ heckeCoupling q) (R₀ : ℕ)
    (a : (BoxLink R₀ → g.image) → ℂ) (ha : Measurable a) (c : ℝ) (hc : ∀ V, ‖a V‖ ≤ c) :
    ∃ (cor : ℕ → ℂ) (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (v : H) (T : H →L[ℝ] H),
      (∀ t, Tendsto (fun k : ℕ => timeCorrelator β haar
          (fun U : Configuration g (evenSide k) =>
            placed (evenSide k) R₀ 0 a U - torusMean β haar R₀ a (evenSide k)) t) atTop (𝓝 (cor t))) ∧
      IsSelfAdjoint T ∧ ‖T‖ ≤ heckeFactor q ∧
      ∀ m n : ℕ, ⟪(T ^ m) v, (T ^ n) v⟫_ℝ = (cor (m + n)).re := by
  have hle : 63 * (Real.exp (4 * |β|) - 1) ≤ heckeFactor q := plaquetteWeight_le_hecke hq hβ
  have hlt : 63 * (Real.exp (4 * |β|) - 1) < 1 := lt_of_le_of_lt hle (heckeFactor_lt_one hq hq1)
  obtain ⟨cor, H, i1, i2, i3, v, T, hconv, hT, hn, -, hm⟩ := limit_channel_operator haar β hlt R₀ a ha c hc
  exact ⟨cor, H, i1, i2, i3, v, T, hconv, hT, hn.trans hle, hm⟩

/-! ### The continuum family -/

section main

variable {g : GaugeGroup} {C : Family g.core} {p : Extraction.Order} {S : Table C.book}
variable (F : Final C p S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)

/-- **The mass gap from a Hecke step at `q`**: `log((q + 1)/(2√q))/ℓ`. -/
theorem hasMassGap_of_heckeStep {order : ℕ → ℕ} (hT : (hierarchy F Q).Properties order) {ℓ : ℝ≥0} {q : ℝ}
    (hq : 0 < q) (hq1 : q ≠ 1) (hℓ : 0 < ℓ) (h : IsHeckeStep F.α.room ℓ q) :
    (hierarchy F Q).theory.HasMassGap (-Real.log (heckeFactor q) / ℓ) :=
  hasMassGap_of_contractsAt F Q hT ((isHeckeStep_iff_contractsAt hq).1 h) hℓ (heckeFactor_pos hq)
    (heckeFactor_lt_one hq hq1)

end main

/-- **The Hecke step along the continuum family (the thesis's identification; open).** The submission's existence
theorem, in the form its construction gives it, with one addition: at some physical time `ℓ > 0` the transfer step
of the mixed theory is a Hecke step at `q`. The thesis takes `q = 3` for Yang–Mills. -/
def ConstructedHeckeStep (q : ℝ) : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∃ C : Family g.core, WilsonRegularity (wilsonFamily C) ∧
    ∀ p : ℕ → ℕ, StrictMono p → ∃ r : ℕ → ℕ, StrictMono r ∧
      ∃ (o : Extraction.Order) (S : Table C.book) (F : Final C o S)
        (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin),
        (hierarchy F Q).Properties (p ∘ r) ∧ ∃ ℓ : ℝ≥0, 0 < ℓ ∧ IsHeckeStep F.α.room ℓ q

/-- The Hecke step gives the one-scale statement. -/
theorem constructedBlockContraction_of_heckeStep {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1)
    (h : ConstructedHeckeStep q) : ConstructedBlockContraction := by
  intro g hg
  obtain ⟨C, hreg, horders⟩ := h g hg
  refine ⟨C, hreg, fun p hp => ?_⟩
  obtain ⟨r, hr, o, S, F, Q, hT, ℓ, hℓ, hs⟩ := horders p hp
  exact ⟨r, hr, o, S, F, Q, hT, ℓ, heckeFactor q, hℓ, heckeFactor_lt_one hq hq1,
    (isHeckeStep_iff_contractsAt hq).1 hs⟩

/-- **The terminal from the thesis's identification.** If the transfer step of the submission's theory is a Hecke
step at some `q ≠ 1`, the theory has a mass gap. -/
theorem jointExistenceWithGap_of_heckeStep {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (h : ConstructedHeckeStep q) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_blockContraction (constructedBlockContraction_of_heckeStep hq hq1 h)

end YangMills
