import YMGap.SectorFourier
import YMGap.DoorWiring

/-!
# The own-period defect is confinement and the no-flux gap: S5 split exactly by the centre (2026-11-23)

Tom, 2026-11-23: "chase it and go to close" (the flux sector).

## Where it stood

* S5, the own-period defect vanishing (`DoorWiring.FamilyPeriodDefectConnected`), is the input both connected
  routes share. It follows from line A's start (`PeriodRateConnected.periodRateConnected_of_start`, then
  `DoorWiring.periodDefectConnected_of_periodRate`; `ProofPath.periodDefectConnected_of_path`).
* **The start is already split by the centre**, with rates. `FluxSplit` and `SplitDoor` split the doubling defect of
  the whole cube into the mean vortex deficit and a no-flux part. `VortexDecay` names the two halves (`VortexArea`,
  the Tomboulis–Yaffe criterion; `NoFluxDecay`) and wires them to the terminal (`FamilyCentreHalves`).
* **The flux is already forced down by the own-period defect**, along one sheet: `FluxCost.timeDefect_ge`,
  `log Z − log Z₀ ≤ 2 log Z(n) − log Z(n; 2n)`.
* `JointFlux` has the joint flux sectors of their kernel along three twists: nonnegative, adding up to the partition
  function (`sum_gjoint`), each squaring when the period doubles (`gjoint_mul_le`).

What was missing is the split at S5 itself, with no rate: S5, not the start, as the two halves.

## What is here

**1. The algebra of sectors** (`Sectors a b e₀`).
* Hypotheses: nonnegative sectors `a_e` at the period `n` and `b_e` at `2n`; each squares, `b_e ≤ a_e²`; the sector
  `e₀` is the largest.
* Write `A = Σ a`, `B = Σ b`, `D = 2 log A − log B`, `D₀ = 2 log a₀ − log b₀` and `Φ = 1 − a₀/A`. Then:
  * **`deficit_le`**: `Φ ≤ 1 − e^{−D}`, and **`deficit_le_defect`**: `Φ ≤ D`, from `B ≤ Σ a² ≤ a₀ A`.
  * **`defect_le`**: `D ≤ D₀ − 2 log(1 − Φ)`.
  * **`noFlux_le`**: `D₀ ≤ D − log(1 − D e^D)` when `D e^D < 1`, since the flux share at `2n` is at most `Φ e^D`.
  * `defect_nonneg`.

**2. The no-flux sector is the largest** (any `Triple` with a real nonnegative kernel).
* **`twTrace_real_nonneg`**: every twisted trace is real and nonnegative.
* So by `SectorFourier.joint_fourier`, **`joint_le_zero`**: `Z_e ≤ Z₀`, and **`joint_zero_ge`**: `Z₀ ≥ Z/q³`.

**3. On their cube slice** (`a = timeAxis`, the three spatial sheets, any central `z` of order `q`).
* `gheat_real_nonneg`; **`cube_sectors`**: the joint sectors at periods `n` and `2n` satisfy `Sectors`, with
  `D = SliceDoubling.defect`, the own-period defect of `ChessRoute.periodDefect`.
* **`jointDeficit_le_defect`**: the joint vortex deficit at the own period is at most the own-period defect.
* **`periodDeficit_le_defect`**: so is the record's vortex deficit along one sheet (`TorusTwist.gPeriodDeficit`);
  along one sheet this is `FluxCost.timeDefect_ge` again.
* **`defect_le_cube`**, **`noFlux_le_cube`**: the two bounds above on their slice.

**4. At their families** (penalty one, every order with their history, any central `z` of finite order, three
sheets).
* `FluxConfinedAt g`: the joint vortex deficit at the own period tends to zero. `NoFluxGapAt g`: so does the no-flux
  defect. Both open.
* **`periodDefectAt_iff`**: `PeriodDefectAt g ↔ FluxConfinedAt g ∧ NoFluxGapAt g`, through `D₀ ≤ 4D` for `D ≤ 1/6`
  (`noFlux_le_four`) and `D ≤ D₀ + 4Φ` for `Φ ≤ 1/2` (`defect_le_four`). It says something only for a nontrivial
  `z`: at `z = 1` the deficit is zero and the no-flux defect is the defect.
* **`periodDefectConnected_of_split`**: S5 from the two halves at one central element per group (for SU(N), the
  generator of the centre). **`fluxConfined_of_periodDefect`**, **`noFluxGap_of_periodDefect`**: S5 gives both at
  every central element.

## What it means

The own-period defect controls the flux and is controlled by it:

  `Φ ≤ D`,   `D₀ ≤ D − log(1 − D e^D)`,   `D ≤ D₀ − 2 log(1 − Φ)`.

So S5 holds exactly when two things vanish at the own period. One is the vortex deficit: confinement in the sense of
't Hooft and Tomboulis–Yaffe, the twisted partition functions in the planes of time approaching the untwisted one. The
other is the defect of the no-flux sector: the gap with the flux removed. Neither is proved here. The degenerate
centre vacua of small physical volume are the first part (`D ≥ −log p₀ = log 8` when the eight SU(2) sectors are
equal); a massless sector would be the second.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.FluxDefect

open MeasureTheory Finset

/-! ## 1. The algebra of sectors -/

section Algebra

variable {E : Type*} [Fintype E] (a b : E → ℝ) (e₀ : E)

/-- **Sectors at the periods `n` and `2n`**: nonnegative, each squaring, `e₀` the largest, positive totals and a
positive `b e₀`. -/
structure Sectors : Prop where
  a_nonneg : ∀ e, 0 ≤ a e
  b_nonneg : ∀ e, 0 ≤ b e
  sq : ∀ e, b e ≤ a e ^ 2
  top : ∀ e, a e ≤ a e₀
  posA : 0 < ∑ e, a e
  posb : 0 < b e₀

/-- The defect `2 log A − log B`. -/
def D : ℝ := 2 * Real.log (∑ e, a e) - Real.log (∑ e, b e)

/-- The defect of the sector `e₀`. -/
def D₀ : ℝ := 2 * Real.log (a e₀) - Real.log (b e₀)

/-- The share of the other sectors: the deficit. -/
def deficit : ℝ := 1 - a e₀ / ∑ e, a e

variable {a b e₀}

lemma Sectors.posB (h : Sectors a b e₀) : 0 < ∑ e, b e :=
  lt_of_lt_of_le h.posb (Finset.single_le_sum (fun e _ => h.b_nonneg e) (Finset.mem_univ e₀))

lemma Sectors.pos_a₀ (h : Sectors a b e₀) : 0 < a e₀ := by
  have hb := h.posb
  have := h.sq e₀
  by_contra hc
  have h0 : a e₀ = 0 := le_antisymm (not_lt.mp hc) (h.a_nonneg e₀)
  rw [h0] at this
  linarith

lemma Sectors.a₀_le (h : Sectors a b e₀) : a e₀ ≤ ∑ e, a e :=
  Finset.single_le_sum (fun e _ => h.a_nonneg e) (Finset.mem_univ e₀)

/-- `B ≤ Σ a² ≤ a₀ A`. -/
lemma Sectors.B_le (h : Sectors a b e₀) : ∑ e, b e ≤ a e₀ * ∑ e, a e := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => (h.sq e).trans ?_
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (h.top e) (h.a_nonneg e)

lemma Sectors.exp_neg_D (h : Sectors a b e₀) :
    Real.exp (-D a b) = (∑ e, b e) / (∑ e, a e) ^ 2 := by
  unfold D
  rw [show -(2 * Real.log (∑ e, a e) - Real.log (∑ e, b e))
      = Real.log (∑ e, b e) - 2 * Real.log (∑ e, a e) by ring, Real.exp_sub, Real.exp_log h.posB,
    show 2 * Real.log (∑ e, a e) = Real.log ((∑ e, a e) ^ 2) by rw [Real.log_pow]; push_cast; ring,
    Real.exp_log (by have := h.posA; positivity)]

/-- **The deficit is at most `1 − e^{−D}`.** -/
theorem deficit_le (h : Sectors a b e₀) : deficit a e₀ ≤ 1 - Real.exp (-D a b) := by
  rw [h.exp_neg_D]
  unfold deficit
  have hA := h.posA
  have hB := h.B_le
  have : (∑ e, b e) / (∑ e, a e) ^ 2 ≤ a e₀ / ∑ e, a e := by
    rw [div_le_div_iff₀ (by positivity) hA]
    nlinarith
  linarith

/-- **The deficit is at most the defect.** -/
theorem deficit_le_defect (h : Sectors a b e₀) : deficit a e₀ ≤ D a b := by
  have h1 := deficit_le h
  have h2 := Real.add_one_le_exp (-D a b)
  linarith

/-- **The defect is nonnegative**: `D ≥ log(A/a₀) ≥ 0`. -/
theorem defect_nonneg (h : Sectors a b e₀) : 0 ≤ D a b := by
  have h1 := deficit_le h
  have h2 : 0 ≤ deficit a e₀ := by
    unfold deficit
    rw [sub_nonneg, div_le_one h.posA]
    exact h.a₀_le
  have h3 : Real.exp (-D a b) ≤ 1 := by linarith
  have := Real.exp_le_one_iff.mp h3
  linarith

/-- **The defect is at most the no-flux defect plus the cost of the deficit**: `D ≤ D₀ − 2 log(1 − Φ)`. -/
theorem defect_le (h : Sectors a b e₀) : D a b ≤ D₀ a b e₀ - 2 * Real.log (1 - deficit a e₀) := by
  have hA := h.posA
  have ha₀ := h.pos_a₀
  have hb₀ := h.posb
  have hB := h.posB
  have e1 : 1 - deficit a e₀ = a e₀ / ∑ e, a e := by unfold deficit; ring
  rw [e1, Real.log_div ha₀.ne' hA.ne']
  unfold D D₀
  have hbB : Real.log (b e₀) ≤ Real.log (∑ e, b e) :=
    Real.log_le_log hb₀ (Finset.single_le_sum (fun e _ => h.b_nonneg e) (Finset.mem_univ e₀))
  linarith

/-- The flux share at `2n` is at most `Φ e^D`. -/
lemma Sectors.flux_share_le (h : Sectors a b e₀) :
    1 - b e₀ / ∑ e, b e ≤ deficit a e₀ * Real.exp (D a b) := by
  classical
  have hA := h.posA
  have ha₀ := h.pos_a₀
  have hB := h.posB
  have hexp : Real.exp (D a b) = (∑ e, a e) ^ 2 / ∑ e, b e := by
    have := h.exp_neg_D
    rw [Real.exp_neg] at this
    have hpos : 0 < (∑ e, b e) / (∑ e, a e) ^ 2 := by positivity
    rw [← inv_inv (Real.exp (D a b)), this, inv_div]
  -- B − b₀ = Σ_{e ≠ e₀} b ≤ Σ_{e ≠ e₀} a² ≤ a₀ (A − a₀)
  have hrest : ∑ e, b e - b e₀ ≤ a e₀ * (∑ e, a e - a e₀) := by
    have eb := Finset.sum_erase_add (s := Finset.univ) (f := fun e => b e) (Finset.mem_univ e₀)
    have ea := Finset.sum_erase_add (s := Finset.univ) (f := fun e => a e) (Finset.mem_univ e₀)
    rw [← eb, ← ea]
    simp only [add_sub_cancel_right]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => (h.sq e).trans ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (h.top e) (h.a_nonneg e)
  rw [hexp]
  unfold deficit
  have key : 1 - b e₀ / ∑ e, b e = (∑ e, b e - b e₀) / ∑ e, b e := by field_simp
  rw [key, div_le_iff₀ hB]
  have e2 : (1 - a e₀ / ∑ e, a e) * ((∑ e, a e) ^ 2 / ∑ e, b e) * ∑ e, b e
      = (∑ e, a e - a e₀) * ∑ e, a e := by field_simp
  rw [e2]
  have : a e₀ * (∑ e, a e - a e₀) ≤ (∑ e, a e - a e₀) * ∑ e, a e := by
    have hd : 0 ≤ ∑ e, a e - a e₀ := sub_nonneg.mpr h.a₀_le
    nlinarith [h.a₀_le]
  linarith

/-- **The no-flux defect is at most the defect plus the flux at `2n`**: `D₀ ≤ D − log(1 − D e^D)` when
`D e^D < 1`. -/
theorem noFlux_le (h : Sectors a b e₀) (hsmall : D a b * Real.exp (D a b) < 1) :
    D₀ a b e₀ ≤ D a b - Real.log (1 - D a b * Real.exp (D a b)) := by
  have hA := h.posA
  have ha₀ := h.pos_a₀
  have hb₀ := h.posb
  have hB := h.posB
  have hshare := h.flux_share_le
  have hΦ := deficit_le_defect h
  have hpos : 0 < 1 - D a b * Real.exp (D a b) := by linarith
  have hw : 1 - D a b * Real.exp (D a b) ≤ b e₀ / ∑ e, b e := by
    have : deficit a e₀ * Real.exp (D a b) ≤ D a b * Real.exp (D a b) :=
      mul_le_mul_of_nonneg_right hΦ (Real.exp_pos _).le
    linarith
  have hlog := Real.log_le_log hpos hw
  rw [Real.log_div hb₀.ne' hB.ne'] at hlog
  have ha : Real.log (a e₀) ≤ Real.log (∑ e, a e) := Real.log_le_log ha₀ h.a₀_le
  unfold D₀
  unfold D at hlog ⊢
  linarith

/-- `−log(1 − x) ≤ 2x` on `[0, 1/2]`. -/
lemma neg_log_one_sub_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : -Real.log (1 - x) ≤ 2 * x := by
  have hpos : 0 < 1 - x := by linarith
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hl
  have hq : (1 - x)⁻¹ - 1 ≤ 2 * x := by
    rw [inv_eq_one_div, div_sub_one hpos.ne', div_le_iff₀ hpos]
    nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 1 / 2 - x)]
  linarith

theorem deficit_nonneg (h : Sectors a b e₀) : 0 ≤ deficit a e₀ := by
  unfold deficit
  rw [sub_nonneg, div_le_one h.posA]
  exact h.a₀_le

/-- **A small defect bounds the no-flux defect linearly**: `D ≤ 1/6 ⇒ D₀ ≤ 4D`. -/
theorem noFlux_le_four (h : Sectors a b e₀) (hD : D a b ≤ 1 / 6) : D₀ a b e₀ ≤ 4 * D a b := by
  have h0 := defect_nonneg h
  have hexp : Real.exp (D a b) ≤ 6 / 5 := by
    have h1 := Real.add_one_le_exp (-D a b)
    have h2 : Real.exp (D a b) * Real.exp (-D a b) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (D a b)]
  have hx0 : 0 ≤ D a b * Real.exp (D a b) := mul_nonneg h0 (Real.exp_pos _).le
  have hx1 : D a b * Real.exp (D a b) ≤ D a b * (6 / 5) := mul_le_mul_of_nonneg_left hexp h0
  have hlog := neg_log_one_sub_le hx0 (by linarith)
  have hno := noFlux_le h (by linarith)
  linarith

/-- **A small deficit bounds the defect linearly**: `Φ ≤ 1/2 ⇒ D ≤ D₀ + 4Φ`. -/
theorem defect_le_four (h : Sectors a b e₀) (hΦ : deficit a e₀ ≤ 1 / 2) :
    D a b ≤ D₀ a b e₀ + 4 * deficit a e₀ := by
  have h1 := defect_le h
  have h2 := neg_log_one_sub_le (deficit_nonneg h) hΦ
  linarith

end Algebra

/-! ## 2. The no-flux sector is the largest -/

section Kernel

open YM YM.TimeKernel YM.Analysis YangMills.FluxSectors YangMills.JointFlux YangMills.SectorFourier

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
  [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ] {q : ℕ} [NeZero q]

/-- A complex number with zero imaginary part is its real part. -/
lemma eq_ofReal_re {z : ℂ} (h : z.im = 0) : z = (z.re : ℂ) := Complex.ext rfl (by simp [h])

/-- **A cyclic integral of real nonnegative kernels is real and nonnegative.** -/
lemma closedF_real_nonneg {N : ℕ} (k : Fin N → K X) (hk : ∀ i x y, (k i x y).im = 0 ∧ 0 ≤ (k i x y).re) :
    (closedF μ k).im = 0 ∧ 0 ≤ (closedF μ k).re := by
  have hcyc : ∀ p, cycle k p = ((∏ i, (k i (p i) (p (finRotate N i))).re : ℝ) : ℂ) := by
    intro p
    unfold cycle
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun i _ => eq_ofReal_re (hk i _ _).1
  unfold closedF
  simp_rw [hcyc]
  rw [integral_complex_ofReal]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  exact integral_nonneg fun p => Finset.prod_nonneg fun i _ => (hk i _ _).2

/-- **Every twisted trace of a real nonnegative kernel is real and nonnegative.** -/
theorem twTrace_real_nonneg {T : K X} (hT : ∀ x y, (T x y).im = 0 ∧ 0 ≤ (T x y).re) (φ : X → X) (N : ℕ) :
    (twTrace μ T φ N).im = 0 ∧ 0 ≤ (twTrace μ T φ N).re := by
  unfold twTrace
  refine closedF_real_nonneg _ fun i x y => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]
    exact hT x (φ y)
  · simp only [Fin.snoc_castSucc]
    exact hT x y

/-- The average against a character is at most the average of the norms. -/
lemma norm_avg_le (e : ZMod q) (f : ZMod q → ℂ) :
    ‖(q : ℂ)⁻¹ * ∑ r : ZMod q, chi q (-(r * e)) * f r‖ ≤ (q : ℝ)⁻¹ * ∑ r : ZMod q, ‖f r‖ := by
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq ?_)) (by positivity)
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [norm_mul, norm_chi, one_mul]

/-- At the trivial sector the character is one. -/
lemma avg_zero (f : ZMod q → ℂ) :
    (q : ℂ)⁻¹ * ∑ r : ZMod q, chi q (-(r * 0)) * f r = (q : ℂ)⁻¹ * ∑ r : ZMod q, f r := by
  simp

/-- The character at zero. -/
lemma chi_mul_zero (r : ZMod q) : chi q (-(r * 0)) = 1 := by
  rw [mul_zero, neg_zero, AddChar.map_zero_eq_one]

variable {ρ₀ ρ₁ ρ₂ : Twists μ q} {T : K X}

/-- The nested average of the twisted traces, as a real number. -/
def tAvg (ρ₀ ρ₁ ρ₂ : Twists μ q) (T : K X) (N : ℕ) : ℝ :=
  (q : ℝ)⁻¹ * ∑ r₂ : ZMod q, ((q : ℝ)⁻¹ * ∑ r₁ : ZMod q, ((q : ℝ)⁻¹ * ∑ r₀ : ZMod q,
    (twTrace μ T ((ρ₂.act r₂ ∘ ρ₁.act r₁) ∘ ρ₀.act r₀) N).re))

/-- **Every joint sector is at most the nested average of the twisted traces.** -/
lemma joint_le_tAvg (h : Triple ρ₀ ρ₁ ρ₂ T) (hT : ∀ x y, (T x y).im = 0 ∧ 0 ≤ (T x y).re) (N : ℕ)
    (e : ZMod q × ZMod q × ZMod q) : joint ρ₀ ρ₁ ρ₂ T N e ≤ tAvg ρ₀ ρ₁ ρ₂ T N := by
  unfold joint
  rw [joint_fourier ρ₀ ρ₁ ρ₂ h N e]
  refine (Complex.re_le_norm _).trans ?_
  refine (norm_avg_le e.2.2 _).trans ?_
  unfold tAvg
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r₂ _ => ?_) (by positivity)
  refine (norm_avg_le e.2.1 _).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r₁ _ => ?_) (by positivity)
  refine (norm_avg_le e.1 _).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r₀ _ => le_of_eq ?_) (by positivity)
  obtain ⟨him, hre⟩ := twTrace_real_nonneg (μ := μ) hT ((ρ₂.act r₂ ∘ ρ₁.act r₁) ∘ ρ₀.act r₀) N
  rw [eq_ofReal_re him, Complex.norm_real, Real.norm_of_nonneg hre, Complex.ofReal_re]

/-- **The no-flux joint sector is the nested average of the twisted traces.** -/
lemma joint_zero_eq (h : Triple ρ₀ ρ₁ ρ₂ T) (hT : ∀ x y, (T x y).im = 0 ∧ 0 ≤ (T x y).re) (N : ℕ) :
    joint ρ₀ ρ₁ ρ₂ T N 0 = tAvg ρ₀ ρ₁ ρ₂ T N := by
  unfold joint
  rw [joint_fourier ρ₀ ρ₁ ρ₂ h N 0]
  change ((q : ℂ)⁻¹ * ∑ r₂ : ZMod q, chi q (-(r₂ * 0)) * ((q : ℂ)⁻¹ * ∑ r₁ : ZMod q, chi q (-(r₁ * 0))
      * ((q : ℂ)⁻¹ * ∑ r₀ : ZMod q, chi q (-(r₀ * 0))
        * twTrace μ T ((ρ₂.act r₂ ∘ ρ₁.act r₁) ∘ ρ₀.act r₀) N))).re = tAvg ρ₀ ρ₁ ρ₂ T N
  simp_rw [chi_mul_zero, one_mul]
  rw [← Complex.ofReal_re (tAvg ρ₀ ρ₁ ρ₂ T N)]
  congr 1
  unfold tAvg
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun r₂ _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun r₀ _ => ?_
  exact eq_ofReal_re (twTrace_real_nonneg (μ := μ) hT _ N).1

/-- **The no-flux sector is the largest**: `Z_e ≤ Z₀`. -/
theorem joint_le_zero (h : Triple ρ₀ ρ₁ ρ₂ T) (hT : ∀ x y, (T x y).im = 0 ∧ 0 ≤ (T x y).re) (N : ℕ)
    (e : ZMod q × ZMod q × ZMod q) : joint ρ₀ ρ₁ ρ₂ T N e ≤ joint ρ₀ ρ₁ ρ₂ T N 0 := by
  rw [joint_zero_eq h hT N]
  exact joint_le_tAvg h hT N e

/-- **The no-flux sector carries at least `1/q³` of the trace**: `Z₀ ≥ Z/q³`. -/
theorem joint_zero_ge (h : Triple ρ₀ ρ₁ ρ₂ T) (hT : ∀ x y, (T x y).im = 0 ∧ 0 ≤ (T x y).re) (N : ℕ) :
    ((q : ℝ)⁻¹) ^ 3 * (closed μ (List.replicate (N + 1) T)).re ≤ joint ρ₀ ρ₁ ρ₂ T N 0 := by
  rw [joint_zero_eq h hT N]
  unfold tAvg
  set t : ZMod q → ZMod q → ZMod q → ℝ := fun r₀ r₁ r₂ =>
    (twTrace μ T ((ρ₂.act r₂ ∘ ρ₁.act r₁) ∘ ρ₀.act r₀) N).re with ht_def
  have ht : ∀ r₀ r₁ r₂, 0 ≤ t r₀ r₁ r₂ := fun r₀ r₁ r₂ => (twTrace_real_nonneg (μ := μ) hT _ N).2
  have h0 : t 0 0 0 = (closed μ (List.replicate (N + 1) T)).re := by
    have hid : ((ρ₂.act 0 ∘ ρ₁.act 0) ∘ ρ₀.act 0) = id := by
      funext x
      simp only [Function.comp, ρ₀.act_zero, ρ₁.act_zero, ρ₂.act_zero, id]
    simp only [ht_def, hid, twTrace_id]
  have hq : 0 ≤ (q : ℝ)⁻¹ := by positivity
  have i0 : ∀ r₁ r₂, 0 ≤ (q : ℝ)⁻¹ * ∑ r₀ : ZMod q, t r₀ r₁ r₂ := fun r₁ r₂ =>
    mul_nonneg hq (Finset.sum_nonneg fun r₀ _ => ht r₀ r₁ r₂)
  have i1 : ∀ r₂, 0 ≤ (q : ℝ)⁻¹ * ∑ r₁ : ZMod q, ((q : ℝ)⁻¹ * ∑ r₀ : ZMod q, t r₀ r₁ r₂) := fun r₂ =>
    mul_nonneg hq (Finset.sum_nonneg fun r₁ _ => i0 r₁ r₂)
  have s0 : (q : ℝ)⁻¹ * t 0 0 0 ≤ (q : ℝ)⁻¹ * ∑ r₀ : ZMod q, t r₀ 0 0 :=
    mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun r₀ _ => ht r₀ 0 0) (Finset.mem_univ 0)) hq
  have s1 : (q : ℝ)⁻¹ * ((q : ℝ)⁻¹ * ∑ r₀ : ZMod q, t r₀ 0 0)
      ≤ (q : ℝ)⁻¹ * ∑ r₁ : ZMod q, ((q : ℝ)⁻¹ * ∑ r₀ : ZMod q, t r₀ r₁ 0) :=
    mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun r₁ _ => i0 r₁ 0) (Finset.mem_univ 0)) hq
  have s2 : (q : ℝ)⁻¹ * ((q : ℝ)⁻¹ * ∑ r₁ : ZMod q, ((q : ℝ)⁻¹ * ∑ r₀ : ZMod q, t r₀ r₁ 0))
      ≤ (q : ℝ)⁻¹ * ∑ r₂ : ZMod q, ((q : ℝ)⁻¹ * ∑ r₁ : ZMod q, ((q : ℝ)⁻¹ * ∑ r₀ : ZMod q, t r₀ r₁ r₂)) :=
    mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun r₂ _ => i1 r₂) (Finset.mem_univ 0)) hq
  calc ((q : ℝ)⁻¹) ^ 3 * (closed μ (List.replicate (N + 1) T)).re
      = (q : ℝ)⁻¹ * ((q : ℝ)⁻¹ * ((q : ℝ)⁻¹ * t 0 0 0)) := by rw [h0]; ring
    _ ≤ (q : ℝ)⁻¹ * ((q : ℝ)⁻¹ * ((q : ℝ)⁻¹ * ∑ r₀ : ZMod q, t r₀ 0 0)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s0 hq) hq
    _ ≤ (q : ℝ)⁻¹ * ((q : ℝ)⁻¹ * ∑ r₁ : ZMod q, ((q : ℝ)⁻¹ * ∑ r₀ : ZMod q, t r₀ r₁ 0)) :=
        mul_le_mul_of_nonneg_left s1 hq
    _ ≤ _ := s2

end Kernel

/-! ## 3. On their cube slice -/

section Cube

open YM YM.TimeKernel YM.Analysis YM.Lattice YM.Wilson YM.Slice YangMills.FluxSectors YangMills.JointFlux
open YangMills.TorusLeaf YangMills.TorusLattice YangMills.TorusTwist YangMills.SliceGaussLaw
open scoped Matrix.Norms.Frobenius

variable {G : Gauge}

section Slice

variable {a : Axis} {y : Flat a → Side} {q : ℕ} [NeZero q] {z : G.El}

/-- **Their heat kernel is real and nonnegative on every cross-section.** -/
lemma gheat_real_nonneg (β : ℝ) (X Y : GLeaf G a y) :
    (gheat a β X Y).im = 0 ∧ 0 ≤ (gheat a β X Y).re := by
  unfold gheat
  rw [integral_complex_ofReal]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  refine integral_nonneg fun u => ?_
  unfold gweight gevenPart
  positivity

/-- **The no-flux joint sector of a cross-section is the largest.** -/
theorem gjoint_le_zero {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i j k : Flat a)
    (si : Per (y i)) (sj : Per (y j)) (sk : Per (y k)) (N : ℕ) (e : ZMod q × ZMod q × ZMod q) :
    gjoint (G := G) β hzq i j k si sj sk N e ≤ gjoint (G := G) β hzq i j k si sj sk N 0 := by
  letI : @BorelSpace (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := borelGLeaf _
  letI : @SecondCountableTopology (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace := secondGLeaf _
  letI : @CompactSpace (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (GLeaf G a y))
  exact joint_le_zero (gtriple hβ hz hzq i j k si sj sk) (gheat_real_nonneg β) N e

/-- **The no-flux joint sector of a cross-section carries at least `1/q³` of its trace.** -/
theorem gjoint_zero_ge {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i j k : Flat a)
    (si : Per (y i)) (sj : Per (y j)) (sk : Per (y k)) (N : ℕ) :
    ((q : ℝ)⁻¹) ^ 3 * (gZ G a y β (N + 1)).re ≤ gjoint (G := G) β hzq i j k si sj sk N 0 := by
  letI : @BorelSpace (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := borelGLeaf _
  letI : @SecondCountableTopology (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace := secondGLeaf _
  letI : @CompactSpace (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (GLeaf G a y))
  exact joint_zero_ge (gtriple hβ hz hzq i j k si sj sk) (gheat_real_nonneg β) N

end Slice

variable {q : ℕ} [NeZero q] {z : G.El}

/-- The joint flux sectors of the cubic slice of side `n` at the time period `n`, one sheet `s` along each of the
three spatial directions `i j k`. -/
def cubeA (n : Side) (β : ℝ) (hzq : z ^ q = 1) (i j k : Flat timeAxis) (s : Per n) :
    ZMod q × ZMod q × ZMod q → ℝ :=
  fun e => gjoint (G := G) (a := timeAxis) (y := fun _ => n) β hzq i j k s s s (n.val - 1) e

/-- The same at the time period `2n`. -/
def cubeB (n : Side) (β : ℝ) (hzq : z ^ q = 1) (i j k : Flat timeAxis) (s : Per n) :
    ZMod q × ZMod q × ZMod q → ℝ :=
  fun e => gjoint (G := G) (a := timeAxis) (y := fun _ => n) β hzq i j k s s s (2 * n.val - 1) e

lemma sub_one_add_one (n : Side) : n.val - 1 + 1 = n.val := Nat.sub_add_cancel n.pos

lemma two_sub_one_add_one (n : Side) : 2 * n.val - 1 + 1 = 2 * n.val := by have := n.pos; omega

lemma sum_cubeA (n : Side) {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i j k : Flat timeAxis) (s : Per n) :
    ∑ e, cubeA (G := G) n β hzq i j k s e = (periodZ (G := G) (n := n) timeAxis β n.val).re := by
  have h := sum_gjoint (G := G) (a := timeAxis) (y := fun _ => n) hβ hz hzq i j k s s s (n.val - 1)
  rw [sub_one_add_one n, gZ_const] at h
  exact h

lemma sum_cubeB (n : Side) {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i j k : Flat timeAxis) (s : Per n) :
    ∑ e, cubeB (G := G) n β hzq i j k s e = (periodZ (G := G) (n := n) timeAxis β (2 * n.val)).re := by
  have h := sum_gjoint (G := G) (a := timeAxis) (y := fun _ => n) hβ hz hzq i j k s s s (2 * n.val - 1)
  rw [two_sub_one_add_one n, gZ_const] at h
  exact h

section Parts

variable (n : Side) {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
  (i j k : Flat timeAxis) (s : Per n)

include hβ hz in
lemma cubeA_nonneg (e : ZMod q × ZMod q × ZMod q) : 0 ≤ cubeA (G := G) n β hzq i j k s e :=
  gjoint_nonneg (G := G) (a := timeAxis) (y := fun _ => n) hβ hz hzq i j k s s s _ e

include hβ hz in
lemma cubeB_nonneg (e : ZMod q × ZMod q × ZMod q) : 0 ≤ cubeB (G := G) n β hzq i j k s e :=
  gjoint_nonneg (G := G) (a := timeAxis) (y := fun _ => n) hβ hz hzq i j k s s s _ e

include hβ hz in
lemma cube_sq (e : ZMod q × ZMod q × ZMod q) :
    cubeB (G := G) n β hzq i j k s e ≤ cubeA (G := G) n β hzq i j k s e ^ 2 :=
  gjoint_mul_le (G := G) (a := timeAxis) (y := fun _ => n) hβ hz hzq i j k s s s (b := 2) (by norm_num)
    (by rw [two_sub_one_add_one n, sub_one_add_one n]) e

include hβ hz in
lemma cube_top (e : ZMod q × ZMod q × ZMod q) :
    cubeA (G := G) n β hzq i j k s e ≤ cubeA (G := G) n β hzq i j k s 0 :=
  gjoint_le_zero (G := G) (a := timeAxis) (y := fun _ => n) hβ hz hzq i j k s s s _ e

include hβ hz in
lemma cube_posA : 0 < ∑ e, cubeA (G := G) n β hzq i j k s e := by
  rw [sum_cubeA n hβ hz hzq i j k s]
  exact SliceDoubling.periodZ_pos timeAxis β hβ n.pos

include hβ hz in
lemma cube_posb : 0 < cubeB (G := G) n β hzq i j k s 0 := by
  have hge := gjoint_zero_ge (G := G) (a := timeAxis) (y := fun _ => n) hβ hz hzq i j k s s s (2 * n.val - 1)
  rw [two_sub_one_add_one n, gZ_const] at hge
  have hZ : 0 < (periodZ (G := G) (n := n) timeAxis β (2 * n.val)).re :=
    SliceDoubling.periodZ_pos timeAxis β hβ (by have := n.pos; omega)
  have hq : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))
  exact lt_of_lt_of_le (mul_pos (pow_pos hq 3) hZ) hge

end Parts

/-- **The joint flux sectors of the cube at the periods `n` and `2n` are `Sectors`.** -/
theorem cube_sectors (n : Side) {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i j k : Flat timeAxis) (s : Per n) :
    Sectors (cubeA (G := G) n β hzq i j k s) (cubeB (G := G) n β hzq i j k s) 0 :=
  ⟨cubeA_nonneg n hβ hz hzq i j k s, cubeB_nonneg n hβ hz hzq i j k s, cube_sq n hβ hz hzq i j k s,
    cube_top n hβ hz hzq i j k s, cube_posA n hβ hz hzq i j k s, cube_posb n hβ hz hzq i j k s⟩

/-- **The defect of the sectors is the own-period defect** (`SliceDoubling.defect`). -/
theorem cube_D (n : Side) {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i j k : Flat timeAxis) (s : Per n) :
    D (cubeA (G := G) n β hzq i j k s) (cubeB (G := G) n β hzq i j k s)
      = SliceDoubling.defect (G := G) (n := n) timeAxis β n.val := by
  unfold D SliceDoubling.defect
  rw [sum_cubeA n hβ hz hzq i j k s, sum_cubeB n hβ hz hzq i j k s]

/-- **The joint vortex deficit of the cube at its own period**: the share of the sectors with electric flux. -/
def jointDeficit (n : Side) (β : ℝ) (hzq : z ^ q = 1) (i j k : Flat timeAxis) (s : Per n) : ℝ :=
  deficit (cubeA (G := G) n β hzq i j k s) 0

/-- **The no-flux defect of the cube at its own period.** -/
def noFluxDefect (n : Side) (β : ℝ) (hzq : z ^ q = 1) (i j k : Flat timeAxis) (s : Per n) : ℝ :=
  D₀ (cubeA (G := G) n β hzq i j k s) (cubeB (G := G) n β hzq i j k s) 0

/-- **The vortex deficit at the own period is at most the own-period defect.** -/
theorem jointDeficit_le_defect (n : Side) {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i j k : Flat timeAxis) (s : Per n) :
    jointDeficit (G := G) n β hzq i j k s ≤ SliceDoubling.defect (G := G) (n := n) timeAxis β n.val := by
  rw [← cube_D n hβ hz hzq i j k s]
  exact deficit_le_defect (cube_sectors n hβ hz hzq i j k s)

/-- **The own-period defect is at most the no-flux defect plus the cost of the deficit.** -/
theorem defect_le_cube (n : Side) {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i j k : Flat timeAxis) (s : Per n) :
    SliceDoubling.defect (G := G) (n := n) timeAxis β n.val
      ≤ noFluxDefect (G := G) n β hzq i j k s - 2 * Real.log (1 - jointDeficit (G := G) n β hzq i j k s) := by
  rw [← cube_D n hβ hz hzq i j k s]
  exact defect_le (cube_sectors n hβ hz hzq i j k s)

/-- **The no-flux defect is at most the own-period defect plus the flux at `2n`.** -/
theorem noFlux_le_cube (n : Side) {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i j k : Flat timeAxis) (s : Per n)
    (hsmall : SliceDoubling.defect (G := G) (n := n) timeAxis β n.val
      * Real.exp (SliceDoubling.defect (G := G) (n := n) timeAxis β n.val) < 1) :
    noFluxDefect (G := G) n β hzq i j k s
      ≤ SliceDoubling.defect (G := G) (n := n) timeAxis β n.val
        - Real.log (1 - SliceDoubling.defect (G := G) (n := n) timeAxis β n.val
          * Real.exp (SliceDoubling.defect (G := G) (n := n) timeAxis β n.val)) := by
  rw [← cube_D n hβ hz hzq i j k s] at hsmall ⊢
  exact noFlux_le (cube_sectors n hβ hz hzq i j k s) hsmall

/-- **The record's vortex deficit along one sheet is at most the joint one.** -/
theorem periodDeficit_le_joint (n : Side) {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i j k : Flat timeAxis) (s : Per n) :
    gPeriodDeficit (G := G) (a := timeAxis) (y := fun _ => n) β hzq i s (n.val - 1)
      ≤ jointDeficit (G := G) n β hzq i j k s := by
  classical
  have hsec := cube_sectors (G := G) n hβ hz hzq i j k s
  have heq := gPeriodDeficit_eq_joint (G := G) (a := timeAxis) (y := fun _ => n) hβ hz hzq i j k s s s (n.val - 1)
  rw [sub_one_add_one n, gZ_const, ← sum_cubeA n hβ hz hzq i j k s] at heq
  rw [heq]
  unfold jointDeficit deficit
  have hpos := hsec.posA
  have hsub : S₁ q ⊆ Finset.univ.erase (0 : ZMod q × ZMod q × ZMod q) := by
    intro e he
    rw [S₁, Finset.mem_product] at he
    refine Finset.mem_erase.mpr ⟨fun h0 => ?_, Finset.mem_univ _⟩
    rw [h0] at he
    exact (Finset.mem_erase.mp he.1).1 rfl
  have hle : ∑ e ∈ S₁ q, cubeA (G := G) n β hzq i j k s e
      ≤ ∑ e ∈ Finset.univ.erase (0 : ZMod q × ZMod q × ZMod q), cubeA (G := G) n β hzq i j k s e :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hsec.a_nonneg e
  have herase := Finset.sum_erase_add (s := Finset.univ) (f := fun e => cubeA (G := G) n β hzq i j k s e)
    (Finset.mem_univ (0 : ZMod q × ZMod q × ZMod q))
  have hS : ∑ e ∈ S₁ q, gjoint (G := G) (a := timeAxis) (y := fun _ => n) β hzq i j k s s s (n.val - 1) e
      = ∑ e ∈ S₁ q, cubeA (G := G) n β hzq i j k s e := rfl
  rw [hS, div_le_iff₀ hpos, sub_mul, div_mul_cancel₀ _ hpos.ne', one_mul]
  linarith

/-- **So is the record's vortex deficit along one sheet** at most the own-period defect. -/
theorem periodDeficit_le_defect (n : Side) {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i j k : Flat timeAxis) (s : Per n) :
    gPeriodDeficit (G := G) (a := timeAxis) (y := fun _ => n) β hzq i s (n.val - 1)
      ≤ SliceDoubling.defect (G := G) (n := n) timeAxis β n.val :=
  (periodDeficit_le_joint n hβ hz hzq i j k s).trans (jointDeficit_le_defect n hβ hz hzq i j k s)

end Cube

/-! ## 4. At their families: S5 is confinement and the no-flux gap -/

section Family

open YM Filter YM.Lattice YM.Slice
open YangMills.ConnectedStart YangMills.ChessRoute YangMills.TimeDefectRoute YangMills.DoorWiring

variable (g : GaugeGroup) {q : ℕ} [NeZero q] {z : g.core.El}

/-- **Confinement at the own period, at one group** (open): along every family of `g` at kernel penalty one and
every order with their history, the joint vortex deficit of the cube at its own period tends to zero, on every
sheet. -/
def FluxConfinedAt (hzq : z ^ q = 1) (i j k : Flat timeAxis) : Prop :=
  ∀ C : YM.Family g.core, C.Makes → C.path.levels.clock.kernel.penalty = 1 →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ x in o.fuse, ∀ s : Per (C.side x.1 x.2),
        jointDeficit (G := g.core) (C.side x.1 x.2) (C.beta x.1 x.2) hzq i j k s < ε

/-- **The no-flux gap at the own period, at one group** (open): at the same families, the defect of the sector with
no flux tends to zero, on every sheet. -/
def NoFluxGapAt (hzq : z ^ q = 1) (i j k : Flat timeAxis) : Prop :=
  ∀ C : YM.Family g.core, C.Makes → C.path.levels.clock.kernel.penalty = 1 →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ x in o.fuse, ∀ s : Per (C.side x.1 x.2),
        noFluxDefect (G := g.core) (C.side x.1 x.2) (C.beta x.1 x.2) hzq i j k s < ε

lemma periodDefect_eq (C : YM.Family g.core) (x : ℕ × ℕ) :
    periodDefect C x
      = SliceDoubling.defect (G := g.core) (n := C.side x.1 x.2) timeAxis (C.beta x.1 x.2) (C.side x.1 x.2).val :=
  rfl

/-- **S5 at one group is confinement and the no-flux gap**, for any central `z` of finite order and any three
sheets. -/
theorem periodDefectAt_iff (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i j k : Flat timeAxis) :
    PeriodDefectAt g ↔ FluxConfinedAt g hzq i j k ∧ NoFluxGapAt g hzq i j k := by
  constructor
  · intro hD
    refine ⟨fun C hm hpen o S F ε hε => ?_, fun C hm hpen o S F ε hε => ?_⟩
    · filter_upwards [hD C hm hpen o S F ε hε] with x hx s
      rw [periodDefect_eq] at hx
      exact (jointDeficit_le_defect _ (beta_nonneg hm x.1 x.2) hz hzq i j k s).trans_lt hx
    · filter_upwards [hD C hm hpen o S F (min (ε / 4) (1 / 6)) (lt_min (by linarith) (by norm_num))] with x hx s
      rw [periodDefect_eq] at hx
      have hsec := cube_sectors (G := g.core) (C.side x.1 x.2) (beta_nonneg hm x.1 x.2) hz hzq i j k s
      have hcd := cube_D (G := g.core) (C.side x.1 x.2) (beta_nonneg hm x.1 x.2) hz hzq i j k s
      have hle := noFlux_le_four hsec (by rw [hcd]; exact hx.le.trans (min_le_right _ _))
      rw [hcd] at hle
      have h4 := hx.trans_le (min_le_left _ _)
      unfold noFluxDefect
      linarith
  · rintro ⟨hF, hN⟩ C hm hpen o S F ε hε
    filter_upwards [hF C hm hpen o S F (min (ε / 5) (1 / 2)) (lt_min (by linarith) (by norm_num)),
      hN C hm hpen o S F (ε / 5) (by linarith)] with x hx hy
    rw [periodDefect_eq]
    have hsec := cube_sectors (G := g.core) (C.side x.1 x.2) (beta_nonneg hm x.1 x.2) hz hzq i j k 0
    have hcd := cube_D (G := g.core) (C.side x.1 x.2) (beta_nonneg hm x.1 x.2) hz hzq i j k 0
    have hle := defect_le_four hsec ((hx 0).le.trans (min_le_right _ _))
    rw [hcd] at hle
    have h1 := (hx 0).trans_le (min_le_left _ _)
    have h2 := hy 0
    unfold jointDeficit at h1
    unfold noFluxDefect at h2
    linarith

/-- **S5 forces confinement at every central element.** -/
theorem fluxConfined_of_periodDefect (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i j k : Flat timeAxis)
    (hD : PeriodDefectAt g) : FluxConfinedAt g hzq i j k :=
  ((periodDefectAt_iff g hz hzq i j k).mp hD).1

/-- **S5 forces the no-flux gap at every central element.** -/
theorem noFluxGap_of_periodDefect (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i j k : Flat timeAxis)
    (hD : PeriodDefectAt g) : NoFluxGapAt g hzq i j k :=
  ((periodDefectAt_iff g hz hzq i j k).mp hD).2

/-- **S5 from the split at one central element per group**: for SU(N) the generator of the centre, `q = N`. -/
theorem periodDefectConnected_of_split
    (h : ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g → ∃ (q : ℕ) (_ : NeZero q) (z : g.core.El)
      (_ : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i j k : Flat timeAxis),
        FluxConfinedAt g hzq i j k ∧ NoFluxGapAt g hzq i j k) :
    FamilyPeriodDefectConnected := by
  intro g hg hc
  obtain ⟨q, hq, z, hz, hzq, i, j, k, hF, hN⟩ := h g hg hc
  exact (periodDefectAt_iff g hz hzq i j k).mpr ⟨hF, hN⟩

/-- **Confinement is forced by S5**: a vanishing own-period defect drives the record's vortex deficit along any
sheet to zero too (`periodDeficit_le_defect`). -/
theorem periodDeficit_tendsto_of_periodDefectAt (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i : Flat timeAxis)
    (hD : PeriodDefectAt g) (C : YM.Family g.core) (hm : C.Makes) (hpen : C.path.levels.clock.kernel.penalty = 1)
    (o : YM.Extraction.Order) (S : YM.Table C.book) (F : YM.Spec.Final C o S) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x in o.fuse, ∀ s : Per (C.side x.1 x.2),
      YangMills.TorusTwist.gPeriodDeficit (G := g.core) (a := timeAxis) (y := fun _ => C.side x.1 x.2)
        (C.beta x.1 x.2) hzq i s ((C.side x.1 x.2).val - 1) < ε := by
  filter_upwards [hD C hm hpen o S F ε hε] with x hx s
  rw [periodDefect_eq] at hx
  exact (periodDeficit_le_defect _ (beta_nonneg hm x.1 x.2) hz hzq i i i s).trans_lt hx

end Family

end YangMills.FluxDefect
