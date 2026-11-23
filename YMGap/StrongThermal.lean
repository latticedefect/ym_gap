import YMGap.StrongDefect
import YMGap.ThermalPurity
import YMGap.FluxCost

/-!
# The thermal input at strong coupling: the thermal state at the torus's own period is nearly pure (2026-11-22)

Tom, 2026-11-22: "Yes, build it" (the thermal input at strong coupling, after `HolonomyLevels` showed that the thermal
holonomy near Haar, the excited weight, the impurity of the thermal state and the spin of the holes are one quantity).

**The quantity.** The time defect at the torus's own period,
`P(n) = 2 log Z(n) − log Z(n; 2n)` (`SliceDoubling.defect` at `N = n`), with `Z(n; 2n)` the torus of spatial side `n`
and time period `2n`. It is the Rényi-2 entropy `−log Tr ρ²` of the thermal state `ρ = Tⁿ/Tr Tⁿ` of their transfer
kernel (`ThermalPurity.p_eq_neg_log_purity`), and `HolonomyLevels.impurity_bounds` makes it equivalent to the excited
weight `s(n)` on a finite spectrum.

**The route, with no new expansion.** `FluxCost.doublingDefect_ge_time` (through the four-period extension
`TorusExtension.torus_positivity`, on their lattice, at every `β ≥ 0`) bounds the time defect by twice the box defect:
`P(n) ≤ 2 D(n)`, `D(n) = log Z(n) − log Z(2n)/16` (**`timeDefect_le_two_doublingDefect`**). At strong coupling
`StrongDefect.doublingDefect_le_exp` bounds `D(n)` by `K₀ e^{−n}`. So:
* **`timeDefect_le_exp`**: for `63 (e^{4β} − 1) ≤ e^{−4}` and `n ≥ 2`, `P(n) ≤ 2 K₀ e^{−n}`, every gauge group.
* **`purity_ge`**: `Tr ρ² = Z(n; 2n)/Z(n)² ≥ e^{−2 K₀ e^{−n}}`: the thermal state at the torus's own period is
  pure up to `e^{−n}`.
* **`spinSq_le_exp`**: the spin of the holes of the Kerr dictionary, `(a/M)²/2 ≤ P(n) ≤ 2 K₀ e^{−n}`.
* **`vortexDeficit_le_exp`**: the flux half of R7 (`FluxSplit`, `SheetDoor`): the mean vortex deficit of every centre
  twist through every sheet is at most `2 K₀ e^{−n}` (`FluxCost.vortexDeficit_le`, `Φ ≤ 2 D(n)`).
* **`wilson_le_thermal_strong`**: through `ThermalPurity.wilson_le_of_defect_le`, every rectangle of the plane
  `(i, time)` other than the whole plane has `|⟨W(R × T)⟩| ≤ ((d²)^{RT/n²} + 1) (2 K₀ e^{−n})^{RT/n²}`. The exponent
  is `RT/n` times a constant: the rate linear in the side that `SpinWilson` predicted, weaker than the area law of
  `StrongAnimals`.

**What it says.** The thermal input of R8ᵗ, in its time-defect form, holds at strong coupling uniformly in the torus,
with the rate `e^{−n}` per torus side. That is the base case of the merged statement of `HolonomyLevels` (P3's lift
aimed at the thermal holonomy). Along the family the couplings are far above the range, and the statement there is
open, as before. R8ᵗ's door asks the excited weight at a bounded physical period on growing tori, not the defect at
the torus's own period; this file does not reach that door.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.StrongThermal

open MeasureTheory
open YM YM.Lattice YM.Wilson YM.Slice YangMills.SliceGaussLaw
open YangMills.StrongDefect YangMills.StiffnessDoor

variable {g : GaugeGroup}

/-- **The time defect is at most twice the box defect**: `P(n) ≤ 2 D(n)`, at every `β ≥ 0`. -/
theorem timeDefect_le_two_doublingDefect (n : Side) {β : ℝ} (hβ : 0 ≤ β) :
    SliceDoubling.defect (G := g.core) (n := n) YM.timeAxis β (n : ℕ) ≤ 2 * doublingDefect g n β := by
  have h := FluxCost.doublingDefect_ge_time g n hβ
  have hside : (periodZ (G := g.core) (n := n) YM.timeAxis β (n : ℕ)).re = partition g.core n β := by
    rw [show ((n : ℕ)) = n.val from rfl, periodZ_side, Complex.ofReal_re]
  unfold SliceDoubling.defect
  rw [hside]
  linarith

/-- **The time defect at strong coupling**: `P(n) ≤ 2 K₀ e^{−n}` for `63 (e^{4β} − 1) ≤ e^{−4}`, `n ≥ 2`. -/
theorem timeDefect_le_exp (n : Side) (hn : 2 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β) (hs : SmallCoupling β) :
    SliceDoubling.defect (G := g.core) (n := n) YM.timeAxis β (n : ℕ)
      ≤ 2 * defectConst * Real.exp (-(n.val : ℝ)) := by
  have h1 := timeDefect_le_two_doublingDefect (g := g) n hβ
  have h2 := doublingDefect_le_exp (g := g) n hn hβ hs
  have h3 : doublingDefect g n β ≤ defectConst * Real.exp (-(n.val : ℝ)) := (le_abs_self _).trans h2
  linarith

/-- **The thermal state at the torus's own period is nearly pure**: `Tr ρ² = Z(n; 2n)/Z(n)² ≥ e^{−2 K₀ e^{−n}}`. -/
theorem purity_ge (n : Side) (hn : 2 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β) (hs : SmallCoupling β) :
    Real.exp (-(2 * defectConst * Real.exp (-(n.val : ℝ))))
      ≤ (periodZ (G := g.core) (n := n) YM.timeAxis β (2 * (n : ℕ))).re / partition g.core n β ^ 2 := by
  have hD := timeDefect_le_exp (g := g) n hn hβ hs
  have hZ := partition_pos (G := g.core) (n := n) β
  have h2 : 0 < (periodZ (G := g.core) (n := n) YM.timeAxis β (2 * (n : ℕ))).re :=
    SliceDoubling.periodZ_pos YM.timeAxis β hβ (by have := n.pos; omega)
  have hside : (periodZ (G := g.core) (n := n) YM.timeAxis β (n : ℕ)).re = partition g.core n β := by
    rw [show ((n : ℕ)) = n.val from rfl, periodZ_side, Complex.ofReal_re]
  unfold SliceDoubling.defect at hD
  rw [hside] at hD
  have hlog : Real.log ((periodZ (G := g.core) (n := n) YM.timeAxis β (2 * (n : ℕ))).re / partition g.core n β ^ 2)
      = Real.log (periodZ (G := g.core) (n := n) YM.timeAxis β (2 * (n : ℕ))).re
        - 2 * Real.log (partition g.core n β) := by
    rw [Real.log_div h2.ne' (by positivity), Real.log_pow]
    push_cast
    ring
  have hpos : 0 < (periodZ (G := g.core) (n := n) YM.timeAxis β (2 * (n : ℕ))).re / partition g.core n β ^ 2 :=
    div_pos h2 (by positivity)
  calc Real.exp (-(2 * defectConst * Real.exp (-(n.val : ℝ))))
      ≤ Real.exp (Real.log ((periodZ (G := g.core) (n := n) YM.timeAxis β (2 * (n : ℕ))).re
          / partition g.core n β ^ 2)) := Real.exp_le_exp.mpr (by rw [hlog]; linarith)
    _ = _ := Real.exp_log hpos

/-- **The spin of the holes at strong coupling**: `(a/M)²/2 ≤ P(n) ≤ 2 K₀ e^{−n}`. -/
theorem spinSq_le_exp (n : Side) (hn : 2 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β) (hs : SmallCoupling β) :
    SpinWilson.spinSqAt (G := g.core) (n := n) β / 2 ≤ 2 * defectConst * Real.exp (-(n.val : ℝ)) :=
  (ThermalPurity.spinSqAt_half_le_defect hβ).trans (timeDefect_le_exp n hn hβ hs)

/-- **The flux half at strong coupling**: for every central `z` of order dividing `q`, every direction and every
sheet, the mean vortex deficit `Φ(n) = 1 − (1/q) Σ_k Z_twisted(z^k)/Z` is at most `2 K₀ e^{−n}`. From
`FluxCost.vortexDeficit_le` (`Φ ≤ 2 D(n)`) and `StrongDefect`. -/
theorem vortexDeficit_le_exp {q : ℕ} [NeZero q] (n : Side) (hn : 2 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (hs : SmallCoupling β) {z : g.core.El} (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i : Flat YM.timeAxis) (s : Per n) :
    TomboulisYaffe.vortexDeficit (q := q) (G := g.core) (n := n) YM.timeAxis β z i s
      ≤ 2 * defectConst * Real.exp (-(n.val : ℝ)) := by
  have h1 := FluxCost.vortexDeficit_le (q := q) g n hβ hz hzq i s
  have h2 := doublingDefect_le_exp (g := g) n hn hβ hs
  have h3 : doublingDefect g n β ≤ defectConst * Real.exp (-(n.val : ℝ)) := (le_abs_self _).trans h2
  linarith

section Public

open YangMills.FluxSectors YangMills.WilsonDoubling YangMills.KanazawaTheorem2 YangMills.WilsonAreaLaw

variable {l : ℕ+}

/-- **The thermal chain at strong coupling, to the Wilson loops**: on the public lattice of even side `n ≥ 2`, for a
scalar centre element of order `q ≥ 2`, every rectangle of the plane `(i, time)` other than the whole plane has
`|⟨W(R × T)⟩| ≤ ((d²)^{RT/n²} + 1) (2 K₀ e^{−n})^{RT/n²}`. -/
theorem wilson_le_thermal_strong {L : ℕ} (hL : l.val = 2 * L) (hl : 2 ≤ l.val) {β : ℝ} (hβ : 0 ≤ β)
    (hs : SmallCoupling β) {z : g.image} {ω : ℂ} (hz : IsScalar z ω) {q : ℕ} [NeZero q] (hq : 1 < q)
    (hωχ : ω = chi q 1) {i : Axis} (hi : i ≠ timeAxis) (y : Site l) (p q' R T : ℕ) (hR : 2 ^ p * R = l.val)
    (hT : 2 ^ q' * T = l.val) (hpq : 1 ≤ p + q') :
    ‖∫ U, rect U y i timeAxis R T ∂wilsonLaw g l β (coreHaar g)‖
      ≤ (((g.core.repDim : ℝ) ^ 2) ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) + 1)
        * (2 * defectConst * Real.exp (-(l.val : ℝ))) ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) :=
  ThermalPurity.wilson_le_of_defect_le hL hβ hz hq hωχ hi y p q' R T hR hT hpq
    (timeDefect_le_exp (g := g) l hl hβ hs)

end Public

end YangMills.StrongThermal
