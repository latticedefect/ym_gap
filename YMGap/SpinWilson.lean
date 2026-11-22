import YMGap.SheetStiffness
import YMGap.KerrOrbits

/-!
# The Wilson loops bounded by the spin of the holes (2026-11-22)

Tom, 2026-11-22: "okay sorry QFT is we think these are compressing a lattice of kerr blackholes", then "Yes, check it"
(whether the Wilson-loop bound can be stated in the spin of the holes of `KerrOrbits`).

**The check.** `KerrOrbits` reads two eigenvalues `x, y` of the transfer step to the power of the time period as a Kerr
hole (`2M = x + y`, `a² = xy`) and proves `Z(2N)/Z(N)² = 1 − ½(a/M)²` (`double_ratio`): a doubling of the **time**
period. `FluxCost.periodZ_double_le` doubles exactly that: `Z(n; 2n) ≤ Z₀(n) Z(n)`, the cubic torus of side `n` against
the torus of spatial side `n` and time period `2n`. So the two doublings are the same, at the torus's own period
`N = n`, and the vortex deficit is bounded by the spin. (`FluxCost.vortexDeficit_le` goes on to the box defect, which
doubles all four sides; that step is not used here.)

**What is proved.**
* `spinSqAt β = 2 (1 − Z(n; 2n)/Z(n)²)`: the spin ratio squared `(a/M)²` of the time transfer at the torus's own
  period, defined for the whole spectrum by the doubling ratio. **`spinSq_two_level`**: for two levels it is
  `spinSq/mass²` of `KerrOrbits`, the hole's `(a/M)²`; with `x/y = e^{2τ}` it is `1/cosh² τ` (`spin_param`), and
  `spin_two_level_le`: at most `4 e^{−2τ}`.
* **`vortexDeficit_le_spinSq`**: the mean vortex deficit of every centre twist through every time sheet is at most
  half the spin, `Φ(n) ≤ (a/M)²/2`, at every `β ≥ 0`.
* **`wilson_le_spinSq`**: through the proved `WilsonAreaLaw.wilson_le_vortexDeficit`, every rectangle of the plane
  other than the whole plane has `|⟨W(R × T)⟩| ≤ ((d²)^{RT/n²} + 1) ((a/M)²/2)^{RT/n²}`, every gauge group with a scalar
  centre element of order at least `2`. No open hypothesis.

**What it says.** Compression spinning the holes down bounds the Wilson loops. A gap `m` of the step gives two levels
with `τ = n m/2` and `(a/M)² ≤ 4 e^{−n m}`: a rate linear in the side, the rate of the start (`FamilyVortexStart`), and
`(e^{−n m})^{RT/n²} = e^{−m RT/n}` is not an area law. The area law needs `(a/M)² ≤ e^{−ρ n²}`: the holes spun down
exponentially in the cross-section, faster than the gap alone gives. Nothing here proves either rate.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.SpinWilson

/-! ## 1. Two levels: the doubling ratio is the hole's spin -/

section TwoLevel

/-- **For two levels the spin of the doubling is the hole's `(a/M)²`**: `2 (1 − (x² + y²)/(x + y)²) = a²/M²`. -/
theorem spinSq_two_level {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    2 * (1 - (x ^ 2 + y ^ 2) / (x + y) ^ 2) = KerrOrbits.spinSq x y / KerrOrbits.mass x y ^ 2 := by
  rw [KerrOrbits.double_ratio hx hy]
  have hM : KerrOrbits.mass x y ≠ 0 := by unfold KerrOrbits.mass; positivity
  field_simp
  ring

/-- **The spin of two levels `g e^{±τ}` is at most `4 e^{−2τ}`**, at every `τ`: with a gap `m` at the period `N`,
`τ = N m/2` and `(a/M)² ≤ 4 e^{−N m}`. -/
theorem spin_two_level_le {g : ℝ} (hg : 0 < g) (τ : ℝ) :
    KerrOrbits.spinSq (g * Real.exp τ) (g * Real.exp (-τ)) / KerrOrbits.mass (g * Real.exp τ) (g * Real.exp (-τ)) ^ 2
      ≤ 4 * Real.exp (-(2 * τ)) := by
  rw [KerrOrbits.spin_param hg τ]
  have hc : Real.exp τ / 2 ≤ Real.cosh τ := by
    rw [Real.cosh_eq]
    have := Real.exp_pos (-τ)
    linarith
  have hc0 : 0 < Real.exp τ / 2 := by positivity
  have hsq : (Real.exp τ / 2) ^ 2 ≤ Real.cosh τ ^ 2 := pow_le_pow_left₀ hc0.le hc 2
  have he : 4 * Real.exp (-(2 * τ)) = 1 / (Real.exp τ / 2) ^ 2 := by
    rw [div_pow, ← Real.exp_nat_mul, Real.exp_neg]
    field_simp
    push_cast
    ring_nf
  rw [he]
  exact one_div_le_one_div_of_le (by positivity) hsq

end TwoLevel

/-! ## 2. On their lattice: the vortex deficit is at most half the spin -/

section Lattice

open MeasureTheory
open YM YM.Lattice YM.Wilson YM.Slice YangMills.FluxSectors YangMills.SliceGaussLaw YangMills.TomboulisYaffe

variable {G : Gauge} {n : Side} {q : ℕ} [NeZero q]

/-- **The spin of the time transfer at the torus's own period**: `(a/M)² = 2 (1 − Z(n; 2n)/Z(n)²)`. -/
def spinSqAt (β : ℝ) : ℝ :=
  2 * (1 - (periodZ (G := G) (n := n) YM.timeAxis β (2 * (n : ℕ))).re / (partition G n β) ^ 2)

/-- **The vortex deficit is at most half the spin**: for every central `z` of order dividing `q`, every time sheet,
at every `β ≥ 0`, `Φ(n) ≤ (a/M)²/2`. From `FluxCost.periodZ_double_le`. -/
theorem vortexDeficit_le_spinSq {β : ℝ} (hβ : 0 ≤ β) {z : G.El} (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i : Flat YM.timeAxis) (s : Per n) :
    vortexDeficit (q := q) (G := G) (n := n) YM.timeAxis β z i s ≤ spinSqAt (G := G) (n := n) β / 2 := by
  have h1 := YangMills.FluxCost.periodZ_double_le (q := q) (G := G) (n := n) hβ hz hzq i s
  have hZ := partition_pos (G := G) (n := n) β
  rw [YangMills.FluxCost.vortexDeficit_eq]
  have hratio : (periodZ (G := G) (n := n) YM.timeAxis β (2 * (n : ℕ))).re / (partition G n β) ^ 2
      ≤ YangMills.FluxCost.noFluxZ (q := q) (G := G) (n := n) β z i s / partition G n β := by
    rw [div_le_div_iff₀ (by positivity) hZ]
    have := mul_le_mul_of_nonneg_right h1 hZ.le
    nlinarith
  unfold spinSqAt
  linarith

end Lattice

/-! ## 3. On the public lattice: the Wilson loops bounded by the spin -/

section Public

open MeasureTheory Filter
open YangMills.FluxSectors YangMills.VortexMerge YangMills.WilsonDoubling YangMills.VortexChain
  YangMills.KanazawaTheorem2 YangMills.KanazawaEndgame YangMills.WilsonAreaLaw
open scoped BigOperators ComplexConjugate

variable {g : GaugeGroup} {l : ℕ+}

/-- **The Wilson loops are bounded by the spin of the holes.** On the public lattice of even side, for every gauge
group with a scalar centre element of order `q ≥ 2`, at every `β ≥ 0`, every rectangle of the plane (`i`, time) other
than the whole plane has `|⟨W(R × T)⟩| ≤ ((d²)^{RT/n²} + 1) ((a/M)²/2)^{RT/n²}`, with `(a/M)² = spinSqAt` the spin of
the time transfer at the torus's own period. -/
theorem wilson_le_spinSq {L : ℕ} (hL : l.val = 2 * L) {β : ℝ} (hβ : 0 ≤ β) {z : g.image} {ω : ℂ}
    (hz : IsScalar z ω) {q : ℕ} [NeZero q] (hq : 1 < q) (hωχ : ω = chi q 1) {i : Axis} (hi : i ≠ timeAxis)
    (y : Site l) (p q' R T : ℕ) (hR : 2 ^ p * R = l.val) (hT : 2 ^ q' * T = l.val) (hpq : 1 ≤ p + q') :
    ‖∫ U, rect U y i timeAxis R T ∂wilsonLaw g l β (coreHaar g)‖
      ≤ (((g.core.repDim : ℝ) ^ 2) ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) + 1)
        * (spinSqAt (G := g.core) (n := l) β / 2) ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) := by
  have hωq := pow_q_of_chi hωχ
  have hW := wilson_le_vortexDeficit hL β hz hq hωχ hi y p q' R T hR hT hpq
  have hΦ := vortexDeficit_le_spinSq (q := q) (G := g.core) (n := l) hβ (z := z) hz.central
    (pow_eq_one_of_scalar hz hωq) ⟨i, hi⟩ 0
  have hΦ0 : 0 ≤ YangMills.TomboulisYaffe.vortexDeficit (G := g.core) (n := l) (q := q) timeAxis β z ⟨i, hi⟩ 0 := by
    rw [vortexDeficit_eq_public β hz hωq hi 0]
    exact public_deficit_nonneg hL β hz hq hωq hi
  exact hW.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hΦ0 hΦ (by positivity)) (by positivity))

end Public

end YangMills.SpinWilson
