import YMGap.StrongWitness
import YMGap.RectangleSpans

/-!
# Confinement at strong coupling, part 2, stage two: the witnesses of a rectangle have its area (2026-11-22)

Tom, 2026-11-22: "we know the area law for teh RXt and we have the torus on the vertexs", then "yeah where you were
going before". Stage one (`StrongWitness.wilson_le_connected`) bounds every closed loop by its connected witnesses,
`|⟨W(γ)⟩| ≤ Σ_{A ∈ connectedWitness q γ} (e^{2β} − 1)^{|A|}`. Here the loop is the boundary of the `R × T`
rectangle (`RectangleSpans.rect`), and every witness has at least the rectangle's area in plaquettes.

**The argument.** A witness `A` carries a chain `m` mod `q`, supported in `A`, with boundary the rectangle
(`Bounds`): `Σ_p m_p (δk)_p ≡ ⟨k, rect⟩ (mod q)` for every integer field `k` on the links. If `|A| < R · min(T, l − T)`,
the strips of `RectangleSpans.spans_rect` give a `k` whose coboundary vanishes on all of `A` and whose pairing with
the rectangle is `−1`. The left side is then `0`, so `q ∣ −1`, which is false. (`spans_rect` is stated for a complex
`ω ≠ 1`; `ω = e^{2πi/q}`, a primitive `q`-th root, turns its conclusion `ω^{⟨k, rect⟩} ≠ 1` into `q ∤ ⟨k, rect⟩`.)

**What is proved.**
* **`area_le_card`**: every `A ∈ connectedWitness q (rect l R T)` has `R · min(T, l − T) ≤ |A|`, for `R ≤ l`, `T < l`.
* **`wilson_rect_le_area`**: `|⟨W(R × T)⟩| ≤ Σ_{A ∈ connectedWitness, |A| ≥ R · min(T, l − T)} (e^{2β} − 1)^{|A|}`.

**What is left.** The number of witnesses of each size (stage three, a lattice-animal count), which turns this sum
into `C^{R + T} (c (e^{2β} − 1))^{R T}`, uniform in the side `l`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.StrongConfinement

open MeasureTheory
open scoped BigOperators

variable {g : GaugeGroup} {l : ℕ+}

section Area

variable (q : ℕ) [Fact q.Prime]

/-- **Every witness of the rectangle has at least its area**: `R · min(T, l − T) ≤ |A|` for every
`A ∈ connectedWitness q (rect l R T)`. -/
theorem area_le_card {R T : ℕ} (hR : R ≤ l.val) (hT : T < l.val) {A : Finset (Site l × Directions)}
    (hA : A ∈ connectedWitness (l := l) q (rect l R T)) : R * min T (l.val - T) ≤ A.card := by
  classical
  by_contra h
  rw [not_le] at h
  have hq : 1 < q := (Fact.out : q.Prime).one_lt
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / q)) q :=
    Complex.isPrimitiveRoot_exp q (by omega)
  obtain ⟨k, hk1, hk0⟩ := spans_rect (l := l) (hζ.ne_one hq) hR hT A.card h
    (fun i => (A.equivFin.symm i).val)
  rw [connectedWitness, Finset.mem_filter] at hA
  obtain ⟨-, -, m, hmA, hm⟩ := hA
  have h0 : ((linkPairing k (rect l R T) : ℤ) : ZMod q) = 0 := by
    rw [← hm k]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hp : p ∈ A
    · have hc : plaqCoboundary k p = 0 := by simpa using hk0 (A.equivFin ⟨p, hp⟩)
      rw [hc, Int.cast_zero, mul_zero]
    · rw [hmA p hp, zero_mul]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  exact hk1 ((hζ.zpow_eq_one_iff_dvd _).mpr h0)

/-- **The rectangle is bounded by its witnesses of at least its area**: at strong coupling,
`|⟨W(R × T)⟩| ≤ Σ_{A ∈ connectedWitness, |A| ≥ R · min(T, l − T)} (e^{2β} − 1)^{|A|}`, for every gauge group with a
scalar centre element of prime order `q` whose phase is a primitive `q`-th root of unity. -/
theorem wilson_rect_le_area (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    {β : ℝ} (hβ : 0 < β) {z : g.image} {ω : ℂ} (hz : IsScalar z ω) (hzq : z ^ q = 1)
    (hω : ∀ j : ℤ, ω ^ j = 1 → (q : ℤ) ∣ j) {R T : ℕ} (hR : R ≤ l.val) (hT : T < l.val) :
    ‖∫ U, wilsonLoop U (rect l R T) ∂wilsonLaw g l β haar‖
      ≤ ∑ A ∈ (connectedWitness (l := l) q (rect l R T)).filter (fun A => R * min T (l.val - T) ≤ A.card),
          (Real.exp (2 * β) - 1) ^ A.card := by
  rw [Finset.filter_true_of_mem fun A hA => area_le_card q hR hT hA]
  exact wilson_le_connected q haar hβ hz hzq hω _

end Area

end YangMills.StrongConfinement
