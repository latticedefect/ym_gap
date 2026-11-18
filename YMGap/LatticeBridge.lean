import YMGap.FluxSectors
import YMGap.TwistedTrace
import WilsonBridge

/-!
# The public lattice and theirs are one: the twisted partition function as a trace (2026-11-18)

Tom, 2026-11-18: "they should be the same things the YM and ours we can connect them".

They are the same. Their `WilsonBridge.lean` (a top-level file of the submission, not ours) defines
`GaugeGroup.core g = ⟨g.n, g.image, g.imageClosed⟩`, so that `YangMills.Configuration g l` and `YM.Wilson.Config g.core l`
are the same type, and proves `energy_eq : wilsonEnergy U = YM.Wilson.energy U` and
`law_eq : wilsonLaw g l β g.core.probHaar = YM.Wilson.law g.core l β`. This file carries the twist across.

## What is here

* `faceValue_eq`: their face value is the public plaquette.
* **`twistedEnergy_eq`**: for a scalar `z = ω · 1`, the public twisted energy with the integer twist `n`
  (`TwistedTrace.twistedEnergy`) is `FluxSectors.twEnergy` with the twist `z^{n f}` on every face.
* **`twistedPartition_eq_twistZ`**: so the public twisted partition function (`TwistedTrace.twistedPartition`, with
  their Haar measure) is `FluxSectors.twistZ`.
* `sheetInt`: the sheet of `FluxSectors.sheetTwist` as an integer twist (`k` on the plaquettes of the sheet oriented
  (`a`, `i`), `−k` oriented (`i`, `a`)); `zpow_sheetInt`.
* **`twistedPartition_sheet_eq_twTrace`**: on the cubic torus of side `N + 1`, the public twisted partition function
  with the sheet twist is `Tr(κᵏ K^{N+1})`, the twisted trace of their transfer kernel. This is plan item C1 on the
  public specification's lattice.
* **`abs_twistedPartition_sheet_le`**: `|Z_twisted| ≤ Z` for the public twisted partition function, at every even
  side.

## What it gives next

With `law_eq`, the reflection positivity of the public lattice (`reflection_positive_wilsonLaw`, the time reflection,
for every bounded observable of the closed half, gauge invariant or not) is a statement about their law, and their
`YM.Slice.reflected_positive` (every axis, gauge-invariant observables strictly inside a half) is one about the public
law. The Tomboulis–Yaffe doubling (`TomboulisYaffe.lean`) can use the first in time and, through the axis symmetry of
the energy (`YM.Wilson.energy_pull`), in space. Not done here.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.LatticeBridge

open MeasureTheory YM.Lattice YangMills.FluxSectors
open scoped BigOperators

variable {g : GaugeGroup} {l : ℕ+}

/-- Their face value is the public plaquette. -/
lemma faceValue_eq (U : YM.Wilson.Config g.core l) (p : Face (Per l)) :
    YM.Lattice.faceValue U p = (plaquette (g := g) U p.1 p.2.val.1 p.2.val.2 : g.core.El) := by
  simp only [YM.Lattice.faceValue, YM.Lattice.square, YM.Lattice.travel, Step.pos_read, Step.neg_read,
    Step.vec_neg, Step.vec_pos, mul_one, plaquette, step]
  congr 4 <;> abel_nf

/-- **The public twisted energy is their energy with the twist `z^n` on the faces.** -/
theorem twistedEnergy_eq {z : g.image} {ω : ℂ} (hz : IsScalar z ω) (n : Site l × Directions → ℤ)
    (U : Configuration g l) :
    twistedEnergy ω n U = twEnergy (G := g.core) (n := l) (fun p => z ^ n p) U := by
  unfold twistedEnergy twEnergy
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [faceValue_eq]
  unfold wilsonLoop
  rw [holonomy_square]
  have key : (YM.Gauge.mat g.core (z ^ n p * plaquette U p.1 p.2.val.1 p.2.val.2)).trace
      = ω ^ n p * (plaquette U p.1 p.2.val.1 p.2.val.2).val.val.trace :=
    (hz.zpow (n p)).trace_mul _
  have hd : ((g.core.repDim : ℕ) : ℝ) = ((g.n + 1 : ℕ) : ℝ) := rfl
  unfold YM.Gauge.price
  erw [key, hd, ← mul_div_assoc]
  congr 1
  rw [show ((g.n + 1 : ℕ) : ℂ) = (((g.n + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re]

/-- **The public twisted partition function is their twisted partition function.** -/
theorem twistedPartition_eq_twistZ (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω)
    (n : Site l × Directions → ℤ) :
    twistedPartition (l := l) β g.core.probHaar ω n = twistZ (G := g.core) (n := l) (fun p => z ^ n p) β := by
  unfold twistedPartition twistZ YM.Wilson.prior
  simp_rw [twistedEnergy_eq hz n]
  rfl

variable (a : Axis)

/-- The sheet of `FluxSectors.sheetTwist` as an integer twist of the public lattice. -/
def sheetInt (k : ℕ) (i : YM.Slice.Flat a) (s : ZMod l.val) (p : Site l × Directions) : ℤ :=
  if p.1 a = -1 ∧ p.1 i.val = s then
    (if p.2.val = (i.val, a) then -(k : ℤ) else if p.2.val = (a, i.val) then (k : ℤ) else 0)
  else 0

lemma zpow_sheetInt (z : g.image) (k : ℕ) (i : YM.Slice.Flat a) (s : ZMod l.val) :
    (fun p => z ^ sheetInt a k i s p) = sheetTwist (G := g.core) (n := l) a (z ^ k) i s := by
  funext p
  unfold sheetInt sheetTwist
  split_ifs <;> simp [zpow_neg, zpow_natCast] <;> rfl

/-- **The public twisted partition function with the sheet twist is the twisted trace of their kernel** (plan item C1
on the public lattice): on the cubic torus of side `N + 1`, `Z_twisted = Tr(κᵏ K^{N+1})`. -/
theorem twistedPartition_sheet_eq_twTrace (β : ℝ) {q : ℕ} [NeZero q] {z : g.image} {ω : ℂ} (hz : IsScalar z ω)
    (hzq : z ^ q = 1) (i : YM.Slice.Flat a) (s : ZMod l.val) (k : ZMod q) {N : ℕ} (hN : (l : ℕ) = N + 1) :
    (twistedPartition (l := l) β g.core.probHaar ω (sheetInt a k.val i s) : ℂ)
      = twTrace (YM.Slice.trans l g.core a) (YM.Slice.heat a β)
          ((centreTwists (G := g.core) a hzq i s).act k) N := by
  rw [twistedPartition_eq_twistZ β hz, zpow_sheetInt]
  exact twistZ_eq_twTrace a β hz.central hzq i s k hN

/-- **`|Z_twisted| ≤ Z` on the public lattice**, for the sheet twist, at every even side. -/
theorem abs_twistedPartition_sheet_le {β : ℝ} (hβ : 0 ≤ β) {q : ℕ} [NeZero q] {z : g.image} {ω : ℂ}
    (hz : IsScalar z ω) (hzq : z ^ q = 1) (i : YM.Slice.Flat a) (s : ZMod l.val) (k : ZMod q) {m : ℕ}
    (hn : (l : ℕ) = 2 * m + 1 + 1) :
    |twistedPartition (l := l) β g.core.probHaar ω (sheetInt a k.val i s)|
      ≤ twistedPartition (l := l) β g.core.probHaar ω 0 := by
  rw [twistedPartition_eq_twistZ β hz, zpow_sheetInt, twistedPartition_eq_twistZ β hz]
  have h1 := abs_twistZ_le (G := g.core) (n := l) (z := z) a hβ hz.central hzq i s k hn
  have h2 := twistZ_one (G := g.core) (n := l) β
  convert h1 using 1
  · rfl
  · rw [← h2]
    congr 1

end YangMills.LatticeBridge
