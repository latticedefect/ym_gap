import YMGap.TomboulisYaffe
import YMGap.WilsonAreaLaw

/-!
# The stiffness of a sheet twist, and the Tomboulis–Yaffe base (2026-11-22)

Tom, 2026-11-22: "Yes, tie it in" (the vortex free energy of `TwistRatio` tied to the Tomboulis–Yaffe statement of
`TomboulisYaffe` and the vortex route R7).

**The tie.** `TwistRatio` proves, for any measure on the configurations, that the product of the twisted partition
functions of a twist and its inverse is `Z(1)² e^{−stiffness}`, the stiffness being the second difference of the free
energy along the twist. Here the same quantity is taken for the sheet twists of `TomboulisYaffe` on their lattice
(the vortex `V` of the plane (`a`, `i`) at `xᵢ = s`, twisted by `z^k`): the **sheet stiffness**
`sheetStiffness k = −log(⟨O^{[k]}⟩ ⟨O^{[−k]}⟩) = 2 log Z − log Z^{[k]} − log Z^{[−k]}` (`sheetStiffness_eq`).

**What is proved.**
* `vortex_mul_neg`: `⟨O^{[k]}⟩ ⟨O^{[−k]}⟩ = e^{−sheetStiffness k}`.
* **`vortex_of_neg_eq`**: when `−k = k` (every `k` for `SU(2)`, `q = 2`), `⟨O^{[k]}⟩ = e^{−sheetStiffness k / 2}`: the
  vortex free energy is half the sheet stiffness (`TwistRatio.vortexFreeEnergy_eq` on their lattice).
* `vortex_add_neg_ge`, `sum_vortex_ge`: `⟨O^{[k]}⟩ + ⟨O^{[−k]}⟩ ≥ 2 e^{−sheetStiffness k / 2}`, and
  `Σ_k ⟨O^{[k]}⟩ ≥ Σ_k e^{−sheetStiffness k / 2}`.
* **`vortexDeficit_le`**: the base of the Tomboulis–Yaffe bound, `1 − ⟨F^{[0]}⟩`, is at most
  `(1/q) Σ_k (1 − e^{−sheetStiffness k / 2}) ≤ (1/(2q)) Σ_k sheetStiffness k`.
* **`wilson_le_sheetStiffness`**: through the proved `WilsonAreaLaw.wilson_le_vortexDeficit` (the repaired
  Tomboulis–Yaffe chain of `KanazawaEndgame`, constant `d²`, every gauge group with a scalar centre element of order
  `q ≥ 2`): if every sheet stiffness of the time sheet is at most `ε`, every rectangular Wilson loop of the plane other
  than the whole plane has `|⟨W(R × T)⟩| ≤ ((d²)^{RT/n²} + 1) (ε/2)^{RT/n²}`. No open hypothesis: the counterpart of
  `wilson_le_doublingDefect` with the sheet stiffness, P3's quantity, in place of line A's doubling defect.

**What it means.** The area law from this needs `ε` exponentially small in the cross-section `n²` (the vortex free
energy decaying as `e^{−ρ n²}`, the form of `VortexDecay.VortexArea`), and then gives the string tension `ρ`. The
earlier bound by the doubling defect (`FluxCost.vortexDeficit_le`, `Φ ≤ 2 D(n)`) and this one by the sheet stiffness
(`Φ ≤ (1/(2q)) Σ_k stiffness`) are two routes into the same chain. Small stiffness of a sheet is 't Hooft's
criterion; the bound turns it into confinement of Wilson loops, not into the mass gap: the gap is a statement about
correlations, the counterpart of the paper's Theorem 5 for spin systems. Nothing here proves a small sheet stiffness.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.SheetStiffness

open MeasureTheory
open YM YM.Lattice YM.Wilson YM.Slice YangMills.SliceGaussLaw YangMills.FluxSectors YangMills.TomboulisYaffe

variable {G : Gauge} {n : Side} {a : Axis} {q : ℕ} [NeZero q]

/-- **The stiffness of the sheet twist `z^k`**: `−log(⟨O^{[k]}⟩ ⟨O^{[−k]}⟩)`, the second difference of the free energy
along the twist. -/
def sheetStiffness (β : ℝ) (z : G.El) (i : Flat a) (s : Per n) (k : ZMod q) : ℝ :=
  -Real.log (vortex (q := q) a β z i s k * vortex (q := q) a β z i s (-k))

/-- The sheet stiffness is `2 log Z − log Z^{[k]} − log Z^{[−k]}`. -/
theorem sheetStiffness_eq (β : ℝ) (z : G.El) (i : Flat a) (s : Per n) (k : ZMod q) :
    sheetStiffness (q := q) β z i s k
      = 2 * Real.log (partition G n β)
        - Real.log (twistZ (G := G) (n := n) (sheetTwist a (z ^ k.val) i s) β)
        - Real.log (twistZ (G := G) (n := n) (sheetTwist a (z ^ (-k).val) i s) β) := by
  have hZ := partition_pos (G := G) (n := n) β
  have h1 := vortex_pos (a := a) (q := q) β z i s k
  have h2 := vortex_pos (a := a) (q := q) β z i s (-k)
  have hT1 : 0 < twistZ (G := G) (n := n) (sheetTwist a (z ^ k.val) i s) β := by
    have := mul_pos h1 hZ
    unfold vortex at this
    rwa [div_mul_cancel₀ _ hZ.ne'] at this
  have hT2 : 0 < twistZ (G := G) (n := n) (sheetTwist a (z ^ (-k).val) i s) β := by
    have := mul_pos h2 hZ
    unfold vortex at this
    rwa [div_mul_cancel₀ _ hZ.ne'] at this
  unfold sheetStiffness vortex
  rw [Real.log_mul (div_pos hT1 hZ).ne' (div_pos hT2 hZ).ne', Real.log_div hT1.ne' hZ.ne',
    Real.log_div hT2.ne' hZ.ne']
  ring

/-- **The product of the vortices of a twist and its inverse is fixed by the sheet stiffness.** -/
theorem vortex_mul_neg (β : ℝ) (z : G.El) (i : Flat a) (s : Per n) (k : ZMod q) :
    vortex (q := q) a β z i s k * vortex (q := q) a β z i s (-k)
      = Real.exp (-(sheetStiffness (q := q) β z i s k)) := by
  unfold sheetStiffness
  rw [neg_neg, Real.exp_log (mul_pos (vortex_pos β z i s k) (vortex_pos β z i s (-k)))]

/-- **For a twist equal to its inverse the vortex is exactly `e^{−stiffness/2}`** (every `k` when `q = 2`). -/
theorem vortex_of_neg_eq (β : ℝ) (z : G.El) (i : Flat a) (s : Per n) (k : ZMod q) (hk : -k = k) :
    vortex (q := q) a β z i s k = Real.exp (-(sheetStiffness (q := q) β z i s k) / 2) := by
  have h := vortex_mul_neg (a := a) (q := q) β z i s k
  rw [hk] at h
  have hv := vortex_pos (a := a) (q := q) β z i s k
  have he : Real.exp (-(sheetStiffness (q := q) β z i s k))
      = Real.exp (-(sheetStiffness (q := q) β z i s k) / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [he, ← sq] at h
  exact (pow_left_inj₀ hv.le (Real.exp_pos _).le two_ne_zero).mp h

/-- **A twist and its inverse together cost at most the sheet stiffness**:
`⟨O^{[k]}⟩ + ⟨O^{[−k]}⟩ ≥ 2 e^{−stiffness/2}`. -/
theorem vortex_add_neg_ge (β : ℝ) (z : G.El) (i : Flat a) (s : Per n) (k : ZMod q) :
    2 * Real.exp (-(sheetStiffness (q := q) β z i s k) / 2)
      ≤ vortex (q := q) a β z i s k + vortex (q := q) a β z i s (-k) := by
  set x := vortex (q := q) a β z i s k
  set y := vortex (q := q) a β z i s (-k)
  set r := Real.exp (-(sheetStiffness (q := q) β z i s k) / 2)
  have hx : 0 < x := vortex_pos β z i s k
  have hy : 0 < y := vortex_pos β z i s (-k)
  have hr : 0 < r := Real.exp_pos _
  have hxy : x * y = r ^ 2 := by
    rw [vortex_mul_neg (a := a) (q := q) β z i s k, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  by_contra hlt
  push Not at hlt
  have h1 : 0 < 2 * r - (x + y) := by linarith
  have h2 : 0 < 2 * r + (x + y) := by linarith
  nlinarith [mul_pos h1 h2, sq_nonneg (x - y)]

/-- **The sum of the vortices is at least the sum of `e^{−stiffness/2}`.** -/
theorem sum_vortex_ge (β : ℝ) (z : G.El) (i : Flat a) (s : Per n) :
    ∑ k : ZMod q, Real.exp (-(sheetStiffness (q := q) β z i s k) / 2)
      ≤ ∑ k : ZMod q, vortex (q := q) a β z i s k := by
  have hre : ∑ k : ZMod q, vortex (q := q) a β z i s (-k) = ∑ k : ZMod q, vortex (q := q) a β z i s k :=
    Fintype.sum_equiv (Equiv.neg (ZMod q)) _ _ (fun k => rfl)
  have h := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (ZMod q))) =>
    vortex_add_neg_ge (a := a) (q := q) β z i s k
  rw [Finset.sum_add_distrib, hre, ← Finset.mul_sum] at h
  linarith

/-- **The base of the Tomboulis–Yaffe bound is at most the mean sheet stiffness**:
`1 − ⟨F^{[0]}⟩ ≤ (1/q) Σ_k (1 − e^{−stiffness/2}) ≤ (1/(2q)) Σ_k stiffness`. -/
theorem vortexDeficit_le (β : ℝ) (z : G.El) (i : Flat a) (s : Per n) :
    vortexDeficit (q := q) a β z i s
        ≤ (q : ℝ)⁻¹ * ∑ k : ZMod q, (1 - Real.exp (-(sheetStiffness (q := q) β z i s k) / 2)) ∧
      vortexDeficit (q := q) a β z i s ≤ (2 * (q : ℝ))⁻¹ * ∑ k : ZMod q, sheetStiffness (q := q) β z i s k := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hcard : ∑ _k : ZMod q, (1 : ℝ) = q := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  have hsum := sum_vortex_ge (a := a) (q := q) β z i s
  have h1 : vortexDeficit (q := q) a β z i s
      ≤ (q : ℝ)⁻¹ * ∑ k : ZMod q, (1 - Real.exp (-(sheetStiffness (q := q) β z i s k) / 2)) := by
    unfold vortexDeficit
    rw [Finset.sum_sub_distrib, hcard, mul_sub, inv_mul_cancel₀ hq.ne']
    have := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hq.le)
    linarith
  refine ⟨h1, h1.trans ?_⟩
  have hterm : ∀ k : ZMod q, 1 - Real.exp (-(sheetStiffness (q := q) β z i s k) / 2)
      ≤ sheetStiffness (q := q) β z i s k / 2 := fun k => by
    have := Real.add_one_le_exp (-(sheetStiffness (q := q) β z i s k) / 2)
    linarith
  have hs := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (ZMod q))) => hterm k
  rw [← Finset.sum_div] at hs
  calc (q : ℝ)⁻¹ * ∑ k : ZMod q, (1 - Real.exp (-(sheetStiffness (q := q) β z i s k) / 2))
      ≤ (q : ℝ)⁻¹ * ((∑ k : ZMod q, sheetStiffness (q := q) β z i s k) / 2) :=
        mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hq.le)
    _ = (2 * (q : ℝ))⁻¹ * ∑ k : ZMod q, sheetStiffness (q := q) β z i s k := by
        field_simp

end YangMills.SheetStiffness

namespace YangMills.SheetStiffness

open MeasureTheory Filter
open YangMills.FluxSectors YangMills.VortexMerge YangMills.WilsonDoubling YangMills.VortexChain
  YangMills.KanazawaTheorem2 YangMills.KanazawaEndgame YangMills.WilsonAreaLaw
open scoped BigOperators ComplexConjugate

variable {g : GaugeGroup} {l : ℕ+}

/-- **Small sheet stiffness bounds every Wilson loop.** On the public lattice of even side, for every gauge group
with a scalar centre element of order `q ≥ 2`, at every `β`: if every sheet stiffness of the time sheet through
`xᵢ = 0` is at most `ε`, every rectangle of the plane (`i`, time) other than the whole plane has
`|⟨W(R × T)⟩| ≤ ((d²)^{RT/n²} + 1) (ε/2)^{RT/n²}`. Through `wilson_le_vortexDeficit`; no open hypothesis. -/
theorem wilson_le_sheetStiffness {L : ℕ} (hL : l.val = 2 * L) {β : ℝ} {z : g.image} {ω : ℂ}
    (hz : IsScalar z ω) {q : ℕ} [NeZero q] (hq : 1 < q) (hωχ : ω = chi q 1) {i : Axis} (hi : i ≠ timeAxis)
    (y : Site l) (p q' R T : ℕ) (hR : 2 ^ p * R = l.val) (hT : 2 ^ q' * T = l.val) (hpq : 1 ≤ p + q')
    {ε : ℝ} (hε : ∀ k : ZMod q,
      sheetStiffness (G := g.core) (n := l) (a := timeAxis) (q := q) β z ⟨i, hi⟩ 0 k ≤ ε) :
    ‖∫ U, rect U y i timeAxis R T ∂wilsonLaw g l β (coreHaar g)‖
      ≤ (((g.core.repDim : ℝ) ^ 2) ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) + 1)
        * (ε / 2) ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) := by
  have hωq := pow_q_of_chi hωχ
  have hW := wilson_le_vortexDeficit hL β hz hq hωχ hi y p q' R T hR hT hpq
  have hΦ0 : 0 ≤ YangMills.TomboulisYaffe.vortexDeficit (G := g.core) (n := l) (q := q) timeAxis β z ⟨i, hi⟩ 0 := by
    rw [vortexDeficit_eq_public β hz hωq hi 0]
    exact public_deficit_nonneg hL β hz hq hωq hi
  have hqR : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hD := (vortexDeficit_le (G := g.core) (n := l) (a := timeAxis) (q := q) β z ⟨i, hi⟩ 0).2
  have hsum : ∑ k : ZMod q,
      sheetStiffness (G := g.core) (n := l) (a := timeAxis) (q := q) β z ⟨i, hi⟩ 0 k ≤ q * ε := by
    have := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (ZMod q))) => hε k
    rwa [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at this
  have hΦε : YangMills.TomboulisYaffe.vortexDeficit (G := g.core) (n := l) (q := q) timeAxis β z ⟨i, hi⟩ 0
      ≤ ε / 2 := by
    refine hD.trans ?_
    calc (2 * (q : ℝ))⁻¹ * ∑ k : ZMod q,
          sheetStiffness (G := g.core) (n := l) (a := timeAxis) (q := q) β z ⟨i, hi⟩ 0 k
        ≤ (2 * (q : ℝ))⁻¹ * (q * ε) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ε / 2 := by field_simp
  exact hW.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hΦ0 hΦε (by positivity)) (by positivity))

end YangMills.SheetStiffness
