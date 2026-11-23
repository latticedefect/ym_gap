import YMGap.CompressionDoor
import YMGap.CubicRoute

/-!
# The gap of the transfer at strong coupling, uniform in the volume (2026-11-23)

Tom, 2026-11-23, on the Poincaré inequality of the triple `D·K·D` on the slice (`TripleJoin.SlicePoincare`, the walk
`K` of the links with the pull `D` of the spatial plaquettes): "Yes, attack it".

**`sliceRatio_strong`**: for `18 tanh b₁ < 1` there are `r > 0` and `n₀` such that at every coupling `β ∈ [0, b₁]` and
every spatial side `n ≥ n₀` the time transfer spectra have the ratio `e^{−r}`: a gap of the transfer at fixed strong
coupling with no dependence on the volume. The proof is two lemmas of the record: the flip's base
`CompressionDoor.timeDefect_le_uniform` (the time defect at the torus's own period is at most `K e^{−r n}`, uniformly
on `[0, b₁]`) and `CubicRoute.sliceRatio_of_defect` at the period `M = n` (a defect `4δ ≤ ε < 1` at period `M` gives
the ratio `exp(log ε / M)`). At `ε = 4K e^{−r n}` the ratio is `(4K)^{1/n} e^{−r}`, below `e^{−r/2}` once
`n ≥ 2 |log 4K|/r`.

What this is and is not. Along a family the coupling grows without bound and `FamilySlicePoincare` asks a ratio
below `e^{−Δ a_N}` at the family's own coupling; this theorem is at fixed `β ≤ b₁`, where the pull of the spatial
plaquettes is weak. At any `β > 0` the record's bound for every volume is `TripleJoin.slicePoincare_finite_volume`,
the ratio `1 − e^{−2β·#tiles}`, whose gap falls to `0` as the slice grows: the cost of the pull counted plaquette by
plaquette. Between the two is what is open.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.StrongSlice

open YM YM.Lattice
open YangMills.TimeDefectRoute

variable {g : GaugeGroup}

/-- **At strong coupling the transfer has a gap uniform in the volume.** For `18 tanh b₁ < 1`: one rate `r > 0` and
one side `n₀` with the ratio `e^{−r}` at every coupling in `[0, b₁]` and every side `n ≥ n₀`. -/
theorem sliceRatio_strong {b₁ : ℝ} (hb0 : 0 ≤ b₁) (hb₁ : 18 * Real.tanh b₁ < 1) :
    ∃ r : ℝ, 0 < r ∧ ∃ n₀ : ℕ, ∀ β : ℝ, 0 ≤ β → β ≤ b₁ → ∀ n : Side, n₀ ≤ n.val →
      SliceRatio g.core β n (Real.exp (-r)) := by
  obtain ⟨K, r, hK, hr, hP⟩ := CompressionDoor.timeDefect_le_uniform (g := g) hb0 hb₁
  set L := Real.log (4 * K) with hL
  refine ⟨r / 2, by positivity, ⌈2 * |L| / r⌉₊ + 2, fun β hβ hβb n hn => ?_⟩
  have hn2 : 2 ≤ n.val := by omega
  have hnr : 2 * |L| / r ≤ (n.val : ℝ) := by
    have h1 := Nat.le_ceil (2 * |L| / r)
    have h2 : ((⌈2 * |L| / r⌉₊ : ℕ) : ℝ) + 2 ≤ (n.val : ℝ) := by exact_mod_cast hn
    linarith
  have hrn : 2 * |L| ≤ r * n.val := by
    have := (div_le_iff₀ hr).mp hnr
    linarith
  have hLle : L ≤ |L| := le_abs_self L
  have hL0 : 0 ≤ |L| := abs_nonneg L
  have hn0 : (0 : ℝ) < n.val := by exact_mod_cast n.pos
  -- the defect at the own period, and `ε = 4K e^{−r n}`
  set ε := 4 * K * Real.exp (-(r * n.val)) with hε
  have h4K : Real.exp L = 4 * K := Real.exp_log (by positivity)
  have hεexp : ε = Real.exp (L - r * n.val) := by
    rw [hε, Real.exp_sub, h4K, Real.exp_neg]; ring
  have hε0 : 0 < ε := by rw [hεexp]; exact Real.exp_pos _
  have hε1 : ε < 1 := by
    rw [hεexp, ← Real.exp_zero]
    apply Real.exp_lt_exp.mpr
    nlinarith [n.pos]
  have hδ : 4 * SliceDoubling.defect (G := g.core) (n := n) YM.timeAxis β (n : ℕ) ≤ ε := by
    have := hP β hβ hβb n hn2
    have h' : SliceDoubling.defect (G := g.core) (n := n) YM.timeAxis β (n : ℕ) ≤ K * Real.exp (-(r * n.val)) :=
      this
    rw [hε]; linarith
  have hR := CubicRoute.sliceRatio_of_defect (G := g.core) hβ (M := (n : ℕ)) n.pos hε0 hε1 hδ
  refine sliceRatio_mono hR (Real.exp_le_exp.mpr ?_)
  -- `log ε / n = L/n − r ≤ −r/2`
  rw [hεexp, Real.log_exp]
  have hcast : ((n : ℕ) : ℝ) = (n.val : ℝ) := rfl
  rw [hcast, div_le_iff₀ hn0]
  nlinarith

end YangMills.StrongSlice
