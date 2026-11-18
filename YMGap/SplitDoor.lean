import YMGap.FluxSplit
import YMGap.BoxDoor

/-!
# The door from the two halves of the start: the vortex deficit and the no-flux defect (2026-11-18)

Tom, 2026-11-18: "…/rh-lean/literature/papers/2611.00175v1.pdf" (after `FluxSplit.lean`).

## The paper, against the split

*The Hawking–Page transition at weak coupling* (hexagon:2611.00175v1; read here §2, §3.1, §8.2, §10; read in full
§1–§10 on 2026-11-17, PLAN §2 I). On `S³` "electric flux lines that leave a charge have nowhere to end": every
physical state is a singlet, the projection is the average over the holonomy `U` round the time circle,
`Z = ∫ dU Tr(x^H Û)`, and the confined phase is the one in which every winding is massive, `1 − z_n(x) > 0` for all
`n` (the saddle `u_n = 0`, centre symmetric), with `Z = ∏_n (1 − z_n)⁻¹` a gas of words whose free energy falls with
the lowest letter energy. On their torus the two halves of `FluxSplit.doublingDefect_split` are these two things:

* **the flux half**, the mean vortex deficit `Φ = (1/q) Σ_k (1 − Z_twisted/Z)`, is what a torus has and `S³` does
  not (flux round a non-contractible cycle); it is small when the windings round space are massive, the centre
  symmetric phase: the Tomboulis–Yaffe line (`TomboulisYaffe`, `VortexMerge`, `VortexChain`);
* **the no-flux half**, the defect `D₀ = log Z₀(n) − log Z₀(2n)/16` of the states with no flux, is the paper's gas of
  words: the letters line (`TimeDefectRoute.FamilyDominated`, row I1 of PLAN §2 I).

## What is here

* **`FamilySplitStart`** (open): for every simple group, family, `Final` and prefactor `c > 0`, a rate `Δ > 0` such
  that at all large lattices the family's own torus (side `n`, even) has, for some time axis, direction, central
  element of order `q + 1` and sheets: the vortex deficit `Φ(n) ≤ min(½, (c/4) e^{−ΔL})`, `Φ(2n) < 1`, and the no-flux
  defect `D₀(n) ≤ (c/2) e^{−ΔL}`, `L = a · n` the physical side.
* `ratio_le` (`Φ/(1 − Φ) ≤ 2t` when `Φ ≤ min(½, t)`, `t ≥ 0`); **`ownStart_of_split`**: `FamilySplitStart` gives
  `BoxDoor.FamilyOwnStart` (the start cube the whole torus, `k = 0`); **`jointExistenceWithGap_of_split`**: the
  terminal.

## What it does not do

Neither half is proved. The flux half is along one direction (one sheet); the no-flux sector of `FluxSplit` still
holds the flux along the other spatial directions. The existence of a central element of order `q + 1` is asked in
the statement (for `SU(N)` it is `e^{2πi/N}`), not derived from `g.IsSimple`. Nothing here is a step on
`WordLossContraction`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.SplitDoor

open Filter
open YM YM.Lattice YM.Wilson YM.Slice YM.TimeKernel YM.Analysis YangMills.SliceGaussLaw YangMills.FluxSectors
  YangMills.FluxSplit

/-- **The two halves of the start, on the family's own torus (open).** -/
def FamilySplitStart : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∀ c : ℝ, 0 < c → ∃ Δ : ℝ, 0 < Δ ∧
        ∀ᶠ x in o.fuse, ∃ (a : Axis) (i : Flat a) (q : ℕ) (z : g.core.El) (_ : ∀ h, z * h = h * z)
          (hzq : z ^ (q + 1) = 1) (s₁ : Per (C.side x.1 x.2)) (s₂ : Per (2 * C.side x.1 x.2)) (m : ℕ),
          ((C.side x.1 x.2 : ℕ+) : ℕ) = 2 * m + 1 + 1 ∧
          deficit (partition g.core (C.side x.1 x.2) (C.beta x.1 x.2))
              (twisted (q := q + 1) a (C.beta x.1 x.2) z i s₁)
            ≤ min (1 / 2) (c / 4 * Real.exp (-(Δ * (C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ))))) ∧
          deficit (partition g.core (2 * C.side x.1 x.2) (C.beta x.1 x.2))
              (twisted (n := 2 * C.side x.1 x.2) (q := q + 1) a (C.beta x.1 x.2) z i s₂) < 1 ∧
          Real.log (noFlux a (C.beta x.1 x.2) hzq i s₁)
              - Real.log (noFlux (n := 2 * C.side x.1 x.2) a (C.beta x.1 x.2) hzq i s₂) / 16
            ≤ c / 2 * Real.exp (-(Δ * (C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ))))

/-- `Φ/(1 − Φ) ≤ 2t` when `Φ ≤ ½` and `Φ ≤ t`, `t ≥ 0`. -/
lemma ratio_le {Φ t : ℝ} (ht : 0 ≤ t) (h : Φ ≤ min (1 / 2) t) : Φ / (1 - Φ) ≤ 2 * t := by
  have h1 : Φ ≤ 1 / 2 := h.trans (min_le_left _ _)
  have h2 : Φ ≤ t := h.trans (min_le_right _ _)
  rw [div_le_iff₀ (by linarith)]
  rcases le_total t (1 / 2) with h3 | h3
  · nlinarith [mul_nonneg (sub_nonneg.2 h2) (by linarith : (0 : ℝ) ≤ 1 + 2 * t),
      mul_nonneg ht (by linarith : (0 : ℝ) ≤ 1 - 2 * t)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (by linarith : (0 : ℝ) ≤ 1 + 2 * t)]

/-- **The two halves give the start** (`BoxDoor.FamilyOwnStart`), with the whole torus as the start cube. -/
theorem ownStart_of_split (h : FamilySplitStart) : FamilyOwnStart := by
  intro g hg C hm o S F c hc
  obtain ⟨Δ, hΔ, hev⟩ := h g hg C hm o S F c hc
  refine ⟨Δ, hΔ, hev.mono fun x hx => ?_⟩
  obtain ⟨a, i, q, z, hz, hzq, s₁, s₂, m, hn, hΦ₁, hΦ₂, hD₀⟩ := hx
  refine ⟨0, C.side x.1 x.2, 2 * C.side x.1 x.2, ?_, ?_, ?_⟩
  · rw [BlockRoute.W_zero, one_mul]
  · rw [PNat.mul_coe]
    rfl
  · have hβ := TimeDefectRoute.beta_nonneg hm x.1 x.2
    set E := Real.exp (-(Δ * (C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ)))) with hE
    have hE0 : 0 ≤ E := (Real.exp_pos _).le
    have hΦ₁' : deficit (partition g.core (C.side x.1 x.2) (C.beta x.1 x.2))
        (twisted (q := q + 1) a (C.beta x.1 x.2) z i s₁) < 1 :=
      lt_of_le_of_lt (hΦ₁.trans (min_le_left _ _)) (by norm_num)
    have hs := (doublingDefect_split a hβ hz hzq i s₁ s₂ hn hΦ₁' hΦ₂).2
    have hr := ratio_le (by positivity : (0 : ℝ) ≤ c / 4 * E) hΦ₁
    have : c / 2 * E + 2 * (c / 4 * E) = c * E := by ring
    linarith

/-- **The terminal from the two halves of the start.** -/
theorem jointExistenceWithGap_of_split (h : FamilySplitStart) : JointExistenceWithGap :=
  jointExistenceWithGap_of_ownStart (ownStart_of_split h)

end YangMills.SplitDoor
