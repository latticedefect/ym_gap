import YMGap.TorusTwoD
import YMGap.TorusSymmetry

/-!
# The two-sided bound on bond moving, tried: what it can and cannot give the time defect (2026-11-23)

Tom, 2026-11-23: "aren't we compressing blackhole we use th haar in the RH-lean can you try"; "Yes, try it" (to the
two-sided bound on bond moving at their couplings). The Migdal–Kadanoff laboratory (`scratch_mkflow`) compresses
their weight to Haar from every coupling, in `4β − 2` steps, with the exponent of asymptotic freedom. Bond moving is
bounded by reflection positivity from one side only. The question here is what a two-sided bound would give the time
defect: the input of the compression door being built the same day (`CompressionDoor.CompressionAt`,
`P_β(2n) ≤ P_{Rβ}(n)`).

**1. Exact compression keeps the time defect: the normalizations cancel.**
* **`D_add_vol`**: a doubling defect does not see a free energy per site: `D (L + c·vol) i x = D L i x`, because
  doubling one period doubles the volume.
* So an exact blocking, whose effective action differs from the fine one by a constant per site, leaves every time
  defect unchanged. That is `CompressionAt` with equality.
* **In two dimensions it is a theorem** (`TorusTwoD.P_compress`, `P_compressN`, `q_compressN`). The time defect at
  side `2ᵏ L` is that of the `k` times compressed weights `a_j^{4ᵏ}` at side `L`, and those fall to Haar like
  `q^{4ᵏ}`. Compression to the base, exactly.

**2. Two-sided bounds of one shape: the slack is the volume.**
* **`D_le_of_sandwich`**: if `G + c₂·vol ≤ L ≤ G + c₁·vol` on every box, the bound this gives on the doubling defect is
  `D G + 2(c₁ − c₂)·vol x`.
* **`D_sandwich_sharp`**: nothing better follows from the sandwich alone. Some `L` meets both bounds and attains the
  slack.
* **`wilson_slack`**: on their cubic torus of side `n`, the time defect at its own period is bounded only up to
  `2(c₁ − c₂)·n⁴`.

**What it says.** A two-sided bond-moving bound is a sandwich of this kind: the fine partition function between two
blocked ones whose free energies per site differ by `c₁ − c₂`. The time defect is an order-one second difference of
the free energy. So the sandwich controls it only if the two normalizations agree to `O(n⁻⁴)` on the boxes `n⁴` and
`n³ × 2n`. That is a statement about finite-size corrections being exponentially small, which is the gap itself.

Tomboulis's 2007 interpolation makes the fine partition function equal to the blocked one at some parameter `α*`.
The parameter depends on the box, so the two boxes of the time defect may get different `α*`, that is `c₁ ≠ c₂`.
This is, as I recall, the gap Ito and Seiler pointed out, here in the record's own quantity. Two-sided bond moving
alone cannot give `CompressionAt`. The compression has to be carried by an exact (or ratio-exact) effective action,
which is the renormalisation group of `CompressionDoor`, open.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.BondMoving

open YangMills.TraceDoublingFour

/-- The volume of a box with four periods. -/
def vol (x : Fin 4 → ℕ) : ℝ := ∏ j, (x j : ℝ)

lemma vol_nonneg (x : Fin 4 → ℕ) : 0 ≤ vol x := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _

lemma vol_update_two (x : Fin 4 → ℕ) (i : Fin 4) : vol (Function.update x i (2 * x i)) = 2 * vol x := by
  unfold vol
  rw [Fin.prod_univ_four, Fin.prod_univ_four]
  fin_cases i <;> simp <;> ring

/-- **A doubling defect does not see a free energy per site.** -/
theorem D_add_vol (L : (Fin 4 → ℕ) → ℝ) (c : ℝ) (i : Fin 4) (x : Fin 4 → ℕ) :
    D (fun y => L y + c * vol y) i x = D L i x := by
  unfold D
  dsimp only
  rw [vol_update_two]
  ring

/-- **Two-sided bounds of one shape and two normalizations**: the bound they give on the doubling defect carries the
slack `2 (c₁ − c₂) vol x`. -/
theorem D_le_of_sandwich {L G : (Fin 4 → ℕ) → ℝ} {c₁ c₂ : ℝ} (hlo : ∀ y, G y + c₂ * vol y ≤ L y)
    (hhi : ∀ y, L y ≤ G y + c₁ * vol y) (i : Fin 4) (x : Fin 4 → ℕ) :
    D L i x ≤ D G i x + 2 * (c₁ - c₂) * vol x := by
  unfold D
  have h1 := hhi x
  have h2 := hlo (Function.update x i (2 * x i))
  rw [vol_update_two] at h2
  linarith

/-- **Nothing better follows from the sandwich alone**: some `L` between the two bounds attains the slack. -/
theorem D_sandwich_sharp (G : (Fin 4 → ℕ) → ℝ) {c₁ c₂ : ℝ} (hc : c₂ ≤ c₁) (i : Fin 4) (x : Fin 4 → ℕ)
    (hx : 0 < x i) :
    ∃ L : (Fin 4 → ℕ) → ℝ, (∀ y, G y + c₂ * vol y ≤ L y) ∧ (∀ y, L y ≤ G y + c₁ * vol y) ∧
      D L i x = D G i x + 2 * (c₁ - c₂) * vol x := by
  classical
  refine ⟨fun y => if y = x then G y + c₁ * vol y else G y + c₂ * vol y, fun y => ?_, fun y => ?_, ?_⟩
  · have := vol_nonneg y
    dsimp only
    split_ifs
    · nlinarith
    · exact le_rfl
  · have := vol_nonneg y
    dsimp only
    split_ifs
    · exact le_rfl
    · nlinarith
  · have hne : Function.update x i (2 * x i) ≠ x := by
      intro h
      have := congrFun h i
      rw [Function.update_self] at this
      omega
    unfold D
    dsimp only
    rw [if_pos rfl, if_neg hne, vol_update_two]
    ring

lemma vol_box (N m : ℕ) : vol (CubicRoute.box N m) = (N : ℝ) * (m : ℝ) ^ 3 := by
  unfold vol CubicRoute.box
  rw [Fin.prod_univ_four]
  simp
  ring

/-- **On their tori**: two-sided bounds of one shape whose free energies per site differ by `c₁ − c₂` bound the time
defect at the own period of the cube of side `n` only up to `2 (c₁ − c₂) n⁴`. -/
theorem wilson_slack (G : YM.Gauge) (β : ℝ) {Gb : (Fin 4 → ℕ) → ℝ} {c₁ c₂ : ℝ}
    (hlo : ∀ y, Gb y + c₂ * vol y ≤ TorusExtension.torusL G β y)
    (hhi : ∀ y, TorusExtension.torusL G β y ≤ Gb y + c₁ * vol y) (n : ℕ) :
    TorusSymmetry.timeDefect G β (CubicRoute.box n n)
      ≤ D Gb 0 (CubicRoute.box n n) + 2 * (c₁ - c₂) * (n : ℝ) ^ 4 := by
  have h := D_le_of_sandwich hlo hhi 0 (CubicRoute.box n n)
  rw [vol_box] at h
  have e : (n : ℝ) * (n : ℝ) ^ 3 = (n : ℝ) ^ 4 := by ring
  rw [e] at h
  exact h

end YangMills.BondMoving
