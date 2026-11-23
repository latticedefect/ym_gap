import YMGap.TorusExtension

/-!
# The half-step block map on their torus: octahedral down to tetrahedral (2026-11-23)

Tom, 2026-11-23: "look you need to use the ward identity, a tweak born rules, the phi fields, and th ekrien index.. we
have the greometry but this is futher compression from the octahedral down to the tetrahedreal the unfolding and the
sheet swaps is giving this"; "Yes, build it". PLAN §2 G, G11: a Hecke step is a sum over the sublattices `αΛ`, with
`α` a quaternion of norm `q`, and the submission's block step is two half-steps `α` then `ᾱ`. `HalfBlockKernel`
(2026-11-15) has a deterministic half-step block map for any `α` on the infinite lattice `ℤ⁴`. Its "not here" lists
the periodic lattice, a measure and a contraction. This file builds the half-step `α = 1 + i` on their torus with four
periods, with the coarse lattice as one sheet of the fine torus and the half-stepped law. The contraction is not built
here either.

**The geometry.** With `ℤ⁴` read as the Lipschitz quaternions, left multiplication by `α = 1 + i` sends
`(p, q, r, s)` to `(p − q, p + q, r − s, r + s)`. Its image `αℤ⁴` is the index-4 sublattice
`{a ≡ b, c ≡ d mod 2}`, with steps
* `v₀ = e₀ + e₁ = α·1`, `v₁ = −e₀ + e₁ = α·i`, `v₂ = e₂ + e₃ = α·j`, `v₃ = −e₂ + e₃ = α·k` (`v`).

These are the diagonals of the plaquettes in the planes `(0, 1)` and `(2, 3)`: a dilation by `√2` and a turn by 45°.
Two half-steps make the doubling, `ᾱα = 2`. Read through the record's unit groups, this is the passage from the
octahedral side (the eight Lipschitz units `Q₈`, the cubic frame) to the tetrahedral side (the 24 Hurwitz units `2T`,
the `D₄` roots).

**What is here.**
* `halfStep U`: the half-step link along `v_μ` is the holonomy of the two fine links around the plaquette:
  `U(s, 0)·U(s + e₀, 1)` along `v₀`, and `U(s − e₀, 0)⁻¹·U(s − e₀, 1)` along `v₁`, and likewise in the plane `(2, 3)`.
* **`halfStep_gauge`**: the map is gauge covariant. A fine gauge transformation acts on the half-step links as the
  transformation at their two ends. The middle site cancels, so the fine gauge freedom off the half-step lattice is
  integrated out exactly.
* `hface`, **`hface_gauge`**, **`price_hface_gauge`**: a half-step plaquette is a fine Wilson loop of eight links.
  Under every fine gauge transformation it is conjugated, so its price is gauge invariant. **`hEnergy_gauge`**: the
  half-step Wilson energy is gauge invariant.
* **The sheets** (`sheet`, periods even): the two parities `a + b`, `c + d` mod 2.
  * **`sheet_v`**: the half-step steps keep the sheet, so the half-step lattice is one sheet.
  * **`sheet_swap₀`**, `sheet_swap₂`: one fine unit step swaps the sheet. These are the sheet swaps, and the four
    sheets are the four cosets of `αℤ⁴`.
* `halfLaw μ`: the half-stepped law, the image of a fine law under the map. `integral_halfLaw`: a half-step observable
  has the same mean under it as its pull-back under the fine law. The block is exact for every observable of the
  half-step links.

**What it does not give.** The half-stepped Wilson law is a law on the half-step lattice, but its action is not the
Wilson action at a blocked coupling. A half-step plaquette is a loop of eight fine links, and the fine plaquettes
between half-step links are integrated out. So this is the block map, not a contraction. What the record's doors (the
Krein pencil, the Hecke step, the Ward and Grassmann forms, `PLAN` §2 G) need from it is that each half-step
contracts, uniformly, at their weak coupling. That is the open step, unchanged (`BondMoving`, `VacuumExponent`,
`CompressionDoor`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.HalfStepKernel

open MeasureTheory
open YM YM.Lattice YangMills.TorusLattice

variable {G : Gauge} {x : Axis → Side}

/-- **The steps of the half-step lattice** `(1 + i)ℤ⁴`: `e₀ + e₁`, `−e₀ + e₁`, `e₂ + e₃`, `−e₂ + e₃`. -/
def v (x : Axis → Side) : Axis → XSite x :=
  ![xstep x 0 + xstep x 1, -xstep x 0 + xstep x 1, xstep x 2 + xstep x 3, -xstep x 2 + xstep x 3]

/-- The four half-step links at a site, one per step `v_μ`. -/
def hlink (U : XConfig G x) : Axis → XSite x → G.El :=
  ![fun s => U (s, 0) * U (s + xstep x 0, 1),
    fun s => (U (s - xstep x 0, 0))⁻¹ * U (s - xstep x 0, 1),
    fun s => U (s, 2) * U (s + xstep x 2, 3),
    fun s => (U (s - xstep x 2, 2))⁻¹ * U (s - xstep x 2, 3)]

/-- **The half-step map**: the link along `v_μ` is the holonomy of two fine links round a plaquette. -/
def halfStep (U : XConfig G x) : XConfig G x := fun p => hlink U p.2 p.1

/-- A fine gauge transformation. -/
def gauge (g : XSite x → G.El) (U : XConfig G x) : XConfig G x :=
  fun p => g p.1 * U p * (g (p.1 + xstep x p.2))⁻¹

lemma axis_cases (μ : Axis) : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by
  fin_cases μ <;> simp

/-- **The half-step map is gauge covariant**: a fine gauge transformation acts on the half-step links as the
transformation at their two ends; the middle site cancels. -/
theorem halfStep_gauge (g : XSite x → G.El) (U : XConfig G x) (s : XSite x) (μ : Axis) :
    halfStep (gauge g U) (s, μ) = g s * halfStep U (s, μ) * (g (s + v x μ))⁻¹ := by
  rcases axis_cases μ with rfl | rfl | rfl | rfl
  · show g s * U (s, 0) * (g (s + xstep x 0))⁻¹ *
        (g (s + xstep x 0) * U (s + xstep x 0, 1) * (g (s + xstep x 0 + xstep x 1))⁻¹)
      = g s * (U (s, 0) * U (s + xstep x 0, 1)) * (g (s + (xstep x 0 + xstep x 1)))⁻¹
    rw [show s + (xstep x 0 + xstep x 1) = s + xstep x 0 + xstep x 1 by abel]
    group
  · show (g (s - xstep x 0) * U (s - xstep x 0, 0) * (g (s - xstep x 0 + xstep x 0))⁻¹)⁻¹ *
        (g (s - xstep x 0) * U (s - xstep x 0, 1) * (g (s - xstep x 0 + xstep x 1))⁻¹)
      = g s * ((U (s - xstep x 0, 0))⁻¹ * U (s - xstep x 0, 1)) * (g (s + (-xstep x 0 + xstep x 1)))⁻¹
    rw [show s - xstep x 0 + xstep x 0 = s by abel,
      show s + (-xstep x 0 + xstep x 1) = s - xstep x 0 + xstep x 1 by abel]
    group
  · show g s * U (s, 2) * (g (s + xstep x 2))⁻¹ *
        (g (s + xstep x 2) * U (s + xstep x 2, 3) * (g (s + xstep x 2 + xstep x 3))⁻¹)
      = g s * (U (s, 2) * U (s + xstep x 2, 3)) * (g (s + (xstep x 2 + xstep x 3)))⁻¹
    rw [show s + (xstep x 2 + xstep x 3) = s + xstep x 2 + xstep x 3 by abel]
    group
  · show (g (s - xstep x 2) * U (s - xstep x 2, 2) * (g (s - xstep x 2 + xstep x 2))⁻¹)⁻¹ *
        (g (s - xstep x 2) * U (s - xstep x 2, 3) * (g (s - xstep x 2 + xstep x 3))⁻¹)
      = g s * ((U (s - xstep x 2, 2))⁻¹ * U (s - xstep x 2, 3)) * (g (s + (-xstep x 2 + xstep x 3)))⁻¹
    rw [show s - xstep x 2 + xstep x 2 = s by abel,
      show s + (-xstep x 2 + xstep x 3) = s - xstep x 2 + xstep x 3 by abel]
    group

/-- **The half-step plaquette** at `s` in the plane `(μ, ν)`: a loop of eight fine links. -/
def hface (U : XConfig G x) (s : XSite x) (μ ν : Axis) : G.El :=
  halfStep U (s, μ) * halfStep U (s + v x μ, ν) * (halfStep U (s + v x ν, μ))⁻¹ * (halfStep U (s, ν))⁻¹

/-- **A half-step plaquette is conjugated by every fine gauge transformation.** -/
theorem hface_gauge (g : XSite x → G.El) (U : XConfig G x) (s : XSite x) (μ ν : Axis) :
    hface (gauge g U) s μ ν = g s * hface U s μ ν * (g s)⁻¹ := by
  unfold hface
  rw [halfStep_gauge, halfStep_gauge, halfStep_gauge, halfStep_gauge,
    show s + v x μ + v x ν = s + v x ν + v x μ by abel]
  group

/-- **Its price is gauge invariant.** -/
theorem price_hface_gauge (g : XSite x → G.El) (U : XConfig G x) (s : XSite x) (μ ν : Axis) :
    G.price (hface (gauge g U) s μ ν) = G.price (hface U s μ ν) := by
  rw [hface_gauge, G.price_conj]

/-- **The half-step Wilson energy** over a set `C` of half-step sites (one sheet). -/
def hEnergy (C : Finset (XSite x)) (U : XConfig G x) : ℝ :=
  ∑ s ∈ C, ∑ p : AxPair, G.price (hface U s p.val.1 p.val.2)

/-- **The half-step Wilson energy is gauge invariant.** -/
theorem hEnergy_gauge (C : Finset (XSite x)) (g : XSite x → G.El) (U : XConfig G x) :
    hEnergy C (gauge g U) = hEnergy C U := by
  unfold hEnergy
  simp only [price_hface_gauge]

/-! ## The sheets -/

section Sheets

variable (hx : ∀ i, 2 ∣ ((x i : ℕ+) : ℕ))

/-- The parity of one coordinate, for an even period. -/
def par (i : Axis) : Per (x i) →+* ZMod 2 := ZMod.castHom (hx i) (ZMod 2)

/-- **The sheet** of a site: the parities of `a + b` and `c + d`. The half-step lattice is the sheet `(0, 0)`. -/
def sheet (s : XSite x) : ZMod 2 × ZMod 2 := (par hx 0 (s 0) + par hx 1 (s 1), par hx 2 (s 2) + par hx 3 (s 3))

lemma par_xstep (i j : Axis) : par hx i (xstep x j i) = if i = j then 1 else 0 := by
  unfold xstep
  by_cases h : i = j
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, map_zero, if_neg h]

lemma sheet_add (s t : XSite x) : sheet hx (s + t) = sheet hx s + sheet hx t := by
  unfold sheet
  simp only [Pi.add_apply, map_add, Prod.mk_add_mk]
  ext <;> ring

lemma sheet_xstep (j : Axis) : sheet hx (xstep x j) =
    ((if (0 : Axis) = j then 1 else 0) + (if (1 : Axis) = j then 1 else 0),
     (if (2 : Axis) = j then 1 else 0) + (if (3 : Axis) = j then 1 else 0)) := by
  unfold sheet
  rw [par_xstep, par_xstep, par_xstep, par_xstep]

lemma sheet_neg (s : XSite x) : sheet hx (-s) = -sheet hx s := by
  unfold sheet
  simp only [Pi.neg_apply, map_neg, Prod.neg_mk]
  ext <;> ring

/-- **The half-step steps keep the sheet.** -/
theorem sheet_v (s : XSite x) (μ : Axis) : sheet hx (s + v x μ) = sheet hx s := by
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [sheet_add]
  rcases axis_cases μ with rfl | rfl | rfl | rfl
  · show sheet hx s + sheet hx (xstep x 0 + xstep x 1) = sheet hx s
    rw [sheet_add, sheet_xstep, sheet_xstep]
    simp only [Prod.mk_add_mk]
    ext <;> simp (config := { decide := true }) [h2]
  · show sheet hx s + sheet hx (-xstep x 0 + xstep x 1) = sheet hx s
    rw [sheet_add, sheet_neg, sheet_xstep, sheet_xstep]
    simp only [Prod.neg_mk, Prod.mk_add_mk]
    ext <;> simp (config := { decide := true }) [h2]
  · show sheet hx s + sheet hx (xstep x 2 + xstep x 3) = sheet hx s
    rw [sheet_add, sheet_xstep, sheet_xstep]
    simp only [Prod.mk_add_mk]
    ext <;> simp (config := { decide := true }) [h2]
  · show sheet hx s + sheet hx (-xstep x 2 + xstep x 3) = sheet hx s
    rw [sheet_add, sheet_neg, sheet_xstep, sheet_xstep]
    simp only [Prod.neg_mk, Prod.mk_add_mk]
    ext <;> simp (config := { decide := true }) [h2]

/-- **One fine unit step along `e₀` swaps the first sheet.** -/
theorem sheet_swap₀ (s : XSite x) : sheet hx (s + xstep x 0) = sheet hx s + (1, 0) := by
  rw [sheet_add, sheet_xstep]
  congr 1

/-- **One fine unit step along `e₂` swaps the second sheet.** -/
theorem sheet_swap₂ (s : XSite x) : sheet hx (s + xstep x 2) = sheet hx s + (0, 1) := by
  rw [sheet_add, sheet_xstep]
  congr 1

end Sheets

/-! ## The half-stepped law -/

lemma continuous_halfStep : Continuous (halfStep (G := G) (x := x)) := by
  refine continuous_pi fun p => ?_
  rcases axis_cases p.2 with h | h | h | h <;>
  · show Continuous fun U : XConfig G x => hlink U p.2 p.1
    rw [h]
    unfold hlink
    fun_prop

/-- **The half-stepped law**: the image of a fine law under the half-step map. -/
def halfLaw (μ : Measure (XConfig G x)) : Measure (XConfig G x) := μ.map halfStep

/-- **The block is exact for half-step observables**: their mean under the half-stepped law is the mean of their
pull-back under the fine law. -/
theorem integral_halfLaw (μ : Measure (XConfig G x)) {F : XConfig G x → ℝ} (hF : Continuous F) :
    ∫ U, F U ∂(halfLaw μ) = ∫ U, F (halfStep U) ∂μ :=
  integral_map continuous_halfStep.aemeasurable hF.aestronglyMeasurable

end YangMills.HalfStepKernel
