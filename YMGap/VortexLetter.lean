import YMGap.PlaquetteAngle

/-!
# The vortex area law is the area letter on the twist's sheet (2026-11-18)

Tom, 2026-11-18: "VortexArea is the area letter on the twist's sheet. YES prove"; "don't assume anything about string
tension.. chase the math and test".

## What is here

* `VortexAreaLetter`, **`vortexArea_iff_letter`**: `VortexDecay.VortexArea` (`Φ ≤ K e^{−ρL²}`) is exactly the area
  letter on the twist's sheet, `Φ ≤ K · areaLetter(tensionLetter ρ a, n · n)`: the tension letter of `PlaquetteAngle`
  (`e^{−ρa²/4}`, whose fourth power is `e^{−ρa²}`, `tensionLetter_pow_four`) once for each of the `n²` plaquettes of the
  cross-section `(i, time)` of the twist. It is the twist's counterpart of `PlaquetteAngle.familyWilsonArea_iff_letter`.
* **`vortexArea_of_letter`**, **`vortexArea_of_plaquetteLetter`**: a letter at most the tension letter, as `areaLetter`
  (four letters per plaquette) or as one factor `p` per plaquette, gives `VortexArea`.
* `familyWilsonArea_of_letter`: on to every Wilson rectangle (`WilsonAreaLaw.familyWilsonArea_of_vortexArea`).

## The tests (`scratch_vortex_letter/`)

* **Two dimensions, `SU(2)`, exact** (`su2_2d_exact.py`, `.out`): `Φ = Σ_{j ∈ ½ + ℕ} a_j^A / Σ_j a_j^A`,
  `a_j = I_{2j+1}(β)/I_1(β)`. At every `β ∈ {0.5, …, 16}` and every area `A ≤ 100`: `Φ ≤ ℓ^A` with `ℓ = a_{1/2} = I₂/I₁`
  the sharp letter, and `Φ/ℓ^A → 1`. Against `areaLetter ℓ A = (ℓ⁴)^A` it fails by factors up to `e^{600}`. On the
  twist's sheet a plaquette of the cross-section carries one letter, not four.
* **Three dimensions, `ℤ₂`, exact** (`z2_vortex_letter.sage 3d`, `.out`, `analyse_3d.py`; the submission's slice form
  `T = DKD` of `scratch_small_torus/torus_core.py`, every flux sector, traces of `T^N` summed exactly). The `i ↔ time`
  exchange is an identity: `Φ(n_i, n_j; N) = Φ(N, n_j; n_i)` in all 153 pairs, at every `β`. The letter per plaquette
  `Φ^{1/(n_i N)}` is stable across the slices: at `β = 0.1, 0.2` it is `tanh β` to 2–4% (`Φ/ℓ^A` between 2 and 9, the
  transverse multiplicity); at `0.3` within 4–10%; at `0.44, 0.5, 0.6` it is `0.47–0.51`, `0.56–0.60`, `0.72–0.75`
  against `tanh β = 0.41, 0.46, 0.54`; at and past the transition `β_c ≈ 0.76` it climbs towards `1` with the volume.
  So the area letter holds in the confined phase with a letter of its own, which is the bare letter `tanh β` only at
  strong coupling.

## What it does not do

The bound itself, `Φ ≤ K p^{n²}` with `p ≤ e^{−ρa²}` along the family, is not proved for any letter: it is `VortexArea`
restated. The tests are `ℤ₂` and two-dimensional `SU(2)`, not the family's groups and couplings.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.VortexLetter

open Filter
open YangMills.PlaquetteAngle YangMills.VortexDecay

variable {g : GaugeGroup}

/-- **The area letter on the twist's sheet**: along the family, on its torus and its double, for every sheet, the vortex
deficit is at most `K` times the area letter of the tension letter `e^{−ρa²/4}` over the `n × n` plaquettes of the
cross-section `(i, time)` of the twist. -/
def VortexAreaLetter (C : YM.Family g.core) (o : YM.Extraction.Order) (D : CentreData g) : Prop :=
  ∃ ρ K : ℝ, 0 < ρ ∧ 0 < K ∧ ∀ᶠ x in o.fuse,
    ∀ (s₁ : YM.Lattice.Per (C.side x.1 x.2)) (s₂ : YM.Lattice.Per (2 * C.side x.1 x.2)),
      phiAt D (C.side x.1 x.2) (C.beta x.1 x.2) s₁
          ≤ K * areaLetter (tensionLetter ρ (C.S.a x.1))
            (((C.side x.1 x.2 : ℕ+) : ℕ) * ((C.side x.1 x.2 : ℕ+) : ℕ)) ∧
        phiAt D (2 * C.side x.1 x.2) (C.beta x.1 x.2) s₂
          ≤ K * areaLetter (tensionLetter ρ (C.S.a x.1))
            (((C.side x.1 x.2 : ℕ+) : ℕ) * ((C.side x.1 x.2 : ℕ+) : ℕ))

lemma exp_physSide_sq (C : YM.Family g.core) (x : ℕ × ℕ) (ρ : ℝ) :
    Real.exp (-(ρ * physSide C x ^ 2))
      = areaLetter (tensionLetter ρ (C.S.a x.1)) (((C.side x.1 x.2 : ℕ+) : ℕ) * ((C.side x.1 x.2 : ℕ+) : ℕ)) := by
  rw [← exp_area_eq_areaLetter, physSide, sq]

/-- **`VortexArea` is the area letter on the twist's sheet**: `Φ ≤ K e^{−ρL²}` is `Φ ≤ K (e^{−ρa²})^{n²}`, the
tension letter to the fourth power once for each plaquette of the cross-section of the twist. -/
theorem vortexArea_iff_letter (C : YM.Family g.core) (o : YM.Extraction.Order) (D : CentreData g) :
    VortexArea C o D ↔ VortexAreaLetter C o D := by
  unfold VortexArea VortexAreaLetter
  simp_rw [exp_physSide_sq]

/-- **A letter at most the tension letter gives the vortex area law**: if eventually `0 ≤ ℓ⁴ ≤ e^{−ρa²}` (that is,
`ρa² ≤ 4 log(1/ℓ)`) and the vortex deficit is at most `K (ℓ⁴)^{n²}` on the torus and its double, then `VortexArea`. -/
theorem vortexArea_of_letter (C : YM.Family g.core) (o : YM.Extraction.Order) (D : CentreData g) (ℓ : ℕ × ℕ → ℝ)
    (ρ K : ℝ) (hρ : 0 < ρ) (hK : 0 < K)
    (hℓ : ∀ᶠ x in o.fuse, 0 ≤ ℓ x ^ 4 ∧ ℓ x ^ 4 ≤ tensionLetter ρ (C.S.a x.1) ^ 4)
    (hΦ : ∀ᶠ x in o.fuse,
      ∀ (s₁ : YM.Lattice.Per (C.side x.1 x.2)) (s₂ : YM.Lattice.Per (2 * C.side x.1 x.2)),
        phiAt D (C.side x.1 x.2) (C.beta x.1 x.2) s₁
            ≤ K * areaLetter (ℓ x) (((C.side x.1 x.2 : ℕ+) : ℕ) * ((C.side x.1 x.2 : ℕ+) : ℕ)) ∧
          phiAt D (2 * C.side x.1 x.2) (C.beta x.1 x.2) s₂
            ≤ K * areaLetter (ℓ x) (((C.side x.1 x.2 : ℕ+) : ℕ) * ((C.side x.1 x.2 : ℕ+) : ℕ))) :
    VortexArea C o D := by
  rw [vortexArea_iff_letter]
  refine ⟨ρ, K, hρ, hK, ?_⟩
  filter_upwards [hℓ, hΦ] with x hx hxΦ
  intro s₁ s₂
  have hle : areaLetter (ℓ x) (((C.side x.1 x.2 : ℕ+) : ℕ) * ((C.side x.1 x.2 : ℕ+) : ℕ))
      ≤ areaLetter (tensionLetter ρ (C.S.a x.1)) (((C.side x.1 x.2 : ℕ+) : ℕ) * ((C.side x.1 x.2 : ℕ+) : ℕ)) := by
    unfold areaLetter
    exact pow_le_pow_left₀ hx.1 hx.2 _
  obtain ⟨h1, h2⟩ := hxΦ s₁ s₂
  exact ⟨h1.trans (mul_le_mul_of_nonneg_left hle hK.le), h2.trans (mul_le_mul_of_nonneg_left hle hK.le)⟩

lemma tensionLetter_pow_four (ρ a : ℝ) : tensionLetter ρ a ^ 4 = Real.exp (-(ρ * a ^ 2)) := by
  unfold tensionLetter
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- **One letter per plaquette of the twist's cross-section gives the vortex area law**: if eventually
`0 ≤ p ≤ e^{−ρa²}` and the vortex deficit is at most `K p^{n²}` on the torus and its double, then `VortexArea`.
This is the form the exact tests take (`scratch_vortex_letter/`): on the twist's sheet a plaquette of the cross-section
is one link for one step of time, and it carries one letter. -/
theorem vortexArea_of_plaquetteLetter (C : YM.Family g.core) (o : YM.Extraction.Order) (D : CentreData g)
    (p : ℕ × ℕ → ℝ) (ρ K : ℝ) (hρ : 0 < ρ) (hK : 0 < K)
    (hp : ∀ᶠ x in o.fuse, 0 ≤ p x ∧ p x ≤ Real.exp (-(ρ * C.S.a x.1 ^ 2)))
    (hΦ : ∀ᶠ x in o.fuse,
      ∀ (s₁ : YM.Lattice.Per (C.side x.1 x.2)) (s₂ : YM.Lattice.Per (2 * C.side x.1 x.2)),
        phiAt D (C.side x.1 x.2) (C.beta x.1 x.2) s₁
            ≤ K * p x ^ (((C.side x.1 x.2 : ℕ+) : ℕ) * ((C.side x.1 x.2 : ℕ+) : ℕ)) ∧
          phiAt D (2 * C.side x.1 x.2) (C.beta x.1 x.2) s₂
            ≤ K * p x ^ (((C.side x.1 x.2 : ℕ+) : ℕ) * ((C.side x.1 x.2 : ℕ+) : ℕ))) :
    VortexArea C o D := by
  rw [vortexArea_iff_letter]
  refine ⟨ρ, K, hρ, hK, ?_⟩
  filter_upwards [hp, hΦ] with x hx hxΦ
  intro s₁ s₂
  have hle : p x ^ (((C.side x.1 x.2 : ℕ+) : ℕ) * ((C.side x.1 x.2 : ℕ+) : ℕ))
      ≤ areaLetter (tensionLetter ρ (C.S.a x.1)) (((C.side x.1 x.2 : ℕ+) : ℕ) * ((C.side x.1 x.2 : ℕ+) : ℕ)) := by
    unfold areaLetter
    rw [tensionLetter_pow_four]
    exact pow_le_pow_left₀ hx.1 hx.2 _
  obtain ⟨h1, h2⟩ := hxΦ s₁ s₂
  exact ⟨h1.trans (mul_le_mul_of_nonneg_left hle hK.le), h2.trans (mul_le_mul_of_nonneg_left hle hK.le)⟩

/-- **The area letter on the twist's sheet gives the area letter on every rectangle**: with
`WilsonAreaLaw.familyWilsonArea_of_vortexArea`, for scalar centre data in the time axis. -/
theorem familyWilsonArea_of_letter (C : YM.Family g.core) (o : YM.Extraction.Order) (D : CentreData g)
    (hDa : D.a = timeAxis) {ω : ℂ} (hz : IsScalar D.z ω) (hωχ : ω = FluxSectors.chi (D.q + 1) 1) (hq : 1 ≤ D.q)
    (h : VortexAreaLetter C o D) : WilsonAreaLaw.FamilyWilsonArea C o D.i.val :=
  WilsonAreaLaw.familyWilsonArea_of_vortexArea C o D hDa hz hωχ hq ((vortexArea_iff_letter C o D).mpr h)

end YangMills.VortexLetter
