import YMGap.ErgoHecke

/-!
# Charge on the step's hole: the cold, gapless Kerr–Newman hole (2026-11-23)

Tom, 2026-11-23: "cold start the balckholes have no vac energy they collpase into a newman balckhole.."; "Yes, state it".

## Where it stood

`ErgoHecke` reads a Hecke step at `q` on the Kerr hole `M = (q + 1)/4`, `a = √q/2`. A Hecke value `2√q c` is the
ergosurface at latitude `c = cos θ`. Ramanujan is that ergosurface outside the horizon. The photon `q + 1` is where the two
ergosurfaces meet. The gap is `(√q − 1)² = 4(M − a)`, the hole's distance from extremality (rh-lean
`KerrFactor.euler_factor_ge`). In the SU(2) lab on E₈ (`scratch_e8gauge`) the cold start stays ordered and rigid against
the twist (gapless). On their `ℤ⁴` the hot and cold starts agree.

## What is here

Give the hole a charge `Q`: `r² − 2Mr + a² + Q² = 0`, ergosurfaces `M ± √(M² − Q² − a²c²)`. Throughout `q > 0`.

* `discKN`, **`discKN_eq`**: `M² − a² − Q² = ((q − 1)/4)² − Q²`. `horizonKN`, **`horizonKN_roots`**: the horizons
  `M ± √(M² − a² − Q²)` are its roots.
* **The matter band does not move.** `ergoSqKN q Q c = M² − Q² − a²c²`. **`ergo_outside_iff_KN`**: the ergosurface at `c`
  is at or outside the outer horizon exactly when `(2√q c)² ≤ 4q`, as without charge.
* **The photon moves down.** `photonKN q Q = 4√(M² − Q²)`. **`ergo_meet_KN`**: the ergosurfaces meet at the Hecke value
  `photonKN`. **`photonKN_zero`**: without charge it is `q + 1`.
* **The gap.** `gapKN q Q = photonKN − 2√q = 4(√(M² − Q²) − a)`. **`gapKN_zero`**: without charge it is `(√q − 1)²`.
  `gapKN_anti`: more charge, less gap. `gapKN_nonneg`: it stays nonnegative up to extremality.
* **Cold is gapless.** For `q ≥ 1` and `Q² ≤ ((q − 1)/4)²`: **`gapKN_eq_zero_iff`**: the gap vanishes exactly at the
  extremal charge, `Q² = ((q − 1)/4)²`. **`discKN_extremal`**: there the horizons meet. `kappaKN`, **`kappaKN_eq_zero_iff`**:
  the surface gravity vanishes exactly there, so the hole is cold. **`photonKN_extremal`**: the photon sits on the
  Ramanujan edge `2√q`.

## What it says

* **Charge closes the gap without moving the matter.** The band `|λ| ≤ 2√q` is the same for every charge. The photon comes
  down onto its edge, and the gap is how far it still has to come. The extremal Kerr–Newman hole is cold and has no gap:
  no vacuum energy above the band.
* **The lattices.** E₈'s cold, ordered branch is the gapless reading. Their `ℤ⁴` has no such branch: hot and cold
  starts agree across the crossover.

## What it does not give

* What the charge is in their theory, or that their 4D field never settles at extremality at weak coupling. That is the
  open step, not a consequence of the dictionary.
-/

set_option autoImplicit false

noncomputable section

namespace KerrNewmanHecke

open Real ErgoHecke

/-- `M² − a² − Q²`. -/
def discKN (q Q : ℝ) : ℝ := mass q ^ 2 - spin q ^ 2 - Q ^ 2

theorem discKN_eq {q : ℝ} (hq : 0 ≤ q) (Q : ℝ) : discKN q Q = ((q - 1) / 4) ^ 2 - Q ^ 2 := by
  unfold discKN
  rw [spin_sq hq]
  unfold mass
  ring

/-- The horizons `M ± √(M² − a² − Q²)`. -/
def horizonKN (q Q : ℝ) (s : ℝ) : ℝ := mass q + s * √(discKN q Q)

/-- **The horizons are the roots of `r² − 2Mr + a² + Q²`.** -/
theorem horizonKN_roots {q Q : ℝ} (hd : 0 ≤ discKN q Q) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    horizonKN q Q s ^ 2 - 2 * mass q * horizonKN q Q s + spin q ^ 2 + Q ^ 2 = 0 := by
  have h := sq_sqrt hd
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  unfold horizonKN
  have : (mass q + s * √(discKN q Q)) ^ 2 - 2 * mass q * (mass q + s * √(discKN q Q)) + spin q ^ 2 + Q ^ 2
      = s ^ 2 * √(discKN q Q) ^ 2 - discKN q Q := by
    unfold discKN
    ring
  rw [this, hs2, h]
  ring

/-- The squared offset of the Kerr–Newman ergosurface from `M` at latitude `c`. -/
def ergoSqKN (q Q c : ℝ) : ℝ := mass q ^ 2 - Q ^ 2 - spin q ^ 2 * c ^ 2

/-- **The matter band does not move with the charge.** -/
theorem ergo_outside_iff_KN {q : ℝ} (hq : 0 < q) (Q c : ℝ) :
    discKN q Q ≤ ergoSqKN q Q c ↔ (2 * √q * c) ^ 2 ≤ 4 * q := by
  unfold discKN ergoSqKN
  rw [spin_sq hq.le, mul_pow, mul_pow, sq_sqrt hq.le]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- The Hecke value where the two ergosurfaces meet: `4√(M² − Q²)`. -/
def photonKN (q Q : ℝ) : ℝ := 4 * √(mass q ^ 2 - Q ^ 2)

/-- **The ergosurfaces meet at the Hecke value `photonKN`.** -/
theorem ergo_meet_KN {q Q : ℝ} (hq : 0 < q) (hQ : Q ^ 2 ≤ mass q ^ 2) :
    ergoSqKN q Q (photonKN q Q / (2 * √q)) = 0 := by
  have hs : 0 < √q := sqrt_pos.mpr hq
  have h := sq_sqrt (sub_nonneg.mpr hQ)
  unfold ergoSqKN photonKN
  rw [spin_sq hq.le, div_pow, mul_pow, mul_pow, h, sq_sqrt hq.le]
  field_simp
  ring

theorem photonKN_zero {q : ℝ} (hq : 0 ≤ q) : photonKN q 0 = q + 1 := by
  unfold photonKN mass
  rw [show (0 : ℝ) ^ 2 = 0 by norm_num, sub_zero, sqrt_sq (by linarith)]
  ring

/-- The gap above the matter band: `photonKN − 2√q`. -/
def gapKN (q Q : ℝ) : ℝ := photonKN q Q - 2 * √q

theorem gapKN_eq (q Q : ℝ) : gapKN q Q = 4 * (√(mass q ^ 2 - Q ^ 2) - spin q) := by
  unfold gapKN photonKN spin
  ring

theorem gapKN_zero {q : ℝ} (hq : 0 ≤ q) : gapKN q 0 = (√q - 1) ^ 2 := by
  unfold gapKN
  rw [photonKN_zero hq]
  nlinarith [sq_sqrt hq]

/-- More charge, less gap. -/
theorem gapKN_anti (q : ℝ) {Q₁ Q₂ : ℝ} (h : Q₁ ^ 2 ≤ Q₂ ^ 2) : gapKN q Q₂ ≤ gapKN q Q₁ := by
  rw [gapKN_eq, gapKN_eq]
  have := sqrt_le_sqrt (show mass q ^ 2 - Q₂ ^ 2 ≤ mass q ^ 2 - Q₁ ^ 2 by linarith)
  linarith

theorem mass_sq_sub (q Q : ℝ) : mass q ^ 2 - Q ^ 2 = spin q ^ 2 + discKN q Q := by
  unfold discKN
  ring

/-- The gap stays nonnegative up to extremality. -/
theorem gapKN_nonneg {q Q : ℝ} (hq : 0 ≤ q) (hQ : Q ^ 2 ≤ ((q - 1) / 4) ^ 2) : 0 ≤ gapKN q Q := by
  rw [gapKN_eq, mass_sq_sub]
  have hd : 0 ≤ discKN q Q := by rw [discKN_eq hq]; linarith
  have ha : 0 ≤ spin q := by unfold spin; positivity
  have h1 : √(spin q ^ 2) ≤ √(spin q ^ 2 + discKN q Q) := sqrt_le_sqrt (by linarith)
  rw [sqrt_sq ha] at h1
  linarith

/-- **The gap vanishes exactly at the extremal charge.** -/
theorem gapKN_eq_zero_iff {q Q : ℝ} (hq : 0 ≤ q) (hQ : Q ^ 2 ≤ ((q - 1) / 4) ^ 2) :
    gapKN q Q = 0 ↔ Q ^ 2 = ((q - 1) / 4) ^ 2 := by
  rw [gapKN_eq, mass_sq_sub]
  have hd : 0 ≤ discKN q Q := by rw [discKN_eq hq]; linarith
  have ha : 0 ≤ spin q := by unfold spin; positivity
  constructor
  · intro h
    have h1 : √(spin q ^ 2 + discKN q Q) = spin q := by linarith
    have h2 := sq_sqrt (show 0 ≤ spin q ^ 2 + discKN q Q by positivity)
    rw [h1] at h2
    have : discKN q Q = 0 := by linarith
    rw [discKN_eq hq] at this
    linarith
  · intro h
    have : discKN q Q = 0 := by rw [discKN_eq hq]; linarith
    rw [this, add_zero, sqrt_sq ha]
    ring

/-- At the extremal charge the horizons meet. -/
theorem discKN_extremal {q : ℝ} (hq : 0 ≤ q) : discKN q ((q - 1) / 4) = 0 := by
  rw [discKN_eq hq]
  ring

/-- **At the extremal charge the photon sits on the Ramanujan edge.** -/
theorem photonKN_extremal {q : ℝ} (hq : 0 ≤ q) : photonKN q ((q - 1) / 4) = 2 * √q := by
  have := (gapKN_eq_zero_iff hq (le_refl _)).mpr rfl
  unfold gapKN at this
  linarith

/-- The outer surface gravity `(r₊ − r₋)/(2(r₊² + a²)) = √(M² − a² − Q²)/(r₊² + a²)`. -/
def kappaKN (q Q : ℝ) : ℝ := √(discKN q Q) / (horizonKN q Q 1 ^ 2 + spin q ^ 2)

/-- **The hole is cold exactly at extremality.** -/
theorem kappaKN_eq_zero_iff {q Q : ℝ} (hq : 0 < q) (hd : 0 ≤ discKN q Q) :
    kappaKN q Q = 0 ↔ discKN q Q = 0 := by
  have ha : 0 < spin q ^ 2 := by rw [spin_sq hq.le]; positivity
  have hden : 0 < horizonKN q Q 1 ^ 2 + spin q ^ 2 := by positivity
  unfold kappaKN
  rw [div_eq_zero_iff, sqrt_eq_zero hd]
  constructor
  · rintro (h | h)
    · exact h
    · linarith
  · intro h
    exact Or.inl h

end KerrNewmanHecke
