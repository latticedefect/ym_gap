import Mathlib
import YMGap.IcosianBaseChange
import YMGap.IcosianTower
import YMGap.RicciClip

/-!
# The icosian base change at every prime level, with its open inputs as `sorry` (2026-11-21)

Tom, 2026-11-21: "BUild it and put but it should be all lelves (we should have weild bound if not sorry it)"; "the
finite levels are a guide the primes level are essentall the levels".

Like `CubeSkeleton.lean`, this file is in no import of the root `YMGap.lean`: it carries the open inputs of
`IcosianBaseChange.lean` as `sorry`, so that the statements at every level are written and joined, and the default
target stays free of `sorry`.

* **`weil_every_level`** (`sorry`): `WeilEveryLevel`, the bound of Ramanujan and Deligne for the 2-isogeny family of
  every odd prime level. Proved in rh-lean from twenty FLT statements taken as hypotheses (toric part of `J₀(p)`,
  Eichler–Shimura, Weil for `X₀(p)` mod `ℓ` and its reductions, Kronecker, the widths):
  `RH.FLTRamanujan.Levels.ramanujan_every_level`, `intake/raw/plans_2026-11-19/flt_ramanujan/FLTRamanujanLevels.lean`
  (standard axioms). It needs FLT's definitions at rh-lean's pin (Lean 4.33.1), so it is not brought here. Proved
  here at the guide levels: `weil_level23`, `weil_level167`.
* **`shadow_every_level`** (`sorry`): `ShadowEveryLevel`, every prime `p ≡ 3, 7 (mod 20)` is `a² + b²` with `a, b` in
  `ℤ[φ]`, so the level algebra `(−1, −p)` sits in the icosian algebra. Classical (`ℚ(i, √5)` has class number one and
  `p` splits in it over `ℚ(√5)`); not in Mathlib. Proved here at the guide levels: `shadow_level23`,
  `shadow_level167`.

* **`mass_every_level`**, **`trace_two_every_level`**, **`ico_trace_every_level`** (`sorry`): the closed polynomial at
  every prime level `q > 7` (rh-lean `intake/raw/plans_2026-11-21/closed_polynomial/`): Eichler's count
  `12n = (q − 1) + 3(1 − χ₋₄) + 4(1 − χ₋₃)`; rung 1, `2 tr B₂ = (1 − χ₋₄) + (1 − χ₋₈) + 2(1 − χ₋₇)` (the roots of
  `Φ₂(X, X)`; where the loops sit is proved, `IcosianBaseChange.loop_cm`); rung 2, the icosian trace
  `2(tr(B₂² − 4) + n) = (1 − χ₋₄) + 2(1 − χ₋₃) + 2(1 − χ₋₇) + 4(1 − χ₋₁₅)` (the roots of `Φ₄(X, X)`). What they need is
  Deuring's criterion and Eichler's formulas; checked by PARI at 667 prime levels in rh-lean.

* **`iwasawa_zero`** (`sorry`): `IcosianTower.IwasawaZero`, the `5`-part of the class number of every layer of the
  icosian Iwasawa tower is trivial (classical; Iwasawa's `μ = λ = ν = 0` for this tower).

From them, with no further input: **`iwasawa_invariants_every_layer`**, **`tower_every_level`** (every odd prime level
and every layer of the tower: the base-changed eigenvalue inside the bound), **`icoTrace_every_level`** (the icosian trace at the prime 2 as one closed
polynomial in the level), **`icosian_rung_every_level`** (at every odd prime level the base-changed operator
`B² − 4` is inside `2√4`), **`classTimeInput_every_level`** (a class model on any prime level is reading A), and the
terminal **`jointExistenceWithGap_of_classTime_every_level`** (with `ProjectedInputRef` and `ConditionalInput`). And the Ricci clip at every level and every layer (`RicciClip`):
**`ricciClip_at_every_level`**, **`ricciFixed_at_every_level`**, **`ricciClip_tower_every_level`**.
-/

set_option autoImplicit false

namespace YangMills.IcosianEveryLevel

open YangMills.IcosianBaseChange

/-- **The Weil bound at every prime level** (open here; rh-lean `ramanujan_every_level` from the FLT tree). -/
theorem weil_every_level : WeilEveryLevel := by
  sorry

/-- **The shadow at every level** (open here; class number one of `ℚ(i, √5)`). -/
theorem shadow_every_level : ShadowEveryLevel := by
  sorry

/-- **At every odd prime level, the base-changed operator `B² − 4` is inside the bound at norm 4.** -/
theorem icosian_rung_every_level (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (K : Type) [Field K] [CharP K p]
    (ι : Type) [Fintype ι] (L : TwoIsogenyLevel p K ι) (u : ι → ℝ) (hu : ∑ i, L.F.mass i * u i = 0) :
    ∑ i, L.F.mass i * (step L.F (step L.F u) i - 4 * u i) ^ 2 ≤ 16 * ∑ i, L.F.mass i * u i ^ 2 :=
  icosian_rung_of_weil weil_every_level p hp hp2 K ι L u hu

/-- **A class model on any prime level is reading A.** -/
theorem classTimeInput_every_level (h : ClassTimeInputEveryLevel) : ClassTimeInput :=
  classTimeInput_of_everyLevel weil_every_level h

/-- **The terminal from a class model on any prime level** and the two decay statements of the descent. -/
theorem jointExistenceWithGap_of_classTime_every_level (h : ClassTimeInputEveryLevel) (h1 : ProjectedInputRef)
    (h2 : ConditionalInput) : JointExistenceWithGap :=
  jointExistenceWithGap_of_classTimeEveryLevel weil_every_level h h1 h2

/-! ## The closed polynomial at every level -/

/-- **Eichler's count of the classes at every level** (open here; Deuring, Eichler's mass formula). -/
theorem mass_every_level : MassEveryLevel := by
  sorry

/-- **Rung 1 at every level** (open here; Deuring's criterion for the discriminants `−4`, `−8`, `−7`; rh-lean
`RH.ClosedPolynomial.ssRootsTwo_eq_coins`, with `hasse_8000` and `hasse_3375` as `sorry` there). -/
theorem trace_two_every_level : TraceTwoEveryLevel := by
  sorry

/-- **Rung 2 at every level, the icosian trace** (open here; `B₂² = B₄ + 2`, the roots of `Φ₄(X, X)` and Deuring
for `−4`, `−3`, `−7`, `−15`; rh-lean `RH.ClosedPolynomial.traceFourZ`). -/
theorem ico_trace_every_level : IcoTraceEveryLevel := by
  sorry

/-- **The icosian trace at the inert prime 2 at every prime level `q > 7`, as one closed polynomial in `q`**:
`12 tr(B₂² − 4) = 6[(1 − χ₋₄) + 2(1 − χ₋₃) + 2(1 − χ₋₇) + 4(1 − χ₋₁₅)] − [(q − 1) + 3(1 − χ₋₄) + 4(1 − χ₋₃)]`. -/
theorem icoTrace_every_level (q : ℕ) (hq : q.Prime) (h7 : 7 < q) (K : Type) [Field K] [CharP K q] (ι : Type)
    [Fintype ι] [Nonempty ι] (L : TwoIsogenyLevel q K ι) :
    12 * icoTrace L =
      6 * ((1 - coin (-4) q) + 2 * (1 - coin (-3) q) + 2 * (1 - coin (-7) q) + 4 * (1 - coin (-15) q)) -
        ((q - 1 : ℤ) + 3 * (1 - coin (-4) q) + 4 * (1 - coin (-3) q)) :=
  icoTrace_closed mass_every_level ico_trace_every_level q hq h7 K ι L


/-! ## The Iwasawa tower: every layer -/

/-- **The `5`-part of the class number never grows up the icosian Iwasawa tower** (open here; classical:
`h(ℚ(√5)) = 1` and the tower is totally ramified at the one prime above 5). -/
theorem iwasawa_zero : IcosianTower.IwasawaZero := by
  sorry

/-- **Iwasawa's invariants of the tower are zero at every layer.** -/
theorem iwasawa_invariants_every_layer (n : ℕ) :
    (padicValNat 5 (NumberField.classNumber (IcosianTower.layer n)) : ℤ) = 0 * 5 ^ n + 0 * n + 0 :=
  IcosianTower.iwasawa_invariants_zero iwasawa_zero n

/-- **Every odd prime level, every layer of the tower**: an eigenvalue off the constants of the level's half-step family,
base changed to `layer n`, is inside `2√N(𝔭₂) = 2·2^{5ⁿ}`. -/
theorem tower_every_level (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (K : Type) [Field K] [CharP K p] (ι : Type)
    [Fintype ι] (L : TwoIsogenyLevel p K ι) (v : ι → ℝ) (lam : ℝ) (hv : step L.F v = lam • v)
    (hperp : ∑ i, L.F.mass i * v i = 0) (hne : v ≠ 0) (n : ℕ) :
    IcosianTower.towerRung lam n ^ 2 ≤ 4 * 2 ^ (2 * 5 ^ n) :=
  IcosianTower.tower_of_weil weil_every_level p hp hp2 K ι L v lam hv hperp hne n

/-! ## The Ricci clip at every level and every layer (2026-11-23; `RicciClip`) -/

/-- **At every odd prime level the Ricci flow clips off the photon and its ghost** at the rate `1 − dt (3 − 2√2)`
per step, `0 ≤ dt ≤ 1/3`. -/
theorem ricciClip_at_every_level (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (K : Type) [Field K] [CharP K p] (ι : Type)
    [Fintype ι] [Nonempty ι] (L : TwoIsogenyLevel p K ι) {dt : ℝ} (hdt0 : 0 ≤ dt) (hdt1 : dt * 3 ≤ 1)
    (u : ι → ℝ) (N : ℕ) :
    L.F.walk.ip (fun i => (RicciClip.ricciStep L.F dt)^[N] u i - L.F.walk.wsum u / L.F.walk.total)
        (fun i => (RicciClip.ricciStep L.F dt)^[N] u i - L.F.walk.wsum u / L.F.walk.total)
      ≤ ((1 - dt * (3 - 2 * Real.sqrt 2)) ^ 2) ^ N * L.F.walk.var u :=
  RicciClip.ricciClip_every_level weil_every_level p hp hp2 K ι L hdt0 hdt1 u N

/-- **At every odd prime level the Ricci flow fixes exactly the photon line.** -/
theorem ricciFixed_at_every_level (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (K : Type) [Field K] [CharP K p]
    (ι : Type) [Fintype ι] [Nonempty ι] (L : TwoIsogenyLevel p K ι) {dt : ℝ} (hdt0 : 0 < dt) (hdt1 : dt * 3 ≤ 1)
    (u : ι → ℝ) : RicciClip.ricciStep L.F dt u = u ↔ ∀ i j, u i = u j :=
  RicciClip.ricciFixed_every_level weil_every_level p hp hp2 K ι L hdt0 hdt1 u

/-- **Every odd prime level, every layer of the tower**: the Ricci flow at layer `n` multiplies every mode off the
photon by at most `1 − dt (2^{5ⁿ} − 1)²` per step. -/
theorem ricciClip_tower_every_level (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (K : Type) [Field K] [CharP K p]
    (ι : Type) [Fintype ι] (L : TwoIsogenyLevel p K ι) (v : ι → ℝ) (lam : ℝ) (hv : step L.F v = lam • v)
    (hperp : ∑ i, L.F.mass i * v i = 0) (hne : v ≠ 0) (n : ℕ) {dt : ℝ} (hdt0 : 0 ≤ dt)
    (hdt1 : dt * ((2 : ℝ) ^ (2 * 5 ^ n) + 1) ≤ 1) :
    |1 - dt * ((2 : ℝ) ^ (2 * 5 ^ n) + 1 - IcosianTower.towerRung lam n)| ≤ 1 - dt * ((2 : ℝ) ^ 5 ^ n - 1) ^ 2 :=
  RicciClip.tower_clip_weil weil_every_level p hp hp2 K ι L v lam hv hperp hne n hdt0 hdt1

end YangMills.IcosianEveryLevel
