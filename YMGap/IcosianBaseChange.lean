import Mathlib
import YMGap.Level167Curves
import YMGap.E8Block

/-!
# The level quaternions are icosian quaternions: the inert base change at every prime level (2026-11-21)

Tom, 2026-11-21, on `IcosianOperators.lean` being off every route: "it should be for all levels we have the proof that
moves from finite to all levels rmajan bound please serach in rhlean"; "we have holomony the quaterions are a shadow o
the octoninas don't you see"; "yes and the modular cycles"; "BUild it and put but it should be all lelves (we should
have weild bound if not sorry it)"; "the finite levels are a guide the primes level are essentall the levels.. we have
mcp of LFMCB and we know wht eh mapof the l functiona dn trace and dirchlets and we know the geometry of the levels";
"WHY are you constantly at finitie levels vs. with the map we can extract the closed polynominal".

Every statement here is for every prime level. No level is singled out.

## The chain

* **The octonions and their shadow.** `E₈` (the integral octonions) has one class, so its Hecke operators are scalars
  until it is marked; the icosians over `ℤ[φ]` are its quaternion shadow (`H4Fold`, `E8Block`; thesis note
  `notes/hartnoll_turok_packing_bridge_2026-09-06.md` §3, §6). `IcosianOperators.lean` is the marking by holonomy.
* **The marking by a level is base change** (the note's §3.1). The definite quaternion algebra over `ℚ` ramified at
  `p` and `∞` becomes the Hamilton algebra over `ℚ(√5)`, the icosians' algebra, when `p` is inert in `ℚ(√5)`; at the
  inert prime `2` (norm 4) a Hecke eigenvalue `a = α + β`, `αβ = 2`, becomes `α² + β² = a² − 4`: the Satake angle
  doubles.
* **The levels are the primes, and the map gives them in closed form** (rh-lean
  `intake/raw/plans_2026-11-21/closed_polynomial/`). The level `q` enters only by reducing fixed integer polynomials
  mod `q`: rung 1 is `Φ₂(X, X) = −(X − 8000)(X − 1728)(X + 3375)²`, rung 2 is `Φ₄(X, X)`; each root is a curve with
  complex multiplication by a discriminant `D`, supersingular mod `q` exactly when `χ_D(q) = −1` (Deuring), so the
  traces of every level are sums of Dirichlet coins.
* **The Weil bound at every level** is rh-lean's `RH.FLTRamanujan.Levels.ramanujan_every_level` (from twenty FLT
  statements as hypotheses, `plans_2026-11-19/flt_ramanujan/`); its second rung `λ² − 2ℓ` is the base-changed
  eigenvalue (`RH.ExponentEveryLevel.dk_sq_le`).
* **The modular cycles.** `λ² − 2ℓ = α² + β²` is the second Frobenius power sum, the closed cycles of length two (rh-lean
  `plans_2026-11-15/wilson_cycles/`: `Tr(Wᵏ)` is the sum of the Wilson loops round the closed reduced cycles).

## What is here (all levels)

* **The second rung of a Ramanujan family.** `step`, `pair`, `pair_step` (symmetric for the masses), `mass_step`
  (keeps mass zero), **`rung_two`**: if a family satisfies the bound of Ramanujan and Deligne at norm `q`, then on the
  observables of mass zero `‖(B² − 2q) u‖² ≤ 4q² ‖u‖²`, the bound at norm `q²`. **`eigen_rung_two`**: an eigenvalue off
  the constants is `2√q cos θ`, `λ² − 2q = 2q cos 2θ`, `(λ² − 2q)² ≤ 4q²`.
* **The levels.** `TwoIsogenyLevel p K ι`: a half-step family of norm 2 on a finite set of `j`-invariants in
  characteristic `p`, closed under 2-isogeny with the family's multiplicities (`Φ₂(jᵢ, Y) = ∏ⱼ (Y − jⱼ)^{count i j}`).
  In odd characteristic this is the supersingular family `B₂(p)` (an ordinary curve has 2-isogenies of every depth;
  the supersingular graph is connected).
* **Rung 1 at every level, proved.** **`phiTwo_diag`**: `Φ₂(a, a) = −(a − 8000)(a − 1728)(a + 3375)²`.
  **`loop_cm`**: at every level a class with a half-step to itself is one of the three curves `j = 8000, 1728, −3375`.
* **The closed traces at every level, stated** (`coin D q = χ_D(q)`, Jacobi's symbol): `MassEveryLevel`
  (`12n = (q − 1) + 3(1 − χ₋₄) + 4(1 − χ₋₃)`), `TraceTwoEveryLevel` (`2 tr B₂ = (1 − χ₋₄) + (1 − χ₋₈) + 2(1 − χ₋₇)`),
  `IcoTraceEveryLevel` (`2(tr(B₂² − 4) + n) = (1 − χ₋₄) + 2(1 − χ₋₃) + 2(1 − χ₋₇) + 4(1 − χ₋₁₅)`), for primes
  `q > 7`. **`icoTrace_closed`**: from the first and the third, the trace of the base-changed operator at the inert
  prime 2 is one closed polynomial in `q` and four characters.
* **`WeilEveryLevel`** and **`icosian_rung_of_weil`**: with the bound at every level, at every odd prime level the
  base-changed operator `B² − 4` is inside `4 = 2√N(2)` off the constants.
* **The shadow.** `ShadowEveryLevel`: every prime `p ≡ 3, 7 (mod 20)` is `a² + b²` with `a, b ∈ ℤ[φ]`, so
  `J = a j + b k` is a `φ`-integral Hamilton quaternion with `J² = −p` anticommuting with `i`: the level algebra
  `(−1, −p)` sits in the icosian algebra. (Classical: `ℚ(i, √5)` has class number one and `p` splits in it.)
* **The door at every level.** `ClassTimeInputEveryLevel`, **`classTimeInput_of_everyLevel`**,
  **`jointExistenceWithGap_of_classTimeEveryLevel`**: with the bound at every level, `ClassClock.lean`'s door runs on
  any prime level.

## The guide levels (proved, after the every-level statements)

`level23`, `level167` (the supersingular curves mod 23 and 167 as levels), `weil_level23`, `weil_level167` (the bound),
**`icosian_rung_level23`**, **`icosian_rung_level167`** (the base-changed operator inside `2√4`, no hypothesis),
**`shadow23`**, **`shadow167`** (`23 = (−1 + 3φ)² + (2 − 3φ)²`, `167 = (7 + 3φ)² + (10 − 3φ)²` in `ℤ[φ]`: `J² = −p`,
`iJ = −Ji`), and **`bc23_poly`**: `M = B₂(23)² − 4` satisfies `(M − 5)(M² + 5M + 5) = 0`, LMFDB's Hecke polynomial of
`2.2.5.1-529.1-c` (the base change of `23.2.a.a` to `ℚ(√5)` at level `(23)`), whose eigenvalue at the prime of norm 4
is `a₂² − 4` (`scratch_icosian_basechange/lmfdb_level23.md`; LMFDB does not reach level `(167)`).

## Open, as `sorry` in `IcosianEveryLevel.lean` (outside the root)

`WeilEveryLevel` (Eichler–Shimura and Weil for `X₀(p)`), `MassEveryLevel`, `TraceTwoEveryLevel`, `IcoTraceEveryLevel`
(Deuring's criterion and Eichler's formulas; rh-lean has rung 1 with two of its three Deuring criteria as `sorry`),
`ShadowEveryLevel` (the class number of `ℚ(i, √5)`). Not here: that the icosian Brandt operators of level `(p)` on
the base change are `B₂(p)² − 4` (Jacquet–Langlands and base change); spin above 0 at other levels; the spin-6
eigenvalues of `IcosianOperators` at other primes (weight `(14, 2)`, not a base change).
-/

set_option autoImplicit false

namespace YangMills.IcosianBaseChange

open Polynomial
open YangMills.E8Block

/-! ## The second rung of a Ramanujan family -/

section rung

variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- One half-step on an observable of the classes: `(B u)_i = Σ_j count i j · u_j`. -/
noncomputable def step (u : ι → ℝ) : ι → ℝ := fun i => ∑ j, (F.count i j : ℝ) * u j

/-- The pairing of the masses. -/
noncomputable def pair (u v : ι → ℝ) : ℝ := ∑ i, F.mass i * u i * v i

/-- **`B` is symmetric for the masses** (Eichler's balance). -/
theorem pair_step (u v : ι → ℝ) : pair F (step F u) v = pair F u (step F v) := by
  simp only [pair, step, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have h := F.balance i j
  calc F.mass i * ((F.count i j : ℝ) * u j) * v i = (F.mass i * (F.count i j : ℝ)) * u j * v i := by ring
    _ = (F.mass j * (F.count j i : ℝ)) * u j * v i := by rw [h]
    _ = F.mass j * u j * ((F.count j i : ℝ) * v i) := by ring

/-- **`B` keeps the observables of mass zero** (Ward and the balance): `Σ mᵢ (Bu)ᵢ = (q + 1) Σ mᵢ uᵢ`. -/
theorem mass_step (u : ι → ℝ) : ∑ i, F.mass i * step F u i = ((F.q : ℝ) + 1) * ∑ i, F.mass i * u i := by
  have h := pair_step F u (fun _ => 1)
  simp only [pair, step, mul_one] at h
  simp only [step]
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw : (∑ j, (F.count i j : ℝ)) = (F.q : ℝ) + 1 := by exact_mod_cast F.ward i
  rw [hw]; ring

theorem ramanujan_step (hR : F.Ramanujan) (u : ι → ℝ) (hu : ∑ i, F.mass i * u i = 0) :
    ∑ i, F.mass i * step F u i ^ 2 ≤ 4 * (F.q : ℝ) * ∑ i, F.mass i * u i ^ 2 := hR u hu

/-- **The second rung of a Ramanujan family.** On the observables of mass zero,
`Σ mᵢ ((B²u)ᵢ − 2q uᵢ)² ≤ 4q² Σ mᵢ uᵢ²`: the operator `B² − 2q` is inside the bound at norm `q²`. -/
theorem rung_two (hR : F.Ramanujan) (u : ι → ℝ) (hu : ∑ i, F.mass i * u i = 0) :
    ∑ i, F.mass i * (step F (step F u) i - 2 * F.q * u i) ^ 2 ≤ 4 * (F.q : ℝ) ^ 2 * ∑ i, F.mass i * u i ^ 2 := by
  set w := step F u
  have hw : ∑ i, F.mass i * w i = 0 := by rw [mass_step, hu, mul_zero]
  have h1 := ramanujan_step F hR w hw
  have h2 : pair F (step F w) u = pair F w w := by rw [pair_step]
  have e : ∑ i, F.mass i * (step F w i - 2 * F.q * u i) ^ 2 =
      ∑ i, F.mass i * step F w i ^ 2 - 4 * F.q * pair F (step F w) u + 4 * (F.q : ℝ) ^ 2 *
        ∑ i, F.mass i * u i ^ 2 := by
    simp only [pair, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [e, h2]
  have e2 : pair F w w = ∑ i, F.mass i * w i ^ 2 := by
    simp only [pair]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e2]
  linarith

/-- An eigenvalue off the constants of a Ramanujan family has `λ² ≤ 4q`. -/
theorem lam_sq_le (hR : F.Ramanujan) (v : ι → ℝ) (lam : ℝ) (hv : step F v = lam • v)
    (hperp : ∑ i, F.mass i * v i = 0) (hne : v ≠ 0) : lam ^ 2 ≤ 4 * F.q := by
  have h := ramanujan_step F hR v hperp
  rw [hv] at h
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow] at h
  have hS : 0 < ∑ i, F.mass i * v i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    refine Finset.sum_pos' (fun j _ => mul_nonneg (F.mass_pos j).le (sq_nonneg _)) ⟨i, Finset.mem_univ _, ?_⟩
    exact mul_pos (F.mass_pos i) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi)))
  have e : ∑ i, F.mass i * (lam ^ 2 * v i ^ 2) = lam ^ 2 * ∑ i, F.mass i * v i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e] at h
  nlinarith

/-- **The doubled angle.** If `λ² ≤ 4q` then `λ = 2√q cos θ` and `λ² − 2q = 2q cos 2θ`. -/
theorem rung_two_angle (lam q : ℝ) (hq : 0 < q) (h : lam ^ 2 ≤ 4 * q) :
    ∃ θ : ℝ, lam = 2 * Real.sqrt q * Real.cos θ ∧ lam ^ 2 - 2 * q = 2 * q * Real.cos (2 * θ) := by
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hs2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
  set c := lam / (2 * Real.sqrt q)
  have hc2 : c ^ 2 ≤ 1 := by
    rw [div_pow, mul_pow, hs2, div_le_one (by positivity)]; linarith
  have hc := abs_le.mp ((sq_le_one_iff_abs_le_one c).mp hc2)
  have hlc : lam = 2 * Real.sqrt q * c := by
    simp only [c]; field_simp
  refine ⟨Real.arccos c, ?_, ?_⟩
  · rw [Real.cos_arccos hc.1 hc.2]; exact hlc
  · rw [Real.cos_two_mul, Real.cos_arccos hc.1 hc.2, hlc, mul_pow, mul_pow, hs2]; ring

/-- **An eigenvalue off the constants, base changed.** `λ = 2√q cos θ`, `λ² − 2q = 2q cos 2θ`, `(λ² − 2q)² ≤ 4q²`. -/
theorem eigen_rung_two (hR : F.Ramanujan) (hq : 0 < F.q) (v : ι → ℝ) (lam : ℝ) (hv : step F v = lam • v)
    (hperp : ∑ i, F.mass i * v i = 0) (hne : v ≠ 0) :
    ∃ θ : ℝ, lam = 2 * Real.sqrt F.q * Real.cos θ ∧ lam ^ 2 - 2 * F.q = 2 * F.q * Real.cos (2 * θ) ∧
      (lam ^ 2 - 2 * F.q) ^ 2 ≤ 4 * (F.q : ℝ) ^ 2 := by
  have h := lam_sq_le F hR v lam hv hperp hne
  obtain ⟨θ, h1, h2⟩ := rung_two_angle lam F.q (by exact_mod_cast hq) h
  refine ⟨θ, h1, h2, ?_⟩
  have hl : 0 ≤ lam ^ 2 := sq_nonneg _
  nlinarith

end rung

/-! ## The levels: the primes -/

/-- **A level of the 2-isogeny walk at the prime `p`.** A half-step family of norm 2 on a finite set of `j`-invariants
in a field of characteristic `p`, closed under 2-isogeny with the family's multiplicities:
`Φ₂(jᵢ, Y) = ∏ⱼ (Y − jⱼ)^{count i j}`. In odd characteristic this is the supersingular family `B₂(p)` (Deuring;
classical, not used). -/
structure TwoIsogenyLevel (p : ℕ) (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] where
  F : HalfStepFamily ι
  q_eq : F.q = 2
  j : ι → K
  j_injective : Function.Injective j
  fibre : ∀ i, Level23.fibrePoly Level23.phiTwo (j i) = ∏ b, (X - C (j b)) ^ F.count i b

/-- **The Weil bound at every prime level (open here).** Every level of every odd prime satisfies the bound of
Ramanujan and Deligne. rh-lean: `RH.FLTRamanujan.Levels.ramanujan_every_level`, from twenty FLT statements. -/
def WeilEveryLevel : Prop :=
  ∀ (p : ℕ), p.Prime → p ≠ 2 → ∀ (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι]
    (L : TwoIsogenyLevel p K ι), L.F.Ramanujan

/-! ## The closed polynomial: the level structure at every prime -/

/-- **`Φ₂` on the diagonal** (rh-lean `RH.ClosedPolynomial.phi2_diag`): `Φ₂(a, a) = −(a − 8000)(a − 1728)(a + 3375)²`,
the class polynomials of the discriminants `−8`, `−4`, `−7` (the last twice), in any field. -/
theorem phiTwo_diag {k : Type*} [Field k] (a : k) :
    (Level23.fibrePoly Level23.phiTwo a).eval a = -((a - 8000) * (a - 1728) * (a + 3375) ^ 2) := by
  rw [Level23.fibrePoly_phiTwo_eq]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, Level23.eval₂_phiTwoC2, Level23.eval₂_phiTwoC1,
    Level23.eval₂_phiTwoC0]
  ring

/-- **At every prime level the loops of the 2-isogeny walk sit over three curves with complex multiplication**: a
class with a half-step to itself has `j = 8000`, `1728` or `−3375` (discriminants `−8`, `−4`, `−7`). -/
theorem loop_cm {p : ℕ} {K : Type} [Field K] [CharP K p] {ι : Type} [Fintype ι] (L : TwoIsogenyLevel p K ι)
    (i : ι) (h : L.F.count i i ≠ 0) : L.j i = 8000 ∨ L.j i = 1728 ∨ L.j i = -3375 := by
  have e := congrArg (Polynomial.eval (L.j i)) (L.fibre i)
  rw [phiTwo_diag, Polynomial.eval_prod] at e
  have hz : ∏ b, Polynomial.eval (L.j i) ((X - C (L.j b)) ^ L.F.count i b) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow h])
  rw [hz, neg_eq_zero] at e
  rcases mul_eq_zero.1 e with h1 | h3
  · rcases mul_eq_zero.1 h1 with h8 | h17
    · exact Or.inl (sub_eq_zero.1 h8)
    · exact Or.inr (Or.inl (sub_eq_zero.1 h17))
  · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left (pow_eq_zero_iff two_ne_zero |>.1 h3)))

/-- The trace of the half-step at a level: `Σᵢ count i i`, the loops. -/
def traceTwo {p : ℕ} {K : Type} [Field K] [CharP K p] {ι : Type} [Fintype ι] (L : TwoIsogenyLevel p K ι) : ℤ :=
  ∑ i, (L.F.count i i : ℤ)

/-- **The trace of the base-changed operator** `B² − 4` at a level: the closed walks of length two, less `4n`. -/
def icoTrace {p : ℕ} {K : Type} [Field K] [CharP K p] {ι : Type} [Fintype ι] (L : TwoIsogenyLevel p K ι) : ℤ :=
  ∑ i, ∑ k, (L.F.count i k : ℤ) * L.F.count k i - 4 * Fintype.card ι

/-- The coin of the discriminant `D` at `q`: the Kronecker character `χ_D(q)` (Jacobi's symbol for odd `q`). -/
def coin (D : ℤ) (q : ℕ) : ℤ := jacobiSym D q

/-- **Eichler's count of the classes at every level (open here)**: `12 n = (q − 1) + 3(1 − χ₋₄(q)) + 4(1 − χ₋₃(q))`. -/
def MassEveryLevel : Prop :=
  ∀ (q : ℕ), q.Prime → 7 < q → ∀ (K : Type) [Field K] [CharP K q] (ι : Type) [Fintype ι] [Nonempty ι]
    (_ : TwoIsogenyLevel q K ι),
      12 * (Fintype.card ι : ℤ) = (q - 1 : ℤ) + 3 * (1 - coin (-4) q) + 4 * (1 - coin (-3) q)

/-- **Rung 1 of the closed polynomial at every level (open here)**: the roots of `Φ₂(X, X)` supersingular mod `q`, one
coin per class polynomial (Deuring), `2 tr B₂ = (1 − χ₋₄) + (1 − χ₋₈) + 2(1 − χ₋₇)`. rh-lean
`RH.ClosedPolynomial.ssRootsTwo_eq_coins` (two of its three Deuring criteria are `sorry` there). -/
def TraceTwoEveryLevel : Prop :=
  ∀ (q : ℕ), q.Prime → 7 < q → ∀ (K : Type) [Field K] [CharP K q] (ι : Type) [Fintype ι] [Nonempty ι]
    (L : TwoIsogenyLevel q K ι),
      2 * traceTwo L = (1 - coin (-4) q) + (1 - coin (-8) q) + 2 * (1 - coin (-7) q)

/-- **Rung 2 of the closed polynomial at every level, the icosian trace (open here).** With `B₂² = B₄ + 2` and
the roots of `Φ₄(X, X)` (discriminants `−4`, `−3`, `−7`, `−15`, rh-lean `RH.ClosedPolynomial.traceFourZ`):
`2 (tr(B₂² − 4) + n) = (1 − χ₋₄) + 2(1 − χ₋₃) + 2(1 − χ₋₇) + 4(1 − χ₋₁₅)`. -/
def IcoTraceEveryLevel : Prop :=
  ∀ (q : ℕ), q.Prime → 7 < q → ∀ (K : Type) [Field K] [CharP K q] (ι : Type) [Fintype ι] [Nonempty ι]
    (L : TwoIsogenyLevel q K ι),
      2 * (icoTrace L + Fintype.card ι) =
        (1 - coin (-4) q) + 2 * (1 - coin (-3) q) + 2 * (1 - coin (-7) q) + 4 * (1 - coin (-15) q)

/-- **The icosian trace at the prime 2 as one closed polynomial in the level**: from Eichler's count and rung 2,
`12 tr(B₂² − 4) = 6[(1 − χ₋₄) + 2(1 − χ₋₃) + 2(1 − χ₋₇) + 4(1 − χ₋₁₅)] − [(q − 1) + 3(1 − χ₋₄) + 4(1 − χ₋₃)]`
at every prime level `q > 7`. -/
theorem icoTrace_closed (hM : MassEveryLevel) (hI : IcoTraceEveryLevel) (q : ℕ) (hq : q.Prime) (h7 : 7 < q)
    (K : Type) [Field K] [CharP K q] (ι : Type) [Fintype ι] [Nonempty ι] (L : TwoIsogenyLevel q K ι) :
    12 * icoTrace L =
      6 * ((1 - coin (-4) q) + 2 * (1 - coin (-3) q) + 2 * (1 - coin (-7) q) + 4 * (1 - coin (-15) q)) -
        ((q - 1 : ℤ) + 3 * (1 - coin (-4) q) + 4 * (1 - coin (-3) q)) := by
  have h1 := hM q hq h7 K ι L
  have h2 := hI q hq h7 K ι L
  linarith

/-! ## The inert base change at every level -/

/-- **At every odd prime level, the base-changed operator is inside the bound at norm 4.** With the Weil bound at
every level: on the observables of mass zero of any level, `‖(B² − 4) u‖² ≤ 16 ‖u‖²`, i.e. the eigenvalues
`a² − 4 = α² + β²` of the inert prime `2` of `ℚ(√5)` are inside `2√4`. -/
theorem icosian_rung_of_weil (hW : WeilEveryLevel) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (K : Type) [Field K]
    [CharP K p] (ι : Type) [Fintype ι] (L : TwoIsogenyLevel p K ι) (u : ι → ℝ)
    (hu : ∑ i, L.F.mass i * u i = 0) :
    ∑ i, L.F.mass i * (step L.F (step L.F u) i - 4 * u i) ^ 2 ≤ 16 * ∑ i, L.F.mass i * u i ^ 2 := by
  have h := rung_two L.F (hW p hp hp2 K ι L) u hu
  rw [L.q_eq] at h
  norm_num at h ⊢
  exact h

theorem icosian_rung_of_level {p : ℕ} {K : Type} [Field K] [CharP K p] {ι : Type} [Fintype ι]
    (L : TwoIsogenyLevel p K ι) (hR : L.F.Ramanujan) (u : ι → ℝ) (hu : ∑ i, L.F.mass i * u i = 0) :
    ∑ i, L.F.mass i * (step L.F (step L.F u) i - 4 * u i) ^ 2 ≤ 16 * ∑ i, L.F.mass i * u i ^ 2 := by
  have h := rung_two L.F hR u hu
  rw [L.q_eq] at h
  norm_num at h ⊢
  exact h

/-! ## The guide levels 23 and 167 (proved) -/

instance charP167 : CharP Level167.F167 167 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 167) Level167.F167).injective 167

/-- **The guide level 23**: the three supersingular curves mod 23. -/
def level23 : TwoIsogenyLevel 23 (ZMod 23) (Fin 3) where
  F := Level23.level23_two
  q_eq := rfl
  j := Level23.ssJ23
  j_injective := Level23.ssJ23_injective
  fibre := Level23.fibrePoly_phiTwo_ssJ23

/-- **The guide level 167**: the fifteen supersingular curves mod 167, over `𝔽₁₆₇[i]`. -/
def level167 : TwoIsogenyLevel 167 Level167.F167 (Fin 15) where
  F := level167_two
  q_eq := rfl
  j := Level167.ssJ167
  j_injective := Level167.ssJ167_injective
  fibre := Level167.fibrePoly_phiTwo_ssJ167

theorem weil_level23 : level23.F.Ramanujan := Level23.level23_two_ramanujan

theorem weil_level167 : level167.F.Ramanujan := level167_two_ramanujan

/-- **At level 23, with no hypothesis.** -/
theorem icosian_rung_level23 (u : Fin 3 → ℝ) (hu : ∑ i, level23.F.mass i * u i = 0) :
    ∑ i, level23.F.mass i * (step level23.F (step level23.F u) i - 4 * u i) ^ 2 ≤
      16 * ∑ i, level23.F.mass i * u i ^ 2 :=
  icosian_rung_of_level level23 weil_level23 u hu

/-- **At level 167, with no hypothesis.** -/
theorem icosian_rung_level167 (u : Fin 15 → ℝ) (hu : ∑ i, level167.F.mass i * u i = 0) :
    ∑ i, level167.F.mass i * (step level167.F (step level167.F u) i - 4 * u i) ^ 2 ≤
      16 * ∑ i, level167.F.mass i * u i ^ 2 :=
  icosian_rung_of_level level167 weil_level167 u hu

/-- **The level-23 base change, as a matrix.** `M = B₂(23)² − 4`. -/
def bc23 : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of (fun i j => (Level23.brandt23 i j : ℤ)) ^ 2 - 4

/-- **LMFDB's form `2.2.5.1-529.1-c` at the prime 2.** `(M − 5)(M² + 5M + 5) = 0`: on the constants `M` is
`5 = N(2) + 1`, and off them its eigenvalues are the roots of `x² + 5x + 5`, the Hecke polynomial LMFDB lists for the
base change of `23.2.a.a` to `ℚ(√5)` at level `(23)`; its eigenvalue at the prime of norm 4 is its generator
(`scratch_icosian_basechange/lmfdb_level23.md`). The roots are `(−5 ± √5)/2`, inside `2√4 = 4`. -/
theorem bc23_poly : (bc23 - 5) * (bc23 ^ 2 + 5 * bc23 + 5) = 0 := by decide +kernel

/-! ## The shadow: the level quaternions in the icosian algebra -/

/-- `i`, as a Hamilton quaternion over `ℤ[φ]`. -/
def qI : Ico := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩

/-- `−n`, as a quaternion. -/
def negScalar (n : ℤ) : Ico := ⟨-n, 0, 0, 0, 0, 0, 0, 0⟩

/-- At 23: `J = (−1 + 3φ) j + (2 − 3φ) k`. -/
def J23 : Ico := ⟨0, 0, -1, 2, 0, 0, 3, -3⟩

/-- At 167: `J = (7 + 3φ) j + (10 − 3φ) k`. -/
def J167 : Ico := ⟨0, 0, 7, 10, 0, 0, 3, -3⟩

/-- **The shadow at 23**: `i² = −1`, `J² = −23`, `iJ = −Ji`, with `J` a `φ`-integral Hamilton quaternion. So the
level-23 algebra `(−1, −23)` sits in the icosian algebra over `ℚ(√5)`. -/
theorem shadow23 :
    Ico.mul qI qI = negScalar 1 ∧ Ico.mul J23 J23 = negScalar 23 ∧
      Ico.mul qI J23 = Ico.gsmul (-1) 0 (Ico.mul J23 qI) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [Ico.mul, Ico.gsmul, qI, J23, negScalar, gA, gB]

/-- **The shadow at 167**: `J² = −167` with `J = (7 + 3φ) j + (10 − 3φ) k`. -/
theorem shadow167 :
    Ico.mul qI qI = negScalar 1 ∧ Ico.mul J167 J167 = negScalar 167 ∧
      Ico.mul qI J167 = Ico.gsmul (-1) 0 (Ico.mul J167 qI) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [Ico.mul, Ico.gsmul, qI, J167, negScalar, gA, gB]

/-- **The shadow at every level (open here).** For every prime `p ≡ 3, 7 (mod 20)` (inert in `ℚ(√5)`, and the level
algebra is `(−1, −p)`) a `φ`-integral quaternion `J = a j + b k` with `J² = −p`. Classically true (`ℚ(i, √5)` has
class number one and `p` splits in it over `ℚ(√5)`). -/
def ShadowEveryLevel : Prop :=
  ∀ p : ℕ, p.Prime → (p % 20 = 3 ∨ p % 20 = 7) →
    ∃ J : Ico, J.a0 = 0 ∧ J.a1 = 0 ∧ J.b0 = 0 ∧ J.b1 = 0 ∧ Ico.mul J J = negScalar p

theorem shadow_level23 : ∃ J : Ico, J.a0 = 0 ∧ J.a1 = 0 ∧ J.b0 = 0 ∧ J.b1 = 0 ∧ Ico.mul J J = negScalar 23 :=
  ⟨J23, rfl, rfl, rfl, rfl, shadow23.2.1⟩

theorem shadow_level167 :
    ∃ J : Ico, J.a0 = 0 ∧ J.a1 = 0 ∧ J.b0 = 0 ∧ J.b1 = 0 ∧ Ico.mul J J = negScalar 167 :=
  ⟨J167, rfl, rfl, rfl, rfl, shadow167.2.1⟩

end YangMills.IcosianBaseChange

namespace YangMills

open ClassClock IcosianBaseChange

/-! ## The class door at every level -/

/-- **A class model on some prime level (open).** Every family with their history and reference coupling above
`6.5·10⁵` has, on some level of some odd prime, a class model of its reference-level theory with the half-step as the
time step. -/
def ClassTimeInputEveryLevel : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    (650000 : ℝ) < C.path.levels.clock.bar →
      ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ ∃ (K : Type) (_ : Field K) (_ : CharP K p) (ι : Type) (_ : Fintype ι)
        (L : TwoIsogenyLevel p K ι), Nonempty (ClassTimeModel C.path L.F)

theorem kappa_level {p : ℕ} {K : Type} [Field K] [CharP K p] {ι : Type} [Fintype ι] (L : TwoIsogenyLevel p K ι) :
    L.F.kappa < 1 := by
  unfold HalfStepFamily.kappa
  rw [L.q_eq]
  norm_num

/-- **With the Weil bound at every level, a model on any prime level is reading A.** -/
theorem classTimeInput_of_everyLevel (hW : WeilEveryLevel) (h : ClassTimeInputEveryLevel) : ClassTimeInput := by
  intro g hg C hm hbar
  obtain ⟨p, hp, hp2, K, _, _, ι, _, L, hM⟩ := h g hg C hm hbar
  exact ⟨ι, inferInstance, L.F, hW p hp hp2 K ι L, kappa_level L, hM⟩

/-- **The terminal from a class model on any prime level**, the Weil bound at every level, and the two decay
statements of the descent. -/
theorem jointExistenceWithGap_of_classTimeEveryLevel (hW : WeilEveryLevel) (h : ClassTimeInputEveryLevel)
    (h1 : ProjectedInputRef) (h2 : ConditionalInput) : JointExistenceWithGap :=
  jointExistenceWithGap_of_classTime (classTimeInput_of_everyLevel hW h) h1 h2

end YangMills
