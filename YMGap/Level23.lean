import YMGap.ClassClock

/-!
# The Leech prime: the three supersingular curves mod 23 (2026-11-17)

Tom: "okay so at d-24 don't we have the monster leech and the invariants and the primes set", "and d8 as well";
then, offered the family at 23 first, "Yes, port 23".

## Where it comes from

rh-lean `Vendor/Whole/Nov07/MonsterFlip.lean` (intake `plans_2026-11-07/fold_rungs/MonsterFlip.lean`), its section
"p = 23, the Leech prime", with the `Φ₂` lemmas it takes from `Vendor/Nov01/Cert41.lean` (the same as in
`Vendor/Nov01/Brandt167Isogeny.lean`), and FLT's `ModularCurve.phiTwo`, `phiTwoC2/C1/C0` and `fibrePoly`
(`Vendor/FLT/Definitions/Def_ModularCurve_ClassicalModularPolynomials.lean`, `Def_ModularCurve_FibrePoly.lean`).
The changes at this pin: FLT is not a dependency here, so its five definitions are restated below character for
character; `brandt23` is a table of naturals (the `count` of a `HalfStepFamily`) instead of integers, so the
`.toNat` of the exponent in `fibrePoly_phiTwo_ssJ23` drops out. Everything else is new here.

The data are Sage's (receipt `scratch_level23/level23.sage`, output `level23.out`): the supersingular `j`'s mod 23
are the root `19` of `supersingular_j_polynomial(23) = j + 4`, with `0` (as `23 ≡ 2 mod 3`) and `1728 = 3` (as
`23 ≡ 3 mod 4`); `Φ₂(0, Y) = (Y − 19)³`, `Φ₂(3, Y) = (Y − 3)(Y − 19)²`, `Φ₂(19, Y) = Y (Y − 19)(Y − 3)`;
`BrandtModule(23).hecke_matrix(2)` is `brandt23` up to the order of the classes, with weights `(2, 1, 3)`; its
characteristic polynomial is `(x − 3)(x² + x − 1)`; the one Galois orbit of newforms of level 23 has `a₂² + a₂ = 1`.

## What is here

* **The invariants.** `ssJ23 = (0, 1728, 19)` in `𝔽₂₃` (`ssJ23_injective`). Every one is fixed by Frobenius
  (`ssJ23_frobenius`): 23 is a Monster prime, and the flip of the Brandt module is trivial.
* **The table is the 2-isogeny correspondence.** **`fibrePoly_phiTwo_ssJ23`**: over `𝔽₂₃`,
  `Φ₂(jᵢ, Y) = ∏ⱼ (Y − jⱼ)^{B₂(23) i j}`. Row `i` of the table is the root multiset of the modular polynomial at
  `jᵢ`, so the three classes are curves and the half-steps are their 2-isogenies.
* **The family.** `level23_two : HalfStepFamily (Fin 3)`: `q = 2`, `count = brandt23`, masses `2, 3, 6`
  (`12/|Aut E|`), Ward (`brandt23_ward`), Eichler (`brandt23_balance`), mass `11 = (23 − 1)/2` (`mass23_sum`).
* **The golden identity.** `brandt23_golden`: `B₂(23)² + B₂(23) = 1 + 𝟙 mᵀ`. Off the constants the table is the
  golden pair `(−1 ± √5)/2`: for the walk, `9 P² u + 3 P u = u` when `Σ mᵢ uᵢ = 0` (`level23_two_golden`).
* **The sharp rate.** **`level23_two_contracts`**: one averaged half-step contracts the square norm off the
  constants by `(3 + √5)/18 = (φ/3)² ≈ 0.291` (`rate23_eq`, `φ` the golden ratio), against Ramanujan's `8/9`. From
  it: **`level23_two_ramanujan`** (the bound of Ramanujan and Deligne, as `(3 + √5)/2 ≤ 8`), `level23_two_kappa`
  (`κ = 8/9`), **`level23_two_sqLoss`** (the loss of every class observable contracts by `(φ/3)²` at every
  half-step), **`level23_two_poincare`** and `level23_two_dissipation` (the constant `1 − φ/3 = (5 − √5)/6 ≈ 0.460`,
  against `(√2 − 1)²/3 ≈ 0.057` from the bound).
* **With a holonomy.** `level23_two_holonomy`: the half-step with a holonomy of `ClassHolonomy.lean` contracts every
  continuous mean-zero observable by `max (8/9) ℓ²`, `ℓ = 1 − e^{−2β}/linkZ β`. That file states the part between the
  classes with Ramanujan's `κ`; the golden rate would replace `8/9` there if `holonomyStep_sq_le` took a contraction
  `κ` of the walk. At their coupling the part within a class, `ℓ²`, is the larger anyway.
* **The doors.** The clock models of `ClassClock.lean` with the family fixed at level 23: `ClassTimeInput23`,
  `classTimeInput_of_level23`, **`jointExistenceWithGap_of_classTime23`** (reading A, the half-step as the time step,
  with `ProjectedInputRef` and `ConditionalInput`); `ClassBlockInput23`, `classBlockInput_of_level23`,
  **`jointExistenceWithGap_of_classBlock23`** (reading B, the blocking step). Here the bound and `κ < 1` are proved,
  so what is left open is the model alone.

## Why 23

rh-lean calls 23 the Leech prime. The primes below 168 that are `≡ −1 (mod 24)` are `23, 47, 71, 167`
(`MonsterFlip.primes_minusOne_mod24`); the first three are Monster primes and `167` is not. At 23 the whole part off
the constants is the golden pair; at 167 the golden pair is the flip-odd plane only (`MonsterFlip.golden_flipOdd167`),
and the rest of the fifteen classes carry the larger eigenvalue `2.6393`. Three classes are the least that carry
the pair.

## What is not here

* **Supersingularity in Lean.** That the three `j`'s are supersingular is classical, not proved here: `0` and `1728`
  by the congruences, and a finite set closed under `Φ₂` that contains a supersingular `j` and is connected under it is
  the supersingular set. rh-lean does not prove it either (`Brandt167Isogeny.lean`: "Not done").
* **The quaternion order.** That `brandt23` is the Brandt matrix of the maximal order ramified at 23 and `∞` is
  Deuring's correspondence and Sage's computation.
* **Their lattice.** Both models stay open. Their level-`0` lattice is `ℤ⁴`, one class; nothing maps their theory to
  the three curves (`ClassClock.lean`, "What is open").
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.Level23

open Polynomial Finset

/-! ### The modular polynomial `Φ₂` (FLT's, restated) -/

/-- FLT's `ModularCurve.phiTwoC2`. -/
def phiTwoC2 : Polynomial ℤ := -Polynomial.X ^ 2 + 1488 * Polynomial.X - 162000

/-- FLT's `ModularCurve.phiTwoC1`. -/
def phiTwoC1 : Polynomial ℤ :=
  1488 * Polynomial.X ^ 2 + 40773375 * Polynomial.X + 8748000000

/-- FLT's `ModularCurve.phiTwoC0`. -/
def phiTwoC0 : Polynomial ℤ :=
  Polynomial.X ^ 3 - 162000 * Polynomial.X ^ 2 + 8748000000 * Polynomial.X
    - 157464000000000

/-- **The classical modular polynomial `Φ₂(X, Y)`**, as a cubic in `Y` over `ℤ[X]` (FLT's `ModularCurve.phiTwo`). -/
def phiTwo : Polynomial (Polynomial ℤ) :=
  Polynomial.X ^ 3 + Polynomial.C phiTwoC2 * Polynomial.X ^ 2
    + Polynomial.C phiTwoC1 * Polynomial.X + Polynomial.C phiTwoC0

/-- FLT's `ModularCurve.fibrePoly`: `Φ(a, Y)` over a field. -/
def fibrePoly {k : Type*} [Field k] (Φ : Polynomial (Polynomial ℤ)) (a : k) : Polynomial k :=
  Φ.map (Polynomial.eval₂RingHom (Int.castRingHom k) a)

section General

variable {k : Type*} [CommRing k]

theorem eval₂_phiTwoC2 (a : k) :
    phiTwoC2.eval₂ (Int.castRingHom k) a = -a ^ 2 + 1488 * a - 162000 := by
  simp [phiTwoC2]

theorem eval₂_phiTwoC1 (a : k) :
    phiTwoC1.eval₂ (Int.castRingHom k) a = 1488 * a ^ 2 + 40773375 * a + 8748000000 := by
  simp [phiTwoC1]

theorem eval₂_phiTwoC0 (a : k) :
    phiTwoC0.eval₂ (Int.castRingHom k) a
      = a ^ 3 - 162000 * a ^ 2 + 8748000000 * a - 157464000000000 := by
  simp [phiTwoC0]

/-- A monic cubic whose coefficients satisfy Vieta for `r, s, t` is `(X − r)(X − s)(X − t)`. -/
theorem cubic_eq_prod_of_vieta (c2 c1 c0 r s t : k) (h2 : r + s + t = -c2)
    (h1 : r * s + r * t + s * t = c1) (h0 : r * s * t = -c0) :
    X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0 = (X - C r) * (X - C s) * (X - C t) := by
  obtain rfl : c2 = -(r + s + t) := by rw [h2, neg_neg]
  obtain rfl : c1 = r * s + r * t + s * t := h1.symm
  obtain rfl : c0 = -(r * s * t) := by rw [h0, neg_neg]
  simp only [map_neg, map_add, map_mul]
  ring

/-- `∏ⱼ (X − C (J j)) ^ #{l | f l = j} = ∏ₗ (X − C (J (f l)))`. -/
theorem prod_pow_card_fiber {m n : ℕ} (f : Fin m → Fin n) (J : Fin n → k) :
    ∏ j, (X - C (J j)) ^ (univ.filter fun l => f l = j).card = ∏ l, (X - C (J (f l))) := by
  rw [← Finset.prod_fiberwise' univ f (fun j => X - C (J j))]
  exact prod_congr rfl fun j _ => (prod_const _).symm

end General

/-- `Φ₂(a, Y)`, expanded: `Y³ + C₂(a) Y² + C₁(a) Y + C₀(a)`. -/
theorem fibrePoly_phiTwo_eq {k : Type*} [Field k] (a : k) :
    fibrePoly phiTwo a = X ^ 3 + C (phiTwoC2.eval₂ (Int.castRingHom k) a) * X ^ 2
      + C (phiTwoC1.eval₂ (Int.castRingHom k) a) * X + C (phiTwoC0.eval₂ (Int.castRingHom k) a) := by
  simp [fibrePoly, phiTwo]

/-! ### The supersingular `j`'s mod 23 and their 2-isogenies -/

instance fact23 : Fact (Nat.Prime 23) := ⟨by norm_num⟩

/-- **The three supersingular `j`-invariants mod 23**: `0`, `1728 = 3`, `19`. -/
def ssJ23 : Fin 3 → ZMod 23 := ![0, 3, 19]

/-- `1728 = 3` in `𝔽₂₃`. -/
theorem twelve28_eq : (1728 : ZMod 23) = 3 := by decide

theorem ssJ23_injective : Function.Injective ssJ23 := by decide

/-- **Frobenius fixes every supersingular `j` mod 23**: they all lie in `𝔽₂₃`. -/
theorem ssJ23_frobenius (i : Fin 3) : ssJ23 i ^ 23 = ssJ23 i := ZMod.pow_card _

/-- The three `Φ₂`-neighbours of `ssJ23 i`, with multiplicity, as indices. -/
def isoNbr23 : Fin 3 → Fin 3 → Fin 3 := ![![2, 2, 2], ![1, 2, 2], ![0, 1, 2]]

/-- **The Brandt matrix `B₂(23)`** in the order of `ssJ23`. -/
def brandt23 : Fin 3 → Fin 3 → ℕ := ![![0, 0, 3], ![0, 1, 2], ![1, 1, 1]]

/-- Row `i` of `B₂(23)` counts the neighbours of `ssJ23 i` by class. -/
theorem brandt23_eq_card_isoNbr :
    ∀ i j, brandt23 i j = (univ.filter fun l => isoNbr23 i l = j).card := by
  decide +kernel

/-- The raw kernel check of Vieta, on the explicit coefficient formulas. -/
theorem ssJ23_vieta_raw (i : Fin 3) :
    ssJ23 (isoNbr23 i 0) + ssJ23 (isoNbr23 i 1) + ssJ23 (isoNbr23 i 2)
        = -(-ssJ23 i ^ 2 + 1488 * ssJ23 i - 162000) ∧
      ssJ23 (isoNbr23 i 0) * ssJ23 (isoNbr23 i 1) + ssJ23 (isoNbr23 i 0) * ssJ23 (isoNbr23 i 2)
          + ssJ23 (isoNbr23 i 1) * ssJ23 (isoNbr23 i 2)
        = 1488 * ssJ23 i ^ 2 + 40773375 * ssJ23 i + 8748000000 ∧
      ssJ23 (isoNbr23 i 0) * ssJ23 (isoNbr23 i 1) * ssJ23 (isoNbr23 i 2)
        = -(ssJ23 i ^ 3 - 162000 * ssJ23 i ^ 2 + 8748000000 * ssJ23 i - 157464000000000) := by
  revert i; decide +kernel

/-- **`B₂(23)` is the `Φ₂`-correspondence on the supersingular `j`'s.** Over `𝔽₂₃`,
`Φ₂(ssJ23 i, Y) = ∏ⱼ (Y − ssJ23 j) ^ (B₂(23) i j)`: the half-steps of norm 2 between the three classes are the
2-isogenies between the three curves. -/
theorem fibrePoly_phiTwo_ssJ23 (i : Fin 3) :
    fibrePoly phiTwo (ssJ23 i) = ∏ j, (X - C (ssJ23 j)) ^ brandt23 i j := by
  simp only [brandt23_eq_card_isoNbr i]
  rw [prod_pow_card_fiber, fibrePoly_phiTwo_eq, Fin.prod_univ_three]
  obtain ⟨h2, h1, h0⟩ := ssJ23_vieta_raw i
  rw [← eval₂_phiTwoC2 (k := ZMod 23)] at h2
  rw [← eval₂_phiTwoC1 (k := ZMod 23)] at h1
  rw [← eval₂_phiTwoC0 (k := ZMod 23)] at h0
  exact cubic_eq_prod_of_vieta _ _ _ _ _ _ h2 h1 h0

/-! ### The family at 23 -/

/-- The masses `12/|Aut E|`: `2` at `j = 0`, `3` at `j = 1728`, `6` at `j = 19`. -/
def mass23 : Fin 3 → ℕ := ![2, 3, 6]

/-- Ward at 23: every curve has three 2-isogenies. -/
theorem brandt23_ward : ∀ i, ∑ j, brandt23 i j = 2 + 1 := by decide +kernel

/-- Eichler at 23: the table is symmetric for the masses. -/
theorem brandt23_balance : ∀ i j, mass23 i * brandt23 i j = mass23 j * brandt23 j i := by decide +kernel

theorem mass23_pos : ∀ i, 0 < mass23 i := by decide +kernel

/-- **The mass at 23 is `11 = (23 − 1)/2`.** -/
theorem mass23_sum : ∑ i, mass23 i = 11 := by decide +kernel

/-- **The golden identity at 23**: `B₂(23)² + B₂(23) = 1 + 𝟙 mᵀ`, entry by entry. -/
theorem brandt23_golden :
    ∀ i j, ∑ k, brandt23 i k * brandt23 k j + brandt23 i j = (if i = j then 1 else 0) + mass23 j := by
  decide +kernel

/-- **Level 23, half-steps of norm 2: the three supersingular curves.** -/
def level23_two : HalfStepFamily (Fin 3) where
  q := 2
  count := brandt23
  mass := fun i => (mass23 i : ℝ)
  mass_pos := fun i => by exact_mod_cast mass23_pos i
  ward := brandt23_ward
  balance := fun i j => by exact_mod_cast brandt23_balance i j

/-- One averaged half-step on an observable of the class. -/
theorem level23_step (u : Fin 3 → ℝ) (i : Fin 3) :
    level23_two.walk.step u i = (∑ j, (brandt23 i j : ℝ) * u j) / 3 := by
  have e : level23_two.walk.step u i
      = ∑ j, (level23_two.count i j : ℝ) / ((level23_two.q : ℝ) + 1) * u j := rfl
  rw [e, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [level23_two]
  norm_num
  ring

/-- **Two half-steps off the constants: `9 P² u + 3 P u = u`.** The averaged half-step acts on the observables of
weighted sum zero by the golden pair `(−1 ± √5)/6`. -/
theorem level23_two_golden (u : Fin 3 → ℝ) (hu : level23_two.walk.wsum u = 0) (i : Fin 3) :
    level23_two.walk.step (level23_two.walk.step u) i = (u i - 3 * level23_two.walk.step u i) / 9 := by
  have h : 2 * u 0 + 3 * u 1 + 6 * u 2 = 0 := by
    have e : level23_two.walk.wsum u = ∑ i, (mass23 i : ℝ) * u i := rfl
    rw [e] at hu
    simpa [mass23, Fin.sum_univ_three] using hu
  simp only [level23_step, Fin.sum_univ_three]
  fin_cases i <;> simp [brandt23] <;> linear_combination h / 9

/-- The sharp rate at 23: `(3 + √5)/18`. -/
def rate23 : ℝ := (3 + Real.sqrt 5) / 18

/-- **The rate is `(φ/3)²`**, `φ` the golden ratio. -/
theorem rate23_eq : rate23 = (Real.goldenRatio / 3) ^ 2 := by
  rw [div_pow, Real.goldenRatio_sq, rate23, Real.goldenRatio]
  ring

lemma sqrt5_facts : Real.sqrt 5 ^ 2 = 5 ∧ 0 ≤ Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
  refine ⟨Real.sq_sqrt (by norm_num), Real.sqrt_nonneg _, ?_⟩
  rw [show (3 : ℝ) = Real.sqrt 9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma rate23_le_one : rate23 ≤ 1 := by
  obtain ⟨-, -, h3⟩ := sqrt5_facts
  unfold rate23
  linarith

/-- The algebra of the golden bound: `9x = n − 3c` and `c² ≤ n x` give `x ≤ (3 + √5)/18 · n`. -/
lemma golden_bound {n x c : ℝ} (hn : 0 ≤ n) (h9 : 9 * x = n - 3 * c) (hcs : c ^ 2 ≤ n * x) :
    x ≤ rate23 * n := by
  obtain ⟨hs, hs0, -⟩ := sqrt5_facts
  unfold rate23
  by_contra hlt
  have h1 : 0 < x - (3 + Real.sqrt 5) / 18 * n := by linarith [not_le.mp hlt]
  have h2 : 0 < x - (3 - Real.sqrt 5) / 18 * n := by nlinarith
  have h3 : (x - (3 + Real.sqrt 5) / 18 * n) * (x - (3 - Real.sqrt 5) / 18 * n)
      = (81 * x ^ 2 - 27 * n * x + n ^ 2) / 81 := by
    linear_combination (-(n ^ 2) / 324) * hs
  have e : (9 * x - n) ^ 2 = 9 * c ^ 2 := by
    rw [show 9 * x - n = -3 * c by linarith]
    ring
  have h4 : 81 * x ^ 2 - 27 * n * x + n ^ 2 ≤ 0 := by nlinarith
  have h5 := mul_pos h1 h2
  rw [h3] at h5
  linarith

/-- **At 23 one averaged half-step contracts the square norm by `(φ/3)² = (3 + √5)/18` off the constants.** -/
theorem level23_two_contracts : level23_two.walk.Contracts rate23 := by
  intro u hu
  set w := level23_two.walk
  have hP : w.step (w.step u) = fun i => (u i - 3 * w.step u i) / 9 :=
    funext (level23_two_golden u hu)
  have hx : w.ip (w.step u) (w.step u) = (w.ip u u - 3 * w.ip u (w.step u)) / 9 := by
    rw [w.ip_step_left u (w.step u), hP]
    unfold Walk.ip
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hcs := w.ip_sq_le u (w.step u)
  exact golden_bound (w.ip_self_nonneg u) (by rw [hx]; ring) hcs

/-- The contraction from Ramanujan's bound at norm 2: `κ = 8/9`. -/
theorem level23_two_kappa : level23_two.kappa = 8 / 9 := by
  unfold HalfStepFamily.kappa
  simp [level23_two]
  norm_num

theorem level23_two_kappa_lt : level23_two.kappa < 1 := by
  rw [level23_two_kappa]
  norm_num

/-- **The bound of Ramanujan and Deligne at 23**, from the golden rate: `Σ m (B u)² ≤ (3 + √5)/2 · Σ m u² ≤ 8 Σ m u²`. -/
theorem level23_two_ramanujan : level23_two.Ramanujan := by
  intro u hu
  set w := level23_two.walk
  have hc := level23_two_contracts u hu
  obtain ⟨-, -, h3⟩ := sqrt5_facts
  have e1 : ∑ i, level23_two.mass i * (∑ j, (level23_two.count i j : ℝ) * u j) ^ 2
      = 9 * w.ip (w.step u) (w.step u) := by
    unfold Walk.ip
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [level23_step]
    show (mass23 i : ℝ) * (∑ j, (brandt23 i j : ℝ) * u j) ^ 2 = 9 * ((mass23 i : ℝ) * _)
    ring
  have e2 : ∑ i, level23_two.mass i * u i ^ 2 = w.ip u u :=
    Finset.sum_congr rfl fun i _ => by rw [sq]; rfl
  have hq : 4 * (level23_two.q : ℝ) = 8 := by
    simp [level23_two]
    norm_num
  have hn := w.ip_self_nonneg u
  rw [e1, e2, hq]
  unfold rate23 at hc
  nlinarith

/-- **At 23 the loss of a class observable contracts by `(φ/3)²` at every half-step.** No hypothesis. -/
theorem level23_two_sqLoss (u : Fin 3 → ℝ) :
    level23_two.walk.sqLoss (level23_two.walk.step u) ≤ rate23 * level23_two.walk.sqLoss u :=
  level23_two.walk.sqLoss_step_le rate23_le_one level23_two_contracts u

/-- **The Poincaré inequality at 23**, with the constant `1 − φ/3 = (5 − √5)/6`. -/
theorem level23_two_poincare (u : Fin 3 → ℝ) :
    (5 - Real.sqrt 5) / 6 * level23_two.walk.var u ≤ level23_two.walk.loss u := by
  obtain ⟨hs, hs0, -⟩ := sqrt5_facts
  have hr : ((1 + Real.sqrt 5) / 6) ^ 2 = rate23 := by
    unfold rate23
    linear_combination hs / 36
  have h := level23_two.walk.poincare (r := (1 + Real.sqrt 5) / 6) (by positivity)
    (by rw [hr]; exact level23_two_contracts) u
  have e : 1 - (1 + Real.sqrt 5) / 6 = (5 - Real.sqrt 5) / 6 := by ring
  rwa [e] at h

/-- **The entropy at 23 is dissipated at the rate `(5 − √5)/6`.** -/
theorem level23_two_dissipation (f : Fin 3 → ℝ) (hf : ∀ i, 0 < f i) :
    (5 - Real.sqrt 5) / 6 * level23_two.walk.var (fun i => Real.log (f i))
      ≤ level23_two.walk.dissipation f :=
  (level23_two_poincare _).trans (level23_two.walk.loss_log_le_dissipation f hf)

/-! ### With a holonomy -/

section holonomy

open YangMills.ClassHolonomy YangMills.LatticeLetter

variable (G : YM.Gauge)

/-- **At 23 every observable of the three curves and a holonomy contracts** by `max (8/9) (1 − e^{−2β}/linkZ β)²`
at every half-step. No hypothesis. -/
theorem level23_two_holonomy {β : ℝ} (hβ : 0 ≤ β) {f : Fin 3 → G.El → ℝ} (hf : ∀ j, Continuous (f j))
    (h0 : ∑ j, level23_two.mass j * classMean G f j = 0) :
    sqNorm G level23_two (holonomyStep G level23_two β f)
      ≤ max (8 / 9) ((1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2) * sqNorm G level23_two f := by
  have h := holonomyStep_contracts G level23_two hβ level23_two_ramanujan hf h0
  rwa [level23_two_kappa] at h

end holonomy

end YangMills.Level23

/-! ### The doors at level 23 -/

namespace YangMills

open ClassClock Level23

/-- **Reading A at level 23 (open).** Every family with their history and reference coupling above `6.5·10⁵` has a
class model of its reference-level theory on the three supersingular curves mod 23. -/
def ClassTimeInput23 : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    (650000 : ℝ) < C.path.levels.clock.bar → Nonempty (ClassTimeModel C.path level23_two)

/-- At level 23 the bound and `κ < 1` are proved, so a model there is reading A. -/
theorem classTimeInput_of_level23 (h : ClassTimeInput23) : ClassTimeInput :=
  fun g hg C hm hbar =>
    ⟨Fin 3, inferInstance, level23_two, level23_two_ramanujan, level23_two_kappa_lt, h g hg C hm hbar⟩

/-- **The terminal from reading A at level 23** and the two decay statements of the descent. -/
theorem jointExistenceWithGap_of_classTime23 (h : ClassTimeInput23) (h1 : ProjectedInputRef)
    (h2 : ConditionalInput) : JointExistenceWithGap :=
  jointExistenceWithGap_of_classTime (classTimeInput_of_level23 h) h1 h2

/-- **Reading B at level 23 (open).** Every family with their history has a class model of its descent on the three
supersingular curves mod 23, with a linear clock. -/
def ClassBlockInput23 : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes → Nonempty (ClassBlockModel C level23_two)

/-- At level 23 the bound and `κ < 1` are proved, so a model there is reading B. -/
theorem classBlockInput_of_level23 (h : ClassBlockInput23) : ClassBlockInput :=
  fun g hg C hm => ⟨Fin 3, inferInstance, level23_two, level23_two_ramanujan, level23_two_kappa_lt, h g hg C hm⟩

/-- **The terminal from reading B at level 23.** -/
theorem jointExistenceWithGap_of_classBlock23 (h : ClassBlockInput23) : JointExistenceWithGap :=
  jointExistenceWithGap_of_classBlock (classBlockInput_of_level23 h)

end YangMills
