import Mathlib
import YMGap.IcosianBaseChange

/-!
# The Iwasawa tower of the icosians: the cyclotomic `ℤ₅`-tower over `ℚ(√5)`, every layer (2026-11-21)

Tom, 2026-11-21: "now build the Iwasawa towers instead of brandt"; before it, in rh-lean, "it's the icosian work is
Iwasawa towers" (`intake/raw/plans_2026-11-20/alpo_remark/NOTES.md`, "The icosian work as the Iwasawa tower") and "we
shoud really change the brandt towers to Iwasawa towers", "via the iconsin" (`plans_2026-11-20/alpo_links/NOTES.md`).

A Brandt tower is a tower of levels (the definite quaternion algebra over `ℚ` ramified at `p`, `p` growing). The
Iwasawa tower is a tower of fields: the icosian algebra `(−1, −1)` over the layers of the cyclotomic `ℤ₅`-extension of
`ℚ(√5)`. `(−1, −1)_{ℚ(√5)}` is unramified at every finite place, so over every layer it stays the totally definite
algebra of discriminant one (rh-lean's note, classical); its maximal order there is the icosian ring extended. Every
statement here is for every layer `n`; no layer is singled out.

## What is here

* **The layers.** `layer n`: the maximal real subfield of `ℚ(ζ_{5^{n+1}})` (Mathlib's `maximalRealSubfield`), a totally
  real number field with a class number (Mathlib). It is the `n`-th layer `ℚ(√5)·ℚ_n` of the cyclotomic `ℤ₅`-tower
  (degree `2·5ⁿ`, `layer 0 = ℚ(√5)`; classical, not proved here: Mathlib has no CM structure on cyclotomic fields at
  this pin).
* **The icosian algebra is totally definite over every layer** (`icosian_definite`, for any field with a real
  embedding): `σ(nrd x) = Σ σ(xᵢ)² ≥ 0`, zero only at `x = 0`.
* **The prime 2 stays inert up the whole tower.** `v5_sixteen`, `v5_four` (lifting the exponent:
  `v₅(16^{5ⁿ} − 1) = v₅(4^{5ⁿ} + 1) = n + 1`), `two_pow_full` (`2^{4·5ⁿ} = 1`), `two_pow_half` (`2^{2·5ⁿ} = −1`),
  **`two_order`** (2 is a primitive root mod `5^{n+1}` for every `n`), **`two_inert`** (no `2^k`, `0 < k < 2·5ⁿ`, is
  `±1`): the class of 2 in `(ℤ/5^{n+1})ˣ/{±1}`, the Galois group of the layer, has order `2·5ⁿ`, the degree. By
  cyclotomic reciprocity (classical) the Frobenius at 2 generates the layer's Galois group: 2 is inert in every layer,
  its residue degree is `2·5ⁿ`, the prime above it has norm `2^{2·5ⁿ}` (and the local degree is even, so the icosian
  algebra is split there).
* **The rungs** (rh-lean `RH.ExponentEveryLevel`, ported: `dk`, `pw_eq_dk`, `dk_cos`, `rung_angle`, `dk_sq_le`;
  `scratch_icosian_tower/ExponentEveryLevel.pin.diff`). `dk λ q x = αˣ + βˣ` for `α + β = λ`, `αβ = q`.
  **`dk_comp`**: `dk(dk(λ, q, m), qᵐ, k) = dk(λ, q, mk)`, one layer of a cyclic tower is a rung of the rung.
* **The eigenvalue up the tower.** `towerRung λ n = dk λ 2 (2·5ⁿ)`: the base change to `layer n` of a Hecke eigenvalue
  `λ = a₂` at 2, its eigenvalue at the inert prime above 2. **`towerRung_zero`**: `λ² − 4`, the base change to
  `ℚ(√5)` of `IcosianBaseChange` (`rung_two`). **`towerRung_succ`**: the next layer is the fifth rung,
  `towerRung λ (n + 1) = dk (towerRung λ n) (2^{2·5ⁿ}) 5`. **`towerRung_sq_le`**: if `λ² ≤ 8` then
  `(towerRung λ n)² ≤ 4·2^{2·5ⁿ} = 4 N(𝔭₂)`, Ramanujan at every layer.
* **Every level, every layer.** **`tower_of_family`**: for any half-step family of norm 2 with the bound of Ramanujan
  and Deligne, every eigenvalue off the constants stays inside the bound at every layer. **`tower_of_weil`**: with
  `WeilEveryLevel`, the same for every odd prime level and every layer.
* **The tower's Iwasawa invariants.** `IwasawaZero`: `5 ∤ h(layer n)` for every `n` (classical: `h(ℚ(√5)) = 1` and the
  tower is totally ramified at the one prime above 5, so the `5`-part of the class number never grows; Iwasawa's
  `μ = λ = ν = 0` here). **`iwasawa_invariants_zero`**: from it, `v₅(h(layer n)) = 0 = μ·5ⁿ + λ·n + ν` at every layer.
  Its `sorry` is in `IcosianEveryLevel.lean`.

## What is not here

That `layer n` has degree `2·5ⁿ` and that Frobenius at 2 is the class of 2 (Mathlib has neither at this pin); that the
icosian algebra is unramified at the finite places of every layer (no local quaternion theory in Mathlib); the icosian
classes over a layer and their Hecke operators (the eigenvalues here are those of the base change, from the levels over
`ℚ`); the masses `2^{1−d}|ζ_{layer n}(−1)| h` and Birch–Tate's `#K₂` (rh-lean's Sage table to `n = 2`); the 2-power
cyclotomic tower of the alpo.ge tree (not built).
-/

set_option autoImplicit false

namespace YangMills.IcosianTower

open NumberField
open YangMills.IcosianBaseChange (step TwoIsogenyLevel WeilEveryLevel lam_sq_le)

/-- The `n`-th layer of the cyclotomic `ℤ₅`-tower over `ℚ(√5)`: the maximal real subfield of `ℚ(ζ_{5^{n+1}})`. -/
noncomputable abbrev layer (n : ℕ) : Subfield (CyclotomicField (5 ^ (n + 1)) ℚ) :=
  maximalRealSubfield (CyclotomicField (5 ^ (n + 1)) ℚ)

example (n : ℕ) : IsTotallyReal (layer n) := inferInstance

example (n : ℕ) : NumberField (layer n) := inferInstance

noncomputable example (n : ℕ) : ℕ := classNumber (layer n)

open Quaternion in
/-- **The icosian algebra is totally definite over every field with a real embedding.** -/
theorem icosian_definite {K : Type*} [Field K] (σ : K →+* ℝ) (x : ℍ[K]) :
    0 ≤ σ (normSq x) ∧ (σ (normSq x) = 0 → x = 0) := by
  rw [normSq_def']
  simp only [map_add, map_pow]
  refine ⟨by positivity, fun h => ?_⟩
  have h1 : σ x.re = 0 := by nlinarith [sq_nonneg (σ x.re), sq_nonneg (σ x.imI), sq_nonneg (σ x.imJ), sq_nonneg (σ x.imK)]
  have h2 : σ x.imI = 0 := by nlinarith [sq_nonneg (σ x.re), sq_nonneg (σ x.imI), sq_nonneg (σ x.imJ), sq_nonneg (σ x.imK)]
  have h3 : σ x.imJ = 0 := by nlinarith [sq_nonneg (σ x.re), sq_nonneg (σ x.imI), sq_nonneg (σ x.imJ), sq_nonneg (σ x.imK)]
  have h4 : σ x.imK = 0 := by nlinarith [sq_nonneg (σ x.re), sq_nonneg (σ x.imI), sq_nonneg (σ x.imJ), sq_nonneg (σ x.imK)]
  ext <;> simp_all [map_eq_zero_iff σ σ.injective]

/-- `5^{n+1}` divides `16^{5^n} − 1` exactly once more than `5^n` does (lifting the exponent). -/
theorem v5_sixteen (n : ℕ) : padicValNat 5 (16 ^ (5 ^ n) - 1 ^ (5 ^ n)) = n + 1 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [padicValNat.pow_sub_pow (p := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (pow_ne_zero _ (by norm_num))]
  rw [padicValNat.prime_pow, show (16 - 1 : ℕ) = 5 * 3 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat.self (by norm_num), padicValNat.eq_zero_of_not_dvd (by norm_num)]
  ring

/-- `5^{n+1}` divides `4^{5^n} + 1` (lifting the exponent, odd power). -/
theorem v5_four (n : ℕ) : padicValNat 5 (4 ^ (5 ^ n) + 1 ^ (5 ^ n)) = n + 1 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [padicValNat.pow_add_pow (p := 5) (by decide) (by norm_num) (by norm_num) (Odd.pow (by decide)), padicValNat.prime_pow,
    show (4 + 1 : ℕ) = 5 by norm_num, padicValNat.self (by norm_num)]
  ring

theorem two_pow_full (n : ℕ) : (2 : ZMod (5 ^ (n + 1))) ^ (4 * 5 ^ n) = 1 := by
  have hd : 5 ^ (n + 1) ∣ 16 ^ (5 ^ n) - 1 := by
    have := pow_padicValNat_dvd (p := 5) (n := 16 ^ (5 ^ n) - 1 ^ (5 ^ n))
    rw [v5_sixteen, one_pow] at this
    exact this
  have h1 : 1 ≤ 16 ^ (5 ^ n) := Nat.one_le_pow _ _ (by norm_num)
  have := (ZMod.natCast_eq_zero_iff _ _).2 hd
  rw [Nat.cast_sub h1, Nat.cast_pow, sub_eq_zero] at this
  rw [pow_mul, show (2 : ZMod (5 ^ (n + 1))) ^ 4 = 16 by norm_num]
  exact_mod_cast this

theorem two_pow_half (n : ℕ) : (2 : ZMod (5 ^ (n + 1))) ^ (2 * 5 ^ n) = -1 := by
  have hd : 5 ^ (n + 1) ∣ 4 ^ (5 ^ n) + 1 := by
    have := pow_padicValNat_dvd (p := 5) (n := 4 ^ (5 ^ n) + 1 ^ (5 ^ n))
    rw [v5_four, one_pow] at this
    exact this
  have := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at this
  rw [pow_mul, show (2 : ZMod (5 ^ (n + 1))) ^ 2 = 4 by norm_num]
  exact eq_neg_of_add_eq_zero_left this

theorem neg_one_ne_one_layer (n : ℕ) : (-1 : ZMod (5 ^ (n + 1))) ≠ 1 := by
  haveI : Fact (2 < 5 ^ (n + 1)) := ⟨lt_of_lt_of_le (by norm_num) (Nat.le_self_pow (by omega) 5)⟩
  exact ZMod.neg_one_ne_one

/-- **2 is a primitive root mod `5^{n+1}`, for every `n`.** -/
theorem two_order (n : ℕ) : orderOf (2 : ZMod (5 ^ (n + 1))) = 4 * 5 ^ n := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by positivity) (two_pow_full n) fun p hp hpd => ?_
  have hp25 : p = 2 ∨ p = 5 := by
    rcases (Nat.Prime.dvd_mul hp).1 hpd with h | h
    · left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
        (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using h))
    · right; exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 (hp.dvd_of_dvd_pow h)
  rcases hp25 with rfl | rfl
  · rw [show 4 * 5 ^ n / 2 = 2 * 5 ^ n by omega, two_pow_half]
    exact neg_one_ne_one_layer n
  · intro h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
      rcases n with _ | m
      · exact absurd hpd (by norm_num)
      · exact ⟨m, rfl⟩
    rw [show 4 * 5 ^ (m + 1) / 5 = 4 * 5 ^ m by rw [pow_succ]; omega, pow_mul,
      show (2 : ZMod (5 ^ (m + 1 + 1))) ^ 4 = 16 by norm_num] at h
    have h16 : ((16 ^ (5 ^ m) - 1 : ℕ) : ZMod (5 ^ (m + 1 + 1))) = 0 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num)), Nat.cast_pow]; push_cast; rw [h, sub_self]
    have hd := (ZMod.natCast_eq_zero_iff _ _).1 h16
    haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have hne : 16 ^ (5 ^ m) - 1 ≠ 0 := by
      have : 1 < 16 ^ (5 ^ m) := Nat.one_lt_pow (pow_ne_zero _ (by norm_num)) (by norm_num)
      omega
    have hle := (padicValNat_dvd_iff_le hne).1 hd
    have hv := v5_sixteen m
    rw [one_pow] at hv
    omega

/-- **2 stays inert up the tower**: no power `2^k` with `0 < k < 2·5ⁿ` is `±1` mod `5^{n+1}`, and `2^{2·5ⁿ} = −1`: the
class of 2 in `(ℤ/5^{n+1})ˣ/{±1}`, the Galois group of the layer, has order `2·5ⁿ`, the degree of the layer. -/
theorem two_inert (n k : ℕ) (hk : 0 < k) (hk' : k < 2 * 5 ^ n) :
    (2 : ZMod (5 ^ (n + 1))) ^ k ≠ 1 ∧ (2 : ZMod (5 ^ (n + 1))) ^ k ≠ -1 := by
  have key : ∀ y : ZMod (5 ^ (n + 1)), y ^ 2 = 1 → (2 : ZMod (5 ^ (n + 1))) ^ k = y → False := by
    intro y hy h
    have h2 : (2 : ZMod (5 ^ (n + 1))) ^ (2 * k) = 1 := by rw [mul_comm, pow_mul, h, hy]
    have := orderOf_dvd_of_pow_eq_one h2
    rw [two_order] at this
    obtain ⟨c, hc⟩ := this
    have : 2 * 5 ^ n ∣ k := ⟨c, Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) (by rw [hc]; ring)⟩
    exact absurd (Nat.le_of_dvd hk this) (by omega)
  exact ⟨fun h => key 1 (one_pow _) h, fun h => key (-1) (by ring) h⟩

/-! ## Rungs (rh-lean `RH.ExponentEveryLevel`, `RH.ExponentLadder.pw`) -/

def pw {R : Type*} [CommRing R] (a b : R) (k : ℕ) : R := a ^ k + b ^ k

def dk {R : Type*} [CommRing R] (lam q : R) : ℕ → R
  | 0 => 2
  | 1 => lam
  | (x + 2) => lam * dk lam q (x + 1) - q * dk lam q x

theorem dk_succ_succ {R : Type*} [CommRing R] (lam q : R) (x : ℕ) :
    dk lam q (x + 2) = lam * dk lam q (x + 1) - q * dk lam q x := rfl

theorem pw_eq_dk_aux {R : Type*} [CommRing R] (a b : R) (x : ℕ) :
    pw a b x = dk (a + b) (a * b) x ∧ pw a b (x + 1) = dk (a + b) (a * b) (x + 1) := by
  induction x with
  | zero => exact ⟨by simp [pw, dk, one_add_one_eq_two], by simp [pw, dk]⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [dk_succ_succ, ← ih.1, ← ih.2]
    unfold pw
    ring

theorem pw_eq_dk {R : Type*} [CommRing R] (a b : R) (x : ℕ) : pw a b x = dk (a + b) (a * b) x :=
  (pw_eq_dk_aux a b x).1

theorem dk_map_aux {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (lam q : R) (x : ℕ) :
    f (dk lam q x) = dk (f lam) (f q) x ∧ f (dk lam q (x + 1)) = dk (f lam) (f q) (x + 1) := by
  induction x with
  | zero => exact ⟨by simp [dk, map_ofNat], by simp [dk]⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [dk_succ_succ, dk_succ_succ, map_sub, map_mul, map_mul, ih.1, ih.2]

theorem dk_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (lam q : R) (x : ℕ) :
    f (dk lam q x) = dk (f lam) (f q) x := (dk_map_aux f lam q x).1

/-- **One layer up is a rung of the rung**: `dk(dk(λ, q, m), q^m, k) = dk(λ, q, mk)`. -/
theorem dk_comp (lam q : ℝ) (m k : ℕ) : dk (dk lam q m) (q ^ m) k = dk lam q (m * k) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((lam : ℂ) ^ 2 - 4 * q) (n := 2) (by norm_num)
  set a : ℂ := (lam + s) / 2
  set b : ℂ := (lam - s) / 2
  have hab : a + b = lam := by simp only [a, b]; ring
  have hq : a * b = q := by simp only [a, b]; linear_combination (-1 / 4 : ℂ) * hs
  apply Complex.ofReal_injective
  have e1 := dk_map Complex.ofRealHom (dk lam q m) (q ^ m) k
  have e2 := dk_map Complex.ofRealHom lam q m
  have e3 := dk_map Complex.ofRealHom lam q (m * k)
  simp only [Complex.ofRealHom_eq_coe, map_pow] at e1 e2 e3
  rw [e1, e2, e3, ← hab, ← hq, ← pw_eq_dk, ← pw_eq_dk, mul_pow, show pw a b m = a ^ m + b ^ m from rfl,
    ← pw_eq_dk]
  simp only [pw, ← pow_mul]

theorem dk_cos_aux (s θ : ℝ) (x : ℕ) :
    dk (2 * s * Real.cos θ) (s ^ 2) x = 2 * s ^ x * Real.cos (x * θ) ∧
      dk (2 * s * Real.cos θ) (s ^ 2) (x + 1) = 2 * s ^ (x + 1) * Real.cos ((x + 1 : ℕ) * θ) := by
  induction x with
  | zero => exact ⟨by simp [dk], by simp [dk]⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [dk_succ_succ, ih.1, ih.2]
    have hc : Real.cos ((n + 1 + 1 : ℕ) * θ) =
        2 * Real.cos θ * Real.cos ((n + 1 : ℕ) * θ) - Real.cos (n * θ) := by
      have e1 : ((n + 1 + 1 : ℕ) : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
      have e2 : (n : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
      rw [e1, e2, Real.cos_add, Real.cos_sub]
      ring
    rw [hc]
    ring

/-- **A rung multiplies the angle.** With `λ = 2s cos θ` and `q = s²`, the rung `x` is `2 s^x cos(xθ)`. -/
theorem dk_cos (s θ : ℝ) (x : ℕ) : dk (2 * s * Real.cos θ) (s ^ 2) x = 2 * s ^ x * Real.cos (x * θ) :=
  (dk_cos_aux s θ x).1

/-- **Every rung from the first.** If `λ² ≤ 4q` (`q > 0`) there is an angle `θ` with `λ = 2√q cos θ`; every rung is
`2 q^{x/2} cos(xθ)` and its deficit is `4q^x − (rung)² = 4q^x sin²(xθ)`. -/
theorem rung_angle (lam q : ℝ) (hq : 0 < q) (h : lam ^ 2 ≤ 4 * q) :
    ∃ θ : ℝ, lam = 2 * Real.sqrt q * Real.cos θ ∧
      ∀ x : ℕ, dk lam q x = 2 * Real.sqrt q ^ x * Real.cos (x * θ) ∧
        4 * q ^ x - dk lam q x ^ 2 = 4 * q ^ x * Real.sin (x * θ) ^ 2 := by
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hs2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
  have ht2 : (lam / (2 * Real.sqrt q)) ^ 2 ≤ 1 := by
    rw [div_pow, mul_pow, hs2, div_le_one (by positivity)]
    linarith
  obtain ⟨h1, h2⟩ := abs_le.mp (sq_le_one_iff_abs_le_one _ |>.mp ht2)
  have hl : lam = 2 * Real.sqrt q * Real.cos (Real.arccos (lam / (2 * Real.sqrt q))) := by
    rw [Real.cos_arccos h1 h2]
    field_simp
  refine ⟨Real.arccos (lam / (2 * Real.sqrt q)), hl, fun x => ?_⟩
  have hd : dk lam q x = 2 * Real.sqrt q ^ x * Real.cos (x * Real.arccos (lam / (2 * Real.sqrt q))) := by
    have := dk_cos (Real.sqrt q) (Real.arccos (lam / (2 * Real.sqrt q))) x
    rw [← hl, hs2] at this
    exact this
  refine ⟨hd, ?_⟩
  have hpow : (Real.sqrt q ^ x) ^ 2 = q ^ x := by rw [← pow_mul, mul_comm, pow_mul, hs2]
  rw [hd, mul_pow, mul_pow, hpow, Real.sin_sq]
  ring

/-- Under `λ² ≤ 4q` every rung is under its bound: `(rung x)² ≤ 4q^x`. -/
theorem dk_sq_le (lam q : ℝ) (hq : 0 < q) (h : lam ^ 2 ≤ 4 * q) (x : ℕ) : dk lam q x ^ 2 ≤ 4 * q ^ x := by
  obtain ⟨θ, -, hθ⟩ := rung_angle lam q hq h
  have h1 := (hθ x).2
  have h2 : 0 ≤ 4 * q ^ x * Real.sin (x * θ) ^ 2 := by positivity
  linarith


/-! ## The eigenvalue up the tower -/

/-- **The base change to `layer n` of a Hecke eigenvalue `λ` at 2**: its eigenvalue at the inert prime above 2, of norm
`2^{2·5ⁿ}`. -/
noncomputable def towerRung (lam : ℝ) (n : ℕ) : ℝ := dk lam 2 (2 * 5 ^ n)

/-- At `ℚ(√5)` (`n = 0`): `λ² − 4`, the inert base change of `IcosianBaseChange`. -/
theorem towerRung_zero (lam : ℝ) : towerRung lam 0 = lam ^ 2 - 4 := by
  simp only [towerRung, pow_zero, mul_one]
  rw [dk_succ_succ]
  simp [dk]; ring

/-- **One layer up is the fifth rung**: `towerRung λ (n + 1) = dk (towerRung λ n) (2^{2·5ⁿ}) 5`. -/
theorem towerRung_succ (lam : ℝ) (n : ℕ) :
    towerRung lam (n + 1) = dk (towerRung lam n) (2 ^ (2 * 5 ^ n)) 5 := by
  simp only [towerRung]
  rw [dk_comp, pow_succ]
  ring_nf

/-- **Ramanujan at every layer**: if `λ² ≤ 8` then `(towerRung λ n)² ≤ 4·2^{2·5ⁿ}`. -/
theorem towerRung_sq_le (lam : ℝ) (h : lam ^ 2 ≤ 8) (n : ℕ) : towerRung lam n ^ 2 ≤ 4 * 2 ^ (2 * 5 ^ n) :=
  dk_sq_le lam 2 (by norm_num) (by linarith) _

/-! ## Every level, every layer -/

/-- **A Ramanujan family of norm 2 stays inside the bound at every layer of the tower.** -/
theorem tower_of_family {ι : Type*} [Fintype ι] (F : HalfStepFamily ι) (hR : F.Ramanujan) (hq : F.q = 2)
    (v : ι → ℝ) (lam : ℝ) (hv : step F v = lam • v) (hperp : ∑ i, F.mass i * v i = 0) (hne : v ≠ 0) (n : ℕ) :
    towerRung lam n ^ 2 ≤ 4 * 2 ^ (2 * 5 ^ n) := by
  have h := lam_sq_le F hR v lam hv hperp hne
  rw [hq] at h
  exact towerRung_sq_le lam (by norm_num at h ⊢; linarith) n

/-- **Every odd prime level, every layer**, with the Weil bound at every level. -/
theorem tower_of_weil (hW : WeilEveryLevel) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (K : Type) [Field K]
    [CharP K p] (ι : Type) [Fintype ι] (L : TwoIsogenyLevel p K ι) (v : ι → ℝ) (lam : ℝ)
    (hv : step L.F v = lam • v) (hperp : ∑ i, L.F.mass i * v i = 0) (hne : v ≠ 0) (n : ℕ) :
    towerRung lam n ^ 2 ≤ 4 * 2 ^ (2 * 5 ^ n) :=
  tower_of_family L.F (hW p hp hp2 K ι L) L.q_eq v lam hv hperp hne n

/-! ## The tower's Iwasawa invariants -/

/-- **The `5`-part of the class number never grows up the tower (open here).** Classical: `h(ℚ(√5)) = 1` and the
cyclotomic `ℤ₅`-tower is totally ramified at the one prime above 5. -/
def IwasawaZero : Prop := ∀ n : ℕ, ¬ 5 ∣ classNumber (layer n)

/-- **Iwasawa's invariants of the tower are zero**: `v₅(h(layer n)) = μ·5ⁿ + λ·n + ν` with `μ = λ = ν = 0`. -/
theorem iwasawa_invariants_zero (h : IwasawaZero) (n : ℕ) :
    (padicValNat 5 (classNumber (layer n)) : ℤ) = 0 * 5 ^ n + 0 * n + 0 := by
  rw [padicValNat.eq_zero_of_not_dvd (h n)]
  simp

end YangMills.IcosianTower
