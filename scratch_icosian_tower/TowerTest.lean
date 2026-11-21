import Mathlib

/-! Scratch: the Mathlib pieces of the icosian Iwasawa tower, checked against Mathlib alone. -/

set_option autoImplicit false

open NumberField

namespace TowerTest

/-- The `n`-th layer of the cyclotomic `ℤ₅`-tower over `ℚ(√5)`: the maximal real subfield of `ℚ(ζ_{5^{n+1}})`. -/
noncomputable abbrev layer (n : ℕ) : Subfield (CyclotomicField (5 ^ (n + 1)) ℚ) :=
  maximalRealSubfield (CyclotomicField (5 ^ (n + 1)) ℚ)

example (n : ℕ) : IsTotallyReal (layer n) := inferInstance

example (n : ℕ) : NumberField (layer n) := inferInstance

noncomputable example (n : ℕ) : ℕ := classNumber (layer n)

open Quaternion in
/-- **The icosian algebra is totally definite over every field with a real embedding.** -/
theorem definite {K : Type*} [Field K] (σ : K →+* ℝ) (x : ℍ[K]) :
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

end TowerTest
