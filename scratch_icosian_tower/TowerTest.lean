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

/-! ## Every prime: the Frobenius class and the residue degree -/

/-- `±1` in the units mod `5^{n+1}`. -/
abbrev pmOne (n : ℕ) : Subgroup (ZMod (5 ^ (n + 1)))ˣ := Subgroup.zpowers (-1)

/-- **The Galois group of `layer n`**, `(ℤ/5^{n+1})ˣ/{±1}`. -/
abbrev galLayer (n : ℕ) := (ZMod (5 ^ (n + 1)))ˣ ⧸ pmOne n

theorem coprime_pow {ℓ : ℕ} (hℓ : ℓ.Coprime 5) (n : ℕ) : ℓ.Coprime (5 ^ (n + 1)) := hℓ.pow_right _

/-- **The Frobenius class of `ℓ` in the layer** (cyclotomic reciprocity: `σ_ℓ(ζ) = ζ^ℓ`, classical). -/
noncomputable def frob (ℓ : ℕ) (hℓ : ℓ.Coprime 5) (n : ℕ) : galLayer n :=
  QuotientGroup.mk (ZMod.unitOfCoprime ℓ (coprime_pow hℓ n))

/-- **The residue degree of `ℓ` in `layer n`**: the order of its Frobenius class. -/
noncomputable def resDeg (ℓ : ℕ) (hℓ : ℓ.Coprime 5) (n : ℕ) : ℕ := orderOf (frob ℓ hℓ n)

theorem neg_one_unit_ne_one (n : ℕ) : (-1 : (ZMod (5 ^ (n + 1)))ˣ) ≠ 1 := by
  intro h
  exact neg_one_ne_one_layer n (by simpa using congrArg Units.val h)

theorem card_pmOne (n : ℕ) : Nat.card (pmOne n) = 2 := by
  rw [Nat.card_zpowers]
  exact orderOf_eq_prime (by simp) (neg_one_unit_ne_one n)

theorem card_units_layer (n : ℕ) : Nat.card (ZMod (5 ^ (n + 1)))ˣ = 4 * 5 ^ n := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow (by norm_num) (by omega)]
  simp [pow_succ]; ring

/-- **The Galois group of the layer has order `2·5ⁿ`**, the degree of the layer. -/
theorem card_galLayer (n : ℕ) : Nat.card (galLayer n) = 2 * 5 ^ n := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (pmOne n)
  rw [card_units_layer, card_pmOne] at h
  unfold galLayer
  omega

/-- **The residue degree divides the degree of the layer.** -/
theorem resDeg_dvd (ℓ : ℕ) (hℓ : ℓ.Coprime 5) (n : ℕ) : resDeg ℓ hℓ n ∣ 2 * 5 ^ n := by
  rw [← card_galLayer]; exact orderOf_dvd_natCard _

theorem resDeg_pos (ℓ : ℕ) (hℓ : ℓ.Coprime 5) (n : ℕ) : 0 < resDeg ℓ hℓ n :=
  Nat.pos_of_dvd_of_pos (resDeg_dvd ℓ hℓ n) (by positivity)

/-- **The number of primes of `layer n` above `ℓ`**: `2·5ⁿ / f`. -/
noncomputable def numPrimes (ℓ : ℕ) (hℓ : ℓ.Coprime 5) (n : ℕ) : ℕ := 2 * 5 ^ n / resDeg ℓ hℓ n

theorem resDeg_mul_numPrimes (ℓ : ℕ) (hℓ : ℓ.Coprime 5) (n : ℕ) :
    resDeg ℓ hℓ n * numPrimes ℓ hℓ n = 2 * 5 ^ n := Nat.mul_div_cancel' (resDeg_dvd ℓ hℓ n)

theorem mem_pmOne {n : ℕ} (u : (ZMod (5 ^ (n + 1)))ˣ) : u ∈ pmOne n ↔ u = 1 ∨ u = -1 := by
  constructor
  · rintro ⟨k, rfl⟩
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left; exact Even.neg_one_zpow ⟨m, rfl⟩
    · right; exact Odd.neg_one_zpow ⟨m, rfl⟩
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _

/-- **At `ℓ = 2` the residue degree is the whole degree** (`two_inert`): 2 is inert in every layer. -/
theorem resDeg_two (n : ℕ) : resDeg 2 (by norm_num) n = 2 * 5 ^ n := by
  unfold resDeg frob
  rw [orderOf_eq_iff (by positivity)]
  constructor
  · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_pmOne]
    right; ext; simp [two_pow_half]
  · intro k hk hk0 h
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_pmOne] at h
    have hi := two_inert n k hk0 hk
    rcases h with h | h
    · exact hi.1 (by simpa using congrArg Units.val h)
    · exact hi.2 (by simpa using congrArg Units.val h)

/-- Reduction from layer `n + 1` to layer `n` on the units. -/
noncomputable def red (n : ℕ) : (ZMod (5 ^ (n + 1 + 1)))ˣ →* (ZMod (5 ^ (n + 1)))ˣ :=
  Units.map (ZMod.castHom (pow_dvd_pow 5 (Nat.le_succ (n + 1))) (ZMod (5 ^ (n + 1)))).toMonoidHom

theorem red_neg_one (n : ℕ) : red n (-1) = -1 := by
  ext; simp [red]

theorem pmOne_le_comap (n : ℕ) : pmOne (n + 1) ≤ (pmOne n).comap (red n) := by
  rw [Subgroup.zpowers_le, Subgroup.mem_comap, red_neg_one]
  exact Subgroup.mem_zpowers _

/-- **The restriction from layer `n + 1` to layer `n`** on the Galois groups. -/
noncomputable def restrict (n : ℕ) : galLayer (n + 1) →* galLayer n :=
  QuotientGroup.map (pmOne (n + 1)) (pmOne n) (red n) (pmOne_le_comap n)

theorem restrict_frob (ℓ : ℕ) (hℓ : ℓ.Coprime 5) (n : ℕ) : restrict n (frob ℓ hℓ (n + 1)) = frob ℓ hℓ n := by
  unfold restrict frob
  rw [QuotientGroup.map_mk]
  congr 1
  ext
  simp [red, ZMod.coe_unitOfCoprime, ZMod.cast_natCast (pow_dvd_pow 5 (Nat.le_succ (n + 1)))]

/-- **Up the tower the residue degree grows by a divisor**: `f(n) ∣ f(n + 1)`. -/
theorem resDeg_dvd_succ (ℓ : ℕ) (hℓ : ℓ.Coprime 5) (n : ℕ) : resDeg ℓ hℓ n ∣ resDeg ℓ hℓ (n + 1) := by
  unfold resDeg
  rw [← restrict_frob ℓ hℓ n]
  exact orderOf_map_dvd _ _

/-! ## The eigenvalue at every prime of every layer -/

/-- **The base change to `layer n` of a Hecke eigenvalue `λ` at `ℓ`**: its eigenvalue at each prime above `ℓ`, of norm
`ℓ^f`, `f` the residue degree. -/
noncomputable def towerRungAt (ℓ : ℕ) (hℓ : ℓ.Coprime 5) (lam : ℝ) (n : ℕ) : ℝ := dk lam ℓ (resDeg ℓ hℓ n)

/-- **One layer up, at every prime**: `towerRungAt ℓ λ (n + 1) = dk (towerRungAt ℓ λ n) (ℓ^{f(n)}) (f(n+1)/f(n))`. -/
theorem towerRungAt_succ (ℓ : ℕ) (hℓ : ℓ.Coprime 5) (lam : ℝ) (n : ℕ) :
    towerRungAt ℓ hℓ lam (n + 1) =
      dk (towerRungAt ℓ hℓ lam n) ((ℓ : ℝ) ^ resDeg ℓ hℓ n) (resDeg ℓ hℓ (n + 1) / resDeg ℓ hℓ n) := by
  unfold towerRungAt
  rw [dk_comp, Nat.mul_div_cancel' (resDeg_dvd_succ ℓ hℓ n)]

/-- **Ramanujan at every prime of every layer**: if `λ² ≤ 4ℓ` then `(towerRungAt ℓ λ n)² ≤ 4·ℓ^f = 4 N(𝔭)`. -/
theorem towerRungAt_sq_le (ℓ : ℕ) (hℓ : ℓ.Coprime 5) (hℓ0 : 0 < ℓ) (lam : ℝ) (h : lam ^ 2 ≤ 4 * ℓ) (n : ℕ) :
    towerRungAt ℓ hℓ lam n ^ 2 ≤ 4 * (ℓ : ℝ) ^ resDeg ℓ hℓ n :=
  dk_sq_le lam ℓ (by exact_mod_cast hℓ0) h _

/-- At `ℓ = 2` it is `towerRung`. -/
theorem towerRungAt_two (lam : ℝ) (n : ℕ) :
    towerRungAt 2 (by norm_num) lam n = dk lam 2 (2 * 5 ^ n) := by
  unfold towerRungAt; rw [resDeg_two]; norm_num

/-- **A prime that splits completely keeps its eigenvalue**: if `ℓ ≡ ±1 (mod 5^{n+1})` then `f = 1` and the
eigenvalue above it is `λ`. -/
theorem towerRungAt_split (ℓ : ℕ) (hℓ : ℓ.Coprime 5) (lam : ℝ) (n : ℕ) (h : frob ℓ hℓ n = 1) :
    towerRungAt ℓ hℓ lam n = lam := by
  unfold towerRungAt resDeg; rw [h, orderOf_one]; rfl

end TowerTest
