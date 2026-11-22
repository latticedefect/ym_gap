import Mathlib

/-!
# Two threads pin a twist: the logarithms of distinct primes never line up (2026-11-22)

Tom, 2026-11-22: "maybe we should bring some of it in.. its not reflection positivity for us because it matter in rhlean
it more about the vaccume stabiliyt and light/photon mass is created from gravity and defect and distorition"; then, of
the two pieces offered, "Two-thread pinning".

## Where it comes from

rh-lean, three files, read end to end and ported to this pin (Lean 4.32.0, Mathlib `81a5d25`); the changes are in
`TwoThreads.pin.diff`:

* `intake/raw/plans_2026-11-21/prime_dimensions/PrimeDimensions.lean` (`RH.PrimeDimensions`, Mathlib only): whole.
* `Vendor/Whole/Nov16/LightCone.lean` (sealed there): the definition `lam` and the two lemmas `cpow_re_im`, `lam_re_im`,
  nothing else (the rest of that file imports rh-lean's statement hub).
* `intake/raw/plans_2026-11-21/cross_thread/CrossThread.lean` (`RH.CrossThread`): every theorem but the last two,
  `two_threads_iff_casimir` and `rh_iff_two_threads`, which are statements about `ζ` and import rh-lean's hub.

The proofs are the sources'. The namespace is `YangMills.TwoThreads`; three qualified names became local.

## What is here

* **The logarithms of distinct primes are independent over `ℤ`** (`log_primes_independent`, by unique factorization), so
  the line `t ↦ (t log p)_p` closes in no torus of two primes (`line_never_closes`).
* **The photon boosts, matter twists.** A mode `s = σ + iγ` has at the place `p` the eigenvalue `lam p s = p^s + p^{1−s}`,
  a boost by `(σ − ½) log p` and a twist by `γ log p` (`lam_re_im`). The photon's deficit is minus a boost and never comes
  back (`photon_deficit`, `boost_never_returns`); a twist comes back near zero at some rung `≤ n` for every `n`
  (`twist_returns`, Dirichlet).
* **The duty cycle.** A twist `πa/b` lines up with the photon's axis exactly at the rungs divisible by `b`
  (`aligned_iff_dvd`); a twist that is not a rational multiple of `π` never does (`never_aligned`); for an element of order
  `2m`, being back at `1` or at the half-way point is the alignment of the twist `π/m` (`cycle_iff_dvd`,
  `cycle_iff_aligned`).
* **The nut on two bolts.** The eigenvalue is real at `p` exactly when the mode is on the line or its twist is a multiple
  of `π` there (`lam_real_iff`); real at `2` and at `3` together exactly when it is on the line or does not twist
  (`two_threads_iff`): a twisting mode real at two primes cannot advance (`twisting_pinned`), and one that both twists and
  advances is cross-threaded at `2` or `3` (`screw_cross_threaded`).

## What it is for here

The mechanism is the one the `O(3)` paper isolates for the uniqueness of its continuum limit
(`openai-math/preprints/…O3-model…/build/sections/uniqueness.tex`, Lemma "Two scale relations force constancy"): two
descriptions of one cutoff give two periods in the offset whose length factors are powers of the distinct primes `2` and
`5`, so the periods are incommensurable by unique factorization, and the family is constant. `TwoScales.lean` states that
mechanism on these lemmas.

## What it does not do

Nothing here is about the Yang–Mills measure: these are facts about numbers. Nothing here is a step on
`WordLossContraction`, and no door to the terminal uses it.
-/

set_option autoImplicit false

namespace YangMills.TwoThreads

/-! ## The logarithms of the primes are independent (rh-lean `RH.PrimeDimensions`) -/

section PrimeDimensions

open Finset

/-- The factorization of a product of powers of distinct primes reads off the exponents. -/
theorem factorization_prod_prime_pow (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (k : ℕ → ℕ) (q : ℕ) (hq : q ∈ S) :
    (∏ p ∈ S, p ^ k p).factorization q = k q := by
  rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (hS p hp).ne_zero), Finset.sum_apply',
    Finset.sum_eq_single q]
  · rw [(hS q hq).factorization_pow, Finsupp.single_eq_same]
  · intro p hp hpq
    rw [(hS p hp).factorization_pow, Finsupp.single_eq_of_ne (Ne.symm hpq)]
  · intro h; exact absurd hq h

/-- **The logarithms of distinct primes are independent over `ℤ`.** -/
theorem log_primes_independent (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (c : ℕ → ℤ)
    (h : ∑ p ∈ S, (c p : ℝ) * Real.log p = 0) : ∀ p ∈ S, c p = 0 := by
  set P : ℕ := ∏ p ∈ S, p ^ (c p).toNat
  set Q : ℕ := ∏ p ∈ S, p ^ (-c p).toNat
  have hP0 : (0 : ℝ) < P := by
    have : 0 < P := Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _
    exact_mod_cast this
  have hQ0 : (0 : ℝ) < Q := by
    have : 0 < Q := Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _
    exact_mod_cast this
  have hlogP : Real.log P = ∑ p ∈ S, ((c p).toNat : ℝ) * Real.log p := by
    simp only [P]; push_cast
    rw [Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (hS p hp).ne_zero))]
    exact Finset.sum_congr rfl fun p _ => Real.log_pow _ _
  have hlogQ : Real.log Q = ∑ p ∈ S, ((-c p).toNat : ℝ) * Real.log p := by
    simp only [Q]; push_cast
    rw [Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (hS p hp).ne_zero))]
    exact Finset.sum_congr rfl fun p _ => Real.log_pow _ _
  have hsplit : ∀ p, (c p : ℝ) = ((c p).toNat : ℝ) - ((-c p).toNat : ℝ) := by
    intro p
    have := Int.toNat_sub_toNat_neg (c p)
    exact_mod_cast this.symm
  have hPQ : Real.log P = Real.log Q := by
    rw [hlogP, hlogQ]
    have : ∑ p ∈ S, (c p : ℝ) * Real.log p = ∑ p ∈ S, ((c p).toNat : ℝ) * Real.log p -
        ∑ p ∈ S, ((-c p).toNat : ℝ) * Real.log p := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun p _ => by rw [hsplit p]; ring
    linarith
  have hPQn : P = Q := by
    have := Real.log_injOn_pos (Set.mem_Ioi.mpr hP0) (Set.mem_Ioi.mpr hQ0) hPQ
    exact_mod_cast this
  intro q hq
  have e1 := factorization_prod_prime_pow S hS (fun p => (c p).toNat) q hq
  have e2 := factorization_prod_prime_pow S hS (fun p => (-c p).toNat) q hq
  have : (c q).toNat = (-c q).toNat := by
    rw [← e1, ← e2]; exact congrArg (fun n => n.factorization q) hPQn
  omega

/-- **The angles of a zero at distinct primes are independent.** For `t ≠ 0`, `Σ_p c_p (t log p) = 0` forces every `c_p = 0`. -/
theorem angles_independent (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {t : ℝ} (ht : t ≠ 0) (c : ℕ → ℤ)
    (h : ∑ p ∈ S, (c p : ℝ) * (t * Real.log p) = 0) : ∀ p ∈ S, c p = 0 := by
  refine log_primes_independent S hS c ?_
  have : t * ∑ p ∈ S, (c p : ℝ) * Real.log p = 0 := by
    rw [Finset.mul_sum, ← h]; exact Finset.sum_congr rfl fun p _ => by ring
  exact (mul_eq_zero.mp this).resolve_left ht

/-- **`ζ`'s line closes in no torus of two primes.** If `t log p` and `t log q` are both multiples of `2π` for distinct primes
`p ≠ q`, then `t = 0`. -/
theorem line_never_closes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {t : ℝ} {m n : ℤ}
    (hm : t * Real.log p = 2 * Real.pi * m) (hn : t * Real.log q = 2 * Real.pi * n) : t = 0 := by
  by_contra ht
  -- n log p − m log q = 0, by the two relations
  have hrel : ((n : ℤ) : ℝ) * Real.log p + ((-m : ℤ) : ℝ) * Real.log q = 0 := by
    have h1 : t * (n * Real.log p - m * Real.log q) = 0 := by
      have : t * (n * Real.log p - m * Real.log q) = n * (t * Real.log p) - m * (t * Real.log q) := by ring
      rw [this, hm, hn]; ring
    have h2 := (mul_eq_zero.mp h1).resolve_left ht
    push_cast; linarith
  have hS : ∀ r ∈ ({p, q} : Finset ℕ), r.Prime := by
    intro r hr
    rcases Finset.mem_insert.mp hr with h | h
    · exact h ▸ hp
    · exact (Finset.mem_singleton.mp h) ▸ hq
  have hind := log_primes_independent {p, q} hS
    (fun r => if r = p then n else if r = q then -m else 0) (by
      rw [Finset.sum_pair hpq]; simp [Ne.symm hpq]; push_cast at hrel ⊢; linarith)
  have hn0 : n = 0 := by simpa using hind p (by simp)
  have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hm0 : m = 0 := by
    have := hind q (by simp); simp [Ne.symm hpq] at this; exact this
  rw [hm0] at hm
  have h0 : t * Real.log p = 0 := by rw [hm]; push_cast; ring
  exact ht ((mul_eq_zero.mp h0).resolve_right hlog.ne')

end PrimeDimensions

open Real

/-! ## The eigenvalue of a mode at a place (rh-lean `RH.LightCone`, sealed there) -/

/-- The eigenvalue `p^s + p^(1−s)` of the mode with spectral parameter `s` at `p`. On the Kerr / scattering and
Connes–van Suijlekom routes (the doors `rh_iff_zeros_confined` and `connes_zeros_confined`). -/
noncomputable def lam (p : ℝ) (s : ℂ) : ℂ := (p : ℂ) ^ s + (p : ℂ) ^ (1 - s)

/-- For `p > 0` and `s = σ + iτ`, the real and imaginary parts of `p^s` are `e^(σ log p) cos(τ log p)` and
`e^(σ log p) sin(τ log p)`. On the Kerr / scattering and Connes–van Suijlekom routes (the doors
`rh_iff_zeros_confined` and `connes_zeros_confined`). -/
lemma cpow_re_im {p : ℝ} (hp : 0 < p) (s : ℂ) :
    ((p : ℂ) ^ s).re = Real.exp (Real.log p * s.re) * Real.cos (Real.log p * s.im) ∧
    ((p : ℂ) ^ s).im = Real.exp (Real.log p * s.re) * Real.sin (Real.log p * s.im) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [Complex.cpow_def_of_ne_zero hp0, ← Complex.ofReal_log hp.le, Complex.exp_re, Complex.exp_im]
  simp

/-- The real and imaginary parts of the eigenvalue: for `p > 0` and `s = σ + iτ`, with `A = p^σ`, `B = p^(1−σ)` and
`φ = τ log p`, `p^s + p^(1−s) = (A + B) cos φ + i (A − B) sin φ`. On the Kerr / scattering and Connes–van Suijlekom
routes (the doors `rh_iff_zeros_confined` and `connes_zeros_confined`). -/
lemma lam_re_im {p : ℝ} (hp : 0 < p) (s : ℂ) :
    (lam p s).re = (Real.exp (Real.log p * s.re) + Real.exp (Real.log p * (1 - s.re))) *
        Real.cos (Real.log p * s.im) ∧
    (lam p s).im = (Real.exp (Real.log p * s.re) - Real.exp (Real.log p * (1 - s.re))) *
        Real.sin (Real.log p * s.im) := by
  obtain ⟨a1, a2⟩ := cpow_re_im hp s
  obtain ⟨b1, b2⟩ := cpow_re_im hp (1 - s)
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub, mul_neg,
    Real.cos_neg, Real.sin_neg] at b1 b2
  unfold lam
  rw [Complex.add_re, Complex.add_im, a1, a2, b1, b2]
  constructor <;> ring

/-! ## The photon: a pure boost -/

/-- The photon's deficit at rung `x` is minus a boost: `4ℓ^x − (ℓ^x + 1)² = −4ℓ^x sinh²(x log ℓ / 2)`. On the exponent-form
deficit (the photon `ℓ^x + 1` beside the cusp forms' `4ℓ^x sin²(xθ)`): why the photon's term is negative. -/
theorem photon_deficit {ℓ : ℝ} (hℓ : 0 < ℓ) (x : ℝ) :
    4 * ℓ ^ x - (ℓ ^ x + 1) ^ 2 = -(4 * ℓ ^ x * Real.sinh (x * Real.log ℓ / 2) ^ 2) := by
  set y := x * Real.log ℓ / 2
  have hx : ℓ ^ x = Real.exp y * Real.exp y := by
    rw [Real.rpow_def_of_pos hℓ, ← Real.exp_add]; congr 1; ring
  have he : Real.exp (-y) = (Real.exp y)⁻¹ := Real.exp_neg y
  have hpos : Real.exp y ≠ 0 := (Real.exp_pos y).ne'
  rw [hx, Real.sinh_eq, he]
  field_simp
  ring

/-- **The boost never comes back.** For `η ≠ 0` and every rung `k ≥ 1`, `sinh²(kη) ≥ sinh² η > 0`: the photon's deficit
stays below `−4ℓ^k sinh²(log ℓ / 2)` at every rung. -/
theorem boost_never_returns {η : ℝ} (hη : η ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    0 < Real.sinh η ^ 2 ∧ Real.sinh η ^ 2 ≤ Real.sinh (k * η) ^ 2 := by
  have hs : Real.sinh η ≠ 0 := fun h => hη (Real.sinh_eq_zero.mp h)
  refine ⟨by positivity, ?_⟩
  have hc : Real.cosh η ≤ Real.cosh (k * η) := by
    rw [Real.cosh_le_cosh, abs_mul, Nat.abs_cast]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hk)
  have h1 := Real.cosh_sq η
  have h2 := Real.cosh_sq (k * η)
  nlinarith [Real.cosh_pos η]

/-! ## Matter: a twist that snakes back -/

/-- **The twist comes back.** For every angle `θ` and every `n ≥ 1` some rung `1 ≤ k ≤ n` has `sin²(kθ) ≤ (π/(n+1))²`: the
cusp form's deficit `4ℓ^k sin²(kθ)` returns near zero (Dirichlet's approximation). -/
theorem twist_returns (θ : ℝ) {n : ℕ} (hn : 0 < n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Real.sin (k * θ) ^ 2 ≤ (π / (n + 1)) ^ 2 := by
  obtain ⟨j, k, hk0, hkn, hjk⟩ := Real.exists_int_int_abs_mul_sub_le (θ / π) hn
  have hk : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
    have : ((k.toNat : ℤ)) = k := Int.toNat_of_nonneg hk0.le
    exact_mod_cast this
  refine ⟨k.toNat, by omega, by omega, ?_⟩
  rw [hk]
  have hπ : 0 < π := Real.pi_pos
  have hsin : |Real.sin (k * θ)| ≤ π / (n + 1) := by
    have e : Real.sin (k * θ - j * π) = (-1) ^ j * Real.sin (k * θ) := Real.sin_sub_int_mul_pi _ _
    have habs : |Real.sin (k * θ)| = |Real.sin (k * θ - j * π)| := by
      rw [e, abs_mul]
      simp
    rw [habs]
    refine (Real.abs_sin_le_abs).trans ?_
    have : k * θ - j * π = π * (k * (θ / π) - j) := by field_simp
    rw [this, abs_mul, abs_of_pos hπ]
    calc π * |(k : ℝ) * (θ / π) - j| ≤ π * (1 / (n + 1)) := by gcongr
      _ = π / (n + 1) := by ring
  have h0 : 0 ≤ π / (n + 1) := by positivity
  calc Real.sin (k * θ) ^ 2 = |Real.sin (k * θ)| ^ 2 := (sq_abs _).symm
    _ ≤ (π / (n + 1)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsin 2

/-! ## The duty cycle: the rungs where the twist lines up with the photon's axis -/

/-- **One rung in `b`.** For a twist `θ = πa/b` with `a, b` coprime and `b > 0`, the cusp form's rung lines up with the photon's
axis (`sin(kθ) = 0`, deficit `0`) exactly at the rungs `k` divisible by `b`. -/
theorem aligned_iff_dvd {a : ℤ} {b : ℕ} (hb : 0 < b) (hab : IsCoprime a (b : ℤ)) (k : ℕ) :
    Real.sin (k * (π * a / b)) = 0 ↔ (b : ℤ) ∣ (k : ℤ) := by
  rw [Real.sin_eq_zero_iff]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  constructor
  · rintro ⟨n, hn⟩
    have h : ((n * b : ℤ) : ℝ) = ((k * a : ℤ) : ℝ) := by
      push_cast
      field_simp at hn
      linear_combination hn
    have h' : n * (b : ℤ) = (k : ℤ) * a := by exact_mod_cast h
    exact hab.symm.dvd_of_dvd_mul_right ⟨n, by rw [← h']; ring⟩
  · rintro ⟨c, hc⟩
    refine ⟨c * a, ?_⟩
    have : (k : ℝ) = b * c := by exact_mod_cast hc
    rw [this]
    push_cast
    field_simp

/-- **Never exactly.** A twist whose angle is not a rational multiple of `π` lines up with the photon's axis at no rung
`k ≥ 1`. -/
theorem never_aligned {θ : ℝ} (hθ : Irrational (θ / π)) {k : ℕ} (hk : 1 ≤ k) : Real.sin (k * θ) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  apply hθ
  refine ⟨(n : ℚ) / k, ?_⟩
  push_cast
  rw [div_eq_div_iff hk' hπ]
  linear_combination hn

/-- **A cycle of finite order is a duty cycle.** For `g` of order `2m`, `g^k` is back at `1` or at the half-way point `g^m`
exactly when `m ∣ k`. -/
theorem cycle_iff_dvd {G : Type*} [Monoid G] {g : G} {m : ℕ} (hg : orderOf g = 2 * m) (k : ℕ) :
    (g ^ k = 1 ∨ g ^ k = g ^ m) ↔ m ∣ k := by
  have hm2 : m ∣ 2 * m := Dvd.intro_left 2 rfl
  constructor
  · rintro (h | h)
    · have := orderOf_dvd_of_pow_eq_one h
      rw [hg] at this
      exact hm2.trans this
    · have h2 : g ^ (m + k) = 1 := by
        rw [pow_add, h, ← pow_add, ← two_mul, ← hg, pow_orderOf_eq_one]
      have := orderOf_dvd_of_pow_eq_one h2
      rw [hg] at this
      exact (Nat.dvd_add_right (dvd_refl m)).1 (hm2.trans this)
  · rintro ⟨c, rfl⟩
    rcases Nat.even_or_odd c with ⟨d, rfl⟩ | ⟨d, rfl⟩
    · left
      rw [show m * (d + d) = 2 * m * d by ring, pow_mul, ← hg, pow_orderOf_eq_one, one_pow]
    · right
      rw [show m * (2 * d + 1) = 2 * m * d + m by ring, pow_add, pow_mul, ← hg, pow_orderOf_eq_one, one_pow, one_mul]

/-- **The cycle is the alignment.** For `g` of order `2m` (`m > 0`), `g^k` is at `1` or at `g^m` exactly at the rungs where the
twist `π/m` lines up with the photon's axis. -/
theorem cycle_iff_aligned {G : Type*} [Monoid G] {g : G} {m : ℕ} (hm : 0 < m) (hg : orderOf g = 2 * m) (k : ℕ) :
    (g ^ k = 1 ∨ g ^ k = g ^ m) ↔ Real.sin (k * (π / m)) = 0 := by
  have h := aligned_iff_dvd (a := 1) hm isCoprime_one_left k
  simp only [Int.cast_one, mul_one] at h
  rw [cycle_iff_dvd hg, h, Int.natCast_dvd_natCast]

/-! ## The nut on two bolts -/

/-- At a place `p > 1` the eigenvalue is real exactly when the mode is on the line or its twist `γ log p` is a multiple of
`π`. -/
theorem lam_real_iff {p : ℝ} (hp : 1 < p) (s : ℂ) :
    (lam p s).im = 0 ↔ s.re = 1 / 2 ∨ Real.sin (Real.log p * s.im) = 0 := by
  obtain ⟨-, him⟩ := lam_re_im (by linarith) s
  have hL : 0 < Real.log p := Real.log_pos hp
  have hA : Real.exp (Real.log p * s.re) - Real.exp (Real.log p * (1 - s.re)) = 0 ↔ s.re = 1 / 2 := by
    rw [sub_eq_zero, Real.exp_eq_exp]
    constructor
    · intro h
      have := mul_left_cancel₀ hL.ne' h
      linarith
    · intro h; rw [h]; ring_nf
  rw [him, mul_eq_zero, hA]

/-- **Two threads.** The eigenvalue is real at `2` and at `3` exactly when the mode is on the line or does not twist: the
threads `log 2` and `log 3` never line up (`line_never_closes`). -/
theorem two_threads_iff (s : ℂ) :
    ((lam 2 s).im = 0 ∧ (lam 3 s).im = 0) ↔ (s.re = 1 / 2 ∨ s.im = 0) := by
  rw [lam_real_iff (by norm_num), lam_real_iff (by norm_num)]
  constructor
  · rintro ⟨h2 | h2, h3⟩
    · exact Or.inl h2
    rcases h3 with h3 | h3
    · exact Or.inl h3
    right
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h2
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h3
    have ht := line_never_closes Nat.prime_two Nat.prime_three (by norm_num)
      (t := 2 * s.im) (m := m) (n := n)
      (by push_cast; linear_combination (-2) * hm) (by push_cast; linear_combination (-2) * hn)
    linarith
  · rintro (h | h)
    · exact ⟨Or.inl h, Or.inl h⟩
    · simp [h]

/-- **Matter is pinned.** A twisting mode (`γ ≠ 0`) whose eigenvalues at `2` and `3` are real cannot advance: it is on the
line. -/
theorem twisting_pinned {s : ℂ} (h2 : (lam 2 s).im = 0) (h3 : (lam 3 s).im = 0)
    (hγ : s.im ≠ 0) : s.re = 1 / 2 :=
  ((two_threads_iff s).1 ⟨h2, h3⟩).resolve_right hγ

/-- **Cross-threaded.** A mode that both twists and advances has a complex eigenvalue at `2` or at `3`. -/
theorem screw_cross_threaded {s : ℂ} (hσ : s.re ≠ 1 / 2) (hγ : s.im ≠ 0) :
    (lam 2 s).im ≠ 0 ∨ (lam 3 s).im ≠ 0 := by
  by_contra h
  push Not at h
  exact hσ (twisting_pinned h.1 h.2 hγ)

end YangMills.TwoThreads
