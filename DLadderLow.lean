import Mathlib

/-!
# The D-ladder, low rungs: `D = 2` closed elementarily (2026-11-02)
Tom: "So shrink the dimensions and prove it"

Mathlib only. No `Γ₀(4)` modular forms: the two-square count is proved in `ℤ[i]` (Gaussian integers, Mathlib's
`GaussianInt`) by multiplicativity and a prime-power recursion. Companion to `DLadder.lean` (the `D = 8` rung,
`Θ_{E8} = E₄`); the weak FE-pair / Mellin machinery of its `Generic` section is copied here with the weight `4`
replaced by `1`. Intake file, not importable.

## Straight note
Each rung is RH (here: GRH for `ζ` and `L(χ₋₄)` together) in lattice coordinates. At `D = 1` the statement is RH itself
(`BKTheta`). Shrinking the dimension carries RH to RH; it does not by itself prove it. The functional equation of the
lattice spectrum is automatic from evenness and unimodularity, and the factorisation `Z = 4 ζ L` only says which
zero set the lattice spectrum contains. Nothing below constrains where the zeros are.

## Rung D = 2 (`ℤ²`): everything closes (namespace `RH.Plans.DLadder.Low`)
* **Counting.** `r_eq`: for `n ≥ 1`, `#{z ∈ ℤ[i] : N z = n} = 4 ∑_{d | n} χ₋₄(d)`; `two_squares_count` in the form
  `#{(a, b) ∈ ℤ² : a² + b² = n} = 4 ∑_{d | n} χ₋₄(d)`, `χ₋₄ = ZMod.χ₄`. Route: `r_two_mul` (`r(2k) = r(k)`, multiplication
  by `1 + i`), `r_sq_three`/`r_pow_three` (`p ≡ 3 mod 4`: `p` prime in `ℤ[i]`, `r(p^{2e}) = 4`, `r(p^{2e+1}) = 0`),
  `r_rec_one`/`r_pow_one` (`p ≡ 1 mod 4`, `p = ω ω̄`: `r(p·p·k) + r(k) = 2 r(p·k)`, so `r(p^e) = 4(e+1)`), `r_mul`
  (coprime multiplicativity `r(m) r(n) = 4 r(mn)`: surjectivity by `gcd(z, m)` and Bezout, fibres are unit orbits),
  and `g4_eq` (`r/4` and `1 * χ₋₄` are multiplicative and agree on prime powers).
* **Epstein.** `z2_thetaData` (`Θ_{ℤ²} = θ₃²`, `Θ(1/t) = t Θ(t)`, weight 1), `ZZ2_eq_zeta`:
  `Z_{ℤ²}(s) = ∑_{(a,b) ≠ 0} (a²+b²)^{-s} = 4 ζ(s) L(χ₋₄, s)` for `Re s > 1`.
* **Absorption.** `hasMellin_P2reg` (`0 < Re s < 2`: `𝓜(P₂ − u^{-2})(s) = Λ₂(s) = ½ Λ_{ℤ²}(s/2)`),
  `Λ2_functional` (`s ↔ 2 − s`), `ZZ2cont_eq_Zfun2` (continuation to `ℂ ∖ {0,1}`), `Λ_Z2_eq_zero_iff`, and
  **`mellin_P2reg_eq_zero_iff_zeta`**: for `0 < Re s < 2`, `𝓜(P₂ − u^{-2})(s) = 0 ↔ ζ(s/2) = 0 ∨ L(χ₋₄, s/2) = 0`.
  No exclusion is needed (unlike `D = 8`): the strip `0 < Re w < 1` contains no pole and no trivial zero of `ζ` or `L(χ₋₄)`.
* **Lines.** `d2_lines_of_grh`, `d2_lines_of_rh` (Mathlib's `RiemannHypothesis` plus GRH for `L(χ₋₄)`) put the spectrum
  on `Re s = 1`; `grh_strip_of_d2_lines` is the converse (all zeros of `ζ` and `L(χ₋₄)` in the strip on `Re = ½`).

## Rung D = 4: NOT proved (left out)
The blocking lemma is Jacobi's four-square count `r₄(n) = 8 ∑_{d | n, 4 ∤ d} d` (hence
`Z_{ℤ⁴}(s) = 8(1 − 4^{1−s}) ζ(s) ζ(s−1)`). Mathlib has Lagrange's existence theorem `Nat.sum_four_squares` only: no Hurwitz
order (no Euclidean structure on it, no count of elements of given norm), no `M₂(Γ₀(4))`, no Jacobi triple product. The
convolution `r₄ = r₂ ⋆ r₂` is elementary but its evaluation is the content of the theorem. The Jacobi side
(`Θ_{ℤ⁴} = θ₃⁴`, `Θ(1/t) = t² Θ(t)`) is already in `DLadder.lean` (`hasSum_Zpow`, `Z4_inversion`). Once `r₄` is known, the
Mellin half is this file's `Generic` section with weight `2`, and the absorption iff has a third alternative
`4^{1−w} = 1` (zeros on `Re w = 1`).
-/

namespace RH.Plans.DLadder.Low

open Real MeasureTheory Filter Topology Asymptotics

section TwoSquares

local notation "ℤ[i]" => GaussianInt

/-- The Gaussian integers of norm `k` (a finite box of lattice points). -/
noncomputable def S (k : ℕ) : Finset ℤ[i] :=
  ((Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k).filter
    (fun p : ℤ × ℤ => p.1 * p.1 + p.2 * p.2 = (k : ℤ))).image (fun p => (⟨p.1, p.2⟩ : ℤ[i]))

lemma norm_mk (a b : ℤ) : (⟨a, b⟩ : ℤ[i]).norm = a * a + b * b := by
  rw [Zsqrtd.norm_def]; simp

lemma mem_S {k : ℕ} {z : ℤ[i]} : z ∈ S k ↔ z.norm = k := by
  unfold S
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨p, ⟨_, h⟩, rfl⟩
    rw [norm_mk]; exact h
  · intro h
    refine ⟨(z.re, z.im), ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
    · have h' : z.re * z.re + z.im * z.im = k := by
        rw [Zsqrtd.norm_def] at h; simpa using h
      constructor <;> nlinarith [mul_self_nonneg z.im, mul_self_nonneg (z.re - 1), mul_self_nonneg (z.re + 1)]
    · have h' : z.re * z.re + z.im * z.im = k := by
        rw [Zsqrtd.norm_def] at h; simpa using h
      constructor <;> nlinarith [mul_self_nonneg z.re, mul_self_nonneg (z.im - 1), mul_self_nonneg (z.im + 1)]
    · rw [Zsqrtd.norm_def] at h; simpa using h

/-- `r k = #{z ∈ ℤ[i] : N z = k} = #{(a, b) ∈ ℤ² : a² + b² = k}`. -/
noncomputable def r (k : ℕ) : ℕ := (S k).card

/-- The four units. -/
def U4 : Finset ℤ[i] := {1, -1, ⟨0, 1⟩, ⟨0, -1⟩}

lemma S_one : S 1 = U4 := by
  ext z
  rw [mem_S]
  unfold U4
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hz : z = ⟨z.re, z.im⟩ := rfl
  constructor
  · intro h
    have h' : z.re * z.re + z.im * z.im = 1 := by
      rw [Zsqrtd.norm_def] at h; simpa using h
    have h1 : z.re ≤ 1 := by nlinarith [mul_self_nonneg z.im]
    have h2 : -1 ≤ z.re := by nlinarith [mul_self_nonneg z.im]
    have h3 : z.im ≤ 1 := by nlinarith [mul_self_nonneg z.re]
    have h4 : -1 ≤ z.im := by nlinarith [mul_self_nonneg z.re]
    obtain ⟨a, b⟩ := z
    simp only at h' h1 h2 h3 h4
    interval_cases a <;> interval_cases b <;> simp_all [Zsqrtd.ext_iff]
  · rintro (rfl | rfl | rfl | rfl) <;> simp [Zsqrtd.norm_def]

lemma r_one : r 1 = 4 := by
  unfold r; rw [S_one]; decide

lemma card_S_of_dvd {c : ℤ[i]} {d k : ℕ} (hc : c.norm = d) (hd : 0 < d)
    (h : ∀ z ∈ S (d * k), c ∣ z) : r (d * k) = r k := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [Zsqrtd.norm_zero] at hc; omega
  have e : S (d * k) = (S k).image (fun w => c * w) := by
    ext z
    simp only [Finset.mem_image, mem_S]
    constructor
    · intro hz
      obtain ⟨w, rfl⟩ := h z (mem_S.mpr hz)
      refine ⟨w, ?_, rfl⟩
      rw [Zsqrtd.norm_mul, hc] at hz
      have : (d : ℤ) * w.norm = d * k := by push_cast at hz; exact hz
      exact mul_left_cancel₀ (by exact_mod_cast hd.ne') this
    · rintro ⟨w, hw, rfl⟩
      rw [Zsqrtd.norm_mul, hc, hw]; push_cast; rfl
  unfold r
  rw [e]
  exact Finset.card_image_of_injective _ (mul_right_injective₀ hc0)

/-- `r (2k) = r k`, via multiplication by `1 + i`. -/
lemma r_two_mul (k : ℕ) : r (2 * k) = r k := by
  refine card_S_of_dvd (c := ⟨1, 1⟩) (d := 2) ?_ (by norm_num) ?_
  · rw [Zsqrtd.norm_def]; simp
  · intro z hz
    rw [mem_S] at hz
    have h' : z.re * z.re + z.im * z.im = 2 * k := by
      rw [Zsqrtd.norm_def] at hz; simpa using hz
    have hp : (z.re + z.im) % 2 = 0 := by
      have h2 : (z.re * z.re + z.im * z.im) % 2 = 0 := by omega
      rcases Int.emod_two_eq_zero_or_one z.re with h | h <;>
        rcases Int.emod_two_eq_zero_or_one z.im with h3 | h3 <;>
        simp [Int.add_emod, Int.mul_emod, h, h3] at h2 ⊢
    refine ⟨⟨(z.re + z.im) / 2, (z.im - z.re) / 2⟩, ?_⟩
    apply Zsqrtd.ext <;> simp <;> omega

lemma r_two_pow (e : ℕ) : r (2 ^ e) = 4 := by
  induction e with
  | zero => simpa using r_one
  | succ e ih => rw [pow_succ, mul_comm, r_two_mul, ih]

lemma star_dvd_iff {a z : ℤ[i]} : a ∣ star z ↔ star a ∣ z := by
  constructor
  · rintro ⟨w, h⟩
    exact ⟨star w, by simpa [star_mul'] using congrArg star h⟩
  · rintro ⟨w, h⟩
    exact ⟨star w, by simpa [star_mul'] using congrArg star h⟩

lemma dvd_or_star_dvd {a z : ℤ[i]} (ha : Prime a) (h : a ∣ ((z.norm : ℤ) : ℤ[i])) :
    a ∣ z ∨ star a ∣ z := by
  rw [Zsqrtd.norm_eq_mul_conj] at h
  rcases ha.dvd_or_dvd h with h | h
  · exact Or.inl h
  · exact Or.inr (star_dvd_iff.mp h)

lemma norm_cast_eq {z : ℤ[i]} {n : ℕ} (hz : z ∈ S n) : ((z.norm : ℤ) : ℤ[i]) = (n : ℤ[i]) := by
  rw [mem_S.mp hz]; simp

lemma dvd3 {p k : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) {z : ℤ[i]} (hz : z ∈ S (p * k)) :
    (p : ℤ[i]) ∣ z := by
  have hpr := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p hp3
  have h : (p : ℤ[i]) ∣ ((z.norm : ℤ) : ℤ[i]) := by
    rw [norm_cast_eq hz]; exact ⟨k, by push_cast; ring⟩
  rcases dvd_or_star_dvd hpr h with h | h
  · exact h
  · simpa using h

lemma r_sq_three {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) (k : ℕ) : r (p * p * k) = r k := by
  have hp := (Fact.out : p.Prime).pos
  refine card_S_of_dvd (c := (p : ℤ[i])) (d := p * p) ?_ (Nat.mul_pos hp hp) ?_
  · rw [Zsqrtd.norm_natCast]; push_cast; rfl
  · intro z hz
    rw [mul_assoc] at hz
    exact dvd3 hp3 hz

lemma r_prime_three {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) : r p = 0 := by
  have h2 := (Fact.out : p.Prime).two_le
  unfold r
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro z hz
  have hd : (p : ℤ[i]) ∣ z := dvd3 (k := 1) hp3 (by simpa using hz)
  obtain ⟨w, rfl⟩ := hd
  have hn := mem_S.mp hz
  rw [Zsqrtd.norm_mul, Zsqrtd.norm_natCast] at hn
  have hw : 0 ≤ w.norm := GaussianInt.norm_nonneg w
  have h2' : (2 : ℤ) ≤ p := by exact_mod_cast h2
  rcases hw.eq_or_lt with h | h
  · rw [← h] at hn; simp at hn; omega
  · nlinarith

lemma r_pow_three {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) (e : ℕ) :
    r (p ^ (2 * e)) = 4 ∧ r (p ^ (2 * e + 1)) = 0 := by
  induction e with
  | zero => exact ⟨by simpa using r_one, by simpa using r_prime_three hp3⟩
  | succ e ih =>
    have h1 : p ^ (2 * (e + 1)) = p * p * p ^ (2 * e) := by ring
    have h2 : p ^ (2 * (e + 1) + 1) = p * p * p ^ (2 * e + 1) := by ring
    rw [h1, h2, r_sq_three hp3, r_sq_three hp3]
    exact ih

lemma prime_of_norm {x : ℤ[i]} {p : ℕ} (hp : p.Prime) (hx : x.norm = p) : Prime x := by
  refine Irreducible.prime ⟨?_, ?_⟩
  · intro hu
    rw [Zsqrtd.isUnit_iff_norm_isUnit, hx, Int.isUnit_iff] at hu
    have := hp.two_le
    omega
  · intro a b hab
    have hpI : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have : (p : ℤ) = a.norm * b.norm := by rw [← hx, hab, Zsqrtd.norm_mul]
    rcases hpI.irreducible.isUnit_or_isUnit this with h | h
    · exact Or.inl ((Zsqrtd.isUnit_iff_norm_isUnit a).mpr h)
    · exact Or.inr ((Zsqrtd.isUnit_iff_norm_isUnit b).mpr h)

section PrimeOne

lemma norm_dvd_norm {x y : ℤ[i]} (h : x ∣ y) : x.norm ∣ y.norm := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨c.norm, Zsqrtd.norm_mul _ _⟩

lemma aux_one {p x : ℤ} (hp : 2 ≤ p) (hx : 0 ≤ x) (h : p * x = 1) : False := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0] at h; simp at h
  · nlinarith


variable {p : ℕ} [hpf : Fact p.Prime] (hp1 : p % 4 = 1) {ω : ℤ[i]} (hω : ω.norm = p)

include hω in
lemma star_norm : (star ω).norm = p := by rw [Zsqrtd.norm_conj, hω]

include hω in
lemma mul_star_eq : ω * star ω = (p : ℤ[i]) := by
  have := Zsqrtd.norm_eq_mul_conj ω
  rw [hω] at this
  simpa using this.symm

include hp1 hω in
lemma not_star_dvd : ¬ star ω ∣ ω := by
  intro h
  have hpI : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpf.out
  have h2 := hpf.out.two_le
  have hnd : (p : ℤ) ∣ (2 * ω.re) * (2 * ω.re) := by
    have h1 : star ω ∣ ((2 * ω.re : ℤ) : ℤ[i]) := by
      have := dvd_add h (dvd_refl (star ω))
      convert this using 1
      apply Zsqrtd.ext <;> simp <;> ring
    have := norm_dvd_norm h1
    rw [star_norm hω, Zsqrtd.norm_intCast] at this
    exact this
  have hnd2 : (p : ℤ) ∣ (2 * ω.im) * (2 * ω.im) := by
    have h1 : star ω ∣ (⟨0, 2 * ω.im⟩ : ℤ[i]) := by
      have := dvd_sub h (dvd_refl (star ω))
      convert this using 1
      apply Zsqrtd.ext <;> simp <;> ring
    have := norm_dvd_norm h1
    rw [star_norm hω, norm_mk] at this
    simpa using this
  have two : ¬ (p : ℤ) ∣ 2 := by
    intro hd
    have := Int.le_of_dvd (by norm_num) hd
    omega
  have ha : (p : ℤ) ∣ ω.re := by
    rcases hpI.dvd_or_dvd hnd with h | h <;>
      rcases hpI.dvd_or_dvd h with h | h <;> first | exact h | exact absurd h two
  have hb : (p : ℤ) ∣ ω.im := by
    rcases hpI.dvd_or_dvd hnd2 with h | h <;>
      rcases hpI.dvd_or_dvd h with h | h <;> first | exact h | exact absurd h two
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hb
  have hn : ω.re * ω.re + ω.im * ω.im = p := by
    have := hω; rw [Zsqrtd.norm_def] at this; simpa using this
  rw [hs, ht] at hn
  have hp0 : (2 : ℤ) ≤ p := by exact_mod_cast h2
  have hp00 : (p : ℤ) ≠ 0 := by omega
  have h3 : (p : ℤ) * ((p : ℤ) * (s * s + t * t)) = p * 1 := by rw [mul_one]; linarith
  exact aux_one hp0 (add_nonneg (mul_self_nonneg s) (mul_self_nonneg t)) (mul_left_cancel₀ hp00 h3)

include hp1 hω in
lemma dvd_of_star_dvd_mul {w : ℤ[i]} (h : star ω ∣ ω * w) : star ω ∣ w := by
  have hpr : Prime (star ω) := prime_of_norm hpf.out (star_norm hω)
  rcases hpr.dvd_or_dvd h with h | h
  · exact absurd h (not_star_dvd hp1 hω)
  · exact h

include hω in
lemma norm_mul_eq (w : ℤ[i]) : (ω * w).norm = p * w.norm := by
  rw [Zsqrtd.norm_mul, hω]

include hω in
lemma norm_star_mul_eq (w : ℤ[i]) : (star ω * w).norm = p * w.norm := by
  rw [Zsqrtd.norm_mul, star_norm hω]

include hω in
lemma S_pk (k : ℕ) :
    S (p * k) = (S k).image (fun w => ω * w) ∪ (S k).image (fun w => star ω * w) := by
  have hpr : Prime ω := prime_of_norm hpf.out hω
  ext z
  simp only [Finset.mem_union, Finset.mem_image, mem_S]
  constructor
  · intro hz
    have h : ω ∣ ((z.norm : ℤ) : ℤ[i]) := by
      rw [hz]
      refine ⟨star ω * k, ?_⟩
      rw [← mul_assoc, mul_star_eq hω]; push_cast; rfl
    rcases dvd_or_star_dvd hpr h with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · refine Or.inl ⟨w, ?_, rfl⟩
      rw [norm_mul_eq hω] at hz
      exact mul_left_cancel₀ (by exact_mod_cast hpf.out.ne_zero : (p : ℤ) ≠ 0) (by exact_mod_cast hz)
    · refine Or.inr ⟨w, ?_, rfl⟩
      rw [norm_star_mul_eq hω] at hz
      exact mul_left_cancel₀ (by exact_mod_cast hpf.out.ne_zero : (p : ℤ) ≠ 0) (by exact_mod_cast hz)
  · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · rw [norm_mul_eq hω, hw]; push_cast; rfl
    · rw [norm_star_mul_eq hω, hw]; push_cast; rfl

include hp1 hω in
lemma inter_pk (k : ℕ) :
    (S (p * k)).image (fun w => ω * w) ∩ (S (p * k)).image (fun w => star ω * w) =
      (S k).image (fun y => (p : ℤ[i]) * y) := by
  ext z
  simp only [Finset.mem_inter, Finset.mem_image, mem_S]
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, ⟨w', hw', h'⟩⟩
    have hd : star ω ∣ ω * w := ⟨w', h'.symm⟩
    obtain ⟨y, rfl⟩ := dvd_of_star_dvd_mul hp1 hω hd
    refine ⟨y, ?_, ?_⟩
    · rw [norm_star_mul_eq hω] at hw
      exact mul_left_cancel₀ (by exact_mod_cast hpf.out.ne_zero : (p : ℤ) ≠ 0) (by exact_mod_cast hw)
    · rw [← mul_star_eq hω]; ring
  · rintro ⟨y, hy, rfl⟩
    refine ⟨⟨star ω * y, ?_, ?_⟩, ⟨ω * y, ?_, ?_⟩⟩
    · rw [norm_star_mul_eq hω, hy]; push_cast; rfl
    · rw [← mul_assoc, mul_star_eq hω]
    · rw [norm_mul_eq hω, hy]; push_cast; rfl
    · rw [← mul_assoc, mul_comm (star ω), mul_star_eq hω]

include hp1 hω in
lemma inter_one_empty :
    (S 1).image (fun w => ω * w) ∩ (S 1).image (fun w => star ω * w) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro z hz
  rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image] at hz
  obtain ⟨⟨w, hw, rfl⟩, ⟨w', hw', h'⟩⟩ := hz
  obtain ⟨y, rfl⟩ := dvd_of_star_dvd_mul hp1 hω (⟨w', h'.symm⟩ : star ω ∣ ω * w)
  rw [mem_S, norm_star_mul_eq hω] at hw
  have := hpf.out.two_le
  have h1 : (p : ℤ) * y.norm = 1 := by exact_mod_cast hw
  exact aux_one (by exact_mod_cast this) (GaussianInt.norm_nonneg y) h1

end PrimeOne

lemma exists_omega {p : ℕ} [hpf : Fact p.Prime] (hp1 : p % 4 = 1) : ∃ ω : ℤ[i], ω.norm = p := by
  obtain ⟨a, b, h⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  refine ⟨⟨a, b⟩, ?_⟩
  rw [norm_mk]
  have := congrArg (Nat.cast : ℕ → ℤ) h
  push_cast at this
  linarith

lemma r_rec_one {p : ℕ} [hpf : Fact p.Prime] (hp1 : p % 4 = 1) (k : ℕ) :
    r (p * (p * k)) + r k = 2 * r (p * k) := by
  obtain ⟨ω, hω⟩ := exists_omega hp1
  have hω0 : ω ≠ 0 := by rintro rfl; rw [Zsqrtd.norm_zero] at hω; have := hpf.out.pos; omega
  have hω0' : star ω ≠ 0 := by
    intro h; apply hω0; simpa using congrArg star h
  have h := Finset.card_union_add_card_inter ((S (p * k)).image (fun w => ω * w))
    ((S (p * k)).image (fun w => star ω * w))
  rw [← S_pk hω, inter_pk hp1 hω,
    Finset.card_image_of_injective _ (mul_right_injective₀ hω0),
    Finset.card_image_of_injective _ (mul_right_injective₀ hω0'),
    Finset.card_image_of_injective _ (mul_right_injective₀ (by exact_mod_cast hpf.out.ne_zero))] at h
  unfold r
  omega

lemma r_prime_one {p : ℕ} [hpf : Fact p.Prime] (hp1 : p % 4 = 1) : r p = 8 := by
  obtain ⟨ω, hω⟩ := exists_omega hp1
  have hω0 : ω ≠ 0 := by rintro rfl; rw [Zsqrtd.norm_zero] at hω; have := hpf.out.pos; omega
  have hω0' : star ω ≠ 0 := by
    intro h; apply hω0; simpa using congrArg star h
  have h := Finset.card_union_add_card_inter ((S 1).image (fun w => ω * w))
    ((S 1).image (fun w => star ω * w))
  rw [← S_pk hω, inter_one_empty hp1 hω,
    Finset.card_image_of_injective _ (mul_right_injective₀ hω0),
    Finset.card_image_of_injective _ (mul_right_injective₀ hω0')] at h
  have h4 : r 1 = 4 := r_one
  have : r (p * 1) = 8 := by unfold r at h4 ⊢; simp at h ⊢; omega
  simpa using this

lemma r_pow_one {p : ℕ} [hpf : Fact p.Prime] (hp1 : p % 4 = 1) (e : ℕ) :
    r (p ^ e) = 4 * (e + 1) ∧ r (p ^ (e + 1)) = 4 * (e + 2) := by
  induction e with
  | zero => exact ⟨by simpa using r_one, by simpa [r_prime_one hp1]⟩
  | succ e ih =>
    refine ⟨by simpa using ih.2, ?_⟩
    have h := r_rec_one hp1 (p ^ e)
    have e1 : p * (p * p ^ e) = p ^ (e + 1 + 1) := by ring
    have e2 : p * p ^ e = p ^ (e + 1) := by ring
    rw [e1, e2, ih.1, ih.2] at h
    omega

lemma star_mul_self {c : ℤ[i]} (hc : c ∈ S 1) : c * star c = 1 := by
  have := Zsqrtd.norm_eq_mul_conj c
  rw [mem_S.mp hc] at this
  simpa using this.symm

lemma exists_factor {m n : ℕ} (hm : 0 < m) (hmn : Nat.Coprime m n) {z : ℤ[i]} (hz : z ∈ S (m * n)) :
    ∃ a ∈ S m, ∃ b ∈ S n, a * b = z := by
  set g := EuclideanDomain.gcd z (m : ℤ[i]) with hg
  have hg1 : g ∣ z := EuclideanDomain.gcd_dvd_left _ _
  have hg2 : g ∣ (m : ℤ[i]) := EuclideanDomain.gcd_dvd_right _ _
  have hzn : z.norm = (m : ℤ) * n := by rw [mem_S.mp hz]; push_cast; ring
  obtain ⟨w, hw⟩ := hg1
  have hgz : g.norm ∣ (m : ℤ) * n := by rw [← hzn, hw, Zsqrtd.norm_mul]; exact dvd_mul_right _ _
  have hgm : g.norm ∣ (m : ℤ) * m := by
    have := norm_dvd_norm hg2
    rwa [Zsqrtd.norm_natCast] at this
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hmn
  have h1 : g.norm ∣ (m : ℤ) := by
    have e : (m : ℤ) = u * ((m : ℤ) * m) + v * ((m : ℤ) * n) := by linear_combination (m : ℤ) * huv.symm
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right hgm _) (dvd_mul_of_dvd_right hgz _)
  have h2 : (m : ℤ) ∣ g.norm := by
    have hb := EuclideanDomain.gcd_eq_gcd_ab z (m : ℤ[i])
    rw [← hg] at hb
    set x := EuclideanDomain.gcdA z (m : ℤ[i])
    set y := EuclideanDomain.gcdB z (m : ℤ[i])
    have hzz : z * star z = (m : ℤ[i]) * n := by
      have := Zsqrtd.norm_eq_mul_conj z
      rw [hzn] at this
      simpa using this.symm
    have e : ((g.norm : ℤ) : ℤ[i]) = ((m : ℤ) : ℤ[i]) *
        (n * (x * star x) + z * x * star y + y * star z * star x + m * y * star y) := by
      rw [Zsqrtd.norm_eq_mul_conj, hb]
      simp only [star_add, star_mul', star_natCast]
      push_cast
      linear_combination (x * star x) * hzz
    have : ((m : ℤ) : ℤ[i]) ∣ ((g.norm : ℤ) : ℤ[i]) := ⟨_, e⟩
    exact (Zsqrtd.intCast_dvd_intCast _ _).mp this
  have hgn : g.norm = m := Int.dvd_antisymm (GaussianInt.norm_nonneg g) (by positivity) h1 h2
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨g, mem_S.mpr hgn, w, ?_, hw.symm⟩
  rw [mem_S]
  rw [hw, Zsqrtd.norm_mul, hgn] at hzn
  have := mul_left_cancel₀ hm0 (show (m : ℤ) * w.norm = m * n by linarith)
  exact_mod_cast this

lemma fiber_unique {m n : ℕ} (hm : 0 < m) (hmn : Nat.Coprime m n) {a b a' b' : ℤ[i]}
    (ha : a ∈ S m) (hb' : b' ∈ S n) (ha' : a' ∈ S m)
    (h : a * b = a' * b') : ∃ c ∈ S 1, a' = a * c ∧ b = c * b' := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hmn
  have hcop : IsCoprime a b' := by
    refine ⟨u * star a, v * star b', ?_⟩
    have e1 := Zsqrtd.norm_eq_mul_conj a
    have e2 := Zsqrtd.norm_eq_mul_conj b'
    rw [mem_S.mp ha] at e1
    rw [mem_S.mp hb'] at e2
    have : ((u * m + v * n : ℤ) : ℤ[i]) = 1 := by rw [huv]; simp
    push_cast at this e1 e2
    linear_combination this - u * e1 - v * e2
  have hd : a ∣ a' := hcop.dvd_of_dvd_mul_right ⟨b, by rw [← h]⟩
  obtain ⟨c, rfl⟩ := hd
  have ha0 : a ≠ 0 := by
    rintro rfl
    have := mem_S.mp ha
    rw [Zsqrtd.norm_zero] at this
    omega
  refine ⟨c, ?_, rfl, ?_⟩
  · rw [mem_S]
    have h1 := mem_S.mp ha'
    rw [Zsqrtd.norm_mul, mem_S.mp ha] at h1
    have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    have := mul_left_cancel₀ hm0 (show (m : ℤ) * c.norm = m * 1 by linarith)
    simpa using this
  · apply mul_left_cancel₀ ha0
    rw [h]; ring

lemma r_mul {m n : ℕ} (hm : 0 < m) (hmn : Nat.Coprime m n) : r m * r n = 4 * r (m * n) := by
  have hfib : ∀ z ∈ S (m * n),
      ((S m ×ˢ S n).filter (fun x : ℤ[i] × ℤ[i] => x.1 * x.2 = z)).card = 4 := by
    intro z hz
    obtain ⟨a0, ha0, b0, hb0, rfl⟩ := exists_factor hm hmn hz
    have ha00 : a0 ≠ 0 := by
      rintro rfl
      have := mem_S.mp ha0
      rw [Zsqrtd.norm_zero] at this
      omega
    have e : (S m ×ˢ S n).filter (fun x : ℤ[i] × ℤ[i] => x.1 * x.2 = a0 * b0) =
        (S 1).image (fun c => (a0 * c, star c * b0)) := by
      ext ⟨a', b'⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha', hb'⟩, h⟩
        obtain ⟨c, hc, h1, h2⟩ := fiber_unique hm hmn ha0 hb' ha' h.symm
        refine ⟨c, hc, h1.symm, ?_⟩
        rw [h2, ← mul_assoc, mul_comm (star c), star_mul_self hc, one_mul]
      · rintro ⟨c, hc, rfl, rfl⟩
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [mem_S, Zsqrtd.norm_mul, mem_S.mp ha0, mem_S.mp hc]; simp
        · rw [mem_S, Zsqrtd.norm_mul, Zsqrtd.norm_conj, mem_S.mp hc, mem_S.mp hb0]; simp
        · calc a0 * c * (star c * b0) = a0 * b0 * (c * star c) := by ring
            _ = a0 * b0 := by rw [star_mul_self hc, mul_one]
    rw [e, Finset.card_image_of_injective]
    · exact r_one
    · intro c c' h
      simp only [Prod.mk.injEq] at h
      exact mul_left_cancel₀ ha00 h.1
  have h := Finset.card_eq_sum_card_fiberwise (f := fun x : ℤ[i] × ℤ[i] => x.1 * x.2)
    (s := S m ×ˢ S n) (t := S (m * n)) (fun x hx => by
      simp only [Finset.mem_coe, Finset.mem_product] at hx ⊢
      rw [mem_S, Zsqrtd.norm_mul, mem_S.mp hx.1, mem_S.mp hx.2]; push_cast; rfl)
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_product, smul_eq_mul] at h
  unfold r
  rw [h]; ring

end TwoSquares

section Assemble

open ArithmeticFunction

/-- `n ↦ χ₄(n)` as an arithmetic function with values in `ℚ`. -/
noncomputable def chi4 : ArithmeticFunction ℚ :=
  ⟨fun n => ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℚ), by simp⟩

lemma chi4_apply (n : ℕ) : chi4 n = ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℚ) := rfl

lemma chi4_mult : chi4.IsMultiplicative := by
  refine ⟨by simp [chi4_apply], fun {m n} _ => ?_⟩
  simp [chi4_apply, Nat.cast_mul, map_mul]

/-- `r n / 4` as an arithmetic function. -/
noncomputable def g4 : ArithmeticFunction ℚ :=
  ⟨fun n => if n = 0 then 0 else (r n : ℚ) / 4, by simp⟩

lemma g4_apply {n : ℕ} (hn : n ≠ 0) : g4 n = (r n : ℚ) / 4 := by
  simp [g4, hn]

lemma g4_mult : g4.IsMultiplicative := by
  refine ⟨by simp [g4_apply, r_one], fun {m n} hmn => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [g4]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [g4]
  rw [g4_apply (by positivity), g4_apply hm.ne', g4_apply hn.ne']
  have := r_mul hm hmn
  have h : (r m : ℚ) * r n = 4 * r (m * n) := by exact_mod_cast this
  linarith

lemma sum_neg_one_pow (e : ℕ) : ∑ j ∈ Finset.range (2 * e), (-1 : ℚ) ^ j = 0 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [show 2 * (e + 1) = 2 * e + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [pow_succ, pow_mul]

lemma F_prime_pow (p e : ℕ) (hp : p.Prime) :
    ((↑(ArithmeticFunction.zeta) : ArithmeticFunction ℚ) * chi4) (p ^ e) =
      ∑ j ∈ Finset.range (e + 1), (((ZMod.χ₄ (p : ZMod 4) : ℤ) : ℚ)) ^ j := by
  rw [coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [chi4_apply]
  push_cast
  rw [map_pow]
  push_cast
  rfl

lemma g4_eq : g4 = (↑(ArithmeticFunction.zeta) : ArithmeticFunction ℚ) * chi4 := by
  rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ g4_mult _
    (isMultiplicative_zeta.natCast.mul chi4_mult)]
  intro p i hp
  have : Fact p.Prime := ⟨hp⟩
  rw [F_prime_pow p i hp, g4_apply (pow_ne_zero _ hp.ne_zero)]
  have h2 := hp.eq_two_or_odd
  rcases h2 with rfl | hodd
  · have hc : ((ZMod.χ₄ ((2 : ℕ) : ZMod 4) : ℤ) : ℚ) = 0 := by
      rw [ZMod.χ₄_nat_eq_if_mod_four]; simp
    rw [hc, r_two_pow]
    induction i with
    | zero => simp
    | succ i ih => simp [Finset.sum_range_succ']
  · have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases h4 with h4 | h4
    · have hc : ((ZMod.χ₄ (p : ZMod 4) : ℤ) : ℚ) = 1 := by
        rw [ZMod.χ₄_nat_one_mod_four h4]; simp
      rw [hc, (r_pow_one h4 i).1]
      simp
    · have hc : ((ZMod.χ₄ (p : ZMod 4) : ℤ) : ℚ) = -1 := by
        rw [ZMod.χ₄_nat_three_mod_four h4]; simp
      rw [hc]
      obtain ⟨e, rfl | rfl⟩ := Nat.even_or_odd' i
      · rw [(r_pow_three h4 e).1, Finset.sum_range_succ, sum_neg_one_pow]
        simp [pow_mul]
      · rw [(r_pow_three h4 e).2, Finset.sum_range_succ, Finset.sum_range_succ, sum_neg_one_pow]
        simp [pow_succ, pow_mul]

/-- **Two-square theorem (Jacobi / Fermat–Euler count).** For `n ≥ 1`,
`#{(a, b) ∈ ℤ² : a² + b² = n} = 4 ∑_{d | n} χ₋₄(d)`, `χ₋₄ = ZMod.χ₄`. -/
theorem r_eq (n : ℕ) (hn : 0 < n) : (r n : ℤ) = 4 * ∑ d ∈ n.divisors, ZMod.χ₄ (d : ZMod 4) := by
  have h := DFunLike.congr_fun g4_eq n
  rw [g4_apply hn.ne', coe_zeta_mul_apply] at h
  have h' : (r n : ℚ) = 4 * ∑ d ∈ n.divisors, ((ZMod.χ₄ (d : ZMod 4) : ℤ) : ℚ) := by
    simp only [chi4_apply] at h
    linarith
  exact_mod_cast h'

end Assemble


set_option linter.unusedSectionVars false

section Strip

/-! ### Strip form of the weak FE-pair Mellin transform (copied verbatim from `BKTheta.lean`; pure Mathlib) -/

/-- Mellin transform of `x ↦ x^{-k}` on `[1, ∞)`: `1/(k − s)` for `Re s < k`. -/
theorem hasMellin_rpow_neg_Ici {k : ℝ} {s : ℂ} (hs : s.re < k) :
    HasMellin ((Set.Ici (1 : ℝ)).indicator (fun x : ℝ => ((x ^ (-k) : ℝ) : ℂ))) s
      (1 / ((k : ℂ) - s)) := by
  have hs' : 0 < (-s).re + (k : ℂ).re := by simp; linarith
  have hG := hasMellin_cpow_Ioc (k : ℂ) hs'
  have hF : (Set.Ici (1 : ℝ)).indicator (fun x : ℝ => ((x ^ (-k) : ℝ) : ℂ)) =
      fun t => (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ (k : ℂ)) (t ^ (-1 : ℝ)) := by
    funext t
    rw [Real.rpow_neg_one]
    by_cases ht : 1 ≤ t
    · have ht0 : 0 < t := by linarith
      have h1 : t⁻¹ ∈ Set.Ioc (0 : ℝ) 1 := ⟨inv_pos.mpr ht0, inv_le_one_of_one_le₀ ht⟩
      rw [Set.indicator_of_mem (Set.mem_Ici.mpr ht), Set.indicator_of_mem h1,
        ← Complex.ofReal_cpow (inv_nonneg.mpr ht0.le), Real.inv_rpow ht0.le, Real.rpow_neg ht0.le]
    · have h1 : t⁻¹ ∉ Set.Ioc (0 : ℝ) 1 := by
        rintro ⟨h2, h3⟩
        have : 0 < t := inv_pos.mp h2
        have := (inv_le_one₀ this).mp h3
        exact ht this
      rw [Set.indicator_of_notMem (by simpa using ht), Set.indicator_of_notMem h1]
  refine ⟨?_, ?_⟩
  · rw [hF, MellinConvergent.comp_rpow (by norm_num : (-1 : ℝ) ≠ 0)]
    have e : s / ((-1 : ℝ) : ℂ) = -s := by push_cast; ring
    rw [e]; exact hG.1
  · have : mellin ((Set.Ici (1 : ℝ)).indicator (fun x : ℝ => ((x ^ (-k) : ℝ) : ℂ))) s =
        mellin (fun t => (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ (k : ℂ)) t⁻¹) s := by
      rw [hF]; simp_rw [Real.rpow_neg_one]
    rw [this, mellin_comp_inv, hG.2]
    congr 1; ring

/-- The correction term separating `f_modif` from `f − f₀ − ε x^{-k} g₀`:
`ε g₀ x^{-k}` on `[1, ∞)` and `f₀` on `(0, 1]`. -/
noncomputable def corr (P : WeakFEPair ℂ) (x : ℝ) : ℂ :=
  (Set.Ici (1 : ℝ)).indicator (fun x : ℝ => (P.ε * P.g₀) * ((x ^ (-P.k) : ℝ) : ℂ)) x +
    (Set.Ioc (0 : ℝ) 1).indicator (fun _ => P.f₀) x

/-- Mellin transform of the correction term: `ε g₀/(k − s) + f₀/s` for `0 < Re s < k`. -/
theorem hasMellin_corr (P : WeakFEPair ℂ) {s : ℂ} (h0 : 0 < s.re) (hk : s.re < P.k) :
    HasMellin (corr P) s ((P.ε * P.g₀) * (1 / ((P.k : ℂ) - s)) + P.f₀ * (1 / s)) := by
  have hF := hasMellin_rpow_neg_Ici hk
  have hI := hasMellin_one_Ioc h0
  have e : corr P = fun x => (P.ε * P.g₀) * (Set.Ici (1 : ℝ)).indicator (fun x : ℝ => ((x ^ (-P.k) : ℝ) : ℂ)) x +
      P.f₀ * (Set.Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) x := by
    funext x
    simp only [corr, Set.indicator_apply]
    split_ifs <;> simp
  rw [e]
  have h1 := hasMellin_const_smul hF.1 (P.ε * P.g₀)
  have h2 := hasMellin_const_smul hI.1 P.f₀
  have h3 := hasMellin_add h1.1 h2.1
  simp only [smul_eq_mul] at h1 h2 h3
  refine ⟨h3.1, ?_⟩
  rw [h3.2, h1.2, h2.2, hF.2, hI.2]

/-- `f_modif` is `f − f₀ − ε x^{-k} g₀` plus the correction, off the single point `x = 1`. -/
theorem f_modif_eq (P : WeakFEPair ℂ) {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    P.f_modif x = (P.f x - P.f₀ - (P.ε * ((x ^ (-P.k) : ℝ) : ℂ)) * P.g₀) + corr P x := by
  rcases lt_or_gt_of_ne hx1 with h | h
  · have h1 : x ∉ Set.Ici (1 : ℝ) := by simpa using h
    have h2 : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨hx, h.le⟩
    simp only [WeakFEPair.f_modif, corr, Pi.add_apply]
    rw [Set.indicator_of_notMem (by simpa using h.le), Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hx, h⟩),
      Set.indicator_of_notMem h1, Set.indicator_of_mem h2, smul_eq_mul]
    ring
  · have h1 : x ∈ Set.Ici (1 : ℝ) := h.le
    have h2 : x ∉ Set.Ioc (0 : ℝ) 1 := by simpa using fun _ => h
    simp only [WeakFEPair.f_modif, corr, Pi.add_apply]
    rw [Set.indicator_of_mem (Set.mem_Ioi.mpr h), Set.indicator_of_notMem (Set.notMem_Ioo_of_ge h.le),
      Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
    ring

/-- **Strip form of the weak FE-pair Mellin transform.** For `0 < Re s < k` the transform of
`f − f₀ − ε x^{-k} g₀` (subtract BOTH constant terms) converges and equals `Λ(s)`. -/
theorem hasMellin_strip (P : WeakFEPair ℂ) {s : ℂ} (h0 : 0 < s.re) (hk : s.re < P.k) :
    HasMellin (fun x => P.f x - P.f₀ - (P.ε * ((x ^ (-P.k) : ℝ) : ℂ)) * P.g₀) s (P.Λ s) := by
  have hm : MellinConvergent P.f_modif s := (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
  have hc := hasMellin_corr P h0 hk
  have hsub := hasMellin_sub hm hc.1
  have hae : (fun x => P.f x - P.f₀ - (P.ε * ((x ^ (-P.k) : ℝ) : ℂ)) * P.g₀) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun x => P.f_modif x - corr P x := by
    have hne : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), x ≠ 1 := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      have : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ ({1} : Set ℝ) :=
        compl_mem_ae_iff.mpr (Set.subsingleton_singleton.measure_zero _)
      exact this.mono fun x hx _ => hx
    filter_upwards [hne, ae_restrict_mem measurableSet_Ioi] with x hx1 hx0
    rw [f_modif_eq P hx0 hx1]; ring
  have hae2 : (fun x : ℝ => (x : ℂ) ^ (s - 1) •
        (P.f x - P.f₀ - (P.ε * ((x ^ (-P.k) : ℝ) : ℂ)) * P.g₀)) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun x : ℝ => (x : ℂ) ^ (s - 1) • (P.f_modif x - corr P x) :=
    hae.mono fun x hx => congrArg _ hx
  refine ⟨?_, ?_⟩
  · exact (hsub.1.congr hae2.symm)
  · have e1 : mellin (fun x => P.f x - P.f₀ - (P.ε * ((x ^ (-P.k) : ℝ) : ℂ)) * P.g₀) s =
        mellin (fun x => P.f_modif x - corr P x) s := integral_congr_ae hae2
    rw [e1, hsub.2, hc.2]
    show P.Λ₀ s - _ = P.Λ s
    simp only [WeakFEPair.Λ, smul_eq_mul]
    ring

end Strip

section Generic

variable {ι : Type*} [Countable ι]

/-- The nonzero part of the theta series of a family of norms `q`: `∑ₓ e^{-π q(x) t}`. -/
noncomputable def thetaP (q : ι → ℝ) (t : ℝ) : ℝ := ∑' x, rexp (-π * q x * t)

/-- Hypotheses on a family of norms `q` of the nonzero vectors of a lattice: every norm is `≥ 1`, the theta series
converges for every `t > 0`, and `Θ(1/t) = t Θ(t)` where `Θ = 1 + thetaP`. -/
structure ThetaData (q : ι → ℝ) : Prop where
  one_le : ∀ x, 1 ≤ q x
  summable : ∀ t : ℝ, 0 < t → Summable fun x => rexp (-π * q x * t)
  feq : ∀ t : ℝ, 0 < t →
    1 + ∑' x, rexp (-π * q x * (1 / t)) = t * (1 + ∑' x, rexp (-π * q x * t))

variable {q : ι → ℝ}

lemma thetaP_nonneg (t : ℝ) : 0 ≤ thetaP q t := tsum_nonneg fun _ => (Real.exp_pos _).le

lemma thetaP_le (hd : ThetaData q) {t : ℝ} (ht : 1 ≤ t) :
    thetaP q t ≤ rexp (-π * (t - 1)) * thetaP q 1 := by
  unfold thetaP
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun x => ?_) (hd.summable t (by linarith))
    ((hd.summable 1 one_pos).mul_left _)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 := hd.one_le x
  nlinarith [Real.pi_pos, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr ht),
    mul_nonneg Real.pi_pos.le (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr ht))]

lemma thetaP_isBigO (hd : ThetaData q) (r : ℝ) :
    (fun t => thetaP q t) =O[atTop] (fun t : ℝ => t ^ r) := by
  have h1 : (fun t => thetaP q t) =O[atTop] (fun t : ℝ => rexp (-π * t)) := by
    refine Asymptotics.IsBigO.of_bound (rexp π * thetaP q 1) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Real.norm_of_nonneg (thetaP_nonneg t), Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (thetaP_le hd ht).trans (le_of_eq ?_)
    rw [show -π * (t - 1) = π + -π * t by ring, Real.exp_add]
    ring
  exact h1.trans (isLittleO_exp_neg_mul_rpow_atTop Real.pi_pos r).isBigO

lemma continuousOn_thetaP (hd : ThetaData q) : ContinuousOn (thetaP q) (Set.Ioi 0) := by
  refine continuousOn_of_forall_continuousAt fun t₀ ht₀ => ?_
  have ha : (0 : ℝ) < t₀ / 2 := by have := Set.mem_Ioi.mp ht₀; linarith
  have hc : ContinuousOn (thetaP q) (Set.Ici (t₀ / 2)) := by
    refine continuousOn_tsum (u := fun x => rexp (-π * q x * (t₀ / 2))) (fun x => ?_)
      (hd.summable _ ha) (fun x t ht => ?_)
    · exact (by fun_prop : Continuous fun t : ℝ => rexp (-π * q x * t)).continuousOn
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      have h0 : 0 ≤ π * q x := mul_nonneg Real.pi_pos.le (by linarith [hd.one_le x])
      nlinarith [Set.mem_Ici.mp ht]
  exact hc.continuousAt (Ici_mem_nhds (by have := Set.mem_Ioi.mp ht₀; linarith))

/-- **The weak FE-pair of a lattice theta series**: `f = g = Θ = 1 + thetaP`, weight `k = 1`, root number `ε = 1`,
constant terms `f₀ = g₀ = 1`. -/
noncomputable def thetaFE (hd : ThetaData q) : WeakFEPair ℂ where
  f := fun t => ((1 + thetaP q t : ℝ) : ℂ)
  g := fun t => ((1 + thetaP q t : ℝ) : ℂ)
  k := 1
  ε := 1
  f₀ := 1
  g₀ := 1
  hf_int := (Complex.continuous_ofReal.comp_continuousOn (continuousOn_thetaP hd |>.const_add 1)).locallyIntegrableOn
    measurableSet_Ioi
  hg_int := (Complex.continuous_ofReal.comp_continuousOn (continuousOn_thetaP hd |>.const_add 1)).locallyIntegrableOn
    measurableSet_Ioi
  hk := by norm_num
  hε := one_ne_zero
  h_feq := by
    intro x hx
    have hx' : 0 < x := hx
    have h := hd.feq x hx'
    have : (1 + thetaP q (1 / x) : ℝ) = x ^ (1 : ℝ) * (1 + thetaP q x) := by
      rw [Real.rpow_one]; simpa [thetaP] using h
    simp only [one_mul, smul_eq_mul]
    rw [← Complex.ofReal_mul, this]
  hf_top := fun r => by
    have h : (fun t : ℝ => ((1 + thetaP q t : ℝ) : ℂ) - 1) = fun t => ((thetaP q t : ℝ) : ℂ) := by
      funext t; push_cast; ring
    simp only [h]
    exact Complex.isBigO_ofReal_left.mpr (thetaP_isBigO hd r)
  hg_top := fun r => by
    have h : (fun t : ℝ => ((1 + thetaP q t : ℝ) : ℂ) - 1) = fun t => ((thetaP q t : ℝ) : ℂ) := by
      funext t; push_cast; ring
    simp only [h]
    exact Complex.isBigO_ofReal_left.mpr (thetaP_isBigO hd r)

lemma integrableOn_term {r : ℝ} (hr : 0 < r) {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ => t ^ (σ - 1) * rexp (-(r * t))) (Set.Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := σ - 1) (b := r) (by linarith)
    le_rfl hr
  refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp [neg_mul]

/-- The Mellin integrand of the nonzero theta series is integrable for real `σ > 1` (from the weak FE-pair). -/
lemma integrableOn_G (hd : ThetaData q) {σ : ℝ} (hσ : 1 < σ) :
    IntegrableOn (fun t : ℝ => t ^ (σ - 1) * thetaP q t) (Set.Ioi 0) := by
  have hmc : MellinConvergent (fun t : ℝ => (thetaFE hd).f t - (thetaFE hd).f₀) (σ : ℂ) :=
    ((thetaFE hd).hasMellin (s := (σ : ℂ)) (by simpa [thetaFE] using hσ)).1
  have h2 : IntegrableOn (fun t : ℝ => ‖(t : ℂ) ^ ((σ : ℂ) - 1) • ((thetaFE hd).f t - (thetaFE hd).f₀)‖)
      (Set.Ioi 0) := hmc.norm
  refine h2.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have ht' : 0 < t := ht
  have h1 : ((thetaFE hd).f t - (thetaFE hd).f₀) = ((thetaP q t : ℝ) : ℂ) := by
    simp [thetaFE]
  simp only [h1, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (thetaP_nonneg t)]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht']
  simp

/-- **Summability of the Epstein series**, for real `σ > 1`: `∑ₓ q(x)^{-σ} < ∞`. No lattice-point counting: it
follows from the Mellin convergence given by the functional equation. -/
lemma summable_rpow (hd : ThetaData q) {σ : ℝ} (hσ : 1 < σ) : Summable fun x => 1 / q x ^ σ := by
  have hσ0 : 0 < σ := by linarith
  have hq : ∀ x, 0 < q x := fun x => by linarith [hd.one_le x]
  have hf : Summable fun x => (1 / (π * q x)) ^ σ * Real.Gamma σ := by
    refine summable_of_sum_le (c := ∫ t in Set.Ioi 0, t ^ (σ - 1) * thetaP q t)
      (fun x => by have := hq x; positivity) (fun u => ?_)
    have hpq : ∀ x, 0 < π * q x := fun x => mul_pos Real.pi_pos (hq x)
    have e1 : ∀ x ∈ u, (1 / (π * q x)) ^ σ * Real.Gamma σ =
        ∫ t in Set.Ioi 0, t ^ (σ - 1) * rexp (-(π * q x * t)) := by
      intro x _
      rw [integral_rpow_mul_exp_neg_mul_Ioi hσ0 (hpq x)]
    rw [Finset.sum_congr rfl e1, ← integral_finsetSum _ (fun x _ => integrableOn_term (hpq x) hσ0)]
    refine setIntegral_mono_on (integrable_finsetSum _ (fun x _ => integrableOn_term (hpq x) hσ0))
      (integrableOn_G hd hσ) measurableSet_Ioi (fun t ht => ?_)
    have ht' : 0 < t := ht
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht'.le _)
    unfold thetaP
    refine ((hd.summable t ht').sum_le_tsum u (fun x _ => (Real.exp_pos _).le)).trans' ?_
    refine le_of_eq (Finset.sum_congr rfl fun x _ => ?_)
    congr 1; ring
  have hc : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos hσ0
  have := hf.mul_left (π ^ σ / Real.Gamma σ)
  refine this.congr (fun x => ?_)
  have hx := hq x
  rw [one_div, Real.inv_rpow (mul_pos Real.pi_pos hx).le, Real.mul_rpow Real.pi_pos.le hx.le]
  have : 0 < π ^ σ := Real.rpow_pos_of_pos Real.pi_pos σ
  have : 0 < q x ^ σ := Real.rpow_pos_of_pos hx σ
  field_simp

/-- The Epstein zeta function of the family `q`: `Z(w) = ∑ₓ q(x)^{-w}` (absolutely convergent for `Re w > 1`
under `ThetaData`, `summable_rpow`). -/
noncomputable def epstein (q : ι → ℝ) (w : ℂ) : ℂ := ∑' x, ((q x : ℝ) : ℂ) ^ (-w)

/-- **Step 1, termwise Mellin identity.** For `Re s > 1`, the Mellin transform of the nonzero theta series, which is
`Λ(s)` of the weak FE-pair, is the termwise sum `∑ₓ π^{-s} Γ(s) q(x)^{-s}`. -/
theorem hasSum_mellin_thetaFE (hd : ThetaData q) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun x => (π : ℂ) ^ (-s) * Complex.Gamma s * 1 / ((q x : ℝ) : ℂ) ^ s) ((thetaFE hd).Λ s) := by
  have hs0 : 0 < s.re := by linarith
  have hk : (thetaFE hd).k < s.re := by simpa [thetaFE] using hs
  have hM := (thetaFE hd).hasMellin hk
  have hF : (fun t : ℝ => (thetaFE hd).f t - (thetaFE hd).f₀) = fun t => ((thetaP q t : ℝ) : ℂ) := by
    funext t; simp [thetaFE]
  rw [hF] at hM
  have hq : ∀ x, (1 : ℂ) = 0 ∨ 0 < q x := fun x => Or.inr (by linarith [hd.one_le x])
  have := hasSum_mellin_pi_mul (a := fun _ => (1 : ℂ)) (q := q) (F := fun t => ((thetaP q t : ℝ) : ℂ))
    (s := s) hq hs0 (fun t ht => ?_) ?_
  · rw [← hM.2]; exact this
  · have h := ((hd.summable t ht).hasSum)
    have h2 := Complex.hasSum_ofReal.mpr h
    simpa [thetaP] using h2
  · simpa using (summable_rpow hd hs)

/-- **Step 1.** For `Re s > 1`: `Λ(s) = π^{-s} Γ(s) Z(s)`, with `Z` the Epstein zeta function. -/
theorem Λ_eq_epstein (hd : ThetaData q) {s : ℂ} (hs : 1 < s.re) :
    (thetaFE hd).Λ s = (π : ℂ) ^ (-s) * Complex.Gamma s * epstein q s := by
  rw [← (hasSum_mellin_thetaFE hd hs).tsum_eq, epstein, ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [Complex.cpow_neg, Complex.cpow_neg (((q x : ℝ) : ℂ)), mul_one, div_eq_mul_inv]

/-- Mellin transforms only see the values on `(0, ∞)`. -/
lemma mellin_congr_pos {f g : ℝ → ℂ} (h : ∀ t, 0 < t → f t = g t) (s : ℂ) :
    mellin f s = mellin g s :=
  setIntegral_congr_fun measurableSet_Ioi fun t ht => by simp only [h t ht]

/-- Convergence of a Mellin transform only depends on the values on `(0, ∞)`. -/
lemma mellinConvergent_congr_pos {f g : ℝ → ℂ} (h : ∀ t, 0 < t → f t = g t) {s : ℂ}
    (hf : MellinConvergent f s) : MellinConvergent g s :=
  hf.congr_fun (fun t ht => by simp only [h t ht]) measurableSet_Ioi

/-- Substituting `t = u²` halves the Mellin variable: `𝓜(F ∘ (·²))(s) = ½ 𝓜F(s/2)`. -/
lemma hasMellin_comp_sq {F G : ℝ → ℂ} {s L : ℂ} (h : HasMellin F (s / 2) L)
    (hG : ∀ u : ℝ, 0 < u → G u = F (u ^ (2 : ℝ))) : HasMellin G s ((1 / 2 : ℂ) * L) := by
  have e : s / ((2 : ℝ) : ℂ) = s / 2 := by push_cast; rfl
  have hC : MellinConvergent (fun u : ℝ => F (u ^ (2 : ℝ))) s := by
    rw [MellinConvergent.comp_rpow (by norm_num : (2 : ℝ) ≠ 0), e]; exact h.1
  refine ⟨mellinConvergent_congr_pos (fun u hu => (hG u hu).symm) hC, ?_⟩
  rw [mellin_congr_pos hG, mellin_comp_rpow, e, h.2]
  simp

/-- The periodized ground state `P(u) = ∑ₓ e^{-π u² q(x)}` (the sum over the nonzero vectors). -/
noncomputable def periodized (q : ι → ℝ) (u : ℝ) : ℝ := thetaP q (u ^ 2)

/-- The regularised periodized ground state: subtract the pole `u^{-2}` at `0`. -/
noncomputable def periodizedReg (q : ι → ℝ) (u : ℝ) : ℝ := periodized q u - (u ^ 2)⁻¹

/-- **Mellin transform of `P`, region of convergence.** For `Re s > 2`, `𝓜P(s) = ½ Λ(s/2)`. -/
theorem hasMellin_periodized (hd : ThetaData q) {s : ℂ} (hs : 2 < s.re) :
    HasMellin (fun u => ((periodized q u : ℝ) : ℂ)) s ((1 / 2 : ℂ) * (thetaFE hd).Λ (s / 2)) := by
  have hk : (thetaFE hd).k < (s / 2).re := by simp [thetaFE]; linarith
  have hM := (thetaFE hd).hasMellin hk
  refine hasMellin_comp_sq hM (fun u hu => ?_)
  simp [thetaFE, periodized]

/-- **Step 1 in the `u`-variable.** For `Re s > 2`: `𝓜P(s) = ½ π^{-s/2} Γ(s/2) Z(s/2)`, `Z` the Epstein zeta. -/
theorem mellin_periodized_eq_epstein (hd : ThetaData q) {s : ℂ} (hs : 2 < s.re) :
    mellin (fun u => ((periodized q u : ℝ) : ℂ)) s =
      (1 / 2 : ℂ) * ((π : ℂ) ^ (-(s / 2)) * Complex.Gamma (s / 2) * epstein q (s / 2)) := by
  rw [(hasMellin_periodized hd hs).2, Λ_eq_epstein hd (by simp; linarith)]

/-- **Strip form.** For `0 < Re s < 2`, the regularised ground state `P(u) − u^{-2}` has a convergent Mellin
transform, equal to `½ Λ(s/2)`, the analytic continuation of the Epstein–Mellin expression. -/
theorem hasMellin_periodizedReg (hd : ThetaData q) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 2) :
    HasMellin (fun u => ((periodizedReg q u : ℝ) : ℂ)) s ((1 / 2 : ℂ) * (thetaFE hd).Λ (s / 2)) := by
  have hs0 : 0 < (s / 2).re := by simpa using h0
  have hs1 : (s / 2).re < (thetaFE hd).k := by simp [thetaFE]; linarith
  have hM := hasMellin_strip (thetaFE hd) hs0 hs1
  refine hasMellin_comp_sq hM (fun u hu => ?_)
  simp [thetaFE, periodizedReg, periodized, Real.rpow_neg_one]

/-- **Functional equation of the weak FE-pair**: `Λ(1 − w) = Λ(w)`. -/
theorem Λ_functional (hd : ThetaData q) (w : ℂ) : (thetaFE hd).Λ (1 - w) = (thetaFE hd).Λ w := by
  have h := (thetaFE hd).functional_equation w
  have hs : (thetaFE hd).symm.Λ w = (thetaFE hd).Λ w := by
    simp [WeakFEPair.Λ, WeakFEPair.Λ₀, WeakFEPair.f_modif, thetaFE]
  rw [hs] at h
  have hk : ((thetaFE hd).k : ℂ) = 1 := by simp [thetaFE]
  have he : (thetaFE hd).ε = 1 := rfl
  rw [hk, he, one_smul] at h
  exact h

/-- `Λ` is holomorphic away from its two simple poles `w = 0` and `w = 1`. -/
theorem Λ_differentiableAt (hd : ThetaData q) {w : ℂ} (h0 : w ≠ 0) (h4 : w ≠ 1) :
    DifferentiableAt ℂ (thetaFE hd).Λ w :=
  (thetaFE hd).differentiableAt_Λ (Or.inl h0) (Or.inl (by simpa [thetaFE] using h4))


end Generic

section Z2

open HurwitzZeta

/-- `θ₃(t) = ∑_{n ∈ ℤ} e^{-π n² t}` is Mathlib's `evenKernel 0`. -/
lemma hasSum_th3 {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ => rexp (-π * (n : ℝ) ^ 2 * t)) (evenKernel 0 t) := by
  have h := hasSum_int_evenKernel 0 ht
  have h0 : ((0 : ℝ) : UnitAddCircle) = 0 := by simp
  rw [h0] at h
  simpa using h

lemma summ3 {t : ℝ} (ht : 0 < t) : Summable fun k : ℤ => ‖rexp (-π * (k : ℝ) ^ 2 * t)‖ := by
  simpa only [Real.norm_eq_abs] using (hasSum_th3 ht).summable.abs

/-- Jacobi inversion for the even kernel: `ϑ_a(1/t) = √t · ϑ^{cos}_a(t)`. -/
lemma even_fe (a : UnitAddCircle) {t : ℝ} (ht : 0 < t) :
    evenKernel a (1 / t) = t ^ (1 / 2 : ℝ) * cosKernel a t := by
  rw [evenKernel_functional_equation, one_div_one_div, Real.div_rpow zero_le_one ht.le, Real.one_rpow,
    one_div_one_div]

/-- `D = 2`: `Θ_{ℤ²}(1/t) = t Θ_{ℤ²}(t)`, weight 1, with `Θ_{ℤ²} = θ₃²`. -/
theorem Z2_inversion {t : ℝ} (ht : 0 < t) : evenKernel 0 (1 / t) ^ 2 = t * evenKernel 0 t ^ 2 := by
  have h3 := even_fe 0 ht
  rw [← evenKernel_eq_cosKernel_of_zero] at h3
  rw [h3, mul_pow]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num

/-- The norm `a² + b²` of a point of `ℤ²`, as a real number. -/
def N2 (v : ℤ × ℤ) : ℝ := (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2

/-- **`Θ_{ℤ²} = θ₃²`**: `∑_{(a,b) ∈ ℤ²} e^{-π t (a² + b²)} = θ₃(t)²`. -/
theorem hasSum_Z2 {t : ℝ} (ht : 0 < t) :
    HasSum (fun v : ℤ × ℤ => rexp (-π * N2 v * t)) (evenKernel 0 t ^ 2) := by
  have h := (hasSum_th3 ht).mul (hasSum_th3 ht)
    (summable_mul_of_summable_norm (summ3 ht) (summ3 ht))
  rw [← sq] at h
  refine h.congr_fun fun v => ?_
  simp only [N2, ← Real.exp_add]
  congr 1; ring

/-- Nonzero points of `ℤ²`. -/
abbrev Z2Nz : Type := {v : ℤ × ℤ // v ≠ 0}

/-- The norm on nonzero points. -/
def Q2 (v : Z2Nz) : ℝ := N2 v.1

lemma hasSum_Z2Nz {t : ℝ} (ht : 0 < t) :
    HasSum (fun v : Z2Nz => rexp (-π * Q2 v * t)) (evenKernel 0 t ^ 2 - 1) := by
  have h := hasSum_ite_sub_hasSum (hasSum_Z2 ht) 0
  have h0 : rexp (-π * N2 0 * t) = 1 := by simp [N2]
  rw [h0] at h
  have hS : (fun y : ℤ × ℤ => if y = 0 then 0 else rexp (-π * N2 y * t)) =
      {y : ℤ × ℤ | y ≠ 0}.indicator (fun y => rexp (-π * N2 y * t)) := by
    funext y
    by_cases hy : y = 0 <;> simp [Set.indicator, hy]
  rw [hS] at h
  exact (hasSum_subtype_iff_indicator (f := fun y : ℤ × ℤ => rexp (-π * N2 y * t))
    (s := {y : ℤ × ℤ | y ≠ 0})).mpr h

lemma one_le_N2 {v : ℤ × ℤ} (hv : v ≠ 0) : 1 ≤ N2 v := by
  have : (1 : ℤ) ≤ v.1 ^ 2 + v.2 ^ 2 := by
    by_contra hc
    have h1 : v.1 ^ 2 + v.2 ^ 2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    exact hv (Prod.ext ‹v.1 = 0› this)
  unfold N2
  exact_mod_cast this

/-- **Theta data for `ℤ²`**: `Q ≥ 1` on nonzero points, convergent theta series, and `Θ(1/t) = t Θ(t)`. -/
theorem z2_thetaData : ThetaData Q2 where
  one_le := fun v => one_le_N2 v.2
  summable := fun t ht => (hasSum_Z2Nz ht).summable
  feq := fun t ht => by
    have h1 := (hasSum_Z2Nz (one_div_pos.mpr ht)).tsum_eq
    have h2 := (hasSum_Z2Nz ht).tsum_eq
    rw [h1, h2, Z2_inversion ht]
    ring

end Z2

section Epstein2

open Complex

local notation "ℤ[i]" => GaussianInt

/-- The norm `a² + b²` of a point of `ℤ²`, as a natural number. -/
def nrm (v : ℤ × ℤ) : ℕ := (v.1 ^ 2 + v.2 ^ 2).toNat

lemma nrm_eq_iff (v : ℤ × ℤ) (m : ℕ) : nrm v = m ↔ v.1 ^ 2 + v.2 ^ 2 = (m : ℤ) := by
  have := sq_nonneg v.1
  have := sq_nonneg v.2
  unfold nrm; omega

lemma natCast_nrm (v : ℤ × ℤ) : ((nrm v : ℕ) : ℝ) = N2 v := by
  have h := (nrm_eq_iff v (nrm v)).mp rfl
  unfold N2
  have : ((v.1 ^ 2 + v.2 ^ 2 : ℤ) : ℝ) = ((nrm v : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at this
  linarith


/-- `r m` is the number of lattice points `(a, b) ∈ ℤ²` with `a² + b² = m`. -/
lemma card_pairs (m : ℕ) : Nat.card {v : ℤ × ℤ // nrm v = m} = r m := by
  have e : {v : ℤ × ℤ // nrm v = m} ≃ (S m) :=
    { toFun := fun v => ⟨⟨v.1.1, v.1.2⟩, by
        rw [mem_S, norm_mk]
        have := (nrm_eq_iff v.1 m).mp v.2
        push_cast at this ⊢
        nlinarith⟩
      invFun := fun z => ⟨(z.1.re, z.1.im), by
        rw [nrm_eq_iff]
        have := mem_S.mp z.2
        rw [Zsqrtd.norm_def] at this
        simp at this
        push_cast
        nlinarith⟩
      left_inv := fun v => rfl
      right_inv := fun z => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl


/-- **Two-square theorem, in lattice-point form.** For `n ≥ 1`,
`#{(a, b) ∈ ℤ² : a² + b² = n} = 4 ∑_{d | n} χ₋₄(d)`, `χ₋₄ = ZMod.χ₄` the nontrivial character mod 4. -/
theorem two_squares_count (n : ℕ) (hn : 0 < n) :
    (Nat.card {v : ℤ × ℤ // v.1 ^ 2 + v.2 ^ 2 = (n : ℤ)} : ℤ) =
      4 * ∑ d ∈ n.divisors, ZMod.χ₄ (d : ZMod 4) := by
  have h : Nat.card {v : ℤ × ℤ // v.1 ^ 2 + v.2 ^ 2 = (n : ℤ)} = r n := by
    rw [← card_pairs n]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun v => (nrm_eq_iff v n).symm)
  rw [h]
  exact r_eq n hn

/-- The `ℤ²` weak FE-pair. -/
noncomputable def Z2FE : WeakFEPair ℂ := thetaFE z2_thetaData

/-- **The Epstein zeta function of `ℤ²`**: `Z_{ℤ²}(w) = ∑_{(a,b) ≠ 0} (a² + b²)^{-w}` (for `Re w > 1`). -/
noncomputable def ZZ2 (w : ℂ) : ℂ := epstein Q2 w

/-- The `D = 2` absorption state `P₂(u) = ∑_{v ∈ ℤ²∖0} e^{-π u² |v|²}`. -/
noncomputable def P2 (u : ℝ) : ℝ := periodized Q2 u

/-- The regularised `D = 2` absorption state `P₂(u) − u^{-2}`. -/
noncomputable def P2reg (u : ℝ) : ℝ := periodizedReg Q2 u

/-- **Step 1.** `Λ_{ℤ²}(s) = π^{-s} Γ(s) Z_{ℤ²}(s)` for `Re s > 1`. -/
theorem Λ_Z2_eq_epstein {s : ℂ} (hs : 1 < s.re) :
    Z2FE.Λ s = (π : ℂ) ^ (-s) * Complex.Gamma s * ZZ2 s :=
  Λ_eq_epstein z2_thetaData hs

/-- **The `D = 2` absorption-spectrum functional** `Λ₂(s) = ½ Λ_{ℤ²}(s/2)`. -/
noncomputable def Λ2 (s : ℂ) : ℂ := (1 / 2 : ℂ) * Z2FE.Λ (s / 2)

/-- Symmetry of the `D = 2` spectrum: `Λ₂(2 − s) = Λ₂(s)`. -/
theorem Λ2_functional (s : ℂ) : Λ2 (2 - s) = Λ2 s := by
  unfold Λ2
  have : (2 - s) / 2 = 1 - s / 2 := by ring
  rw [this]
  exact congrArg _ (Λ_functional z2_thetaData (s / 2))

/-- **Strip form, `D = 2`.** For `0 < Re s < 2` the regularised state `P₂(u) − u^{-2}` has a convergent Mellin
transform equal to `Λ₂(s)`. -/
theorem hasMellin_P2reg {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 2) :
    HasMellin (fun u => ((P2reg u : ℝ) : ℂ)) s (Λ2 s) :=
  hasMellin_periodizedReg z2_thetaData h0 h1

/-- The regularised Mellin spectrum of `P₂` vanishes exactly where `Λ_{ℤ²}(s/2)` does. -/
theorem mellin_P2reg_eq_zero_iff {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 2) :
    mellin (fun u => ((P2reg u : ℝ) : ℂ)) s = 0 ↔ Z2FE.Λ (s / 2) = 0 := by
  rw [(hasMellin_P2reg h0 h1).2, Λ2]
  simp


lemma norm_epstein_term2 {s : ℂ} (x : Z2Nz) :
    ‖((Q2 x : ℝ) : ℂ) ^ (-s)‖ = 1 / Q2 x ^ s.re := by
  have hq : 0 < Q2 x := by have := one_le_N2 x.2; unfold Q2; linarith
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hq, Complex.neg_re, Real.rpow_neg hq.le, one_div]

lemma hasSum_epstein_all {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun v : ℤ × ℤ => ((N2 v : ℝ) : ℂ) ^ (-s)) (ZZ2 s) := by
  have hZ : Summable fun x : Z2Nz => ((Q2 x : ℝ) : ℂ) ^ (-s) :=
    Summable.of_norm (by simpa only [norm_epstein_term2] using summable_rpow z2_thetaData hs)
  have h1 : HasSum (fun x : Z2Nz => ((Q2 x : ℝ) : ℂ) ^ (-s)) (ZZ2 s) := hZ.hasSum
  have h2 := (hasSum_subtype_iff_indicator (f := fun v : ℤ × ℤ => ((N2 v : ℝ) : ℂ) ^ (-s))
    (s := {v : ℤ × ℤ | v ≠ 0})).mp h1
  have e : {v : ℤ × ℤ | v ≠ 0}.indicator (fun v : ℤ × ℤ => ((N2 v : ℝ) : ℂ) ^ (-s)) =
      fun v : ℤ × ℤ => ((N2 v : ℝ) : ℂ) ^ (-s) := by
    funext v
    by_cases hv : v = 0
    · have hs0 : -s ≠ 0 := by
        intro h; have : s = 0 := neg_eq_zero.mp h
        rw [this] at hs; simp at hs; linarith
      simp [hv, N2, Complex.zero_cpow hs0]
    · simp [Set.indicator, hv]
  rwa [e] at h2


lemma hasSum_fibre2 {a : ℂ} (φ : ℕ → ℂ) (h : HasSum (fun v : ℤ × ℤ => φ (nrm v)) a) :
    HasSum (fun m : ℕ => (r m : ℂ) * φ m) a := by
  have h2 := h.tsum_fiberwise nrm
  have key : ∀ m : ℕ, ∑' b : (nrm ⁻¹' {m}), φ (nrm b) = (r m : ℂ) * φ m := fun m => by
    have e : ∑' b : (nrm ⁻¹' {m}), φ (nrm b) = ∑' _ : (nrm ⁻¹' {m}), φ m :=
      tsum_congr fun b => by rw [show nrm b = m from b.2]
    rw [e, tsum_const, nsmul_eq_mul]
    congr 2
    exact card_pairs m
  simpa only [key] using h2


/-- Grouping the Epstein series by norm: `Z_{ℤ²}(s) = ∑_m r₂(m) m^{-s}`. -/
theorem hasSum_ZZ2_fibre {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun m : ℕ => (r m : ℂ) * ((m : ℝ) : ℂ) ^ (-s)) (ZZ2 s) := by
  have h := hasSum_epstein_all hs
  have e : (fun v : ℤ × ℤ => ((N2 v : ℝ) : ℂ) ^ (-s)) =
      fun v => (fun m : ℕ => ((m : ℝ) : ℂ) ^ (-s)) (nrm v) := by
    funext v
    show ((N2 v : ℝ) : ℂ) ^ (-s) = (((nrm v : ℕ) : ℝ) : ℂ) ^ (-s)
    rw [natCast_nrm]
  rw [e] at h
  exact hasSum_fibre2 _ h


end Epstein2

section LSer

open Complex

/-- The nontrivial Dirichlet character mod 4, `ℂ`-valued. -/
noncomputable def chiC : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

lemma chiC_nat (n : ℕ) : chiC (n : ZMod 4) = ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℂ) := rfl

lemma chiC_ne_one : chiC ≠ 1 := by
  intro h
  have h3 := congrArg (fun χ : DirichletCharacter ℂ 4 => χ ((3 : ℕ) : ZMod 4)) h
  simp only [chiC_nat] at h3
  rw [ZMod.χ₄_nat_three_mod_four (by norm_num)] at h3
  have hu : IsUnit ((3 : ℕ) : ZMod 4) :=
    Units.isUnit ⟨3, 3, by decide, by decide⟩
  rw [MulChar.one_apply hu] at h3
  norm_num at h3

lemma conv_eq (n : ℕ) :
    LSeries.convolution (1 : ℕ → ℂ) (fun n : ℕ => chiC (n : ZMod 4)) n =
      ∑ d ∈ n.divisors, ((ZMod.χ₄ (d : ZMod 4) : ℤ) : ℂ) := by
  rw [LSeries.convolution_def]
  dsimp only
  rw [Nat.sum_divisorsAntidiagonal' (f := fun x y => (1 : ℕ → ℂ) x * chiC (y : ZMod 4))]
  simp [chiC_nat]

/-- **`Z_{ℤ²}(s) = 4 · ζ(s) · L(χ₋₄, s)` for `Re s > 1`.** The Epstein zeta function
`Z_{ℤ²}(s) = ∑_{(a,b) ≠ 0} (a² + b²)^{-s}` via `r₂(n) = 4 ∑_{d | n} χ₋₄(d)` (`r_eq`). -/
theorem ZZ2_eq_zeta {s : ℂ} (hs : 1 < s.re) :
    ZZ2 s = 4 * (riemannZeta s * DirichletCharacter.LFunction chiC s) := by
  have h1 := hasSum_ZZ2_fibre hs
  have hz := LSeriesHasSum_one hs
  have hL : LSeriesHasSum (fun n : ℕ => chiC (n : ZMod 4)) s
      (DirichletCharacter.LFunction chiC s) := by
    rw [DirichletCharacter.LFunction_eq_LSeries chiC hs]
    exact (DirichletCharacter.LSeriesSummable_of_one_lt_re chiC hs).LSeriesHasSum
  have h2 := (hz.convolution hL).mul_left 4
  have hs0 : -s ≠ 0 := by
    intro h; have : s = 0 := neg_eq_zero.mp h
    rw [this] at hs; simp at hs; linarith
  have key : ∀ m : ℕ, (r m : ℂ) * ((m : ℝ) : ℂ) ^ (-s) =
      4 * LSeries.term (LSeries.convolution (1 : ℕ → ℂ) (fun n : ℕ => chiC (n : ZMod 4))) s m := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · simp [Complex.zero_cpow hs0, LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hm, conv_eq]
      have hr : (r m : ℂ) = 4 * ∑ d ∈ m.divisors, ((ZMod.χ₄ (d : ZMod 4) : ℤ) : ℂ) := by
        have := r_eq m (Nat.pos_of_ne_zero hm)
        exact_mod_cast congrArg (Int.cast : ℤ → ℂ) this
      rw [hr, Complex.ofReal_natCast, Complex.cpow_neg]
      ring
  have h3 : HasSum (fun m : ℕ => (r m : ℂ) * ((m : ℝ) : ℂ) ^ (-s))
      (4 * (riemannZeta s * DirichletCharacter.LFunction chiC s)) := by
    have : (fun m : ℕ => (r m : ℂ) * ((m : ℝ) : ℂ) ^ (-s)) = fun m =>
        4 * LSeries.term (LSeries.convolution (1 : ℕ → ℂ) (fun n : ℕ => chiC (n : ZMod 4))) s m :=
      funext key
    rw [this]; exact h2
  exact h1.unique h3

end LSer

section Continuation2

open Complex

/-- The continued Epstein zeta of `ℤ²`: `π^w Λ_{ℤ²}(w) / Γ(w)`. -/
noncomputable def ZZ2cont (w : ℂ) : ℂ := (π : ℂ) ^ w * (Complex.Gamma w)⁻¹ * Z2FE.Λ w

/-- The closed form `4 ζ(w) L(χ₋₄, w)`. -/
noncomputable def Zfun2 (w : ℂ) : ℂ := 4 * (riemannZeta w * DirichletCharacter.LFunction chiC w)

lemma ZZ2cont_differentiableAt {w : ℂ} (h0 : w ≠ 0) (h1 : w ≠ 1) : DifferentiableAt ℂ ZZ2cont w := by
  have a : DifferentiableAt ℂ (fun w : ℂ => (π : ℂ) ^ w) w :=
    (differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast Real.pi_ne_zero)))
  have b : DifferentiableAt ℂ (fun w : ℂ => (Complex.Gamma w)⁻¹) w := by
    have := (Complex.differentiable_one_div_Gamma w)
    simpa [one_div] using this
  exact (a.mul b).mul (Λ_differentiableAt z2_thetaData h0 h1)

lemma Zfun2_differentiableAt {w : ℂ} (h1 : w ≠ 1) : DifferentiableAt ℂ Zfun2 w :=
  (differentiableAt_const _).mul
    ((differentiableAt_riemannZeta h1).mul
      (DirichletCharacter.differentiable_LFunction chiC_ne_one w))

lemma ZZ2cont_eq_Zfun2_of_re {w : ℂ} (hw : 1 < w.re) : ZZ2cont w = Zfun2 w := by
  have hG : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hp : (π : ℂ) ^ w ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exact absurd h (by exact_mod_cast Real.pi_ne_zero)
  unfold ZZ2cont Zfun2
  rw [Λ_Z2_eq_epstein hw, ZZ2_eq_zeta hw, Complex.cpow_neg]
  field_simp

/-- **Analytic continuation of the `ℤ²` Epstein zeta.** For `w ∉ {0, 1}`,
`π^w Λ_{ℤ²}(w) / Γ(w) = 4 · ζ(w) · L(χ₋₄, w)`: both sides are holomorphic on the connected open set
`ℂ ∖ {0, 1}` and agree for `Re w > 1`. -/
theorem ZZ2cont_eq_Zfun2 {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) : ZZ2cont w = Zfun2 w := by
  set S : Set ℂ := {0, 1} with hS
  have hSf : S.Finite := Set.toFinite _
  have hUo : IsOpen Sᶜ := hSf.isClosed.isOpen_compl
  have hUc : IsPreconnected Sᶜ :=
    (hSf.countable.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  have hf : AnalyticOnNhd ℂ ZZ2cont Sᶜ := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUo
    have hz' : z ≠ 0 ∧ z ≠ 1 := by simpa [hS] using hz
    exact (ZZ2cont_differentiableAt hz'.1 hz'.2).differentiableWithinAt
  have hg : AnalyticOnNhd ℂ Zfun2 Sᶜ := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUo
    have hz' : z ≠ 0 ∧ z ≠ 1 := by simpa [hS] using hz
    exact (Zfun2_differentiableAt hz'.2).differentiableWithinAt
  have h5 : (2 : ℂ) ∈ Sᶜ := by simp [hS]
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), ZZ2cont z = Zfun2 z := by
    refine Filter.Eventually.frequently ?_
    have : ∀ᶠ z in 𝓝 (2 : ℂ), 1 < z.re :=
      (continuous_re.tendsto 2).eventually (lt_mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re))
    exact Filter.Eventually.filter_mono nhdsWithin_le_nhds (this.mono fun z hz => ZZ2cont_eq_Zfun2_of_re hz)
  have := hf.eqOn_of_preconnected_of_frequently_eq hg hUc h5 hfreq
  exact this (show w ∈ Sᶜ by simp [hS, hw0, hw1])

/-- **The zero set of `Λ_{ℤ²}` in the critical strip is the zero set of `ζ(w) L(χ₋₄, w)`.** For `0 < Re w < 1`:
`Λ_{ℤ²}(w) = 0 ↔ ζ(w) = 0 ∨ L(χ₋₄, w) = 0`. No exclusion is needed: the strip contains no trivial zero of
`ζ` or of `L(χ₋₄)`, no pole, and `Γ` is nonzero there. -/
theorem Λ_Z2_eq_zero_iff {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    Z2FE.Λ w = 0 ↔ riemannZeta w = 0 ∨ DirichletCharacter.LFunction chiC w = 0 := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at h0
  have hw1 : w ≠ 1 := fun h => by rw [h] at h1; norm_num at h1
  have hE := ZZ2cont_eq_Zfun2 hw0 hw1
  have hG : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos h0
  have hp : (π : ℂ) ^ w ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exact absurd h (by exact_mod_cast Real.pi_ne_zero)
  unfold ZZ2cont Zfun2 at hE
  constructor
  · intro h
    rw [h, mul_zero] at hE
    have : (4 : ℂ) * (riemannZeta w * DirichletCharacter.LFunction chiC w) = 0 := hE.symm
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' (by norm_num)
    · exact mul_eq_zero.mp h'
  · intro h
    have : (4 : ℂ) * (riemannZeta w * DirichletCharacter.LFunction chiC w) = 0 := by
      rcases h with h | h <;> simp [h]
    rw [this] at hE
    have h3 : (π : ℂ) ^ w * (Complex.Gamma w)⁻¹ ≠ 0 := mul_ne_zero hp (inv_ne_zero hG)
    exact (mul_eq_zero.mp hE).resolve_left h3

/-- **`D = 2` absorption statement.** In the strip `0 < Re s < 2`, the regularised Mellin spectrum of the
`ℤ²` absorption state `P₂(u) − u^{-2}` vanishes exactly when `ζ(s/2) = 0` or `L(χ₋₄, s/2) = 0`; with `w = s/2`,
the line `Re w = 1/2` is `Re s = 1`, the centre of the strip. -/
theorem mellin_P2reg_eq_zero_iff_zeta {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 2) :
    mellin (fun u => ((P2reg u : ℝ) : ℂ)) s = 0 ↔
      riemannZeta (s / 2) = 0 ∨ DirichletCharacter.LFunction chiC (s / 2) = 0 := by
  rw [mellin_P2reg_eq_zero_iff h0 h1]
  exact Λ_Z2_eq_zero_iff (by simpa using h0) (by simp; linarith)

end Continuation2

section D2Lines

open Complex

/-- **GRH puts the `ℤ²` absorption spectrum on the line `Re s = 1`** (`Re(s/2) = 1/2`): if every zero of `ζ`
and of `L(χ₋₄)` in the critical strip lies on `Re = ½`, every zero of the `D = 2` regularised spectrum in
`0 < Re s < 2` has `Re s = 1`. -/
theorem d2_lines_of_grh
    (hZ : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → ρ.re = 1 / 2)
    (hL : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction chiC ρ = 0 → ρ.re = 1 / 2)
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 2)
    (hz : mellin (fun u => ((P2reg u : ℝ) : ℂ)) s = 0) : s.re = 1 := by
  have h0' : 0 < (s / 2).re := by simpa using h0
  have h1' : (s / 2).re < 1 := by simp; linarith
  rcases (mellin_P2reg_eq_zero_iff_zeta h0 h1).mp hz with h | h
  · have := hZ _ h0' h1' h
    simp at this; linarith
  · have := hL _ h0' h1' h
    simp at this; linarith

/-- **RH (Mathlib's statement) and GRH for `L(χ₋₄)` put the `D = 2` spectrum on `Re s = 1`.** -/
theorem d2_lines_of_rh (hRH : RiemannHypothesis)
    (hL : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction chiC ρ = 0 → ρ.re = 1 / 2)
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 2)
    (hz : mellin (fun u => ((P2reg u : ℝ) : ℂ)) s = 0) : s.re = 1 := by
  refine d2_lines_of_grh (fun ρ hρ0 hρ1 hρ => hRH ρ hρ ?_ ?_) hL h0 h1 hz
  · rintro ⟨n, hn⟩
    have := congrArg Complex.re hn
    simp at this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · intro h
    rw [h] at hρ1
    simp at hρ1

/-- **Conversely**, if every zero of the `D = 2` spectrum in the strip has `Re s = 1`, then GRH holds in the
critical strip for both `ζ` and `L(χ₋₄)`: every zero has `Re ρ = ½`. -/
theorem grh_strip_of_d2_lines
    (hlines : ∀ s : ℂ, 0 < s.re → s.re < 2 →
      mellin (fun u => ((P2reg u : ℝ) : ℂ)) s = 0 → s.re = 1) :
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → ρ.re = 1 / 2) ∧
    (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction chiC ρ = 0 → ρ.re = 1 / 2) := by
  have key : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
      (riemannZeta ρ = 0 ∨ DirichletCharacter.LFunction chiC ρ = 0) → ρ.re = 1 / 2 := by
    intro ρ h0 h1 h
    have hs0 : 0 < (2 * ρ).re := by simp; linarith
    have hs1 : (2 * ρ).re < 2 := by simp; linarith
    have e : (2 * ρ) / 2 = ρ := by ring
    have hz : mellin (fun u => ((P2reg u : ℝ) : ℂ)) (2 * ρ) = 0 :=
      (mellin_P2reg_eq_zero_iff_zeta hs0 hs1).mpr (by rw [e]; exact h)
    have := hlines _ hs0 hs1 hz
    simp at this; linarith
  exact ⟨fun ρ h0 h1 h => key ρ h0 h1 (Or.inl h), fun ρ h0 h1 h => key ρ h0 h1 (Or.inr h)⟩

end D2Lines

end RH.Plans.DLadder.Low
