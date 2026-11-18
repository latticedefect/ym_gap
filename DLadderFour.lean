import Mathlib

/-!
# The D-ladder, rung `D = 4`: Jacobi's four-square theorem and the `ℤ⁴` absorption spectrum (2026-11-02)
Tom: "jacobis r4 should be …", "continue"

Mathlib only. Companion to `DLadderLow.lean` (`D = 2`) and `DLadder.lean` (`D = 8`). Intake file, not importable.
Namespace `RH.Plans.DLadder.Four`.

## Straight note
Each rung is RH in lattice coordinates. At `D = 4` the spectrum zeros are the zeros of `ζ(s/2)` and of `ζ(s/2 − 1)`
(two lines `Re s = 1` and `Re s = 3` under RH) together with the explicit family `4^{1−s/2} = 1` on `Re s = 2`, which comes
from the factor `1 − 4^{1−s}` of the Jacobi Dirichlet series and has nothing to do with `ζ`. The functional equation of the
lattice spectrum is automatic from evenness and unimodularity; the factorisation only says which zero set the lattice
spectrum contains. Nothing below constrains where the zeros are.

## Part 1. Jacobi's four-square theorem (from scratch, Hurwitz order)
* `jacobi_four_squares`: for `n ≥ 1`,
  `#{(a,b,c,d) ∈ ℤ⁴ : a² + b² + c² + d² = n} = 8 ∑_{d | n, 4 ∤ d} d`.
* Route. `Hur : Subring ℍ[ℚ]` (the `ℤ`-span of `1, i, j, ω`, `ω = (1+i+j+k)/2`; `hq_mul` is the structure-constant table,
  checked by `ring`), integer norm `nrm`, conjugation `hstar`, `x · x̄ = N x`. `exists_near` (every rational quaternion is within
  norm `< 1` of a Hurwitz one: round to the nearest lattice point of `ℤ⁴`, or, if all four distances are `½`, it is
  already a point of the half-integer coset), `exists_divide` (left Euclid), `bezout` (right gcd by strong induction).
  `S k` = Hurwitz quaternions of norm `k`; `card_S`: `#S(k) = r₄(4k)` (doubled coordinates); `card_S_one`: `24` units.
  `card_mul`: `#S(n) #S(m) = 24 #S(mn)` for coprime `m, n` (`exists_factor` by right gcd, fibres are unit orbits,
  `fibre_card`). `cover`: `p ∣ N x ⇒ x = y g` with `N g = p`. `assoc_or_coprime`: two norm-`p` elements are unit
  multiples of each other or generate the unit left ideal. `count_rec`: for a prime `p` with `#S(p) = 24 (p+1)`,
  `#S(pm) + p·#(S(pm) ∩ pℌ) = (p+1) #S(m)` (double counting of factorisations `x = y g`).
  `card_S_prime`: `#S(p) = 24 (p+1)` for an odd prime `p`. Route: `rho : ℌ →+* ℍ[𝔽_p]`, `phi0 : ℍ[K] →+* M₂(K)` when
  `−1 = σ² + τ²` (`QuaternionAlgebra.Basis.liftHom`), `Phi = phi0 ∘ rho`, `det Φ(x) = N x`; the `p²−1` nonzero vectors `v` of
  `𝔽_p²` each kill exactly one unit orbit (`24` elements) of norm-`p` elements (`card_A`), each norm-`p` element kills `p−1`
  nonzero vectors (`card_ker_matrix`, subgroup of order `p`), so `#S(p) (p−1) = 24 (p²−1)`.
  `card_S_pow_odd`: `#S(p^k) = 24 (1 + p + ⋯ + p^k)`. For `2`: `r4_two_mul_eq` (`r₄(2n) = r₄(4n)`, the map
  `(a,b,c,d) ↦ (a+b, a−b, c+d, c−d)`) gives `#S(2m) = #S(m)`. `card_S_eq`: `#S(n) = 24 ∑_{d | n, d odd} d`
  (multiplicativity, `ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers`). `r4_two_mul_odd`: `r₄(2n) = 3 r₄(n)`
  for odd `n` (the three norm-doubling maps `Tn`, disjoint images by parity, cover). `Gs_two_mul`, `Gs_odd`, assembly.
* Unconditional in Mathlib (`propext`, `Classical.choice`, `Quot.sound`).

## Part 2. The `D = 4` rung (the `DLadderLow.lean` template, weight `2`)
* `Z4_inversion` (`Θ_{ℤ⁴}(1/t) = t² Θ_{ℤ⁴}(t)`), `hasSum_Z4` (`Θ_{ℤ⁴} = θ₃⁴`), `z4_thetaData`.
* `ZZ4_eq_zeta`: `Z_{ℤ⁴}(s) = ∑_{v ≠ 0} (a²+b²+c²+d²)^{-s} = 8 (1 − 4^{1−s}) ζ(s) ζ(s−1)` for `Re s > 2`
  (via `jacobi_four_squares`, `hasSum_term_fG`: `L(n·[4∤n], s) = (1 − 4^{1−s}) ζ(s−1)`).
* `hasMellin_P4reg`: for `0 < Re s < 4`, `𝓜(P₄ − u^{-4})(s) = Λ₄(s) = ½ Λ_{ℤ⁴}(s/2)`; `Λ4_functional` (`s ↔ 4 − s`).
* `ZZ4cont_eq_Zfun4`: continuation to `ℂ ∖ {0,1,2}`. **`mellin_P4reg_eq_zero_iff_zeta`**: for `0 < Re s < 4`, `s ≠ 2`,
  `𝓜(P₄ − u^{-4})(s) = 0 ↔ ζ(s/2) = 0 ∨ ζ(s/2 − 1) = 0 ∨ 4^{1−s/2} = 1`. The point `s = 2` is excluded: there
  the true value is `Λ_{ℤ⁴}(1) = −4 log 4 / π ≠ 0` (by the limit of the closed form; not proved here) while the third
  alternative holds trivially. No other exclusion: the strip
  `0 < Re w < 2` contains no pole of `Z`, and no trivial zero of `ζ(w)` or `ζ(w − 1)` (`Re(w−1) > −1`).
* `d4_lines_of_rh`, `d4_zeros_of_rh` (Mathlib's `RiemannHypothesis`: zeros have `Re s ∈ {1, 3}`, or `Re s = 2` in the
  family `4^{1−s/2} = 1`, `re_eq_two_of_four_cpow`); `rh_strip_of_d4_lines` is the converse.
-/

namespace RH.Plans.DLadder.Four

section Part1

open Quaternion

section Hurwitz

/-- The quaternion `(m + s/2) + (n + s/2) i + (r + s/2) j + (s/2) k = m + n i + r j + s ω`, `ω = (1+i+j+k)/2`. -/
def hq (m n r s : ℤ) : ℍ[ℚ] := ⟨(m : ℚ) + s / 2, (n : ℚ) + s / 2, (r : ℚ) + s / 2, (s : ℚ) / 2⟩

@[simp] lemma hq_re (m n r s : ℤ) : (hq m n r s).re = (m : ℚ) + s / 2 := rfl
@[simp] lemma hq_imI (m n r s : ℤ) : (hq m n r s).imI = (n : ℚ) + s / 2 := rfl
@[simp] lemma hq_imJ (m n r s : ℤ) : (hq m n r s).imJ = (r : ℚ) + s / 2 := rfl
@[simp] lemma hq_imK (m n r s : ℤ) : (hq m n r s).imK = (s : ℚ) / 2 := rfl

lemma hq_mul (m n r s m' n' r' s' : ℤ) :
    hq m n r s * hq m' n' r' s' =
      hq (m * m' - n * n' - n * r' - n * s' + r * n' - r * r' - s * r' - s * s')
        (m * n' + n * m' - n * r' + r * n' + r * s' + s * n' - s * r')
        (m * r' - n * r' - n * s' + r * m' + r * n' + r * s' + s * n')
        (m * s' + 2 * n * r' + n * s' - 2 * r * n' - r * s' + s * m' - s * n' + s * r' + s * s') := by
  apply Quaternion.ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, hq_re, hq_imI,
      hq_imJ, hq_imK] <;> push_cast <;> ring

lemma hq_add (m n r s m' n' r' s' : ℤ) :
    hq m n r s + hq m' n' r' s' = hq (m + m') (n + n') (r + r') (s + s') := by
  apply Quaternion.ext <;>
    simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, hq_re, hq_imI,
      hq_imJ, hq_imK] <;> push_cast <;> ring

lemma hq_neg (m n r s : ℤ) : -hq m n r s = hq (-m) (-n) (-r) (-s) := by
  apply Quaternion.ext <;>
    simp only [Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg, hq_re, hq_imI,
      hq_imJ, hq_imK] <;> push_cast <;> ring

lemma hq_inj {m n r s m' n' r' s' : ℤ} (h : hq m n r s = hq m' n' r' s') :
    m = m' ∧ n = n' ∧ r = r' ∧ s = s' := by
  have h0 := congrArg (fun q : ℍ[ℚ] => q.re) h
  have h1 := congrArg (fun q : ℍ[ℚ] => q.imI) h
  have h2 := congrArg (fun q : ℍ[ℚ] => q.imJ) h
  have h3 := congrArg (fun q : ℍ[ℚ] => q.imK) h
  simp only [hq_re, hq_imI, hq_imJ, hq_imK] at h0 h1 h2 h3
  have e3 : (s : ℚ) = s' := by linarith
  have e0 : (m : ℚ) = m' := by linarith
  have e1 : (n : ℚ) = n' := by linarith
  have e2 : (r : ℚ) = r' := by linarith
  exact ⟨by exact_mod_cast e0, by exact_mod_cast e1, by exact_mod_cast e2, by exact_mod_cast e3⟩

/-- The Hurwitz order: `ℤ`-span of `1, i, j, ω`. -/
def Hur : Subring ℍ[ℚ] where
  carrier := {q | ∃ m n r s : ℤ, q = hq m n r s}
  mul_mem' := by
    rintro _ _ ⟨m, n, r, s, rfl⟩ ⟨m', n', r', s', rfl⟩
    exact ⟨_, _, _, _, hq_mul _ _ _ _ _ _ _ _⟩
  one_mem' := ⟨1, 0, 0, 0, by apply Quaternion.ext <;> simp⟩
  add_mem' := by
    rintro _ _ ⟨m, n, r, s, rfl⟩ ⟨m', n', r', s', rfl⟩
    exact ⟨_, _, _, _, hq_add _ _ _ _ _ _ _ _⟩
  zero_mem' := ⟨0, 0, 0, 0, by apply Quaternion.ext <;> simp⟩
  neg_mem' := by
    rintro _ ⟨m, n, r, s, rfl⟩
    exact ⟨_, _, _, _, hq_neg _ _ _ _⟩

/-- The Hurwitz quaternions. -/
abbrev ℌ : Type := ↥Hur

lemma mem_Hur {q : ℍ[ℚ]} : q ∈ Hur ↔ ∃ m n r s : ℤ, q = hq m n r s := Iff.rfl

lemma exists_crd (x : ℌ) : ∃ c : ℤ × ℤ × ℤ × ℤ, (x : ℍ[ℚ]) = hq c.1 c.2.1 c.2.2.1 c.2.2.2 := by
  obtain ⟨m, n, r, s, h⟩ := x.2
  exact ⟨(m, n, r, s), h⟩

/-- Integer coordinates `(m, n, r, s)` of a Hurwitz quaternion, `x = m + n i + r j + s ω`. -/
noncomputable def crd (x : ℌ) : ℤ × ℤ × ℤ × ℤ := Classical.choose (exists_crd x)

lemma crd_spec (x : ℌ) :
    (x : ℍ[ℚ]) = hq (crd x).1 (crd x).2.1 (crd x).2.2.1 (crd x).2.2.2 := Classical.choose_spec (exists_crd x)

/-- The Hurwitz quaternion `m + n i + r j + s ω`. -/
def ofC (m n r s : ℤ) : ℌ := ⟨hq m n r s, ⟨m, n, r, s, rfl⟩⟩

@[simp] lemma ofC_val (m n r s : ℤ) : (ofC m n r s : ℍ[ℚ]) = hq m n r s := rfl

lemma crd_ofC (m n r s : ℤ) : crd (ofC m n r s) = (m, n, r, s) := by
  have h := crd_spec (ofC m n r s)
  rw [ofC_val] at h
  obtain ⟨h1, h2, h3, h4⟩ := hq_inj h.symm
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

lemma eq_ofC (x : ℌ) : x = ofC (crd x).1 (crd x).2.1 (crd x).2.2.1 (crd x).2.2.2 :=
  Subtype.ext (crd_spec x)

/-- The (integer) norm form `4 N(m + n i + r j + s ω) = (2m+s)² + (2n+s)² + (2r+s)² + s²`. -/
def hnorm (m n r s : ℤ) : ℤ := m ^ 2 + n ^ 2 + r ^ 2 + s ^ 2 + m * s + n * s + r * s

lemma hnorm_nonneg (m n r s : ℤ) : 0 ≤ hnorm m n r s := by
  unfold hnorm
  nlinarith [sq_nonneg (2 * m + s), sq_nonneg (2 * n + s), sq_nonneg (2 * r + s), sq_nonneg s]

lemma normSq_hq (m n r s : ℤ) : Quaternion.normSq (hq m n r s) = ((hnorm m n r s : ℤ) : ℚ) := by
  rw [Quaternion.normSq_def']
  simp only [hq_re, hq_imI, hq_imJ, hq_imK, hnorm]
  push_cast
  ring

/-- The norm of a Hurwitz quaternion, a natural number. -/
noncomputable def nrm (x : ℌ) : ℕ := (hnorm (crd x).1 (crd x).2.1 (crd x).2.2.1 (crd x).2.2.2).toNat

lemma nrm_cast (x : ℌ) : ((nrm x : ℕ) : ℚ) = Quaternion.normSq (x : ℍ[ℚ]) := by
  rw [crd_spec x, normSq_hq]
  have := hnorm_nonneg (crd x).1 (crd x).2.1 (crd x).2.2.1 (crd x).2.2.2
  unfold nrm
  rw [← Int.cast_natCast, Int.toNat_of_nonneg this]

lemma nrm_ofC (m n r s : ℤ) : ((nrm (ofC m n r s) : ℕ) : ℤ) = hnorm m n r s := by
  have h := nrm_cast (ofC m n r s)
  rw [ofC_val, normSq_hq] at h
  exact_mod_cast h

lemma nrm_mul (x y : ℌ) : nrm (x * y) = nrm x * nrm y := by
  have h : ((nrm (x * y) : ℕ) : ℚ) = ((nrm x * nrm y : ℕ) : ℚ) := by
    rw [nrm_cast, Nat.cast_mul, nrm_cast, nrm_cast, Subring.coe_mul, map_mul]
  exact_mod_cast h

lemma nrm_eq_zero {x : ℌ} : nrm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h1 : Quaternion.normSq (x : ℍ[ℚ]) = 0 := by rw [← nrm_cast, h]; simp
    have h2 := Quaternion.normSq_eq_zero.mp h1
    exact Subtype.ext h2
  · rintro rfl
    have h1 : ((nrm (0 : ℌ) : ℕ) : ℚ) = 0 := by rw [nrm_cast]; simp
    exact_mod_cast h1

lemma nrm_one : nrm (1 : ℌ) = 1 := by
  have h1 : ((nrm (1 : ℌ) : ℕ) : ℚ) = 1 := by rw [nrm_cast]; simp
  exact_mod_cast h1

lemma nrm_natCast (n : ℕ) : nrm (n : ℌ) = n * n := by
  have h1 : ((nrm (n : ℌ) : ℕ) : ℚ) = ((n * n : ℕ) : ℚ) := by
    rw [nrm_cast, Subring.coe_natCast, Quaternion.normSq_natCast]; push_cast; ring
  exact_mod_cast h1

lemma nrm_ne_zero {x : ℌ} (hx : x ≠ 0) : 0 < nrm x := Nat.pos_of_ne_zero (fun h => hx (nrm_eq_zero.mp h))

/-- Conjugation preserves the Hurwitz order. -/
def hstar (x : ℌ) : ℌ :=
  ⟨star (x : ℍ[ℚ]), by
    obtain ⟨m, n, r, s, h⟩ := x.2
    refine ⟨m + s, -n, -r, -s, ?_⟩
    rw [h]
    apply Quaternion.ext <;> simp [hq_re] <;> ring⟩

@[simp] lemma hstar_val (x : ℌ) : (hstar x : ℍ[ℚ]) = star (x : ℍ[ℚ]) := rfl

lemma hstar_mul (x y : ℌ) : hstar (x * y) = hstar y * hstar x := by
  apply Subtype.ext
  simp [star_mul]

lemma hstar_hstar (x : ℌ) : hstar (hstar x) = x := Subtype.ext (by simp)

lemma hstar_add (x y : ℌ) : hstar (x + y) = hstar x + hstar y := Subtype.ext (by simp)

lemma hstar_natCast (n : ℕ) : hstar (n : ℌ) = n := Subtype.ext (by simp)

lemma mul_hstar (x : ℌ) : x * hstar x = (nrm x : ℌ) := by
  apply Subtype.ext
  rw [Subring.coe_mul, hstar_val, Quaternion.self_mul_star, ← nrm_cast, Subring.coe_natCast]
  rfl

lemma hstar_mul_self (x : ℌ) : hstar x * x = (nrm x : ℌ) := by
  apply Subtype.ext
  rw [Subring.coe_mul, hstar_val, Quaternion.star_mul_self, ← nrm_cast, Subring.coe_natCast]
  rfl

/-- Elements of the Hurwitz order which are rational integers. -/
lemma int_of_real {q : ℌ} {c : ℚ} (h : (q : ℍ[ℚ]) = (c : ℍ[ℚ])) : ∃ z : ℤ, c = z := by
  obtain ⟨m, n, r, s, h'⟩ := q.2
  rw [h'] at h
  have h0 := congrArg (fun q : ℍ[ℚ] => q.re) h
  have h3 := congrArg (fun q : ℍ[ℚ] => q.imK) h
  simp only [hq_re, hq_imK, Quaternion.re_ratCast, Quaternion.imK_ratCast, Rat.cast_id] at h0 h3
  have hs : (s : ℚ) = 0 := by linarith
  exact ⟨m, by linarith⟩

/-- The integral quaternion `a + b i + c j + d k`. -/
def lip (a b c d : ℤ) : ℌ := ofC (a - d) (b - d) (c - d) (2 * d)

/-- The half-odd quaternion `(a + ½) + (b + ½) i + (c + ½) j + (d + ½) k`. -/
def hlf (a b c d : ℤ) : ℌ := ofC (a - d) (b - d) (c - d) (2 * d + 1)

lemma lip_re (a b c d : ℤ) : (lip a b c d : ℍ[ℚ]).re = a := by simp [lip]
lemma lip_imI (a b c d : ℤ) : (lip a b c d : ℍ[ℚ]).imI = b := by simp [lip]
lemma lip_imJ (a b c d : ℤ) : (lip a b c d : ℍ[ℚ]).imJ = c := by simp [lip]
lemma lip_imK (a b c d : ℤ) : (lip a b c d : ℍ[ℚ]).imK = d := by simp [lip]
lemma hlf_re (a b c d : ℤ) : (hlf a b c d : ℍ[ℚ]).re = (a : ℚ) + 1 / 2 := by simp [hlf]; ring
lemma hlf_imI (a b c d : ℤ) : (hlf a b c d : ℍ[ℚ]).imI = (b : ℚ) + 1 / 2 := by simp [hlf]; ring
lemma hlf_imJ (a b c d : ℤ) : (hlf a b c d : ℍ[ℚ]).imJ = (c : ℚ) + 1 / 2 := by simp [hlf]; ring
lemma hlf_imK (a b c d : ℤ) : (hlf a b c d : ℍ[ℚ]).imK = (d : ℚ) + 1 / 2 := by simp [hlf]; ring

lemma half_cases (t : ℚ) (h : (t - round t) ^ 2 = 1 / 4) : ∃ a : ℤ, t = a + 1 / 2 := by
  have : (t - round t - 1 / 2) * (t - round t + 1 / 2) = 0 := by nlinarith
  rcases mul_eq_zero.mp this with h1 | h1
  · exact ⟨round t, by linarith⟩
  · exact ⟨round t - 1, by push_cast; linarith⟩

/-- **Covering**: every rational quaternion is within norm `< 1` of a Hurwitz quaternion. -/
lemma exists_near (w : ℍ[ℚ]) : ∃ q : ℌ, Quaternion.normSq (w - (q : ℍ[ℚ])) < 1 := by
  have b0 := abs_sub_round w.re
  have b1 := abs_sub_round w.imI
  have b2 := abs_sub_round w.imJ
  have b3 := abs_sub_round w.imK
  have sq_le : ∀ t : ℚ, |t| ≤ 1 / 2 → t ^ 2 ≤ 1 / 4 := fun t ht => by
    have := abs_le.mp ht
    nlinarith
  have s0 := sq_le _ b0
  have s1 := sq_le _ b1
  have s2 := sq_le _ b2
  have s3 := sq_le _ b3
  by_cases hc : (w.re - round w.re) ^ 2 + (w.imI - round w.imI) ^ 2 + (w.imJ - round w.imJ) ^ 2 +
      (w.imK - round w.imK) ^ 2 < 1
  · refine ⟨lip (round w.re) (round w.imI) (round w.imJ) (round w.imK), ?_⟩
    rw [Quaternion.normSq_def']
    simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, lip_re, lip_imI,
      lip_imJ, lip_imK]
    exact hc
  · push Not at hc
    obtain ⟨a, ha⟩ := half_cases w.re (by linarith)
    obtain ⟨b, hb⟩ := half_cases w.imI (by linarith)
    obtain ⟨c, hc'⟩ := half_cases w.imJ (by linarith)
    obtain ⟨d, hd⟩ := half_cases w.imK (by linarith)
    refine ⟨hlf a b c d, ?_⟩
    rw [Quaternion.normSq_def']
    simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, hlf_re, hlf_imI,
      hlf_imJ, hlf_imK]
    rw [ha, hb, hc', hd]
    norm_num

/-- **Left division with remainder**: `x = q y + r`, `N r < N y`. -/
lemma exists_divide (x y : ℌ) (hy : y ≠ 0) : ∃ q r : ℌ, x = q * y + r ∧ nrm r < nrm y := by
  have hy' : (y : ℍ[ℚ]) ≠ 0 := fun h => hy (Subtype.ext h)
  obtain ⟨q, hq⟩ := exists_near ((x : ℍ[ℚ]) * (y : ℍ[ℚ])⁻¹)
  refine ⟨q, x - q * y, by noncomm_ring, ?_⟩
  have e : ((x - q * y : ℌ) : ℍ[ℚ]) = ((x : ℍ[ℚ]) * (y : ℍ[ℚ])⁻¹ - q) * y := by
    simp [sub_mul, mul_assoc, inv_mul_cancel₀ hy']
  have hpos : 0 < Quaternion.normSq (y : ℍ[ℚ]) := by
    rw [← nrm_cast]; exact_mod_cast nrm_ne_zero hy
  have : ((nrm (x - q * y) : ℕ) : ℚ) < (nrm y : ℚ) := by
    rw [nrm_cast, nrm_cast, e, map_mul]
    nlinarith
  exact_mod_cast this

/-- **Bezout / right gcd**: `d = a x + b y`, and `d` is a right divisor of `x` and `y`. -/
lemma bezout : ∀ (n : ℕ) (x y : ℌ), nrm y = n → ∃ d a b u v : ℌ, d = a * x + b * y ∧ x = u * d ∧ y = v * d := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hn
    by_cases hy : y = 0
    · subst hy
      exact ⟨x, 1, 0, 1, 0, by simp, by simp, by simp⟩
    · obtain ⟨q, r, hqr, hr⟩ := exists_divide x y hy
      obtain ⟨d, a', b', u', v', h1, h2, h3⟩ := ih (nrm r) (hn ▸ hr) y r rfl
      refine ⟨d, b', a' - b' * q, q * u' + v', u', ?_, ?_, h2⟩
      · rw [h1, hqr]; noncomm_ring
      · rw [hqr, h3, h2]; noncomm_ring

lemma nrm_crd (x : ℌ) :
    ((nrm x : ℕ) : ℤ) = hnorm (crd x).1 (crd x).2.1 (crd x).2.2.1 (crd x).2.2.2 := by
  conv_lhs => rw [eq_ofC x]
  exact nrm_ofC _ _ _ _

lemma crd_injective : Function.Injective crd := by
  intro x y h
  calc x = ofC (crd x).1 (crd x).2.1 (crd x).2.2.1 (crd x).2.2.2 := eq_ofC x
    _ = ofC (crd y).1 (crd y).2.1 (crd y).2.2.1 (crd y).2.2.2 := by rw [h]
    _ = y := (eq_ofC y).symm

end Hurwitz

section Sets

lemma abs_le_of_sq_le (a : ℤ) (k : ℕ) (h : a ^ 2 ≤ 4 * k) : -(2 * (k : ℤ)) ≤ a ∧ a ≤ 2 * k := by
  have hk : (0 : ℤ) ≤ k := Nat.cast_nonneg k
  constructor <;> by_contra hc <;> push Not at hc <;> nlinarith

lemma crd_mem_box {x : ℌ} {k : ℕ} (h : nrm x = k) :
    crd x ∈ (Finset.Icc (-(2 * (k : ℤ))) (2 * k) ×ˢ Finset.Icc (-(2 * (k : ℤ))) (2 * k) ×ˢ
      Finset.Icc (-(2 * (k : ℤ))) (2 * k) ×ˢ Finset.Icc (-(2 * (k : ℤ))) (2 * k) :
        Finset (ℤ × ℤ × ℤ × ℤ)) := by
  have h1 := nrm_crd x
  rw [h] at h1
  generalize crd x = c at h1 ⊢
  obtain ⟨m, n, r, s⟩ := c
  unfold hnorm at h1
  simp only [Finset.mem_product, Finset.mem_Icc]
  simp only at h1 ⊢
  have ha := abs_le_of_sq_le (2 * m + s) k (by nlinarith [sq_nonneg (2 * n + s), sq_nonneg (2 * r + s), sq_nonneg s])
  have hb := abs_le_of_sq_le (2 * n + s) k (by nlinarith [sq_nonneg (2 * m + s), sq_nonneg (2 * r + s), sq_nonneg s])
  have hc := abs_le_of_sq_le (2 * r + s) k (by nlinarith [sq_nonneg (2 * n + s), sq_nonneg (2 * m + s), sq_nonneg s])
  have hd := abs_le_of_sq_le s k (by nlinarith [sq_nonneg (2 * n + s), sq_nonneg (2 * r + s), sq_nonneg (2 * m + s)])
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

lemma S_finite (k : ℕ) : {x : ℌ | nrm x = k}.Finite := by
  refine Set.Finite.of_injOn (f := crd) (t := ↑(Finset.Icc (-(2 * (k : ℤ))) (2 * k) ×ˢ
    Finset.Icc (-(2 * (k : ℤ))) (2 * k) ×ˢ Finset.Icc (-(2 * (k : ℤ))) (2 * k) ×ˢ
      Finset.Icc (-(2 * (k : ℤ))) (2 * k) : Finset (ℤ × ℤ × ℤ × ℤ))) ?_ crd_injective.injOn (Finset.finite_toSet _)
  intro x hx
  exact crd_mem_box hx

/-- The Hurwitz quaternions of norm `k`. -/
noncomputable def S (k : ℕ) : Finset ℌ := (S_finite k).toFinset

@[simp] lemma mem_S {k : ℕ} {x : ℌ} : x ∈ S k ↔ nrm x = k := by simp [S]

lemma sq_mod4 (a : ℤ) : (a ^ 2 % 4 = 0 ∧ a % 2 = 0) ∨ (a ^ 2 % 4 = 1 ∧ a % 2 = 1) := by
  obtain ⟨q, rfl | rfl⟩ := Int.even_or_odd' a
  · left; constructor
    · have : (2 * q) ^ 2 = 4 * (q * q) := by ring
      rw [this]; omega
    · omega
  · right; constructor
    · have : (2 * q + 1) ^ 2 = 4 * (q * q + q) + 1 := by ring
      rw [this]; omega
    · omega

lemma parity_of_sq4 {a b c d : ℤ} (h : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) % 4 = 0) :
    a % 2 = d % 2 ∧ b % 2 = d % 2 ∧ c % 2 = d % 2 := by
  have := sq_mod4 a; have := sq_mod4 b; have := sq_mod4 c; have := sq_mod4 d
  generalize a ^ 2 = A at *
  generalize b ^ 2 = B at *
  generalize c ^ 2 = C at *
  generalize d ^ 2 = D at *
  omega

/-- Points of `ℤ⁴`. -/
abbrev V4 : Type := ℤ × ℤ × ℤ × ℤ

/-- The sum of four squares. -/
def sq4 (v : V4) : ℤ := v.1 ^ 2 + v.2.1 ^ 2 + v.2.2.1 ^ 2 + v.2.2.2 ^ 2

/-- `r₄(n) = #{v ∈ ℤ⁴ : v₀² + v₁² + v₂² + v₃² = n}`. -/
noncomputable def r4 (n : ℕ) : ℕ := Nat.card {v : V4 // sq4 v = n}

/-- Doubled coordinates of a Hurwitz quaternion. -/
noncomputable def dbl (x : ℌ) : V4 :=
  (2 * (crd x).1 + (crd x).2.2.2, 2 * (crd x).2.1 + (crd x).2.2.2, 2 * (crd x).2.2.1 + (crd x).2.2.2,
    (crd x).2.2.2)

lemma sq4_dbl (x : ℌ) : sq4 (dbl x) = 4 * (nrm x : ℤ) := by
  rw [nrm_crd x]; unfold sq4 dbl hnorm; ring

lemma dbl_injective : Function.Injective dbl := by
  intro x y h
  apply crd_injective
  simp only [dbl, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact Prod.ext (by omega) (Prod.ext (by omega) (Prod.ext (by omega) h4))

lemma exists_dbl {v : V4} {k : ℕ} (h : sq4 v = 4 * k) : ∃ x : ℌ, nrm x = k ∧ dbl x = v := by
  obtain ⟨a, b, c, d⟩ := v
  have hmod : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) % 4 = 0 := by unfold sq4 at h; simp only at h; omega
  obtain ⟨h1, h2, h3⟩ := parity_of_sq4 hmod
  have hx : dbl (ofC ((a - d) / 2) ((b - d) / 2) ((c - d) / 2) d) = (a, b, c, d) := by
    simp only [dbl, crd_ofC, Prod.mk.injEq, and_true]
    omega
  refine ⟨ofC ((a - d) / 2) ((b - d) / 2) ((c - d) / 2) d, ?_, hx⟩
  have := sq4_dbl (ofC ((a - d) / 2) ((b - d) / 2) ((c - d) / 2) d)
  rw [hx, h] at this
  omega

/-- **`#{Hurwitz quaternions of norm k} = r₄(4k)`**: a Hurwitz quaternion is a point of `ℤ⁴` of norm `4k`, in
doubled coordinates. -/
theorem card_S (k : ℕ) : (S k).card = r4 (4 * k) := by
  rw [← Nat.card_eq_finsetCard]
  unfold r4
  refine Nat.card_congr (Equiv.ofBijective (fun x : S k => (⟨dbl x.1, ?_⟩ : {v : V4 // sq4 v = ((4 * k : ℕ) : ℤ)})) ⟨?_, ?_⟩)
  · rw [sq4_dbl, mem_S.mp x.2]; push_cast; ring
  · intro x y hxy
    exact Subtype.ext (dbl_injective (congrArg Subtype.val hxy))
  · rintro ⟨v, hv⟩
    obtain ⟨x, hx1, hx2⟩ := exists_dbl (v := v) (k := k) (by rw [hv]; push_cast; ring)
    exact ⟨⟨x, mem_S.mpr hx1⟩, Subtype.ext hx2⟩

end Sets


section Fibres

noncomputable def T4 : Finset V4 :=
  (Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2).filter
    (fun v : V4 => sq4 v = 4)

lemma mem_T4 (a b c d : ℤ) : (a, b, c, d) ∈ T4 ↔ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 := by
  unfold T4
  rw [Finset.mem_filter]
  simp only [Finset.mem_product, Finset.mem_Icc, sq4]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, h⟩ <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]

/-- The 24 points of `ℤ⁴` of norm `4`. -/
lemma r4_four : r4 4 = 24 := by
  have hT : T4.card = 24 := by decide +kernel
  unfold r4
  rw [← hT, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.subtypeEquivRight ?_)
  rintro ⟨a, b, c, d⟩
  rw [mem_T4]
  simp [sq4]

open scoped Classical

/-- There are exactly `24` Hurwitz units. -/
lemma card_S_one : (S 1).card = 24 := by
  rw [card_S]; exact r4_four

lemma natCast_eq_ofC (n : ℕ) : (n : ℌ) = ofC n 0 0 0 := by
  apply Subtype.ext
  rw [Subring.coe_natCast, ofC_val]
  apply Quaternion.ext <;> simp [hq_re]

lemma mem_S_one {c : ℌ} : c ∈ S 1 ↔ nrm c = 1 := mem_S

lemma unit_left {c : ℌ} (hc : nrm c = 1) : hstar c * c = 1 := by
  rw [hstar_mul_self, hc]; simp

lemma unit_right {c : ℌ} (hc : nrm c = 1) : c * hstar c = 1 := by
  rw [mul_hstar, hc]; simp

lemma nrm_hstar (x : ℌ) : nrm (hstar x) = nrm x := by
  have h1 : ((nrm (hstar x) : ℕ) : ℚ) = (nrm x : ℚ) := by
    rw [nrm_cast, nrm_cast, hstar_val, Quaternion.normSq_star]
  exact_mod_cast h1

lemma natCast_comm (n : ℕ) (x : ℌ) : (n : ℌ) * x = x * n := Nat.cast_comm n x

/-- **Fibre of the multiplication map is a unit orbit.** If every factorisation `x = y g` (with `y ∈ S a`,
`g ∈ S b`) has `g` a unit multiple of a given `g₀`, then there are exactly `24` factorisations. -/
lemma fibre_card (a b : ℕ) (hb : 0 < b) (x y₀ g₀ : ℌ) (hy₀ : y₀ ∈ S a) (hg₀ : g₀ ∈ S b) (hx : y₀ * g₀ = x)
    (huniq : ∀ y g : ℌ, y ∈ S a → g ∈ S b → y * g = x → ∃ c ∈ S 1, g = c * g₀) :
    ((S a ×ˢ S b).filter (fun p : ℌ × ℌ => p.1 * p.2 = x)).card = 24 := by
  have hg0 : g₀ ≠ 0 := fun h => by
    have := mem_S.mp hg₀; rw [h] at this; simp [nrm_eq_zero.mpr rfl] at this; omega
  have e : (S a ×ˢ S b).filter (fun p : ℌ × ℌ => p.1 * p.2 = x) =
      (S 1).image (fun c => (y₀ * hstar c, c * g₀)) := by
    ext ⟨y, g⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hy, hg⟩, hyg⟩
      obtain ⟨c, hc, rfl⟩ := huniq y g hy hg hyg
      refine ⟨c, hc, ?_, rfl⟩
      have hc1 := mem_S.mp hc
      have : y * c * g₀ = y₀ * g₀ := by rw [mul_assoc, hyg, hx]
      have h2 := mul_right_cancel₀ hg0 this
      rw [← h2, mul_assoc, unit_right hc1, mul_one]
    · rintro ⟨c, hc, rfl, rfl⟩
      have hc1 := mem_S.mp hc
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [mem_S, nrm_mul, nrm_hstar, hc1, mem_S.mp hy₀]; ring
      · rw [mem_S, nrm_mul, hc1, mem_S.mp hg₀]; ring
      · calc y₀ * hstar c * (c * g₀) = y₀ * (hstar c * c) * g₀ := by noncomm_ring
          _ = x := by rw [unit_left hc1, mul_one, hx]
  rw [e, Finset.card_image_of_injective, card_S_one]
  intro c c' h
  simp only [Prod.mk.injEq] at h
  exact mul_right_cancel₀ hg0 h.2

lemma expand_aux {R : Type*} [Ring R] (a b z zs as bs : R) (m n : ℕ) (hz : z * zs = ((m * n : ℕ) : R)) :
    (a * z + b * m) * (zs * as + m * bs) = m * (n * (a * as) + a * z * bs + b * zs * as + m * (b * bs)) := by
  have e1 : ∀ (k : ℕ) (w : R), w * (k : R) = k • w := fun k w => (nsmul_eq_mul' w k).symm
  have e2 : ∀ (k : ℕ) (w : R), (k : R) * w = k • w := fun k w => (nsmul_eq_mul k w).symm
  have hz' : z * zs = (m * n) • (1 : R) := by rw [hz]; simp
  calc (a * z + b * m) * (zs * as + m * bs)
      = a * (z * zs) * as + a * z * (m * bs) + b * m * (zs * as) + b * m * (m * bs) := by noncomm_ring
    _ = (m * n) • (a * as) + m • (a * z * bs) + m • (b * zs * as) + (m * m) • (b * bs) := by
      rw [hz']
      simp only [e1, e2, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_smul, mul_one, mul_smul_comm]
    _ = m * (n * (a * as) + a * z * bs + b * zs * as + m * (b * bs)) := by
      simp only [e2, smul_add, smul_smul]

lemma dvd_of_natCast_mul {m e : ℕ} {t : ℌ} (h : (m : ℌ) * t = (e : ℌ)) : m ∣ e := by
  have h' := congrArg (fun x : ℌ => (x : ℍ[ℚ])) h
  simp only [natCast_eq_ofC, Subring.coe_mul, ofC_val] at h'
  rw [crd_spec t, hq_mul] at h'
  obtain ⟨h1, -, -, -⟩ := hq_inj h'
  have h2 : (m : ℤ) * (crd t).1 = e := by simpa using h1
  exact Int.natCast_dvd_natCast.mp ⟨(crd t).1, h2.symm⟩

/-- Every Hurwitz quaternion of norm `m n` (`m`, `n` coprime) is a product of one of norm `n` and one of norm `m`. -/
lemma exists_factor {m n : ℕ} (hm : 0 < m) (hmn : Nat.Coprime m n) {z : ℌ} (hz : z ∈ S (m * n)) :
    ∃ u ∈ S n, ∃ d ∈ S m, u * d = z := by
  obtain ⟨d, a, b, u, v, hd, hzu, hmv⟩ := bezout _ z (m : ℌ) rfl
  have hzn : nrm z = m * n := mem_S.mp hz
  have h1 : nrm d ∣ m * n := ⟨nrm u, by rw [← hzn, hzu, nrm_mul]; ring⟩
  have h2 : nrm d ∣ m * m := ⟨nrm v, by
    have := congrArg nrm hmv
    rw [nrm_natCast, nrm_mul] at this
    rw [this]; ring⟩
  have h3 : nrm d ∣ m := by
    have := Nat.dvd_gcd h1 h2
    rwa [Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one hmn.symm, mul_one] at this
  have hs : hstar d = hstar z * hstar a + m * hstar b := by
    rw [hd, hstar_add, hstar_mul, hstar_mul, hstar_natCast]
  have hz' : z * hstar z = ((m * n : ℕ) : ℌ) := by rw [mul_hstar, hzn]
  have key : d * hstar d = m * (n * (a * hstar a) + a * z * hstar b + b * hstar z * hstar a + m * (b * hstar b)) := by
    calc d * hstar d = (a * z + b * m) * hstar d := by rw [← hd]
      _ = (a * z + b * m) * (hstar z * hstar a + m * hstar b) := by rw [← hs]
      _ = _ := expand_aux a b z (hstar z) (hstar a) (hstar b) m n hz'
  rw [mul_hstar] at key
  have h4 : m ∣ nrm d := dvd_of_natCast_mul key.symm
  have hdm : nrm d = m := Nat.dvd_antisymm h3 h4
  refine ⟨u, mem_S.mpr ?_, d, mem_S.mpr hdm, hzu.symm⟩
  have : nrm z = nrm u * nrm d := by rw [hzu, nrm_mul]
  rw [hzn, hdm] at this
  exact (Nat.eq_of_mul_eq_mul_left hm (by linarith)).symm

lemma coprime_uniq {m n : ℕ} (hm : 0 < m) (hmn : Nat.Coprime m n) {u d u₀ d₀ : ℌ}
    (hu : u ∈ S n) (hd : d ∈ S m) (hu₀ : u₀ ∈ S n) (hd₀ : d₀ ∈ S m) (h : u * d = u₀ * d₀) :
    ∃ c ∈ S 1, d = c * d₀ := by
  obtain ⟨α, β, hαβ⟩ := Nat.isCoprime_iff_coprime.mpr hmn
  have hm0 : (m : ℌ) = hstar d₀ * d₀ := by rw [hstar_mul_self, mem_S.mp hd₀]
  have hn0 : (n : ℌ) = hstar u * u := by rw [hstar_mul_self, mem_S.mp hu]
  have h1 : (m : ℌ) * d = (d * hstar d₀) * d₀ := by
    rw [natCast_comm, hm0]; noncomm_ring
  have h2 : (n : ℌ) * d = (hstar u * u₀) * d₀ := by
    calc (n : ℌ) * d = hstar u * (u * d) := by rw [hn0]; noncomm_ring
      _ = _ := by rw [h]; noncomm_ring
  have hαβ' : (α : ℌ) * m + β * n = 1 := by
    have := congrArg (Int.cast : ℤ → ℌ) hαβ
    simpa using this
  set e : ℌ := α * (d * hstar d₀) + β * (hstar u * u₀) with he
  have hde : d = e * d₀ := by
    calc d = ((α : ℌ) * m + β * n) * d := by rw [hαβ']; simp
      _ = α * ((m : ℌ) * d) + β * ((n : ℌ) * d) := by noncomm_ring
      _ = e * d₀ := by rw [h1, h2, he]; noncomm_ring
  refine ⟨e, mem_S.mpr ?_, hde⟩
  have := congrArg nrm hde
  rw [nrm_mul, mem_S.mp hd, mem_S.mp hd₀] at this
  have h3 : m * nrm e = m * 1 := by linarith
  exact Nat.eq_of_mul_eq_mul_left hm h3

/-- **Multiplicativity of the Hurwitz count** for coprime arguments:
`#S(n) · #S(m) = 24 · #S(m n)`. -/
theorem card_mul {m n : ℕ} (hm : 0 < m) (hmn : Nat.Coprime m n) :
    (S n).card * (S m).card = 24 * (S (m * n)).card := by
  have hmaps : ∀ x ∈ S n ×ˢ S m, x.1 * x.2 ∈ S (m * n) := by
    intro x hx
    rw [Finset.mem_product] at hx
    rw [mem_S, nrm_mul, mem_S.mp hx.1, mem_S.mp hx.2]; ring
  have h := Finset.card_eq_sum_card_fiberwise (f := fun x : ℌ × ℌ => x.1 * x.2) (s := S n ×ˢ S m)
    (t := S (m * n)) (fun x hx => hmaps x hx)
  have hfib : ∀ z ∈ S (m * n),
      ((S n ×ˢ S m).filter (fun x : ℌ × ℌ => x.1 * x.2 = z)).card = 24 := by
    intro z hz
    obtain ⟨u₀, hu₀, d₀, hd₀, rfl⟩ := exists_factor hm hmn hz
    refine fibre_card n m hm _ u₀ d₀ hu₀ hd₀ rfl ?_
    intro u d hu hd hud
    exact coprime_uniq hm hmn hu hd hu₀ hd₀ hud
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_product, smul_eq_mul] at h
  rw [h]; ring

section Primes

lemma nrm_lip (a b c d : ℤ) : ((nrm (lip a b c d) : ℕ) : ℤ) = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  unfold lip; rw [nrm_ofC]; unfold hnorm; ring

/-- Lagrange: there is a Hurwitz quaternion of norm `p`. -/
lemma exists_norm (n : ℕ) : ∃ g : ℌ, nrm g = n := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
  refine ⟨lip a b c d, ?_⟩
  have := nrm_lip a b c d
  have h' : ((a : ℤ)) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = n := by exact_mod_cast h
  omega

lemma comm_aux (p : ℕ) (a w : ℌ) : a * ((p : ℌ) * w) = (p : ℌ) * (a * w) := by
  rw [← mul_assoc, ← natCast_comm p a, mul_assoc]

lemma pmul_hstar (p : ℕ) (w : ℌ) : hstar ((p : ℌ) * w) = hstar w * (p : ℌ) := by
  rw [hstar_mul, hstar_natCast]

lemma hstar_eq_pmul {p : ℕ} {x w : ℌ} (h : hstar x = (p : ℌ) * w) : x = (p : ℌ) * hstar w := by
  have := congrArg hstar h
  rw [hstar_hstar, hstar_mul, hstar_natCast] at this
  rw [this, natCast_comm]

/-- If `p ∣ N x`, then `x` has a right factor of norm `p`. -/
lemma cover {p : ℕ} (hp : p.Prime) {x : ℌ} (hx : p ∣ nrm x) : ∃ y g : ℌ, nrm g = p ∧ x = y * g := by
  obtain ⟨d, a, b, u, v, hd, hxu, hpv⟩ := bezout _ x (p : ℌ) rfl
  have hp0 := hp.pos
  have hp2 := hp.two_le
  have h2 : nrm d ∣ p ^ 2 := ⟨nrm v, by
    have := congrArg nrm hpv
    rw [nrm_natCast, nrm_mul] at this
    rw [pow_two, this]; ring⟩
  obtain ⟨i, hi, hdi⟩ := (Nat.dvd_prime_pow hp).mp h2
  interval_cases i
  · -- N d = 1: impossible
    exfalso
    have hd1 : nrm d = 1 := by simpa using hdi
    obtain ⟨m, hm⟩ := hx
    have h1 : (1 : ℌ) = (hstar d * a) * x + (hstar d * b) * p := by
      calc (1 : ℌ) = hstar d * d := (unit_left hd1).symm
        _ = _ := by rw [hd]; noncomm_ring
    set a' := hstar d * a
    set b' := hstar d * b
    have hxx : x * hstar x = (p : ℌ) * (m : ℌ) := by rw [mul_hstar, hm]; push_cast; rfl
    have hsx : hstar x = (p : ℌ) * (a' * m + b' * hstar x) := by
      calc hstar x = (a' * x + b' * p) * hstar x := by rw [← h1, one_mul]
        _ = a' * (x * hstar x) + b' * (p : ℌ) * hstar x := by noncomm_ring
        _ = _ := by rw [hxx, comm_aux, mul_assoc b' (p : ℌ) (hstar x), comm_aux, mul_add]
    have hx2 := hstar_eq_pmul hsx
    set W := hstar (a' * m + b' * hstar x)
    have h3 : (1 : ℌ) = (a' * W + b') * (p : ℌ) := by
      calc (1 : ℌ) = a' * x + b' * p := h1
        _ = a' * ((p : ℌ) * W) + b' * p := by rw [← hx2]
        _ = _ := by rw [comm_aux, natCast_comm, add_mul]
    have h4 := congrArg nrm h3
    rw [nrm_one, nrm_mul, nrm_natCast] at h4
    rcases Nat.eq_zero_or_pos (nrm (a' * W + b')) with h5 | h5
    · rw [h5] at h4; omega
    · nlinarith
  · exact ⟨u, d, by simpa using hdi, hxu⟩
  · have hdi2 : nrm d = p * p := by rw [hdi]; ring
    have hv : nrm v = 1 := by
      have := congrArg nrm hpv
      rw [nrm_natCast, nrm_mul, hdi2] at this
      have h5 : p * p * nrm v = p * p * 1 := by linarith
      exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp0 hp0) h5
    have hdv : d = hstar v * (p : ℌ) := by
      calc d = (hstar v * v) * d := by rw [unit_left hv, one_mul]
        _ = hstar v * (v * d) := by rw [mul_assoc]
        _ = _ := by rw [← hpv]
    obtain ⟨g₀, hg₀⟩ := exists_norm p
    have hpg : (p : ℌ) = hstar g₀ * g₀ := by rw [hstar_mul_self, hg₀]
    refine ⟨u * hstar v * hstar g₀, g₀, hg₀, ?_⟩
    calc x = u * d := hxu
      _ = u * (hstar v * (hstar g₀ * g₀)) := by rw [hdv, ← hpg]
      _ = _ := by noncomm_ring

/-- Two elements of norm `p` are unit multiples of each other, or generate the unit left ideal. -/
lemma assoc_or_coprime {p : ℕ} (hp : p.Prime) {g g' : ℌ} (hg : nrm g = p) (hg' : nrm g' = p) :
    (∃ c : ℌ, nrm c = 1 ∧ g' = c * g) ∨ ∃ a b : ℌ, 1 = a * g + b * g' := by
  obtain ⟨d, a, b, u, v, hd, hgu, hgv⟩ := bezout _ g g' rfl
  have h1 : nrm d ∣ p := ⟨nrm u, by rw [← hg, hgu, nrm_mul]; ring⟩
  rcases (Nat.dvd_prime hp).mp h1 with h | h
  · right
    refine ⟨hstar d * a, hstar d * b, ?_⟩
    calc (1 : ℌ) = hstar d * d := (unit_left h).symm
      _ = _ := by rw [hd]; noncomm_ring
  · left
    have hu : nrm u = 1 := by
      have := congrArg nrm hgu
      rw [nrm_mul, hg, h] at this
      exact (Nat.eq_of_mul_eq_mul_right hp.pos (by linarith : nrm u * p = 1 * p))
    have hv : nrm v = 1 := by
      have := congrArg nrm hgv
      rw [nrm_mul, hg', h] at this
      exact (Nat.eq_of_mul_eq_mul_right hp.pos (by linarith : nrm v * p = 1 * p))
    refine ⟨v * hstar u, by rw [nrm_mul, hv, nrm_hstar, hu], ?_⟩
    calc g' = v * d := hgv
      _ = v * (hstar u * u) * d := by rw [unit_left hu, mul_one]
      _ = v * hstar u * g := by rw [hgu]; noncomm_ring

lemma prim_uniq {p : ℕ} (hp : p.Prime) {y g y₀ g₀ x : ℌ} (hg : nrm g = p) (hg₀ : nrm g₀ = p)
    (hx : y * g = x) (hx₀ : y₀ * g₀ = x) (hprim : ¬ ∃ w, x = (p : ℌ) * w) :
    ∃ c ∈ S 1, g = c * g₀ := by
  rcases assoc_or_coprime hp hg₀ hg with ⟨c, hc, hgc⟩ | ⟨a, b, h1⟩
  · exact ⟨c, mem_S.mpr hc, hgc⟩
  · exfalso; apply hprim
    have hsx : hstar x = hstar g₀ * hstar y₀ := by rw [← hx₀, hstar_mul]
    have hsx' : hstar x = hstar g * hstar y := by rw [← hx, hstar_mul]
    have e1 : g₀ * hstar x = (p : ℌ) * hstar y₀ := by rw [hsx, ← mul_assoc, mul_hstar, hg₀]
    have e2 : g * hstar x = (p : ℌ) * hstar y := by rw [hsx', ← mul_assoc, mul_hstar, hg]
    have : hstar x = (p : ℌ) * (a * hstar y₀ + b * hstar y) := by
      calc hstar x = (a * g₀ + b * g) * hstar x := by rw [← h1, one_mul]
        _ = a * (g₀ * hstar x) + b * (g * hstar x) := by noncomm_ring
        _ = _ := by rw [e1, e2, comm_aux, comm_aux, mul_add]
    exact ⟨_, hstar_eq_pmul this⟩

lemma imprim_fibre {p m : ℕ} (hp : p.Prime) {w : ℌ} (hw : m = p * nrm w) :
    ((S m ×ˢ S p).filter (fun q : ℌ × ℌ => q.1 * q.2 = (p : ℌ) * w)).card = (S p).card := by
  have e : (S m ×ˢ S p).filter (fun q : ℌ × ℌ => q.1 * q.2 = (p : ℌ) * w) =
      (S p).image (fun g => (w * hstar g, g)) := by
    ext ⟨y, g⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hy, hg⟩, hyg⟩
      have hg1 := mem_S.mp hg
      have hg0 : g ≠ 0 := fun h => by
        rw [h] at hg1; rw [nrm_eq_zero.mpr rfl] at hg1; exact hp.ne_zero hg1.symm
      have hh : y * g = (w * hstar g) * g := by
        rw [hyg, mul_assoc, hstar_mul_self, hg1, natCast_comm]
      exact ⟨g, hg, (mul_right_cancel₀ hg0 hh).symm, rfl⟩
    · rintro ⟨g', hg', rfl, rfl⟩
      have hg1 := mem_S.mp hg'
      refine ⟨⟨?_, hg'⟩, ?_⟩
      · rw [mem_S, nrm_mul, nrm_hstar, hg1, hw]; ring
      · rw [mul_assoc, hstar_mul_self, hg1, natCast_comm]
  rw [e, Finset.card_image_of_injective]
  intro g g' h
  simp only [Prod.mk.injEq] at h
  exact h.2

lemma natCast_ne_zero' {p : ℕ} (hp : p.Prime) : (p : ℌ) ≠ 0 := by
  intro h
  have := congrArg nrm h
  rw [nrm_natCast, nrm_eq_zero.mpr rfl] at this
  exact hp.ne_zero (by simpa using this)

lemma E_card_succ {p m' : ℕ} (hp : p.Prime) :
    ((S (p * (p * m'))).filter (fun x : ℌ => ∃ w, x = (p : ℌ) * w)).card = (S m').card := by
  have e : (S (p * (p * m'))).filter (fun x : ℌ => ∃ w, x = (p : ℌ) * w) =
      (S m').image (fun w => (p : ℌ) * w) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, mem_S]
    constructor
    · rintro ⟨hx, w, rfl⟩
      refine ⟨w, ?_, rfl⟩
      rw [nrm_mul, nrm_natCast] at hx
      have h2 : (p * p) * nrm w = (p * p) * m' := by linarith
      exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hp.pos) h2
    · rintro ⟨w, hw, rfl⟩
      refine ⟨?_, w, rfl⟩
      rw [nrm_mul, nrm_natCast, hw]; ring
  rw [e, Finset.card_image_of_injective]
  intro w w' h
  exact mul_left_cancel₀ (natCast_ne_zero' hp) h

lemma E_card_zero {p m : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) :
    ((S (p * m)).filter (fun x : ℌ => ∃ w, x = (p : ℌ) * w)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [Finset.mem_filter, mem_S] at hx
  obtain ⟨hx, w, rfl⟩ := hx
  rw [nrm_mul, nrm_natCast] at hx
  apply hpm
  refine ⟨nrm w, ?_⟩
  have h2 : p * m = p * (p * nrm w) := by rw [← hx]; ring
  exact Nat.eq_of_mul_eq_mul_left hp.pos h2

/-- **The Hecke-type counting identity.** For a prime `p` with `#S(p) = 24 (p+1)` and `m ≥ 1`:
`#S(p m) + p · #(S(p m) ∩ pℌ) = (p+1) · #S(m)`. -/
lemma count_rec {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hP : (S p).card = 24 * (p + 1)) :
    (S (p * m)).card + p * ((S (p * m)).filter (fun x : ℌ => ∃ w, x = (p : ℌ) * w)).card =
      (p + 1) * (S m).card := by
  have hmaps : ∀ x ∈ S m ×ˢ S p, x.1 * x.2 ∈ S (p * m) := by
    intro x hx
    rw [Finset.mem_product] at hx
    rw [mem_S, nrm_mul, mem_S.mp hx.1, mem_S.mp hx.2]; ring
  have h := Finset.card_eq_sum_card_fiberwise (f := fun x : ℌ × ℌ => x.1 * x.2) (s := S m ×ˢ S p)
    (t := S (p * m)) (fun x hx => hmaps x hx)
  rw [← Finset.sum_filter_add_sum_filter_not (S (p * m)) (fun x : ℌ => ∃ w, x = (p : ℌ) * w)] at h
  have hE : ∀ x ∈ (S (p * m)).filter (fun x : ℌ => ∃ w, x = (p : ℌ) * w),
      ((S m ×ˢ S p).filter (fun q : ℌ × ℌ => q.1 * q.2 = x)).card = (S p).card := by
    intro x hx
    rw [Finset.mem_filter, mem_S] at hx
    obtain ⟨hx, w, rfl⟩ := hx
    rw [nrm_mul, nrm_natCast] at hx
    have h2 : p * m = p * (p * nrm w) := by rw [← hx]; ring
    exact imprim_fibre hp (Nat.eq_of_mul_eq_mul_left hp.pos h2)
  have hP' : ∀ x ∈ (S (p * m)).filter (fun x : ℌ => ¬ ∃ w, x = (p : ℌ) * w),
      ((S m ×ˢ S p).filter (fun q : ℌ × ℌ => q.1 * q.2 = x)).card = 24 := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxS, hprim⟩ := hx
    have hxn := mem_S.mp hxS
    obtain ⟨y₀, g₀, hg₀, hxy⟩ := cover hp (show p ∣ nrm x from ⟨m, hxn⟩)
    have hy₀ : nrm y₀ = m := by
      have := congrArg nrm hxy
      rw [nrm_mul, hg₀, hxn] at this
      exact Nat.eq_of_mul_eq_mul_left hp.pos (by linarith : p * nrm y₀ = p * m)
    refine fibre_card m p hp.pos x y₀ g₀ (mem_S.mpr hy₀) (mem_S.mpr hg₀) hxy.symm ?_
    intro y g hy hg hyg
    exact prim_uniq hp (mem_S.mp hg) hg₀ hyg hxy.symm hprim
  rw [Finset.sum_congr rfl hE, Finset.sum_congr rfl hP', Finset.sum_const, Finset.sum_const, smul_eq_mul,
    smul_eq_mul, Finset.card_product, hP] at h
  have hc := Finset.card_filter_add_card_filter_not (s := S (p * m)) (fun x : ℌ => ∃ w, x = (p : ℌ) * w)
  nlinarith

end Primes

end Fibres

section Reduction

/-- Product of coordinate vectors, `(m,n,r,s)·(m',n',r',s')` in the basis `1, i, j, ω`. -/
def cm (a b : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (a.1 * b.1 - a.2.1 * b.2.1 - a.2.1 * b.2.2.1 - a.2.1 * b.2.2.2 + a.2.2.1 * b.2.1 - a.2.2.1 * b.2.2.1 -
      a.2.2.2 * b.2.2.1 - a.2.2.2 * b.2.2.2,
    a.1 * b.2.1 + a.2.1 * b.1 - a.2.1 * b.2.2.1 + a.2.2.1 * b.2.1 + a.2.2.1 * b.2.2.2 + a.2.2.2 * b.2.1 -
      a.2.2.2 * b.2.2.1,
    a.1 * b.2.2.1 - a.2.1 * b.2.2.1 - a.2.1 * b.2.2.2 + a.2.2.1 * b.1 + a.2.2.1 * b.2.1 +
      a.2.2.1 * b.2.2.2 + a.2.2.2 * b.2.1,
    a.1 * b.2.2.2 + 2 * a.2.1 * b.2.2.1 + a.2.1 * b.2.2.2 - 2 * a.2.2.1 * b.2.1 - a.2.2.1 * b.2.2.2 +
      a.2.2.2 * b.1 - a.2.2.2 * b.2.1 + a.2.2.2 * b.2.2.1 + a.2.2.2 * b.2.2.2)

lemma crd_mul (x y : ℌ) : crd (x * y) = cm (crd x) (crd y) := by
  have h : x * y = ofC (cm (crd x) (crd y)).1 (cm (crd x) (crd y)).2.1 (cm (crd x) (crd y)).2.2.1
      (cm (crd x) (crd y)).2.2.2 := by
    apply Subtype.ext
    rw [Subring.coe_mul, crd_spec x, crd_spec y, hq_mul, ofC_val]
    rfl
  rw [h, crd_ofC]

lemma crd_add (x y : ℌ) : crd (x + y) =
    ((crd x).1 + (crd y).1, (crd x).2.1 + (crd y).2.1, (crd x).2.2.1 + (crd y).2.2.1,
      (crd x).2.2.2 + (crd y).2.2.2) := by
  have h : x + y = ofC ((crd x).1 + (crd y).1) ((crd x).2.1 + (crd y).2.1) ((crd x).2.2.1 + (crd y).2.2.1)
      ((crd x).2.2.2 + (crd y).2.2.2) := by
    apply Subtype.ext
    rw [Subring.coe_add, crd_spec x, crd_spec y, hq_add, ofC_val]
  rw [h, crd_ofC]

lemma one_eq_ofC : (1 : ℌ) = ofC 1 0 0 0 := by
  apply Subtype.ext
  rw [ofC_val]
  apply Quaternion.ext <;> simp

lemma zero_eq_ofC : (0 : ℌ) = ofC 0 0 0 0 := by
  apply Subtype.ext
  rw [ofC_val]
  apply Quaternion.ext <;> simp

variable {K : Type*} [Field K]

/-- `m + n i + r j + s ω` in `ℍ[K]` (needs `2` invertible to be a ring hom). -/
def hqK (m n r s : ℤ) : ℍ[K] := ⟨(m : K) + s / 2, (n : K) + s / 2, (r : K) + s / 2, (s : K) / 2⟩

@[simp] lemma hqK_re (m n r s : ℤ) : (hqK m n r s : ℍ[K]).re = (m : K) + s / 2 := rfl
@[simp] lemma hqK_imI (m n r s : ℤ) : (hqK m n r s : ℍ[K]).imI = (n : K) + s / 2 := rfl
@[simp] lemma hqK_imJ (m n r s : ℤ) : (hqK m n r s : ℍ[K]).imJ = (r : K) + s / 2 := rfl
@[simp] lemma hqK_imK (m n r s : ℤ) : (hqK m n r s : ℍ[K]).imK = (s : K) / 2 := rfl

lemma hqK_mul (h2 : (2 : K) ≠ 0) (m n r s m' n' r' s' : ℤ) :
    (hqK m n r s : ℍ[K]) * hqK m' n' r' s' =
      hqK (m * m' - n * n' - n * r' - n * s' + r * n' - r * r' - s * r' - s * s')
        (m * n' + n * m' - n * r' + r * n' + r * s' + s * n' - s * r')
        (m * r' - n * r' - n * s' + r * m' + r * n' + r * s' + s * n')
        (m * s' + 2 * n * r' + n * s' - 2 * r * n' - r * s' + s * m' - s * n' + s * r' + s * s') := by
  apply Quaternion.ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, hqK_re, hqK_imI,
      hqK_imJ, hqK_imK] <;> push_cast <;> field_simp <;> ring

lemma hqK_add (m n r s m' n' r' s' : ℤ) :
    (hqK m n r s : ℍ[K]) + hqK m' n' r' s' = hqK (m + m') (n + n') (r + r') (s + s') := by
  apply Quaternion.ext <;>
    simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, hqK_re, hqK_imI,
      hqK_imJ, hqK_imK] <;> push_cast <;> ring

lemma hqK_one : (hqK 1 0 0 0 : ℍ[K]) = 1 := by
  apply Quaternion.ext <;> simp

lemma hqK_zero : (hqK 0 0 0 0 : ℍ[K]) = 0 := by
  apply Quaternion.ext <;> simp

/-- Reduction of the Hurwitz order modulo a field in which `2` is invertible. -/
noncomputable def rho (h2 : (2 : K) ≠ 0) : ℌ →+* ℍ[K] where
  toFun x := hqK (crd x).1 (crd x).2.1 (crd x).2.2.1 (crd x).2.2.2
  map_one' := by rw [one_eq_ofC, crd_ofC]; exact hqK_one
  map_mul' x y := by
    show hqK (crd (x * y)).1 (crd (x * y)).2.1 (crd (x * y)).2.2.1 (crd (x * y)).2.2.2 = _
    rw [crd_mul]
    exact (hqK_mul h2 _ _ _ _ _ _ _ _).symm
  map_zero' := by rw [zero_eq_ofC, crd_ofC]; exact hqK_zero
  map_add' x y := by
    show hqK (crd (x + y)).1 (crd (x + y)).2.1 (crd (x + y)).2.2.1 (crd (x + y)).2.2.2 = _
    rw [crd_add]
    exact (hqK_add _ _ _ _ _ _ _ _).symm

lemma rho_apply (h2 : (2 : K) ≠ 0) (x : ℌ) :
    rho h2 x = hqK (crd x).1 (crd x).2.1 (crd x).2.2.1 (crd x).2.2.2 := rfl

lemma normSq_hqK (h2 : (2 : K) ≠ 0) (m n r s : ℤ) :
    Quaternion.normSq (hqK m n r s : ℍ[K]) = ((hnorm m n r s : ℤ) : K) := by
  rw [Quaternion.normSq_def']
  simp only [hqK_re, hqK_imI, hqK_imJ, hqK_imK, hnorm]
  push_cast
  field_simp
  ring

lemma normSq_rho (h2 : (2 : K) ≠ 0) (x : ℌ) : Quaternion.normSq (rho h2 x) = ((nrm x : ℕ) : K) := by
  rw [rho_apply, normSq_hqK h2]
  have := nrm_crd x
  rw [← Int.cast_natCast (R := K), this]

end Reduction

section Split

variable {K : Type*} [Field K]

/-- The matrix `i ↦ [[0,1],[-1,0]]`. -/
def Imat : Matrix (Fin 2) (Fin 2) K := !![0, 1; -1, 0]

/-- The matrix `j ↦ [[σ,τ],[τ,-σ]]`, `σ² + τ² = -1`. -/
def Jmat (σ τ : K) : Matrix (Fin 2) (Fin 2) K := !![σ, τ; τ, -σ]

noncomputable def basisM (σ τ : K) (hst : σ ^ 2 + τ ^ 2 = -1) :
    QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) K) (-1 : K) 0 (-1) where
  i := Imat
  j := Jmat σ τ
  k := Imat * Jmat σ τ
  i_mul_i := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Imat, Matrix.mul_apply, Fin.sum_univ_two]
  j_mul_j := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Jmat, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | (linear_combination hst) | ring1
  i_mul_j := rfl
  j_mul_i := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Imat, Jmat, Matrix.mul_apply, Fin.sum_univ_two]

/-- **`ℍ[K] → M₂(K)`** when `-1 = σ² + τ²`: the quaternion algebra splits. -/
noncomputable def phi0 (σ τ : K) (hst : σ ^ 2 + τ ^ 2 = -1) : ℍ[K] →+* Matrix (Fin 2) (Fin 2) K :=
  (QuaternionAlgebra.Basis.liftHom (basisM σ τ hst)).toRingHom

lemma phi0_apply (σ τ : K) (hst : σ ^ 2 + τ ^ 2 = -1) (q : ℍ[K]) :
    phi0 σ τ hst q = !![q.re + q.imJ * σ + q.imK * τ, q.imI + q.imJ * τ - q.imK * σ;
      -q.imI + q.imJ * τ - q.imK * σ, q.re - q.imJ * σ - q.imK * τ] := by
  have h : phi0 σ τ hst q = QuaternionAlgebra.Basis.lift (basisM σ τ hst) q := rfl
  rw [h]
  unfold QuaternionAlgebra.Basis.lift
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [basisM, Imat, Jmat, Algebra.algebraMap_eq_smul_one] <;> ring

lemma phi0_det (σ τ : K) (hst : σ ^ 2 + τ ^ 2 = -1) (q : ℍ[K]) :
    (phi0 σ τ hst q).det = Quaternion.normSq q := by
  rw [phi0_apply, Matrix.det_fin_two_of, Quaternion.normSq_def']
  linear_combination (-(q.imJ ^ 2 + q.imK ^ 2)) * hst

lemma phi0_eq_zero (h2 : (2 : K) ≠ 0) (σ τ : K) (hst : σ ^ 2 + τ ^ 2 = -1) (q : ℍ[K])
    (h : phi0 σ τ hst q = 0) : q = 0 := by
  rw [phi0_apply] at h
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp at h00 h01 h10 h11
  have ha : q.re = 0 := by
    apply (mul_left_inj' h2).mp; linear_combination h00 + h11
  have hb : q.imI = 0 := by
    apply (mul_left_inj' h2).mp; linear_combination h01 - h10
  have hu : q.imJ * σ + q.imK * τ = 0 := by
    apply (mul_left_inj' h2).mp; linear_combination h00 - h11
  have hw : q.imJ * τ - q.imK * σ = 0 := by
    apply (mul_left_inj' h2).mp; linear_combination h01 + h10
  have hc : q.imJ = 0 := by linear_combination q.imJ * hst - σ * hu - τ * hw
  have hd : q.imK = 0 := by linear_combination q.imK * hst - τ * hu + σ * hw
  apply Quaternion.ext <;> simp [ha, hb, hc, hd]

/-- A quaternion over `K` from its four coordinates. -/
def qk (a b c d : K) : ℍ[K] := ⟨a, b, c, d⟩
@[simp] lemma qk_re (a b c d : K) : (qk a b c d).re = a := rfl
@[simp] lemma qk_imI (a b c d : K) : (qk a b c d).imI = b := rfl
@[simp] lemma qk_imJ (a b c d : K) : (qk a b c d).imJ = c := rfl
@[simp] lemma qk_imK (a b c d : K) : (qk a b c d).imK = d := rfl

lemma phi0_surj (h2 : (2 : K) ≠ 0) (σ τ : K) (hst : σ ^ 2 + τ ^ 2 = -1) (M : Matrix (Fin 2) (Fin 2) K) :
    ∃ q : ℍ[K], phi0 σ τ hst q = M := by
  obtain ⟨u, hu⟩ : ∃ u : K, u = (M 0 0 - M 1 1) / 2 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : K, w = (M 0 1 + M 1 0) / 2 := ⟨_, rfl⟩
  have hcd1 : (-(σ * u + τ * w)) * σ + (σ * w - τ * u) * τ = u := by linear_combination (-u) * hst
  have hcd2 : (-(σ * u + τ * w)) * τ - (σ * w - τ * u) * σ = w := by linear_combination (-w) * hst
  have e1 : (M 0 0 + M 1 1) / 2 + u = M 0 0 := by rw [hu]; field_simp; ring
  have e2 : (M 0 0 + M 1 1) / 2 - u = M 1 1 := by rw [hu]; field_simp; ring
  have e3 : (M 0 1 - M 1 0) / 2 + w = M 0 1 := by rw [hw]; field_simp; ring
  have e4 : -((M 0 1 - M 1 0) / 2) + w = M 1 0 := by rw [hw]; field_simp; ring
  refine ⟨qk ((M 0 0 + M 1 1) / 2) ((M 0 1 - M 1 0) / 2) (-(σ * u + τ * w)) (σ * w - τ * u), ?_⟩
  rw [phi0_apply]
  ext a b
  fin_cases a <;> fin_cases b <;> simp
  · linear_combination hcd1 + e1
  · linear_combination hcd2 + e3
  · linear_combination hcd2 + e4
  · linear_combination -hcd1 + e2

end Split

section Count

open Matrix in
lemma card_ker_matrix {p : ℕ} [hpf : Fact p.Prime] (M : Matrix (Fin 2) (Fin 2) (ZMod p)) (hM : M ≠ 0)
    (hdet : M.det = 0) :
    (Finset.univ.filter (fun v : Fin 2 → ZMod p => M.mulVec v = 0)).card = p := by
  let Ker : AddSubgroup (Fin 2 → ZMod p) := (LinearMap.ker M.mulVecLin).toAddSubgroup
  have hmem : ∀ v, v ∈ Ker ↔ M.mulVec v = 0 := fun v => by
    simp [Ker, LinearMap.mem_ker]
  have hdvd : Nat.card Ker ∣ Nat.card (Fin 2 → ZMod p) := AddSubgroup.card_addSubgroup_dvd_card Ker
  have hcard : Nat.card (Fin 2 → ZMod p) = p ^ 2 := by
    simp [Nat.card_eq_fintype_card, ZMod.card]
  rw [hcard] at hdvd
  obtain ⟨i, hi, hKi⟩ := (Nat.dvd_prime_pow hpf.out).mp hdvd
  have hfin : (Finset.univ.filter (fun v : Fin 2 → ZMod p => M.mulVec v = 0)).card = Nat.card Ker := by
    have e : Ker ≃ {v : Fin 2 → ZMod p // M.mulVec v = 0} := Equiv.subtypeEquivRight hmem
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hfin]
  interval_cases i
  · exfalso
    have h1 : Nat.card Ker = 1 := by simpa using hKi
    rw [AddSubgroup.card_eq_one] at h1
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have : v ∈ Ker := (hmem v).mpr hv
    rw [h1] at this
    exact hv0 (by simpa using this)
  · simpa using hKi
  · exfalso
    have h1 : Ker = ⊤ := by
      apply AddSubgroup.eq_top_of_card_eq
      rw [hKi, hcard]
    apply hM
    ext a b
    have := (hmem (Pi.single b 1)).mp (by rw [h1]; trivial)
    have := congrFun this a
    simpa [Matrix.mulVec_single_one] using this

variable {p : ℕ} [hpf : Fact p.Prime]

lemma two_ne_zero_zmod (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hpf.out Nat.prime_two).mp h')

variable (h2 : (2 : ZMod p) ≠ 0) (σ τ : ZMod p) (hst : σ ^ 2 + τ ^ 2 = -1)

/-- **`ℌ → M₂(𝔽_p)`**: the Hurwitz order modulo an odd prime. -/
noncomputable def Phi : ℌ →+* Matrix (Fin 2) (Fin 2) (ZMod p) := (phi0 σ τ hst).comp (rho h2)

include h2 in
lemma Phi_det (x : ℌ) : (Phi h2 σ τ hst x).det = ((nrm x : ℕ) : ZMod p) := by
  simp only [Phi, RingHom.comp_apply]
  rw [phi0_det, normSq_rho]

include h2 hst in
lemma Phi_ne_zero {g : ℌ} (hg : nrm g = p) : Phi h2 σ τ hst g ≠ 0 := by
  intro h
  have h0 : rho h2 g = 0 := phi0_eq_zero h2 σ τ hst _ h
  rw [rho_apply] at h0
  have hn := nrm_crd g
  rw [hg] at hn
  generalize crd g = c at h0 hn
  obtain ⟨m, n, r, s⟩ := c
  have c0 := congrArg (fun q : ℍ[ZMod p] => q.re) h0
  have c1 := congrArg (fun q : ℍ[ZMod p] => q.imI) h0
  have c2 := congrArg (fun q : ℍ[ZMod p] => q.imJ) h0
  have c3 := congrArg (fun q : ℍ[ZMod p] => q.imK) h0
  simp only [hqK_re, hqK_imI, hqK_imJ, hqK_imK, Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero,
    Quaternion.imK_zero] at c0 c1 c2 c3
  have hs : (s : ZMod p) = 0 := by
    rcases div_eq_zero_iff.mp c3 with h | h
    · exact h
    · exact absurd h h2
  have hm : (m : ZMod p) = 0 := by rw [hs] at c0; simpa using c0
  have hn' : (n : ZMod p) = 0 := by rw [hs] at c1; simpa using c1
  have hr : (r : ZMod p) = 0 := by rw [hs] at c2; simpa using c2
  obtain ⟨m', hm'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp hm
  obtain ⟨n', hn''⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp hn'
  obtain ⟨r', hr'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd r p).mp hr
  obtain ⟨s', hs'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd s p).mp hs
  unfold hnorm at hn
  simp only [] at hn
  rw [hm', hn'', hr', hs'] at hn
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hpf.out.ne_zero
  have hQ : (p : ℤ) * (m' ^ 2 + n' ^ 2 + r' ^ 2 + s' ^ 2 + m' * s' + n' * s' + r' * s') = 1 := by
    apply mul_left_cancel₀ hp0
    linear_combination -hn
  have := Int.eq_one_of_mul_eq_one_right (by positivity) hQ
  have h1 : p = 1 := by exact_mod_cast this
  exact hpf.out.one_lt.ne' h1

include h2 hst in
lemma exists_elem_Phi (M : Matrix (Fin 2) (Fin 2) (ZMod p)) : ∃ x : ℌ, Phi h2 σ τ hst x = M := by
  obtain ⟨q, hq⟩ := phi0_surj h2 σ τ hst M
  refine ⟨lip ((q.re.val : ℕ) : ℤ) ((q.imI.val : ℕ) : ℤ) ((q.imJ.val : ℕ) : ℤ) ((q.imK.val : ℕ) : ℤ), ?_⟩
  have : rho h2 (lip ((q.re.val : ℕ) : ℤ) ((q.imI.val : ℕ) : ℤ) ((q.imJ.val : ℕ) : ℤ) ((q.imK.val : ℕ) : ℤ)) = q := by
    rw [rho_apply]
    unfold lip
    rw [crd_ofC]
    apply Quaternion.ext <;> simp <;> field_simp <;> ring
  simp only [Phi, RingHom.comp_apply, this, hq]

include h2 hst in
/-- The kernel of `Φ(g)` for `N g = p` has exactly `p` elements. -/
lemma card_ker_Phi {g : ℌ} (hg : nrm g = p) :
    (Finset.univ.filter (fun v : Fin 2 → ZMod p => (Phi h2 σ τ hst g).mulVec v = 0)).card = p := by
  apply card_ker_matrix _ (Phi_ne_zero h2 σ τ hst hg)
  rw [Phi_det h2 σ τ hst, hg]
  simp

include h2 hst in
/-- For `v ≠ 0`, the elements of norm `p` killing `v` are exactly one unit orbit: there are `24`. -/
lemma card_A (v : Fin 2 → ZMod p) (hv : v ≠ 0) :
    ((S p).filter (fun g : ℌ => (Phi h2 σ τ hst g).mulVec v = 0)).card = 24 := by
  classical
  -- existence
  have hex : ∃ g₀ ∈ S p, (Phi h2 σ τ hst g₀).mulVec v = 0 := by
    obtain ⟨x, hx⟩ := exists_elem_Phi h2 σ τ hst !![v 1, -v 0; 0, 0]
    have hdetx : ((nrm x : ℕ) : ZMod p) = 0 := by
      rw [← Phi_det h2 σ τ hst, hx]; simp [Matrix.det_fin_two_of]
    obtain ⟨y, g, hg, hxy⟩ := cover hpf.out ((ZMod.natCast_eq_zero_iff _ _).mp hdetx)
    refine ⟨g, mem_S.mpr hg, ?_⟩
    have hNne : (!![v 1, -v 0; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod p)) ≠ 0 := by
      intro h
      apply hv
      have h00 := congrFun (congrFun h 0) 0
      have h01 := congrFun (congrFun h 0) 1
      simp at h00 h01
      ext i; fin_cases i <;> simp [h00, h01]
    have hNdet : (!![v 1, -v 0; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 0 := by
      simp [Matrix.det_fin_two_of]
    have hKx := card_ker_matrix _ hNne hNdet
    have hKg := card_ker_Phi h2 σ τ hst hg
    have hsub : Finset.univ.filter (fun w : Fin 2 → ZMod p => (Phi h2 σ τ hst g).mulVec w = 0) ⊆
        Finset.univ.filter (fun w : Fin 2 → ZMod p => (!![v 1, -v 0; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec w = 0) := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [← hx, hxy, map_mul, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hKx, hKg])
    have hvmem : v ∈ Finset.univ.filter (fun w : Fin 2 → ZMod p => (!![v 1, -v 0; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec w = 0) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    rw [← heq] at hvmem
    simpa using hvmem
  obtain ⟨g₀, hg₀, hv₀⟩ := hex
  have hg₀n := mem_S.mp hg₀
  have hg0 : g₀ ≠ 0 := fun h => by
    rw [h, nrm_eq_zero.mpr rfl] at hg₀n; exact hpf.out.ne_zero hg₀n.symm
  have e : (S p).filter (fun g : ℌ => (Phi h2 σ τ hst g).mulVec v = 0) = (S 1).image (fun c => c * g₀) := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hg, hgv⟩
      rcases assoc_or_coprime hpf.out hg₀n (mem_S.mp hg) with ⟨c, hc, hgc⟩ | ⟨a, b, h1⟩
      · exact ⟨c, mem_S.mpr hc, hgc.symm⟩
      · exfalso
        apply hv
        have := congrArg (fun z : ℌ => (Phi h2 σ τ hst z).mulVec v) h1
        simp only [map_one, Matrix.one_mulVec, map_add, map_mul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
          hv₀, hgv, Matrix.mulVec_zero, add_zero] at this
        exact this
    · rintro ⟨c, hc, rfl⟩
      refine ⟨mem_S.mpr (by rw [nrm_mul, mem_S.mp hc, hg₀n]; ring), ?_⟩
      rw [map_mul, ← Matrix.mulVec_mulVec, hv₀, Matrix.mulVec_zero]
  rw [e, Finset.card_image_of_injective, card_S_one]
  intro c c' h
  exact mul_right_cancel₀ hg0 h

include h2 hst in
/-- **`#S(p) = 24 (p + 1)` for an odd prime `p`**: the `p + 1` points of `ℙ¹(𝔽_p)` index the `p + 1` left
ideals of norm `p`, each with `24` generators. -/
theorem card_S_prime : (S p).card = 24 * (p + 1) := by
  classical
  let Vnz : Finset (Fin 2 → ZMod p) := Finset.univ.filter (fun v => v ≠ 0)
  have hVnz : Vnz.card = p ^ 2 - 1 := by
    have h1 : (Finset.univ : Finset (Fin 2 → ZMod p)).card = p ^ 2 := by simp [ZMod.card]
    have h2' : Vnz = (Finset.univ : Finset (Fin 2 → ZMod p)).erase 0 := by
      ext v; simp [Vnz]
    rw [h2', Finset.card_erase_of_mem (Finset.mem_univ _), h1]
  have key := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := S p) (t := Vnz) (fun (g : ℌ) (v : Fin 2 → ZMod p) => (Phi h2 σ τ hst g).mulVec v = 0)
  have hL : ∀ g ∈ S p, (Finset.bipartiteAbove (fun (g : ℌ) (v : Fin 2 → ZMod p) =>
      (Phi h2 σ τ hst g).mulVec v = 0) Vnz g).card = p - 1 := by
    intro g hg
    have hK := card_ker_Phi h2 σ τ hst (mem_S.mp hg)
    have e : Finset.bipartiteAbove (fun (g : ℌ) (v : Fin 2 → ZMod p) => (Phi h2 σ τ hst g).mulVec v = 0) Vnz g =
        (Finset.univ.filter (fun v : Fin 2 → ZMod p => (Phi h2 σ τ hst g).mulVec v = 0)).erase 0 := by
      ext v; simp [Finset.bipartiteAbove, Vnz, and_comm]
    rw [e, Finset.card_erase_of_mem (by simp), hK]
  have hR : ∀ v ∈ Vnz, (Finset.bipartiteBelow (fun (g : ℌ) (v : Fin 2 → ZMod p) =>
      (Phi h2 σ τ hst g).mulVec v = 0) (S p) v).card = 24 := by
    intro v hv
    have hv0 : v ≠ 0 := by simpa [Vnz] using hv
    exact card_A h2 σ τ hst v hv0
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_const, Finset.sum_const, smul_eq_mul,
    smul_eq_mul, hVnz] at key
  have hp1 : 1 ≤ p := hpf.out.one_lt.le
  have hle : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hpf.out.pos
  have hne : ((p : ℤ) - 1) ≠ 0 := by
    have := hpf.out.two_le
    omega
  have key' : ((S p).card : ℤ) * ((p : ℤ) - 1) = 24 * ((p : ℤ) ^ 2 - 1) := by
    have := congrArg (Nat.cast : ℕ → ℤ) key
    push_cast [Nat.cast_sub hp1, Nat.cast_sub hle] at this
    linarith
  have : ((S p).card : ℤ) = 24 * ((p : ℤ) + 1) := by
    apply mul_right_cancel₀ hne
    linear_combination key'
  exact_mod_cast this

end Count

section Vectors

lemma sq_mod2 (a : ℤ) : a ^ 2 % 2 = a % 2 := by
  rcases sq_mod4 a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- `r₄(2n) = r₄(4n)`: the map `(a,b,c,d) ↦ (a+b, a-b, c+d, c-d)` is a bijection of the norm-`2n` points onto the
norm-`4n` points of `ℤ⁴` (all of which have coordinates of one parity). -/
theorem r4_two_mul_eq (n : ℕ) : r4 (2 * n) = r4 (4 * n) := by
  unfold r4
  refine Nat.card_congr (Equiv.ofBijective
    (fun v : {v : V4 // sq4 v = ((2 * n : ℕ) : ℤ)} =>
      (⟨(v.1.1 + v.1.2.1, v.1.1 - v.1.2.1, v.1.2.2.1 + v.1.2.2.2, v.1.2.2.1 - v.1.2.2.2), ?_⟩ :
        {v : V4 // sq4 v = ((4 * n : ℕ) : ℤ)})) ⟨?_, ?_⟩)
  · have := v.2
    unfold sq4 at this ⊢
    push_cast at this ⊢
    nlinarith
  · rintro ⟨⟨a, b, c, d⟩, hv⟩ ⟨⟨a', b', c', d'⟩, hw⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h ⊢
    omega
  · rintro ⟨⟨w0, w1, w2, w3⟩, hw⟩
    have hmod : (w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w3 ^ 2) % 4 = 0 := by
      unfold sq4 at hw; simp only [] at hw; push_cast at hw; omega
    have hpar := sq_mod4 w0
    obtain ⟨p0, p1, p2⟩ : w0 % 2 = w3 % 2 ∧ w1 % 2 = w3 % 2 ∧ w2 % 2 = w3 % 2 := by
      have := parity_of_sq4 (a := w0) (b := w1) (c := w2) (d := w3) hmod
      exact this
    obtain ⟨a, b, ha, hb⟩ : ∃ a b : ℤ, w0 = a + b ∧ w1 = a - b := ⟨(w0 + w1) / 2, (w0 - w1) / 2, by omega, by omega⟩
    obtain ⟨c, d, hc, hd⟩ : ∃ c d : ℤ, w2 = c + d ∧ w3 = c - d := ⟨(w2 + w3) / 2, (w2 - w3) / 2, by omega, by omega⟩
    refine ⟨⟨(a, b, c, d), ?_⟩, ?_⟩
    · unfold sq4 at hw ⊢
      simp only [] at hw ⊢
      rw [ha, hb, hc, hd] at hw
      push_cast at hw ⊢
      nlinarith
    · apply Subtype.ext
      simp only [Prod.mk.injEq]
      refine ⟨by omega, by omega, by omega, by omega⟩

/-- The three norm-doubling maps `y ↦ (1+i)y, (1+j)y, (1+k)y` (up to a sign convention) on `ℤ⁴`. -/
def Tn (i : Fin 3) (y : V4) : V4 :=
  match i with
  | 0 => (y.1 - y.2.1, y.1 + y.2.1, y.2.2.1 - y.2.2.2, y.2.2.1 + y.2.2.2)
  | 1 => (y.1 - y.2.2.1, y.2.1 - y.2.2.2, y.1 + y.2.2.1, y.2.1 + y.2.2.2)
  | 2 => (y.1 - y.2.2.2, y.2.1 + y.2.2.1, y.2.1 - y.2.2.1, y.1 + y.2.2.2)

lemma sq4_Tn (i : Fin 3) (y : V4) : sq4 (Tn i y) = 2 * sq4 y := by
  fin_cases i <;> simp only [Tn, sq4] <;> ring

lemma sq4_parity (v : V4) : sq4 v % 2 = (v.1 + v.2.1 + v.2.2.1 + v.2.2.2) % 2 := by
  unfold sq4
  have := sq_mod2 v.1; have := sq_mod2 v.2.1; have := sq_mod2 v.2.2.1; have := sq_mod2 v.2.2.2
  generalize v.1 ^ 2 = A at *
  generalize v.2.1 ^ 2 = B at *
  generalize v.2.2.1 ^ 2 = C at *
  generalize v.2.2.2 ^ 2 = D at *
  omega

lemma sq4_mod4 (v : V4) : sq4 v % 4 = 2 →
    (v.1 % 2 = v.2.1 % 2 ∧ v.2.2.1 % 2 = v.2.2.2 % 2) ∨ (v.1 % 2 = v.2.2.1 % 2 ∧ v.2.1 % 2 = v.2.2.2 % 2) ∨
      (v.1 % 2 = v.2.2.2 % 2 ∧ v.2.1 % 2 = v.2.2.1 % 2) := by
  intro h
  unfold sq4 at h
  have := sq_mod4 v.1; have := sq_mod4 v.2.1; have := sq_mod4 v.2.2.1; have := sq_mod4 v.2.2.2
  generalize v.1 ^ 2 = A at *
  generalize v.2.1 ^ 2 = B at *
  generalize v.2.2.1 ^ 2 = C at *
  generalize v.2.2.2 ^ 2 = D at *
  omega

lemma surj_aux (z : V4) (n : ℕ) (hz : sq4 z = ((2 * n : ℕ) : ℤ)) (hn : n % 2 = 1) :
    ∃ (y : V4) (i : Fin 3), sq4 y = n ∧ Tn i y = z := by
  obtain ⟨z0, z1, z2, z3⟩ := z
  have hz4 : sq4 (z0, z1, z2, z3) % 4 = 2 := by rw [hz]; push_cast; omega
  have key : ∀ (y : V4) (i : Fin 3), Tn i y = (z0, z1, z2, z3) → sq4 y = n := by
    intro y i hT
    have := sq4_Tn i y
    rw [hT, hz] at this
    push_cast at this
    linarith
  rcases sq4_mod4 _ hz4 with ⟨p1, p2⟩ | ⟨p1, p2⟩ | ⟨p1, p2⟩
  · have hT : Tn 0 (((z0 + z1) / 2, (z1 - z0) / 2, (z2 + z3) / 2, (z3 - z2) / 2) : V4) = (z0, z1, z2, z3) := by
      simp only [Tn, Prod.mk.injEq]; simp only [] at p1 p2; omega
    exact ⟨_, 0, key _ _ hT, hT⟩
  · have hT : Tn 1 (((z0 + z2) / 2, (z1 + z3) / 2, (z2 - z0) / 2, (z3 - z1) / 2) : V4) = (z0, z1, z2, z3) := by
      simp only [Tn, Prod.mk.injEq]; simp only [] at p1 p2; omega
    exact ⟨_, 1, key _ _ hT, hT⟩
  · have hT : Tn 2 (((z0 + z3) / 2, (z1 + z2) / 2, (z1 - z2) / 2, (z3 - z0) / 2) : V4) = (z0, z1, z2, z3) := by
      simp only [Tn, Prod.mk.injEq]; simp only [] at p1 p2; omega
    exact ⟨_, 2, key _ _ hT, hT⟩

/-- **`r₄(2n) = 3 r₄(n)` for odd `n`**: the three maps `Tn` have disjoint images that cover the norm-`2n` points. -/
theorem r4_two_mul_odd (n : ℕ) (hn : n % 2 = 1) : r4 (2 * n) = 3 * r4 n := by
  unfold r4
  have hsq : ∀ v : V4, sq4 v = (n : ℤ) → (v.1 + v.2.1 + v.2.2.1 + v.2.2.2) % 2 = 1 := by
    intro v hv
    have := sq4_parity v
    rw [hv] at this
    omega
  have e : {v : V4 // sq4 v = (n : ℤ)} × Fin 3 ≃ {v : V4 // sq4 v = ((2 * n : ℕ) : ℤ)} :=
    Equiv.ofBijective (fun q => ⟨Tn q.2 q.1.1, by rw [sq4_Tn, q.1.2]; push_cast; ring⟩) ⟨?_, ?_⟩
  · rw [← Nat.card_congr e, Nat.card_prod]
    simp
    ring
  · rintro ⟨⟨⟨a, b, c, d⟩, hv⟩, i⟩ ⟨⟨⟨a', b', c', d'⟩, hw⟩, j⟩ h
    have h1 := hsq _ hv
    have h2 := hsq _ hw
    have h' : Tn i (a, b, c, d) = Tn j (a', b', c', d') := congrArg (fun z => z.1) h
    dsimp only at h1 h2
    have hinj : ∀ i : Fin 3, Tn i (a, b, c, d) = Tn i (a', b', c', d') → (a, b, c, d) = (a', b', c', d') := by
      intro i hi; fin_cases i <;> simp only [Tn, Prod.mk.injEq] at hi ⊢ <;> omega
    by_cases hij : i = j
    · subst hij; exact Prod.ext (Subtype.ext (hinj i h')) rfl
    · exfalso
      fin_cases i <;> fin_cases j <;> simp only [Tn, Prod.mk.injEq] at h' <;> first | exact hij rfl | omega
  · rintro ⟨z, hz⟩
    obtain ⟨y, i, hy, hT⟩ := surj_aux z n hz hn
    exact ⟨(⟨y, hy⟩, i), Subtype.ext hT⟩

end Vectors

section Assemble

open ArithmeticFunction

lemma card_S_two_mul (m : ℕ) : (S (2 * m)).card = (S m).card := by
  have h := r4_two_mul_eq (2 * m)
  rw [show 2 * (2 * m) = 4 * m by ring] at h
  rw [card_S, card_S]
  exact h.symm

lemma card_S_two_pow (k : ℕ) : (S (2 ^ k)).card = 24 := by
  induction k with
  | zero => simpa using card_S_one
  | succ k ih => rw [pow_succ, mul_comm, card_S_two_mul, ih]

lemma card_S_prime' {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (S p).card = 24 * (p + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨σ, τ, hst⟩ := ZMod.sq_add_sq p (-1)
  exact card_S_prime (two_ne_zero_zmod hp2) σ τ hst

/-- **`#S(p^k) = 24 (1 + p + ⋯ + p^k)`** for an odd prime `p`. -/
lemma card_S_pow_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    (S (p ^ k)).card = 24 * ∑ i ∈ Finset.range (k + 1), p ^ i := by
  have hP := card_S_prime' hp hp2
  have claim : ∀ k : ℕ, (S (p ^ k)).card = 24 * ∑ i ∈ Finset.range (k + 1), p ^ i ∧
      (S (p ^ (k + 1))).card = 24 * ∑ i ∈ Finset.range (k + 2), p ^ i := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simpa using card_S_one, ?_⟩
      simp [hP, Finset.sum_range_succ]; ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hm : 0 < p ^ (k + 1) := pow_pos hp.pos _
      have h := count_rec hp hm hP
      have e1 : p * p ^ (k + 1) = p ^ (k + 1 + 1) := by ring
      have e3 : p * (p * p ^ k) = p * p ^ (k + 1) := by ring
      have hE := E_card_succ hp (m' := p ^ k)
      rw [e3] at hE
      rw [hE, e1, ih.1, ih.2] at h
      have hσ : ∑ i ∈ Finset.range (k + 1 + 2), p ^ i + p * ∑ i ∈ Finset.range (k + 1), p ^ i =
          (p + 1) * ∑ i ∈ Finset.range (k + 2), p ^ i := by
        simp only [Finset.sum_range_succ _ (k + 2), Finset.sum_range_succ _ (k + 1)]
        ring
      nlinarith [hσ]
  exact (claim k).1

noncomputable def hS : ArithmeticFunction ℚ :=
  ⟨fun n => if n = 0 then 0 else ((S n).card : ℚ) / 24, by simp⟩

lemma hS_apply {n : ℕ} (hn : n ≠ 0) : hS n = ((S n).card : ℚ) / 24 := by simp [hS, hn]

lemma hS_mult : hS.IsMultiplicative := by
  refine ⟨by simp [hS_apply, card_S_one], fun {m n} hmn => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [hS]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hS]
  rw [hS_apply (by positivity), hS_apply hm.ne', hS_apply hn.ne']
  have := card_mul hm hmn
  have h : ((S n).card : ℚ) * (S m).card = 24 * (S (m * n)).card := by exact_mod_cast this
  field_simp
  linarith

/-- `d ↦ d` on odd `d`, `0` on even `d`. -/
noncomputable def fOdd : ArithmeticFunction ℚ :=
  ⟨fun d => if Odd d then (d : ℚ) else 0, by simp⟩

lemma fOdd_apply (d : ℕ) : fOdd d = if Odd d then (d : ℚ) else 0 := rfl

lemma fOdd_mult : fOdd.IsMultiplicative := by
  refine ⟨by simp [fOdd_apply], fun {m n} _ => ?_⟩
  simp only [fOdd_apply, Nat.odd_mul]
  by_cases hm : Odd m <;> by_cases hn : Odd n <;> simp [hm, hn]

lemma sum_fOdd_prime_pow_odd {p : ℕ} (hp2 : p ≠ 2) (hp : p.Prime) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), fOdd (p ^ i) = ((∑ i ∈ Finset.range (k + 1), p ^ i : ℕ) : ℚ) := by
  have hodd : Odd p := hp.eq_two_or_odd'.resolve_left hp2
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fOdd_apply, if_pos (hodd.pow)]
  push_cast; rfl

lemma sum_fOdd_two_pow (k : ℕ) : ∑ i ∈ Finset.range (k + 1), fOdd (2 ^ i) = 1 := by
  induction k with
  | zero => simp [fOdd_apply]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, fOdd_apply, if_neg]
    · simp
    · rw [Nat.not_odd_iff_even]; exact (Nat.even_pow.mpr ⟨even_two, by omega⟩)

lemma hS_eq : hS = fOdd * (↑(ArithmeticFunction.zeta) : ArithmeticFunction ℚ) := by
  rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hS_mult _
    (fOdd_mult.mul isMultiplicative_zeta.natCast)]
  intro p i hp
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, hS_apply (pow_ne_zero _ hp.ne_zero)]
  rcases hp.eq_two_or_odd' with rfl | hodd
  · rw [sum_fOdd_two_pow, card_S_two_pow]; norm_num
  · have hp2 : p ≠ 2 := by rintro rfl; exact absurd hodd (by decide)
    rw [sum_fOdd_prime_pow_odd hp2 hp, card_S_pow_odd hp hp2]
    push_cast; ring

/-- The sum of the odd divisors. -/
def Fo (n : ℕ) : ℕ := ∑ d ∈ n.divisors.filter Odd, d

/-- **`#S(n) = 24 · σ(odd part of n)`**: `#{Hurwitz quaternions of norm n} = 24 ∑_{d | n, d odd} d`. -/
theorem card_S_eq (n : ℕ) (hn : 0 < n) : (S n).card = 24 * Fo n := by
  have h := DFunLike.congr_fun hS_eq n
  rw [hS_apply hn.ne', coe_mul_zeta_apply] at h
  have h2 : ∑ d ∈ n.divisors, fOdd d = ((Fo n : ℕ) : ℚ) := by
    unfold Fo
    rw [Finset.sum_filter]
    push_cast
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [fOdd_apply]
  rw [h2] at h
  have : ((S n).card : ℚ) = 24 * (Fo n : ℚ) := by linarith
  exact_mod_cast this

end Assemble

section Jacobi

/-- The sum of the divisors of `n` not divisible by `4`. -/
def Gs (n : ℕ) : ℕ := ∑ d ∈ n.divisors.filter (fun d => ¬ 4 ∣ d), d

lemma Fo_two_mul (m : ℕ) : Fo (2 * m) = Fo m := by
  unfold Fo
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have : (2 * m).divisors.filter Odd = m.divisors.filter Odd := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, _⟩, ho⟩
      exact ⟨⟨Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_two_right.mpr ho) hd, hm.ne'⟩, ho⟩
    · rintro ⟨⟨hd, _⟩, ho⟩
      exact ⟨⟨hd.mul_left 2, by positivity⟩, ho⟩
  rw [this]

lemma Gs_odd {n : ℕ} (hn : n % 2 = 1) : Gs n = Fo n := by
  unfold Gs Fo
  have : n.divisors.filter (fun d => ¬ 4 ∣ d) = n.divisors.filter Odd := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨hd, h4⟩
      exact ⟨hd, Odd.of_dvd_nat (Nat.odd_iff.mpr hn) hd.1⟩
    · rintro ⟨hd, ho⟩
      refine ⟨hd, ?_⟩
      have := Nat.odd_iff.mp ho
      omega
  rw [this]

lemma Gs_two_mul {m : ℕ} (hm : 0 < m) : Gs (2 * m) = 3 * Fo m := by
  unfold Gs
  rw [← Finset.sum_filter_add_sum_filter_not ((2 * m).divisors.filter (fun d => ¬ 4 ∣ d)) Odd]
  have h1 : ((2 * m).divisors.filter (fun d => ¬ 4 ∣ d)).filter Odd = (2 * m).divisors.filter Odd := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, _⟩, ho⟩; exact ⟨hd, ho⟩
    · rintro ⟨hd, ho⟩
      refine ⟨⟨hd, ?_⟩, ho⟩
      have := Nat.odd_iff.mp ho
      omega
  have h2 : ((2 * m).divisors.filter (fun d => ¬ 4 ∣ d)).filter (fun d => ¬ Odd d) =
      (m.divisors.filter Odd).image (fun e => 2 * e) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨hd, _⟩, h4⟩, ho⟩
      have heven : Even d := Nat.not_odd_iff_even.mp ho
      obtain ⟨e, he⟩ := heven
      have he2 : d = 2 * e := by omega
      subst he2
      refine ⟨e, ⟨⟨(Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp hd, hm.ne'⟩, ?_⟩, rfl⟩
      rw [Nat.odd_iff]; omega
    · rintro ⟨e, ⟨⟨hd, _⟩, ho⟩, rfl⟩
      have := Nat.odd_iff.mp ho
      refine ⟨⟨⟨Nat.mul_dvd_mul_left 2 hd, by positivity⟩, by omega⟩, ?_⟩
      rw [Nat.not_odd_iff_even]; exact even_two_mul e
  rw [h1, h2, Finset.sum_image (fun a _ b _ h => by simpa using h), ← Finset.mul_sum]
  have := Fo_two_mul m
  unfold Fo at this ⊢
  rw [this]; ring

/-- **Jacobi's four-square theorem.** For `n ≥ 1`,
`#{(a,b,c,d) ∈ ℤ⁴ : a² + b² + c² + d² = n} = 8 ∑_{d | n, 4 ∤ d} d`. -/
theorem jacobi_four_squares (n : ℕ) (hn : 0 < n) :
    Nat.card {v : ℤ × ℤ × ℤ × ℤ // v.1 ^ 2 + v.2.1 ^ 2 + v.2.2.1 ^ 2 + v.2.2.2 ^ 2 = (n : ℤ)} =
      8 * ∑ d ∈ n.divisors.filter (fun d => ¬ 4 ∣ d), d := by
  show r4 n = 8 * Gs n
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | hodd
  · have hm2 : n = 2 * m := by omega
    subst hm2
    have hmpos : 0 < m := by omega
    rw [r4_two_mul_eq, ← card_S, card_S_eq m hmpos, Gs_two_mul hmpos]; ring
  · have hn1 : n % 2 = 1 := Nat.odd_iff.mp hodd
    have h1 := r4_two_mul_odd n hn1
    have h2 := r4_two_mul_eq n
    rw [← card_S, card_S_eq n hn] at h2
    rw [Gs_odd hn1]
    omega

end Jacobi

end Part1

section Part2

open Real MeasureTheory Filter Topology Asymptotics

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
converges for every `t > 0`, and `Θ(1/t) = t^2 Θ(t)` where `Θ = 1 + thetaP`. -/
structure ThetaData (q : ι → ℝ) : Prop where
  one_le : ∀ x, 1 ≤ q x
  summable : ∀ t : ℝ, 0 < t → Summable fun x => rexp (-π * q x * t)
  feq : ∀ t : ℝ, 0 < t →
    1 + ∑' x, rexp (-π * q x * (1 / t)) = t ^ 2 * (1 + ∑' x, rexp (-π * q x * t))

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

/-- **The weak FE-pair of a lattice theta series**: `f = g = Θ = 1 + thetaP`, weight `k = 2`, root number `ε = 1`,
constant terms `f₀ = g₀ = 1`. -/
noncomputable def thetaFE (hd : ThetaData q) : WeakFEPair ℂ where
  f := fun t => ((1 + thetaP q t : ℝ) : ℂ)
  g := fun t => ((1 + thetaP q t : ℝ) : ℂ)
  k := 2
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
    have : (1 + thetaP q (1 / x) : ℝ) = x ^ (2 : ℝ) * (1 + thetaP q x) := by
      simpa [thetaP, Real.rpow_natCast] using h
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

/-- The Mellin integrand of the nonzero theta series is integrable for real `σ > 2` (from the weak FE-pair). -/
lemma integrableOn_G (hd : ThetaData q) {σ : ℝ} (hσ : 2 < σ) :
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

/-- **Summability of the Epstein series**, for real `σ > 2`: `∑ₓ q(x)^{-σ} < ∞`. No lattice-point counting: it
follows from the Mellin convergence given by the functional equation. -/
lemma summable_rpow (hd : ThetaData q) {σ : ℝ} (hσ : 2 < σ) : Summable fun x => 1 / q x ^ σ := by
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

/-- The Epstein zeta function of the family `q`: `Z(w) = ∑ₓ q(x)^{-w}` (absolutely convergent for `Re w > 2`
under `ThetaData`, `summable_rpow`). -/
noncomputable def epstein (q : ι → ℝ) (w : ℂ) : ℂ := ∑' x, ((q x : ℝ) : ℂ) ^ (-w)

/-- **Step 1, termwise Mellin identity.** For `Re s > 2`, the Mellin transform of the nonzero theta series, which is
`Λ(s)` of the weak FE-pair, is the termwise sum `∑ₓ π^{-s} Γ(s) q(x)^{-s}`. -/
theorem hasSum_mellin_thetaFE (hd : ThetaData q) {s : ℂ} (hs : 2 < s.re) :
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

/-- **Step 1.** For `Re s > 2`: `Λ(s) = π^{-s} Γ(s) Z(s)`, with `Z` the Epstein zeta function. -/
theorem Λ_eq_epstein (hd : ThetaData q) {s : ℂ} (hs : 2 < s.re) :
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

/-- The regularised periodized ground state: subtract the pole `u^{-4}` at `0`. -/
noncomputable def periodizedReg (q : ι → ℝ) (u : ℝ) : ℝ := periodized q u - (u ^ 4)⁻¹

/-- **Mellin transform of `P`, region of convergence.** For `Re s > 4`, `𝓜P(s) = ½ Λ(s/2)`. -/
theorem hasMellin_periodized (hd : ThetaData q) {s : ℂ} (hs : 4 < s.re) :
    HasMellin (fun u => ((periodized q u : ℝ) : ℂ)) s ((1 / 2 : ℂ) * (thetaFE hd).Λ (s / 2)) := by
  have hk : (thetaFE hd).k < (s / 2).re := by simp [thetaFE]; linarith
  have hM := (thetaFE hd).hasMellin hk
  refine hasMellin_comp_sq hM (fun u hu => ?_)
  simp [thetaFE, periodized]

/-- **Step 1 in the `u`-variable.** For `Re s > 4`: `𝓜P(s) = ½ π^{-s/2} Γ(s/2) Z(s/2)`, `Z` the Epstein zeta. -/
theorem mellin_periodized_eq_epstein (hd : ThetaData q) {s : ℂ} (hs : 4 < s.re) :
    mellin (fun u => ((periodized q u : ℝ) : ℂ)) s =
      (1 / 2 : ℂ) * ((π : ℂ) ^ (-(s / 2)) * Complex.Gamma (s / 2) * epstein q (s / 2)) := by
  rw [(hasMellin_periodized hd hs).2, Λ_eq_epstein hd (by simp; linarith)]

/-- **Strip form.** For `0 < Re s < 4`, the regularised ground state `P(u) − u^{-4}` has a convergent Mellin
transform, equal to `½ Λ(s/2)`, the analytic continuation of the Epstein–Mellin expression. -/
theorem hasMellin_periodizedReg (hd : ThetaData q) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 4) :
    HasMellin (fun u => ((periodizedReg q u : ℝ) : ℂ)) s ((1 / 2 : ℂ) * (thetaFE hd).Λ (s / 2)) := by
  have hs0 : 0 < (s / 2).re := by simpa using h0
  have hs1 : (s / 2).re < (thetaFE hd).k := by simp [thetaFE]; linarith
  have hM := hasMellin_strip (thetaFE hd) hs0 hs1
  refine hasMellin_comp_sq hM (fun u hu => ?_)
  have h4 : (u ^ (2 : ℝ)) ^ (-(2 : ℝ)) = (u ^ 4)⁻¹ := by
    rw [← Real.rpow_mul hu.le, show (2 : ℝ) * -2 = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu.le,
      Real.rpow_natCast]
  simp [thetaFE, periodizedReg, periodized]
  norm_cast; ring

/-- **Functional equation of the weak FE-pair**: `Λ(2 − w) = Λ(w)`. -/
theorem Λ_functional (hd : ThetaData q) (w : ℂ) : (thetaFE hd).Λ (2 - w) = (thetaFE hd).Λ w := by
  have h := (thetaFE hd).functional_equation w
  have hs : (thetaFE hd).symm.Λ w = (thetaFE hd).Λ w := by
    simp [WeakFEPair.Λ, WeakFEPair.Λ₀, WeakFEPair.f_modif, thetaFE]
  rw [hs] at h
  have hk : ((thetaFE hd).k : ℂ) = 2 := by simp [thetaFE]
  have he : (thetaFE hd).ε = 1 := rfl
  rw [hk, he, one_smul] at h
  exact h

/-- `Λ` is holomorphic away from its two simple poles `w = 0` and `w = 2`. -/
theorem Λ_differentiableAt (hd : ThetaData q) {w : ℂ} (h0 : w ≠ 0) (h4 : w ≠ 2) :
    DifferentiableAt ℂ (thetaFE hd).Λ w :=
  (thetaFE hd).differentiableAt_Λ (Or.inl h0) (Or.inl (by simpa [thetaFE] using h4))

/-- `ThetaData` transports along a relabelling of the index set. -/
theorem ThetaData.comp_equiv {κ : Type*} [Countable κ] (e : κ ≃ ι) (hd : ThetaData q) :
    ThetaData (fun k => q (e k)) where
  one_le k := hd.one_le _
  summable t ht := (e.summable_iff (f := fun x => rexp (-π * q x * t))).mpr (hd.summable t ht)
  feq t ht := by
    have h := hd.feq t ht
    rwa [← e.tsum_eq (fun x => rexp (-π * q x * (1 / t))),
      ← e.tsum_eq (fun x => rexp (-π * q x * t))] at h

end Generic

section Z4

open HurwitzZeta

/-- `θ₃(t) = ∑_{n ∈ ℤ} e^{-π n² t}` is Mathlib's `evenKernel 0`. -/
lemma hasSum_th3 {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ => rexp (-π * (n : ℝ) ^ 2 * t)) (evenKernel 0 t) := by
  have h := hasSum_int_evenKernel 0 ht
  have h0 : ((0 : ℝ) : UnitAddCircle) = 0 := by simp
  rw [h0] at h
  simpa using h

lemma summ3 {t : ℝ} (ht : 0 < t) : Summable fun k : ℤ => ‖rexp (-π * (k : ℝ) ^ 2 * t)‖ := by
  have h := (hasSum_th3 ht).summable
  refine h.congr fun k => ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]

/-- Jacobi inversion for the even kernel: `ϑ_a(1/t) = √t · ϑ^{cos}_a(t)`. -/
lemma even_fe (a : UnitAddCircle) {t : ℝ} (ht : 0 < t) :
    evenKernel a (1 / t) = t ^ (1 / 2 : ℝ) * cosKernel a t := by
  rw [evenKernel_functional_equation, one_div_one_div, Real.div_rpow zero_le_one ht.le, Real.one_rpow,
    one_div_one_div]

/-- `D = 4`: `Θ_{ℤ⁴}(1/t) = t² Θ_{ℤ⁴}(t)`, weight 2, with `Θ_{ℤ⁴} = θ₃⁴`. -/
theorem Z4_inversion {t : ℝ} (ht : 0 < t) : evenKernel 0 (1 / t) ^ 4 = t ^ 2 * evenKernel 0 t ^ 4 := by
  have h3 := even_fe 0 ht
  rw [← evenKernel_eq_cosKernel_of_zero] at h3
  rw [h3, mul_pow]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_natCast]; norm_num

/-- The norm `a² + b² + c² + d²` of a point of `ℤ⁴`, as a real number. -/
def N4 (v : V4) : ℝ := ((sq4 v : ℤ) : ℝ)

lemma hasSum_mul_pair {ι κ : Type*} (f : ι → ℝ) (g : κ → ℝ) {a b : ℝ} (hf : HasSum f a) (hg : HasSum g b)
    (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ j, 0 ≤ g j) : HasSum (fun p : ι × κ => f p.1 * g p.2) (a * b) := by
  have hfn : Summable fun i => ‖f i‖ := hf.summable.congr (fun i => (Real.norm_of_nonneg (hf0 i)).symm)
  have hgn : Summable fun j => ‖g j‖ := hg.summable.congr (fun j => (Real.norm_of_nonneg (hg0 j)).symm)
  exact hf.mul hg (summable_mul_of_summable_norm hfn hgn)

/-- **`Θ_{ℤ⁴} = θ₃⁴`**: `∑_{v ∈ ℤ⁴} e^{-π t |v|²} = θ₃(t)⁴`. -/
theorem hasSum_Z4 {t : ℝ} (ht : 0 < t) :
    HasSum (fun v : V4 => rexp (-π * N4 v * t)) (evenKernel 0 t ^ 4) := by
  have h2 := hasSum_mul_pair _ _ (hasSum_th3 ht) (hasSum_th3 ht) (fun i => (Real.exp_pos _).le)
    (fun i => (Real.exp_pos _).le)
  have h4 := hasSum_mul_pair _ _ h2 h2 (fun p => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (fun p => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have e : evenKernel 0 t ^ 4 = (evenKernel 0 t * evenKernel 0 t) * (evenKernel 0 t * evenKernel 0 t) := by ring
  rw [e]
  have key : HasSum ((fun v : V4 => rexp (-π * N4 v * t)) ∘ (Equiv.prodAssoc ℤ ℤ (ℤ × ℤ)))
      ((evenKernel 0 t * evenKernel 0 t) * (evenKernel 0 t * evenKernel 0 t)) := by
    refine h4.congr_fun fun q => ?_
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := q
    simp only [Function.comp, Equiv.prodAssoc_apply, N4, sq4]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    push_cast
    ring
  exact (Equiv.hasSum_iff _).mp key

/-- Nonzero points of `ℤ⁴`. -/
abbrev Z4Nz : Type := {v : V4 // v ≠ 0}

/-- The norm on nonzero points. -/
def Q4 (v : Z4Nz) : ℝ := N4 v.1

lemma hasSum_Z4Nz {t : ℝ} (ht : 0 < t) :
    HasSum (fun v : Z4Nz => rexp (-π * Q4 v * t)) (evenKernel 0 t ^ 4 - 1) := by
  have h := hasSum_ite_sub_hasSum (hasSum_Z4 ht) 0
  have h0 : rexp (-π * N4 0 * t) = 1 := by simp [N4, sq4]
  rw [h0] at h
  have hS : (fun y : V4 => if y = 0 then 0 else rexp (-π * N4 y * t)) =
      {y : V4 | y ≠ 0}.indicator (fun y => rexp (-π * N4 y * t)) := by
    funext y
    by_cases hy : y = 0 <;> simp [Set.indicator, hy]
  rw [hS] at h
  exact (hasSum_subtype_iff_indicator (f := fun y : V4 => rexp (-π * N4 y * t))
    (s := {y : V4 | y ≠ 0})).mpr h

lemma one_le_N4 {v : V4} (hv : v ≠ 0) : 1 ≤ N4 v := by
  obtain ⟨a, b, c, d⟩ := v
  have : (1 : ℤ) ≤ sq4 (a, b, c, d) := by
    by_contra hc
    have h1 : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0 := by
      unfold sq4 at hc; simp only [] at hc
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hc' : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hd : d = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    exact hv (by simp [ha, hb, hc', hd])
  unfold N4
  exact_mod_cast this

/-- **Theta data for `ℤ⁴`**: `Q ≥ 1` on nonzero points, convergent theta series, and `Θ(1/t) = t² Θ(t)`. -/
theorem z4_thetaData : ThetaData Q4 where
  one_le := fun v => one_le_N4 v.2
  summable := fun t ht => (hasSum_Z4Nz ht).summable
  feq := fun t ht => by
    have h1 := (hasSum_Z4Nz (one_div_pos.mpr ht)).tsum_eq
    have h2 := (hasSum_Z4Nz ht).tsum_eq
    rw [h1, h2, Z4_inversion ht]
    ring

end Z4

section Epstein4

open Complex

/-- The `ℤ⁴` weak FE-pair. -/
noncomputable def Z4FE : WeakFEPair ℂ := thetaFE z4_thetaData

/-- **The Epstein zeta function of `ℤ⁴`**: `Z_{ℤ⁴}(w) = ∑_{v ≠ 0} |v|^{-2w}` (for `Re w > 2`). -/
noncomputable def ZZ4 (w : ℂ) : ℂ := epstein Q4 w

/-- The `D = 4` absorption state `P₄(u) = ∑_{v ∈ ℤ⁴∖0} e^{-π u² |v|²}`. -/
noncomputable def P4 (u : ℝ) : ℝ := periodized Q4 u

/-- The regularised `D = 4` absorption state `P₄(u) − u^{-4}`. -/
noncomputable def P4reg (u : ℝ) : ℝ := periodizedReg Q4 u

/-- **Step 1.** `Λ_{ℤ⁴}(s) = π^{-s} Γ(s) Z_{ℤ⁴}(s)` for `Re s > 2`. -/
theorem Λ_Z4_eq_epstein {s : ℂ} (hs : 2 < s.re) :
    Z4FE.Λ s = (π : ℂ) ^ (-s) * Complex.Gamma s * ZZ4 s :=
  Λ_eq_epstein z4_thetaData hs

/-- **The `D = 4` absorption-spectrum functional** `Λ₄(s) = ½ Λ_{ℤ⁴}(s/2)`. -/
noncomputable def Λ4 (s : ℂ) : ℂ := (1 / 2 : ℂ) * Z4FE.Λ (s / 2)

/-- Symmetry of the `D = 4` spectrum: `Λ₄(4 − s) = Λ₄(s)`. -/
theorem Λ4_functional (s : ℂ) : Λ4 (4 - s) = Λ4 s := by
  unfold Λ4
  have : (4 - s) / 2 = 2 - s / 2 := by ring
  rw [this]
  exact congrArg _ (Λ_functional z4_thetaData (s / 2))

/-- **Strip form, `D = 4`.** For `0 < Re s < 4` the regularised state `P₄(u) − u^{-4}` has a convergent Mellin
transform equal to `Λ₄(s)`. -/
theorem hasMellin_P4reg {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 4) :
    HasMellin (fun u => ((P4reg u : ℝ) : ℂ)) s (Λ4 s) :=
  hasMellin_periodizedReg z4_thetaData h0 h1

/-- The regularised Mellin spectrum of `P₄` vanishes exactly where `Λ_{ℤ⁴}(s/2)` does. -/
theorem mellin_P4reg_eq_zero_iff {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 4) :
    mellin (fun u => ((P4reg u : ℝ) : ℂ)) s = 0 ↔ Z4FE.Λ (s / 2) = 0 := by
  rw [(hasMellin_P4reg h0 h1).2, Λ4]
  simp

lemma norm_epstein_term4 {s : ℂ} (x : Z4Nz) :
    ‖((Q4 x : ℝ) : ℂ) ^ (-s)‖ = 1 / Q4 x ^ s.re := by
  have hq : 0 < Q4 x := by have := one_le_N4 x.2; unfold Q4; linarith
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hq, Complex.neg_re, Real.rpow_neg hq.le, one_div]

lemma hasSum_epstein_all4 {s : ℂ} (hs : 2 < s.re) :
    HasSum (fun v : V4 => ((N4 v : ℝ) : ℂ) ^ (-s)) (ZZ4 s) := by
  have hZ : Summable fun x : Z4Nz => ((Q4 x : ℝ) : ℂ) ^ (-s) :=
    Summable.of_norm (by simpa only [norm_epstein_term4] using summable_rpow z4_thetaData hs)
  have h1 : HasSum (fun x : Z4Nz => ((Q4 x : ℝ) : ℂ) ^ (-s)) (ZZ4 s) := hZ.hasSum
  have h2 := (hasSum_subtype_iff_indicator (f := fun v : V4 => ((N4 v : ℝ) : ℂ) ^ (-s))
    (s := {v : V4 | v ≠ 0})).mp h1
  have e : {v : V4 | v ≠ 0}.indicator (fun v : V4 => ((N4 v : ℝ) : ℂ) ^ (-s)) =
      fun v : V4 => ((N4 v : ℝ) : ℂ) ^ (-s) := by
    funext v
    by_cases hv : v = 0
    · have hs0 : -s ≠ 0 := by
        intro h; have : s = 0 := neg_eq_zero.mp h
        rw [this] at hs; simp at hs; linarith
      simp [hv, N4, sq4, Complex.zero_cpow hs0]
    · simp [Set.indicator, hv]
  rwa [e] at h2

/-- The norm `a² + b² + c² + d²` of a point of `ℤ⁴`, as a natural number. -/
def nrm4 (v : V4) : ℕ := (sq4 v).toNat

lemma sq4_nonneg (v : V4) : 0 ≤ sq4 v := by
  unfold sq4; positivity

lemma nrm4_eq_iff (v : V4) (m : ℕ) : nrm4 v = m ↔ sq4 v = (m : ℤ) := by
  have := sq4_nonneg v
  unfold nrm4; omega

lemma natCast_nrm4 (v : V4) : ((nrm4 v : ℕ) : ℝ) = N4 v := by
  have h := (nrm4_eq_iff v (nrm4 v)).mp rfl
  unfold N4
  have : ((sq4 v : ℤ) : ℝ) = ((nrm4 v : ℕ) : ℝ) := by exact_mod_cast h
  linarith

/-- `r₄(m)` is the number of lattice points `v ∈ ℤ⁴` with `|v|² = m`. -/
lemma card_fibre4 (m : ℕ) : Nat.card {v : V4 // nrm4 v = m} = r4 m :=
  Nat.card_congr (Equiv.subtypeEquivRight fun v => nrm4_eq_iff v m)

lemma hasSum_fibre4 {a : ℂ} (φ : ℕ → ℂ) (h : HasSum (fun v : V4 => φ (nrm4 v)) a) :
    HasSum (fun m : ℕ => (r4 m : ℂ) * φ m) a := by
  have h2 := h.tsum_fiberwise nrm4
  have key : ∀ m : ℕ, ∑' b : (nrm4 ⁻¹' {m}), φ (nrm4 b) = (r4 m : ℂ) * φ m := fun m => by
    have e : ∑' b : (nrm4 ⁻¹' {m}), φ (nrm4 b) = ∑' _ : (nrm4 ⁻¹' {m}), φ m :=
      tsum_congr fun b => by rw [show nrm4 b = m from b.2]
    rw [e, tsum_const, nsmul_eq_mul]
    congr 2
    exact card_fibre4 m
  simpa only [key] using h2

/-- Grouping the Epstein series by norm: `Z_{ℤ⁴}(s) = ∑_m r₄(m) m^{-s}`. -/
theorem hasSum_ZZ4_fibre {s : ℂ} (hs : 2 < s.re) :
    HasSum (fun m : ℕ => (r4 m : ℂ) * ((m : ℝ) : ℂ) ^ (-s)) (ZZ4 s) := by
  have h := hasSum_epstein_all4 hs
  have e : (fun v : V4 => ((N4 v : ℝ) : ℂ) ^ (-s)) =
      fun v => (fun m : ℕ => ((m : ℝ) : ℂ) ^ (-s)) (nrm4 v) := by
    funext v
    show ((N4 v : ℝ) : ℂ) ^ (-s) = (((nrm4 v : ℕ) : ℝ) : ℂ) ^ (-s)
    rw [natCast_nrm4]
  rw [e] at h
  exact hasSum_fibre4 _ h

end Epstein4

section LSeriesG

open Complex ArithmeticFunction

/-- `n ↦ n` if `4 ∤ n`, `0` if `4 ∣ n`. -/
noncomputable def fG (n : ℕ) : ℂ := if 4 ∣ n then 0 else (n : ℂ)

/-- `n ↦ n` if `4 ∣ n`, `0` otherwise. -/
noncomputable def f4 (n : ℕ) : ℂ := if 4 ∣ n then (n : ℂ) else 0

lemma LSeriesSummable_id {s : ℂ} (hs : 2 < s.re) : LSeriesSummable (fun n : ℕ => (n : ℂ)) s := by
  refine LSeriesSummable_of_le_const_mul_rpow (x := 2) hs ⟨1, fun n _ => ?_⟩
  simp [show (2 : ℝ) - 1 = ((1 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- `L(n ↦ n, s) = ζ(s − 1)` for `Re s > 2`. -/
theorem LSeries_id_eq_riemannZeta {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n : ℕ => (n : ℂ)) s = riemannZeta (s - 1) := by
  have hs1 : 1 < (s - 1).re := by rw [Complex.sub_re]; norm_num; linarith
  rw [← LSeries_one_eq_riemannZeta hs1]
  unfold LSeries
  refine tsum_congr (fun n => ?_)
  rcases eq_or_ne n 0 with hn | hn
  · subst hn; simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Pi.one_apply,
        Complex.cpow_sub _ _ (Nat.cast_ne_zero.mpr hn), Complex.cpow_one]
    have h4 : (n : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exact absurd h (Nat.cast_ne_zero.mpr hn)
    have h5 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp

lemma hasSum_term_id {s : ℂ} (hs : 2 < s.re) :
    HasSum (LSeries.term (fun n : ℕ => (n : ℂ)) s) (riemannZeta (s - 1)) := by
  have := (LSeriesSummable_id hs).LSeriesHasSum
  rwa [LSeries_id_eq_riemannZeta hs] at this

lemma term_f4_mul4 {s : ℂ} (m : ℕ) :
    LSeries.term f4 s (4 * m) = (4 : ℂ) ^ (1 - s) * LSeries.term (fun n : ℕ => (n : ℂ)) s m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [LSeries.term_zero]
  · have h4m : 4 * m ≠ 0 := by omega
    rw [LSeries.term_of_ne_zero h4m, LSeries.term_of_ne_zero hm]
    have e1 : f4 (4 * m) = (4 : ℂ) * (m : ℂ) := by
      unfold f4; rw [if_pos (dvd_mul_right 4 m)]; push_cast; ring
    have e2 : (((4 * m : ℕ) : ℂ)) ^ s = (4 : ℂ) ^ s * (m : ℂ) ^ s := by
      push_cast
      exact_mod_cast Complex.natCast_mul_natCast_cpow 4 m s
    rw [e1, e2, Complex.cpow_sub _ _ (by norm_num : (4 : ℂ) ≠ 0), Complex.cpow_one]
    have h4 : (4 : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exact absurd h (by norm_num)
    have h5 : (m : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exact absurd h (Nat.cast_ne_zero.mpr hm)
    field_simp

lemma hasSum_term_f4 {s : ℂ} (hs : 2 < s.re) :
    HasSum (LSeries.term f4 s) ((4 : ℂ) ^ (1 - s) * riemannZeta (s - 1)) := by
  have h1 := (hasSum_term_id hs).mul_left ((4 : ℂ) ^ (1 - s))
  have hinj : Function.Injective (fun m : ℕ => 4 * m) := fun a b h => by simpa using h
  rw [← hinj.hasSum_iff]
  · refine h1.congr_fun fun m => ?_
    exact term_f4_mul4 m
  · intro n hn
    have : ¬ 4 ∣ n := by
      rintro ⟨k, rfl⟩
      exact hn ⟨k, rfl⟩
    rcases eq_or_ne n 0 with rfl | h0
    · exact absurd (dvd_zero 4) this
    · rw [LSeries.term_of_ne_zero h0]
      simp [f4, this]

/-- **`L(f, s) = (1 − 4^{1−s}) ζ(s − 1)`** for the function `f(n) = n·[4 ∤ n]`, `Re s > 2`. -/
theorem hasSum_term_fG {s : ℂ} (hs : 2 < s.re) :
    LSeriesHasSum fG s ((1 - (4 : ℂ) ^ (1 - s)) * riemannZeta (s - 1)) := by
  have h := (hasSum_term_id hs).sub (hasSum_term_f4 hs)
  have e : LSeries.term fG s = fun n => LSeries.term (fun n : ℕ => (n : ℂ)) s n - LSeries.term f4 s n := by
    funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, ← sub_div]
      congr 1
      unfold fG f4
      split_ifs <;> simp
  unfold LSeriesHasSum
  rw [e]
  have e2 : (1 - (4 : ℂ) ^ (1 - s)) * riemannZeta (s - 1) =
      riemannZeta (s - 1) - (4 : ℂ) ^ (1 - s) * riemannZeta (s - 1) := by ring
  rw [e2]
  exact h

lemma conv_eqG (n : ℕ) :
    LSeries.convolution (1 : ℕ → ℂ) fG n = ((Gs n : ℕ) : ℂ) := by
  rw [LSeries.convolution_def]
  dsimp only
  rw [Nat.sum_divisorsAntidiagonal' (f := fun x y => (1 : ℕ → ℂ) x * fG y)]
  unfold Gs
  rw [Finset.sum_filter]
  push_cast
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [fG]

/-- **`Z_{ℤ⁴}(s) = 8 (1 − 4^{1−s}) ζ(s) ζ(s − 1)` for `Re s > 2`.** The Epstein zeta function
`Z_{ℤ⁴}(s) = ∑_{v ≠ 0} |v|^{-2s}` via Jacobi's `r₄(n) = 8 ∑_{d | n, 4 ∤ d} d` (`jacobi_four_squares`). -/
theorem ZZ4_eq_zeta {s : ℂ} (hs : 2 < s.re) :
    ZZ4 s = 8 * (riemannZeta s * ((1 - (4 : ℂ) ^ (1 - s)) * riemannZeta (s - 1))) := by
  have h1 := hasSum_ZZ4_fibre hs
  have hz := LSeriesHasSum_one (show 1 < s.re by linarith)
  have h2 := ((hz.convolution (hasSum_term_fG hs)).mul_left 8)
  have hs0 : -s ≠ 0 := by
    intro h; have : s = 0 := neg_eq_zero.mp h
    rw [this] at hs; simp at hs; linarith
  have key : ∀ m : ℕ, (r4 m : ℂ) * ((m : ℝ) : ℂ) ^ (-s) =
      8 * LSeries.term (LSeries.convolution (1 : ℕ → ℂ) fG) s m := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · simp [Complex.zero_cpow hs0, LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hm, conv_eqG]
      have hr : (r4 m : ℂ) = 8 * ((Gs m : ℕ) : ℂ) := by
        have := jacobi_four_squares m (Nat.pos_of_ne_zero hm)
        have h' : r4 m = 8 * Gs m := this
        exact_mod_cast h'
      rw [hr, Complex.ofReal_natCast, Complex.cpow_neg]
      ring
  have h3 : HasSum (fun m : ℕ => (r4 m : ℂ) * ((m : ℝ) : ℂ) ^ (-s))
      (8 * (riemannZeta s * ((1 - (4 : ℂ) ^ (1 - s)) * riemannZeta (s - 1)))) := by
    have : (fun m : ℕ => (r4 m : ℂ) * ((m : ℝ) : ℂ) ^ (-s)) = fun m =>
        8 * LSeries.term (LSeries.convolution (1 : ℕ → ℂ) fG) s m := funext key
    rw [this]; exact h2
  exact h1.unique h3

end LSeriesG

section Continuation4

open Complex

/-- The continued `ℤ⁴` Epstein zeta function `π^w Λ_{ℤ⁴}(w) / Γ(w)`. -/
noncomputable def ZZ4cont (w : ℂ) : ℂ := (π : ℂ) ^ w * (Complex.Gamma w)⁻¹ * Z4FE.Λ w

/-- The closed form `8 (1 − 4^{1−w}) ζ(w) ζ(w − 1)`. -/
noncomputable def Zfun4 (w : ℂ) : ℂ := 8 * (riemannZeta w * ((1 - (4 : ℂ) ^ (1 - w)) * riemannZeta (w - 1)))

lemma ZZ4cont_differentiableAt {w : ℂ} (h0 : w ≠ 0) (h2 : w ≠ 2) : DifferentiableAt ℂ ZZ4cont w := by
  have h1 : DifferentiableAt ℂ (fun w : ℂ => (π : ℂ) ^ w) w :=
    (differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast Real.pi_ne_zero)))
  have h2' : DifferentiableAt ℂ (fun w : ℂ => (Complex.Gamma w)⁻¹) w := by
    have := (Complex.differentiable_one_div_Gamma w)
    simpa [one_div] using this
  exact (h1.mul h2').mul (Λ_differentiableAt z4_thetaData h0 h2)

lemma Zfun4_differentiableAt {w : ℂ} (h1 : w ≠ 1) (h2 : w ≠ 2) : DifferentiableAt ℂ Zfun4 w := by
  have a : DifferentiableAt ℂ (fun w : ℂ => (4 : ℂ) ^ (1 - w)) w :=
    ((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl (by norm_num))
  have b : DifferentiableAt ℂ riemannZeta w := differentiableAt_riemannZeta h1
  have c : DifferentiableAt ℂ (fun w : ℂ => riemannZeta (w - 1)) w := by
    have h : w - 1 ≠ 1 := fun h => h2 (by linear_combination h)
    exact (differentiableAt_riemannZeta h).comp w (differentiableAt_id.sub_const 1)
  exact (differentiableAt_const _).mul (b.mul (((differentiableAt_const _).sub a).mul c))

lemma ZZ4cont_eq_Zfun4_of_re {w : ℂ} (hw : 2 < w.re) : ZZ4cont w = Zfun4 w := by
  have hG : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hp : (π : ℂ) ^ w ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exact absurd h (by exact_mod_cast Real.pi_ne_zero)
  unfold ZZ4cont Zfun4
  rw [Λ_Z4_eq_epstein hw, ZZ4_eq_zeta hw, Complex.cpow_neg]
  field_simp

/-- **Analytic continuation of the `ℤ⁴` Epstein zeta.** For `w ∉ {0, 1, 2}`,
`π^w Λ_{ℤ⁴}(w) / Γ(w) = 8 (1 − 4^{1−w}) ζ(w) ζ(w − 1)`: both sides are holomorphic on the connected open set
`ℂ ∖ {0, 1, 2}` and agree for `Re w > 2`. -/
theorem ZZ4cont_eq_Zfun4 {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) (hw2 : w ≠ 2) : ZZ4cont w = Zfun4 w := by
  set U : Set ℂ := {0, 1, 2} with hU
  have hUf : U.Finite := Set.toFinite _
  have hUo : IsOpen Uᶜ := hUf.isClosed.isOpen_compl
  have hUc : IsPreconnected Uᶜ :=
    (hUf.countable.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  have hf : AnalyticOnNhd ℂ ZZ4cont Uᶜ := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUo
    have hz' : z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 2 := by simpa [hU] using hz
    exact (ZZ4cont_differentiableAt hz'.1 hz'.2.2).differentiableWithinAt
  have hg : AnalyticOnNhd ℂ Zfun4 Uᶜ := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUo
    have hz' : z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 2 := by simpa [hU] using hz
    exact (Zfun4_differentiableAt hz'.2.1 hz'.2.2).differentiableWithinAt
  have h3 : (3 : ℂ) ∈ Uᶜ := by simp [hU]
  have hfreq : ∃ᶠ z in 𝓝[≠] (3 : ℂ), ZZ4cont z = Zfun4 z := by
    refine Filter.Eventually.frequently ?_
    have : ∀ᶠ z in 𝓝 (3 : ℂ), 2 < z.re :=
      (continuous_re.tendsto 3).eventually (lt_mem_nhds (by norm_num : (2 : ℝ) < (3 : ℂ).re))
    exact Filter.Eventually.filter_mono nhdsWithin_le_nhds (this.mono fun z hz => ZZ4cont_eq_Zfun4_of_re hz)
  have := hf.eqOn_of_preconnected_of_frequently_eq hg hUc h3 hfreq
  exact this (show w ∈ Uᶜ by simp [hU, hw0, hw1, hw2])

/-- **The zero set of `Λ_{ℤ⁴}` in the strip.** For `0 < Re w < 2`, `w ≠ 1`:
`Λ_{ℤ⁴}(w) = 0 ↔ ζ(w) = 0 ∨ ζ(w − 1) = 0 ∨ 4^{1−w} = 1`. The point `w = 1` is excluded: there the pole of `ζ(w)` is
cancelled by the zero of `1 − 4^{1−w}` and the value is `−4 log 4 ≠ 0`, not a zero of `Λ`, while the third alternative
holds trivially. -/
theorem Λ_Z4_eq_zero_iff {w : ℂ} (h0 : 0 < w.re) (h2 : w.re < 2) (h1 : w ≠ 1) :
    Z4FE.Λ w = 0 ↔ riemannZeta w = 0 ∨ riemannZeta (w - 1) = 0 ∨ (4 : ℂ) ^ (1 - w) = 1 := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at h0
  have hw2 : w ≠ 2 := fun h => by rw [h] at h2; norm_num at h2
  have hE := ZZ4cont_eq_Zfun4 hw0 h1 hw2
  have hG : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos h0
  have hp : (π : ℂ) ^ w ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exact absurd h (by exact_mod_cast Real.pi_ne_zero)
  unfold ZZ4cont Zfun4 at hE
  constructor
  · intro h
    rw [h, mul_zero] at hE
    have : (8 : ℂ) * (riemannZeta w * ((1 - (4 : ℂ) ^ (1 - w)) * riemannZeta (w - 1))) = 0 := hE.symm
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' (by norm_num)
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exact Or.inl h''
      · rcases mul_eq_zero.mp h'' with h3 | h3
        · exact Or.inr (Or.inr (by linear_combination -h3))
        · exact Or.inr (Or.inl h3)
  · intro h
    have : (8 : ℂ) * (riemannZeta w * ((1 - (4 : ℂ) ^ (1 - w)) * riemannZeta (w - 1))) = 0 := by
      rcases h with h | h | h
      · simp [h]
      · simp [h]
      · rw [h]; simp
    rw [this] at hE
    have h3 : (π : ℂ) ^ w * (Complex.Gamma w)⁻¹ ≠ 0 := mul_ne_zero hp (inv_ne_zero hG)
    exact (mul_eq_zero.mp hE).resolve_left h3

/-- **`D = 4` absorption statement.** In the strip `0 < Re s < 4`, `s ≠ 2`, the regularised Mellin spectrum of the
`ℤ⁴` absorption state `P₄(u) − u^{-4}` vanishes exactly when `ζ(s/2) = 0`, or `ζ(s/2 − 1) = 0`, or `4^{1−s/2} = 1`
(the last family lies on `Re s = 2`). With `w = s/2` the first two are the lines `Re w = 1/2` and `Re w = 3/2`
(nontrivial zeros of `ζ(w)`, resp. of `ζ(w − 1)`) under RH. -/
theorem mellin_P4reg_eq_zero_iff_zeta {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 4) (h2 : s ≠ 2) :
    mellin (fun u => ((P4reg u : ℝ) : ℂ)) s = 0 ↔
      riemannZeta (s / 2) = 0 ∨ riemannZeta (s / 2 - 1) = 0 ∨ (4 : ℂ) ^ (1 - s / 2) = 1 := by
  rw [mellin_P4reg_eq_zero_iff h0 h1]
  refine Λ_Z4_eq_zero_iff (by simpa using h0) (by simp; linarith) (fun h => h2 ?_)
  linear_combination 2 * h

end Continuation4

section D4Lines

open Complex

/-- The zeros coming from `4^{1−s/2} = 1` lie on the line `Re s = 2`. -/
theorem re_eq_two_of_four_cpow {s : ℂ} (h : (4 : ℂ) ^ (1 - s / 2) = 1) : s.re = 2 := by
  have h1 := congrArg (fun z : ℂ => ‖z‖) h
  simp only [norm_one] at h1
  have h4 : ((4 : ℝ) : ℂ) = (4 : ℂ) := by norm_num
  rw [← h4, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
  have he : (1 - s / 2).re = 0 := by
    rcases lt_trichotomy (1 - s / 2).re 0 with hlt | heq | hgt
    · have := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 4) hlt
      linarith
    · exact heq
    · have := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 4) hgt
      linarith
  simp at he
  linarith

/-- **RH puts the `ℤ⁴` absorption spectrum on `Re s ∈ {1, 3}`** (`Re(s/4) ∈ {1/4, 3/4}`), apart from the family
`4^{1−s/2} = 1` on `Re s = 2`. -/
theorem d4_lines_of_rh (hRH : RiemannHypothesis) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 4) (h2 : s ≠ 2)
    (h3 : (4 : ℂ) ^ (1 - s / 2) ≠ 1) (hz : mellin (fun u => ((P4reg u : ℝ) : ℂ)) s = 0) :
    s.re = 1 ∨ s.re = 3 := by
  rcases (mellin_P4reg_eq_zero_iff_zeta h0 h1 h2).mp hz with h | h | h
  · left
    have hre := hRH (s / 2) h (by
        rintro ⟨n, hn⟩
        have := congrArg Complex.re hn
        simp at this
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith) (by
        intro h1'
        rw [h1'] at h
        exact riemannZeta_one_ne_zero h)
    have : (s / 2).re = s.re / 2 := by simp
    linarith
  · right
    have hre := hRH (s / 2 - 1) h (by
        rintro ⟨n, hn⟩
        have hr := congrArg Complex.re hn
        simp at hr
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith) (by
        intro h1'
        rw [h1'] at h
        exact riemannZeta_one_ne_zero h)
    have : (s / 2 - 1).re = s.re / 2 - 1 := by simp
    linarith
  · exact absurd h h3

/-- **All zeros of the `D = 4` spectrum in the strip, under RH:** `Re s ∈ {1, 2, 3}`, with `Re s = 2` exactly
the family `4^{1−s/2} = 1`. -/
theorem d4_zeros_of_rh (hRH : RiemannHypothesis) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 4) (h2 : s ≠ 2)
    (hz : mellin (fun u => ((P4reg u : ℝ) : ℂ)) s = 0) :
    s.re = 1 ∨ s.re = 3 ∨ (s.re = 2 ∧ (4 : ℂ) ^ (1 - s / 2) = 1) := by
  by_cases h3 : (4 : ℂ) ^ (1 - s / 2) = 1
  · exact Or.inr (Or.inr ⟨re_eq_two_of_four_cpow h3, h3⟩)
  · rcases d4_lines_of_rh hRH h0 h1 h2 h3 hz with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- **Conversely**, if every zero of the `D = 4` spectrum in the strip (off the family `4^{1−s/2} = 1`) has
`Re s ∈ {1, 3}`, then every zero of `ζ` in the critical strip `0 < Re ρ < 1` is on `Re ρ = ½`. -/
theorem rh_strip_of_d4_lines
    (hlines : ∀ s : ℂ, 0 < s.re → s.re < 4 → s ≠ 2 → (4 : ℂ) ^ (1 - s / 2) ≠ 1 →
      mellin (fun u => ((P4reg u : ℝ) : ℂ)) s = 0 → s.re = 1 ∨ s.re = 3)
    {ρ : ℂ} (hρ : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) : ρ.re = 1 / 2 := by
  have hs0 : 0 < (2 * ρ).re := by simp; linarith
  have hs1 : (2 * ρ).re < 4 := by simp; linarith
  have hs2 : 2 * ρ ≠ 2 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have h3 : (4 : ℂ) ^ (1 - (2 * ρ) / 2) ≠ 1 := by
    intro h
    have := re_eq_two_of_four_cpow h
    simp at this
    linarith
  have hz : mellin (fun u => ((P4reg u : ℝ) : ℂ)) (2 * ρ) = 0 :=
    (mellin_P4reg_eq_zero_iff_zeta hs0 hs1 hs2).mpr (Or.inl (by simpa using hρ))
  rcases hlines _ hs0 hs1 hs2 h3 hz with h | h <;> simp at h <;> linarith

end D4Lines

end Part2

end RH.Plans.DLadder.Four
