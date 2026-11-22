import Mathlib
import YMGap.TwoThreads

/-!
# Two scale relations force constancy: the `O(3)` uniqueness mechanism on two threads (2026-11-22)

Tom, 2026-11-22: "Two-thread pinning" (to bring rh-lean's two-thread pinning in for the uniqueness side of the gap).

## Where it comes from

The `O(3)` paper (`openai-math/preprints/The-canonical-massive-continuum-limit-of-the-two-dimensional-O3-model-…/
build/sections/uniqueness.tex`) proves that its continuum limit does not depend on the offset `s` by an argument it
isolates as "an elementary uniqueness mechanism", Lemma "Two scale relations force constancy". Two descriptions of one
cutoff relate members of the family `G_s`: one more ordinary step shifts the offset by `γ` and multiplies the length by
`L` (a power of two); an inclined first step shifts it by `d`, divides the length by `5` and rotates by `ϑ`,
`cos ϑ = 3/5`. If `d/γ` were rational, `5^{−q} = L^p`, against unique factorization; so `ℤγ + ℤd` is dense and a continuous
family with both periods is constant. And `ϑ/π` is irrational, so the powers of the rotation are dense and the family is
rotation invariant. Both steps are rh-lean's two-thread pinning (`TwoThreads`): the logarithms of distinct primes never
line up (`TwoThreads.log_primes_independent`), and a twist that is not a rational multiple of `π` never closes
(`TwoThreads.never_aligned`). PLAN.md §2 B listed this argument as reading owed for the vacuum (B2).

## What is here

* `periods f`: the periods of a function on `ℝ`, an additive subgroup. **`const_of_two_periods`**: a continuous function
  with two periods of irrational ratio is constant (density of `ℤa + ℤb`, Mathlib's `dense_addSubgroupClosure_pair_iff`).
* `scale_zsmul`: a positive length with `ℓ(x + γ) = L ℓ(x)` has `ℓ(x + nγ) = Lⁿ ℓ(x)` for every integer `n`.
  **`ratio_irrational_of_scales`**: two scale relations whose factors have independent logarithms give an irrational
  ratio of periods. **`independent_of_prime_powers`**: factors that are (roots of) powers of two distinct primes have
  independent logarithms (`TwoThreads.log_primes_independent`).
* **`const_of_two_scales`**: the mechanism, globally on `ℝ`: a continuous family with periods `γ`, `d` and a positive
  length scaling by `L` and `b` across them, `log L`, `log b` independent, is constant.
* The two instances: **`o3_scales_independent`**, the paper's `L = 2ᵏ` and `b = 1/5`; **`two_three_scales_independent`**,
  one doubling (`L = 2`) against a block by a quaternion of norm `3` (`b = 1/√3`): the threads `2` and `3` of
  `TwoThreads.two_threads_iff`.
* The rotation: **`rotation_const`** (a continuous `2π`-periodic function invariant under a rotation by an irrational
  fraction of a turn is constant); **`gauss_pow_ne`** (`(3 ± 4i)ⁿ ≠ 5ⁿ` in `ℤ[i]` for `n ≥ 1`: send `i` to `2` or `3` in
  `ZMod 5`); **`three_four_five_irrational`** (`cos ϑ = 3/5` gives `ϑ/π` irrational); **`invariant_of_three_four_five`**
  (the paper's rotation step).

## What it would take to be a door here

On the Yang–Mills side the mechanism needs a family of limiting objects `G_s` of their construction indexed by an
offset, continuous in it, with two descriptions of one cutoff: one more doubling (length factor `2`) and a second
blocking by a non-cubic similarity of `ℤ⁴` (a quaternion of norm `3` or `5`, length factor `√3` or `√5`), each giving the
same microscopic law. None of that is in the Lean. In four dimensions the rotation step needs a dense subgroup of
`SO(4)`, not one irrational angle. This file states the mechanism and its two instances; it proves nothing about their
family.

## What it does not do

It is not a statement about the Yang–Mills measure, the vacuum or the gap: `VacuumUnique` and `OneScaleGap` are open as
they were. The paper's local form (the relations on an interval `(−R, R)` and the extension to `ℝ`) is not written; the
mechanism is stated on `ℝ`. Nothing here is a step on `WordLossContraction`, and no door to the terminal uses it.
-/

set_option autoImplicit false

namespace YangMills.TwoScales

open Real Complex

/-! ## Two periods of irrational ratio -/

/-- The periods of `f : ℝ → X`: the `s` with `f (x + s) = f x` for every `x`. -/
def periods {X : Type*} (f : ℝ → X) : AddSubgroup ℝ where
  carrier := {s | ∀ x, f (x + s) = f x}
  zero_mem' := fun x => by simp
  add_mem' := fun {a b} ha hb x => by
    show f (x + (a + b)) = f x
    rw [← add_assoc, hb, ha]
  neg_mem' := fun {a} ha x => by
    show f (x + -a) = f x
    have := ha (x + -a)
    rw [neg_add_cancel_right] at this
    exact this.symm

/-- **A continuous function with two periods of irrational ratio is constant.** -/
theorem const_of_two_periods {X : Type*} [TopologicalSpace X] [T2Space X] {f : ℝ → X} (hf : Continuous f)
    {a b : ℝ} (ha : ∀ x, f (x + a) = f x) (hb : ∀ x, f (x + b) = f x) (hab : Irrational (a / b)) :
    ∀ x y, f x = f y := by
  have hle : AddSubgroup.closure {a, b} ≤ periods f := by
    rw [AddSubgroup.closure_le]
    intro s hs
    rcases hs with rfl | rfl
    · exact ha
    · exact hb
  have hd : Dense (AddSubgroup.closure ({a, b} : Set ℝ) : Set ℝ) := dense_addSubgroupClosure_pair_iff.mpr hab
  intro x y
  have hext : (fun s => f (x + s)) = fun _ => f x :=
    Continuous.ext_on hd (hf.comp (continuous_const.add continuous_id)) continuous_const
      (fun s hs => hle hs x)
  have := congrFun hext (y - x)
  simp only [add_sub_cancel] at this
  exact this.symm

/-! ## Two scale relations give an irrational ratio -/

/-- A scale relation iterated over the integer multiples of its period. -/
theorem scale_zsmul {ℓ : ℝ → ℝ} {γ L : ℝ} (hL : L ≠ 0) (h : ∀ x, ℓ (x + γ) = L * ℓ x) (n : ℤ) (x : ℝ) :
    ℓ (x + n * γ) = L ^ n * ℓ x := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have := h (x + k * γ)
    rw [add_assoc, ← add_one_mul (k : ℝ) γ] at this
    push_cast at ih ⊢
    rw [this, ih, zpow_add_one₀ hL]
    ring
  | pred k ih =>
    have := h (x + (-(k : ℝ) - 1) * γ)
    rw [add_assoc, show (-(k : ℝ) - 1) * γ + γ = -(k : ℝ) * γ by ring] at this
    have key : ℓ (x + (-(k : ℝ) - 1) * γ) = L⁻¹ * ℓ (x + -(k : ℝ) * γ) := by
      rw [this]; field_simp
    push_cast at ih ⊢
    rw [key, ih, zpow_sub_one₀ hL]
    ring

/-- **Two scale relations with independent factors give an irrational ratio of periods.** If a positive length scales
by `L` across `γ` and by `b` across `d`, and `log L`, `log b` are independent over `ℤ`, then `d/γ` is irrational. -/
theorem ratio_irrational_of_scales {ℓ : ℝ → ℝ} (hℓ : ∀ x, 0 < ℓ x) {γ d L b : ℝ} (hγ : γ ≠ 0)
    (hLγ : ∀ x, ℓ (x + γ) = L * ℓ x) (hbd : ∀ x, ℓ (x + d) = b * ℓ x)
    (hind : ∀ m n : ℤ, (m : ℝ) * Real.log L + n * Real.log b = 0 → m = 0 ∧ n = 0) : Irrational (d / γ) := by
  have hL : 0 < L := by
    have h := hLγ 0
    have h0 := hℓ 0
    have h1 := hℓ (0 + γ)
    rw [h] at h1
    exact pos_of_mul_pos_left h1 h0.le
  have hb : 0 < b := by
    have h := hbd 0
    have h0 := hℓ 0
    have h1 := hℓ (0 + d)
    rw [h] at h1
    exact pos_of_mul_pos_left h1 h0.le
  rintro ⟨r, hr⟩
  have hden : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
  -- `den · d = num · γ`
  have hrel : ((r.den : ℤ) : ℝ) * d = (r.num : ℝ) * γ := by
    have : (r : ℝ) = r.num / r.den := Rat.cast_def r
    rw [this] at hr
    field_simp at hr
    push_cast
    linarith
  have e1 := scale_zsmul hb.ne' hbd (r.den : ℤ) 0
  have e2 := scale_zsmul hL.ne' hLγ r.num 0
  rw [hrel] at e1
  have hpow : b ^ (r.den : ℤ) = L ^ r.num := by
    have h0 := (hℓ 0).ne'
    rw [e1] at e2
    exact mul_right_cancel₀ h0 e2
  have hlog : (r.num : ℝ) * Real.log L + ((-(r.den : ℤ) : ℤ) : ℝ) * Real.log b = 0 := by
    have := congrArg Real.log hpow
    rw [Real.log_zpow, Real.log_zpow] at this
    push_cast at this ⊢
    linarith
  have := (hind _ _ hlog).2
  have : (r.den : ℤ) = 0 := by omega
  exact r.den_nz (by exact_mod_cast this)

/-- **Factors that are roots of powers of two distinct primes have independent logarithms.** With `L^e = p^a` and
`(b⁻¹)^f = r^c` (`e, f, a, c ≥ 1`), `m log L + n log b = 0` forces `m = n = 0`. -/
theorem independent_of_prime_powers {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) {L b : ℝ} {e f a c : ℕ}
    (he : 0 < e) (hf : 0 < f) (ha : 0 < a) (hc : 0 < c)
    (hLe : L ^ e = (p : ℝ) ^ a) (hbf : b⁻¹ ^ f = (r : ℝ) ^ c) :
    ∀ m n : ℤ, (m : ℝ) * Real.log L + n * Real.log b = 0 → m = 0 ∧ n = 0 := by
  intro m n h
  have hlL : (e : ℝ) * Real.log L = a * Real.log p := by
    rw [← Real.log_pow, hLe, Real.log_pow]
  have hlb : (f : ℝ) * Real.log b = -(c * Real.log r) := by
    have := congrArg Real.log hbf
    rw [Real.log_pow, Real.log_pow, Real.log_inv] at this
    linarith
  -- `m f a log p − n e c log r = 0`
  have hrel : ((m * f * a : ℤ) : ℝ) * Real.log p + ((-(n * e * c) : ℤ) : ℝ) * Real.log r = 0 := by
    have h2 : (e : ℝ) * f * ((m : ℝ) * Real.log L + n * Real.log b) = 0 := by rw [h]; ring
    have : (e : ℝ) * f * ((m : ℝ) * Real.log L + n * Real.log b) =
        (m * f) * ((e : ℝ) * Real.log L) + (n * e) * ((f : ℝ) * Real.log b) := by ring
    rw [this, hlL, hlb] at h2
    push_cast
    linarith
  have hS : ∀ q ∈ ({p, r} : Finset ℕ), q.Prime := by
    intro q hq
    rcases Finset.mem_insert.mp hq with h | h
    · exact h ▸ hp
    · exact (Finset.mem_singleton.mp h) ▸ hr
  have hind := YangMills.TwoThreads.log_primes_independent {p, r} hS
    (fun q => if q = p then m * f * a else if q = r then -(n * e * c) else 0) (by
      rw [Finset.sum_pair hpr]; simp [Ne.symm hpr]; push_cast at hrel ⊢; linarith)
  have h1 : m * f * a = 0 := by
    have := hind p (by simp); rwa [if_pos rfl] at this
  have h2 : -(n * e * c) = 0 := by
    have := hind r (by simp); rwa [if_neg (Ne.symm hpr), if_pos rfl] at this
  have hf0 : (f : ℤ) ≠ 0 := by exact_mod_cast hf.ne'
  have ha0 : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  have he0 : (e : ℤ) ≠ 0 := by exact_mod_cast he.ne'
  have hc0 : (c : ℤ) ≠ 0 := by exact_mod_cast hc.ne'
  refine ⟨?_, ?_⟩
  · rcases mul_eq_zero.mp h1 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact h
      · exact absurd h hf0
    · exact absurd h ha0
  · have h2' : n * e * c = 0 := by omega
    rcases mul_eq_zero.mp h2' with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact h
      · exact absurd h he0
    · exact absurd h hc0

/-! ## The mechanism -/

/-- **Two scale relations force constancy** (the `O(3)` paper's elementary uniqueness mechanism, on `ℝ`). A continuous
family `G` with periods `γ ≠ 0` and `d`, and a positive length scaling by `L` across `γ` and by `b` across `d` with
`log L`, `log b` independent, is constant. -/
theorem const_of_two_scales {X : Type*} [TopologicalSpace X] [T2Space X] {G : ℝ → X} (hG : Continuous G)
    {ℓ : ℝ → ℝ} (hℓ : ∀ x, 0 < ℓ x) {γ d L b : ℝ} (hγ : γ ≠ 0)
    (hGγ : ∀ x, G (x + γ) = G x) (hGd : ∀ x, G (x + d) = G x)
    (hLγ : ∀ x, ℓ (x + γ) = L * ℓ x) (hbd : ∀ x, ℓ (x + d) = b * ℓ x)
    (hind : ∀ m n : ℤ, (m : ℝ) * Real.log L + n * Real.log b = 0 → m = 0 ∧ n = 0) :
    ∀ x y, G x = G y :=
  const_of_two_periods hG hGd hGγ (ratio_irrational_of_scales hℓ hγ hLγ hbd hind)

/-- **The paper's two scales.** `L = 2ᵏ` (`k ≥ 1`) and `b = 1/5` have independent logarithms. -/
theorem o3_scales_independent {k : ℕ} (hk : 0 < k) :
    ∀ m n : ℤ, (m : ℝ) * Real.log ((2 : ℝ) ^ k) + n * Real.log (5⁻¹ : ℝ) = 0 → m = 0 ∧ n = 0 :=
  independent_of_prime_powers Nat.prime_two (by norm_num : Nat.Prime 5) (by norm_num) (e := 1) (f := 1) one_pos one_pos
    hk one_pos (by push_cast; ring) (by norm_num)

/-- **The threads `2` and `3`.** One doubling (`L = 2`) against a block by a quaternion of norm `3` (`b = 1/√3`): the
logarithms are independent. -/
theorem two_three_scales_independent :
    ∀ m n : ℤ, (m : ℝ) * Real.log 2 + n * Real.log (Real.sqrt 3)⁻¹ = 0 → m = 0 ∧ n = 0 := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine independent_of_prime_powers Nat.prime_two Nat.prime_three (by norm_num) (e := 1) (f := 2) (a := 1) (c := 1)
    one_pos two_pos one_pos one_pos (by norm_num) ?_
  rw [inv_inv, Real.sq_sqrt (by norm_num)]
  norm_num

/-! ## The rotation -/

/-- **A rotation by an irrational fraction of a turn.** A continuous `2π`-periodic function invariant under a rotation
by `θ` with `θ/(2π)` irrational is constant. -/
theorem rotation_const {X : Type*} [TopologicalSpace X] [T2Space X] {f : ℝ → X} (hf : Continuous f)
    (hper : ∀ x, f (x + 2 * π) = f x) {θ : ℝ} (hθ : ∀ x, f (x + θ) = f x) (hirr : Irrational (θ / (2 * π))) :
    ∀ x y, f x = f y :=
  const_of_two_periods hf hθ hper hirr

/-- **`(3 ± 4i)ⁿ` is never `5ⁿ`** in `ℤ[i]` for `n ≥ 1`: the ring map to `ZMod 5` sending `i` to `2` (for `+4`) or to
`3` (for `−4`) takes `3 ± 4i` to `1` and `5` to `0`. -/
theorem gauss_pow_ne (n : ℕ) (hn : 0 < n) (s : ℤ) (hs : s = 4 ∨ s = -4) :
    (⟨3, s⟩ : GaussianInt) ^ n ≠ (5 : GaussianInt) ^ n := by
  intro h
  obtain ⟨r, hr, h1⟩ : ∃ r : ZMod 5, r * r = ((-1 : ℤ) : ZMod 5) ∧ ((3 : ℤ) : ZMod 5) + (s : ZMod 5) * r = 1 := by
    rcases hs with rfl | rfl
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
  have := congrArg (Zsqrtd.lift ⟨r, hr⟩) h
  rw [map_pow, map_pow, Zsqrtd.lift_apply_apply, Zsqrtd.lift_apply_apply] at this
  have h5 : (((5 : GaussianInt).re : ℤ) : ZMod 5) + (((5 : GaussianInt).im : ℤ) : ZMod 5) * r = 0 := by
    have : (5 : GaussianInt).re = 5 := rfl
    have h' : (5 : GaussianInt).im = 0 := rfl
    rw [this, h']; simp; decide
  simp only at this
  rw [h1, h5, one_pow, zero_pow hn.ne'] at this
  exact absurd this (by decide)

/-- **The 3-4-5 angle is not a rational multiple of `π`.** If `cos ϑ = 3/5` and `ϑ = (p/q) π`, then `e^{iϑ}` to the
power `2q` is `1`, so `(3 ± 4i)^{2q} = 5^{2q}` in `ℤ[i]`, which `gauss_pow_ne` forbids. (The paper argues by algebraic
integers: `2 cos ϑ = 6/5` is not one.) -/
theorem three_four_five_irrational {θ : ℝ} (hc : Real.cos θ = 3 / 5) : Irrational (θ / π) := by
  rintro ⟨q, hq⟩
  have hπ : π ≠ 0 := Real.pi_ne_zero
  set n : ℕ := 2 * q.den with hn
  have hn0 : 0 < n := by positivity
  have hθ : θ = (q : ℝ) * π := by field_simp at hq ⊢; linarith
  have hexp : Complex.exp (θ * I) ^ n = 1 := by
    rw [← Complex.exp_nat_mul]
    have : (n : ℂ) * (θ * I) = (q.num : ℂ) * (2 * π * I) := by
      rw [hθ, hn]; push_cast
      rw [Rat.cast_def]
      have hd : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.den_nz
      field_simp
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  have hs2 : Real.sin θ ^ 2 = (4 / 5) ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  have hs : Real.sin θ = 4 / 5 ∨ Real.sin θ = -(4 / 5) := sq_eq_sq_iff_eq_or_eq_neg.mp hs2
  obtain ⟨s, hs4, hz⟩ : ∃ s : ℤ, (s = 4 ∨ s = -4) ∧
      (5 : ℂ) * Complex.exp (θ * I) = ((⟨3, s⟩ : GaussianInt) : ℂ) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc]
    rcases hs with h | h
    · refine ⟨4, Or.inl rfl, ?_⟩
      rw [h, GaussianInt.toComplex_def]; push_cast; ring
    · refine ⟨-4, Or.inr rfl, ?_⟩
      rw [h, GaussianInt.toComplex_def]; push_cast; ring
  apply gauss_pow_ne n hn0 s hs4
  apply GaussianInt.toComplex_injective
  simp only [map_pow, map_ofNat]
  rw [← hz, mul_pow, hexp, mul_one]

/-- **The paper's rotation step.** A continuous `2π`-periodic function invariant under the rotation by `ϑ`,
`cos ϑ = 3/5`, is constant: the powers of that rotation are dense in the circle. -/
theorem invariant_of_three_four_five {X : Type*} [TopologicalSpace X] [T2Space X] {f : ℝ → X} (hf : Continuous f)
    (hper : ∀ x, f (x + 2 * π) = f x) {θ : ℝ} (hc : Real.cos θ = 3 / 5) (hθ : ∀ x, f (x + θ) = f x) :
    ∀ x y, f x = f y := by
  refine rotation_const hf hper hθ ?_
  have h := three_four_five_irrational hc
  have : θ / (2 * π) = (θ / π) / (2 : ℕ) := by push_cast; ring
  rw [this]
  exact h.div_natCast two_ne_zero

end YangMills.TwoScales
