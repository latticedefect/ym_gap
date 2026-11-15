import Mathlib
import Definitions.Def_RH_Golden_Chi5

/-!
# The golden field's photon: `Res_{s=1} ζ_{ℚ(√5)} = 2 log φ / √5`

Tom: "Yes, prove it" (after `KnotsPrimes` §C: the golden orbit's local weight is `1`).

`K = QuadraticAlgebra ℚ 1 1` is `ℚ(ω)`, `ω² = 1 + ω`. Mathlib's analytic class number formula
(`NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT`) gives the residue
`2^{r₁} (2π)^{r₂} R h / (w √|D|)`; §1 computes every term for `K` (`residue`).

§2–§7 (Tom: "Yes, prove it", for `ζ_{ℚ(√5)} = ζ · L(χ₅)`): `𝓞 K ≅ ℤ[ω]`; the primes above `p` (split, inert, and `5`
ramified) and the number `c(n)` of ideals of norm `n` (`c_split`, `c_inert`, `c_ram`, `c_mul`); the splitting law from
quadratic reciprocity (`chi5_of_root`); `c = 1 ⋆ χ₅` (`cAF_eq`); `dedekindZeta K s = ζ(s) L(s, χ₅)` for `Re s > 1`
(`dedekindZeta_eq`), with `χ₅` the repository's `RH.Golden.chi5`; and `L(1, χ₅) = 2 log φ / √5` (`LFunction_chi5_one`).

Intake (not built). Compile: `lake env lean intake/raw/plans_2026-11-08/golden_residue/GoldenResidue.lean`.
-/

namespace RH.GoldenResidue

open NumberField QuadraticAlgebra

/-- `x² = 1 + x` has no rational root. -/
theorem no_rat_root : ∀ r : ℚ, r ^ 2 ≠ 1 + 1 * r := by
  intro r h
  have hr : ((r : ℝ) - Real.goldenRatio) * ((r : ℝ) - Real.goldenConj) = 0 := by
    have h' : (r : ℝ) ^ 2 = 1 + r := by exact_mod_cast (by simpa using h : r ^ 2 = 1 + r)
    have := Real.goldenRatio_add_goldenConj
    have := Real.goldenRatio_mul_goldenConj
    nlinarith
  rcases mul_eq_zero.mp hr with h1 | h1
  · exact Real.goldenRatio_irrational ⟨r, by linarith⟩
  · exact Real.goldenConj_irrational ⟨r, by linarith⟩

instance : Fact (∀ r : ℚ, r ^ 2 ≠ 1 + 1 * r) := ⟨no_rat_root⟩

/-- The golden field `ℚ(√5) = ℚ(ω)`, `ω² = 1 + ω`. -/
abbrev K := QuadraticAlgebra ℚ 1 1

instance : NumberField K where

theorem finrank_K : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two 1 1

/-! ## Trace and norm -/

theorem mk_eq (x : K) : x = algebraMap ℚ K x.re + x.im • (ω : K) := by
  ext <;> simp

theorem trace_one : Algebra.trace ℚ K 1 = 2 := by
  rw [show (1 : K) = algebraMap ℚ K 1 by simp, Algebra.trace_algebraMap, finrank_K]; norm_num

theorem trace_omega : Algebra.trace ℚ K ω = 1 := by
  rw [Algebra.trace_eq_matrix_trace (QuadraticAlgebra.basis (1 : ℚ) 1), Matrix.trace_fin_two]
  simp [Algebra.leftMulMatrix_eq_repr_mul, QuadraticAlgebra.basis]

theorem trace_eq (x : K) : Algebra.trace ℚ K x = 2 * x.re + x.im := by
  conv_lhs => rw [mk_eq x]
  rw [map_add, Algebra.trace_algebraMap, finrank_K, map_smul, trace_omega]
  simp

theorem norm_eq (x : K) : Algebra.norm ℚ x = x.re * x.re + x.re * x.im - x.im * x.im := by
  rw [Algebra.norm_apply]
  have h2 : Algebra.lmul ℚ K x = DistribSMul.toLinearMap ℚ K x :=
    LinearMap.ext fun y => by simp [smul_eq_mul]
  rw [h2, QuadraticAlgebra.det_toLinearMap_eq_norm, QuadraticAlgebra.norm_def]
  ring

/-! ## The ring of integers is `ℤ[ω]` -/

theorem rat_isIntegral_iff (q : ℚ) : IsIntegral ℤ q ↔ ∃ z : ℤ, q = z := by
  rw [IsIntegrallyClosed.isIntegral_iff]
  exact ⟨fun ⟨y, hy⟩ => ⟨y, by rw [← hy]; simp⟩, fun ⟨z, hz⟩ => ⟨z, by rw [hz]; simp⟩⟩

theorem int_of_sq_int {r : ℚ} {k : ℤ} (h : r ^ 2 = k) : ∃ z : ℤ, r = z := by
  rw [← rat_isIntegral_iff]
  refine ⟨Polynomial.X ^ 2 - Polynomial.C k, ?_, ?_⟩
  · exact Polynomial.monic_X_pow_sub_C _ (by norm_num)
  · rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, h]
    simp

theorem omega_isIntegral : IsIntegral ℤ (ω : K) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.X - 1, ?_, ?_⟩
  · have : (Polynomial.X ^ 2 - Polynomial.X - 1 : Polynomial ℤ) = Polynomial.X ^ 2 - (Polynomial.X + 1) := by ring
    rw [this]
    exact Polynomial.monic_X_pow_sub (by
      rw [show (Polynomial.X + 1 : Polynomial ℤ) = Polynomial.X + Polynomial.C 1 by simp,
        Polynomial.degree_X_add_C]; norm_num)
  · have h := QuadraticAlgebra.omega_mul_omega_eq_add (R := ℚ) (a := 1) (b := 1)
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one]
    rw [sq, h]
    simp

theorem isIntegral_iff (x : K) :
    IsIntegral ℤ x ↔ (∃ m : ℤ, x.re = m) ∧ (∃ n : ℤ, x.im = n) := by
  constructor
  · intro hx
    obtain ⟨t, ht⟩ := (rat_isIntegral_iff _).mp (Algebra.isIntegral_trace (L := ℚ) hx)
    obtain ⟨n, hn⟩ := (rat_isIntegral_iff _).mp (Algebra.isIntegral_norm ℚ hx)
    rw [trace_eq] at ht
    rw [norm_eq] at hn
    -- `(5 im)² = 5 (t² − 4n)`
    obtain ⟨c, hc⟩ := int_of_sq_int (r := 5 * x.im) (k := 5 * (t ^ 2 - 4 * n)) (by
      push_cast; rw [← ht, ← hn]; ring)
    have h5 : (5 : ℤ) ∣ c := by
      have hc2 : c ^ 2 = 5 * (t ^ 2 - 4 * n) := by
        have : ((c : ℚ)) ^ 2 = 5 * (t ^ 2 - 4 * n) := by
          rw [← hc]; rw [← ht, ← hn]; ring
        exact_mod_cast this
      have hp : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
      exact hp.dvd_of_dvd_pow (n := 2) ⟨_, hc2⟩
    obtain ⟨e, he⟩ := h5
    have him : x.im = e := by
      have : (5 : ℚ) * x.im = 5 * e := by rw [hc, he]; push_cast; ring
      linarith
    -- `u = 2 re` is an even integer
    set u : ℤ := t - e with hu
    have hu2 : (u : ℚ) = 2 * x.re := by rw [hu]; push_cast; rw [← ht, him]; ring
    have heven : Even (u ^ 2) := by
      refine ⟨2 * n - u * e + 2 * e ^ 2, ?_⟩
      have : ((u : ℚ)) ^ 2 = 2 * n - u * e + 2 * e ^ 2 + (2 * n - u * e + 2 * e ^ 2) := by
        rw [hu2, ← hn, ← him]; ring
      exact_mod_cast this
    obtain ⟨v, hv⟩ := (Int.even_pow.mp heven).1
    refine ⟨⟨v, ?_⟩, ⟨e, him⟩⟩
    have : (2 : ℚ) * x.re = 2 * v := by rw [← hu2, hv]; push_cast; ring
    linarith
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    have hx : x = (m : K) + (n : K) * ω := by
      ext <;> simp [hm, hn]
    rw [hx]
    have h1 : IsIntegral ℤ (m : K) := by
      simpa using (isIntegral_algebraMap (R := ℤ) (A := K) (x := m))
    have h2 : IsIntegral ℤ (n : K) := by
      simpa using (isIntegral_algebraMap (R := ℤ) (A := K) (x := n))
    exact h1.add (h2.mul omega_isIntegral)

/-! ## The two real places -/

theorem gold_rel : Real.goldenRatio * Real.goldenRatio = (1 : ℚ) • (1 : ℝ) + (1 : ℚ) • Real.goldenRatio := by
  simp only [one_smul]; nlinarith [Real.goldenRatio_sq]

theorem conj_rel : Real.goldenConj * Real.goldenConj = (1 : ℚ) • (1 : ℝ) + (1 : ℚ) • Real.goldenConj := by
  simp only [one_smul]; nlinarith [Real.goldenConj_sq]

/-- `ω ↦ φ`. -/
noncomputable def σp : K →ₐ[ℚ] ℝ := QuadraticAlgebra.lift ⟨Real.goldenRatio, gold_rel⟩

/-- `ω ↦ ψ = 1 − φ`. -/
noncomputable def σm : K →ₐ[ℚ] ℝ := QuadraticAlgebra.lift ⟨Real.goldenConj, conj_rel⟩

theorem σp_apply (x : K) : σp x = x.re + x.im * Real.goldenRatio := by
  show x.re • (1 : ℝ) + x.im • Real.goldenRatio = _
  simp [Algebra.smul_def]

theorem σm_apply (x : K) : σm x = x.re + x.im * Real.goldenConj := by
  show x.re • (1 : ℝ) + x.im • Real.goldenConj = _
  simp [Algebra.smul_def]

/-- `σ₊(x) σ₋(x)` is the norm. -/
theorem σp_mul_σm (x : K) : σp x * σm x = ((x.re * x.re + x.re * x.im - x.im * x.im : ℚ) : ℝ) := by
  rw [σp_apply, σm_apply]
  have h1 := Real.goldenRatio_add_goldenConj
  have h2 := Real.goldenRatio_mul_goldenConj
  push_cast
  linear_combination (x.im : ℝ) * (x.re : ℝ) * h1 + (x.im : ℝ) ^ 2 * h2

/-- The complex embedding through `σ₊`. -/
noncomputable def ep : K →+* ℂ := (algebraMap ℝ ℂ).comp (σp : K →+* ℝ)

/-- The complex embedding through `σ₋`. -/
noncomputable def em : K →+* ℂ := (algebraMap ℝ ℂ).comp (σm : K →+* ℝ)

theorem ep_isReal : ComplexEmbedding.IsReal ep := by
  rw [ComplexEmbedding.isReal_iff]; ext x; simp [ep]

theorem em_isReal : ComplexEmbedding.IsReal em := by
  rw [ComplexEmbedding.isReal_iff]; ext x; simp [em]

/-- The place `|σ₊(·)|`. -/
noncomputable def wp : InfinitePlace K := InfinitePlace.mk ep

/-- The place `|σ₋(·)|`. -/
noncomputable def wm : InfinitePlace K := InfinitePlace.mk em

theorem wp_apply (x : K) : wp x = |σp x| := by
  simp [wp, InfinitePlace.apply, ep]

theorem wm_apply (x : K) : wm x = |σm x| := by
  simp [wm, InfinitePlace.apply, em]

theorem wp_isReal : InfinitePlace.IsReal wp := ⟨ep, ep_isReal, rfl⟩

theorem wm_isReal : InfinitePlace.IsReal wm := ⟨em, em_isReal, rfl⟩

theorem wp_ne_wm : wp ≠ wm := by
  intro h
  have h1 := congrArg (fun w : InfinitePlace K => w ω) h
  simp only [wp_apply, wm_apply, σp_apply, σm_apply] at h1
  simp at h1
  rw [abs_of_pos Real.goldenRatio_pos, abs_of_neg Real.goldenConj_neg] at h1
  have := Real.goldenRatio_add_goldenConj
  have := Real.one_lt_goldenRatio
  linarith

theorem nrRealPlaces_K : InfinitePlace.nrRealPlaces K = 2 := by
  have hle : 2 ≤ InfinitePlace.nrRealPlaces K := by
    classical
    have : ({⟨wp, wp_isReal⟩, ⟨wm, wm_isReal⟩} : Finset {w : InfinitePlace K // InfinitePlace.IsReal w}).card = 2 :=
      Finset.card_pair (by intro h; exact wp_ne_wm (congrArg Subtype.val h))
    rw [← this]; exact Finset.card_le_univ _
  have := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [finrank_K] at this
  omega

theorem nrComplexPlaces_K : InfinitePlace.nrComplexPlaces K = 0 := by
  have := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [finrank_K, nrRealPlaces_K] at this
  omega

theorem place_eq (w : InfinitePlace K) : w = wp ∨ w = wm := by
  classical
  have hcard : Fintype.card (InfinitePlace K) = 2 := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, nrRealPlaces_K, nrComplexPlaces_K]
  by_contra! h
  have : ({w, wp, wm} : Finset (InfinitePlace K)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h.1, h.2]), Finset.card_pair wp_ne_wm]
  have := Finset.card_le_univ ({w, wp, wm} : Finset (InfinitePlace K))
  omega

/-! ## The basis `{1, ω}` of `𝓞 K`, the discriminant `5`, the class number `1` -/

/-- `ω` as an algebraic integer. -/
noncomputable def ω' : 𝓞 K := ⟨ω, omega_isIntegral⟩

@[simp] theorem coe_ω' : ((ω' : 𝓞 K) : K) = ω := rfl

theorem coe_mem (x : 𝓞 K) : (∃ m : ℤ, (x : K).re = m) ∧ ∃ n : ℤ, (x : K).im = n :=
  (isIntegral_iff _).mp (RingOfIntegers.isIntegral_coe x)

theorem li : LinearIndependent ℤ ![(1 : 𝓞 K), ω'] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h1 := congrArg (fun z : 𝓞 K => (z : K)) h
  simp only [map_add, map_zsmul, map_one, map_zero] at h1
  have hre := congrArg QuadraticAlgebra.re h1
  have him := congrArg QuadraticAlgebra.im h1
  simp at hre him
  exact ⟨by exact_mod_cast hre, by exact_mod_cast him⟩

theorem sp : ⊤ ≤ Submodule.span ℤ (Set.range ![(1 : 𝓞 K), ω']) := by
  intro x _
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := coe_mem x
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨![m, n], ?_⟩
  rw [Fin.sum_univ_two]
  apply RingOfIntegers.ext
  ext <;> simp [hm, hn]

/-- The integral basis `{1, ω}`. -/
noncomputable def bZ : Module.Basis (Fin 2) ℤ (𝓞 K) := Module.Basis.mk li sp

theorem bZ_apply (i : Fin 2) : bZ i = ![(1 : 𝓞 K), ω'] i := by
  simp [bZ]

theorem discr_K : NumberField.discr K = 5 := by
  apply (algebraMap ℤ ℚ).injective_int
  rw [← NumberField.discr_eq_discr K bZ, ← Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) K]
  have hb : ⇑(bZ.localizationLocalization ℚ (nonZeroDivisors ℤ) K) = ![(1 : K), ω] := by
    ext i : 1
    fin_cases i <;> simp [Module.Basis.localizationLocalization_apply, bZ_apply]
  rw [hb, Algebra.discr_def, Matrix.det_fin_two]
  simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, trace_eq]
  norm_num

theorem classNumber_K : NumberField.classNumber K = 1 := by
  rw [NumberField.classNumber_eq_one_iff]
  apply RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
  rw [discr_K, nrComplexPlaces_K, finrank_K]
  norm_num

/-! ## Roots of unity: `±1` -/

set_option backward.isDefEq.respectTransparency false in
theorem torsion_pm_one (x : Units.torsion K) : (x : (𝓞 K)ˣ) = 1 ∨ (x : (𝓞 K)ˣ) = -1 := by
  by_cases! hc : 2 < orderOf (x : (𝓞 K)ˣ)
  · rw [← orderOf_units, ← orderOf_submonoid] at hc
    have := InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hc (IsPrimitiveRoot.orderOf (x.1 : K))
    rw [nrRealPlaces_K] at this
    omega
  · interval_cases hi : orderOf (x : (𝓞 K)ˣ)
    · linarith [orderOf_pos_iff.2 ((CommGroup.mem_torsion x.1).1 x.2)]
    · exact Or.intro_left _ (orderOf_eq_one_iff.1 hi)
    · rw [← orderOf_units, CharP.orderOf_eq_two_iff 0 (by decide)] at hi
      simp [← Units.val_inj, ← Units.val_inj, Units.val_neg, Units.val_one, hi]

theorem torsionOrder_K : Units.torsionOrder K = 2 := by
  classical
  let := Fintype.ofFinite (Units.torsion K)
  rw [Units.torsionOrder, Nat.card_eq_fintype_card]
  refine (Finset.card_eq_two.2 ⟨1, ⟨-1, neg_one_mem_torsion⟩,
    by simp [← Subtype.coe_ne_coe], Finset.ext fun x ↦ ⟨fun _ ↦ ?_, fun _ ↦ Finset.mem_univ _⟩⟩)
  rw [Finset.mem_insert, Finset.mem_singleton, ← Subtype.val_inj, ← Subtype.val_inj]
  exact torsion_pm_one x

/-! ## The units are `±φⁿ` -/

/-- `ω` is a unit: `ω (ω − 1) = 1`. -/
noncomputable def φu : (𝓞 K)ˣ where
  val := ω'
  inv := ω' - 1
  val_inv := by
    apply RingOfIntegers.ext
    simp only [map_mul, map_sub, map_one, coe_ω']
    ext <;> simp
  inv_val := by
    apply RingOfIntegers.ext
    simp only [map_mul, map_sub, map_one, coe_ω']
    ext <;> simp

theorem σp_φu : σp ((φu : 𝓞 K) : K) = Real.goldenRatio := by
  show σp (ω : K) = _
  rw [σp_apply]; simp

/-- For `z ∈ 𝓞 K`, `σ₊(z) σ₋(z)` is an integer. -/
theorem norm_int (z : 𝓞 K) : ∃ N : ℤ, σp (z : K) * σm (z : K) = N := by
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := coe_mem z
  refine ⟨m * m + m * n - n * n, ?_⟩
  rw [σp_mul_σm, hm, hn]; push_cast; ring

/-- A unit has `|σ₊ σ₋| = 1`. -/
theorem unit_norm (v : (𝓞 K)ˣ) : |σp ((v : 𝓞 K) : K) * σm ((v : 𝓞 K) : K)| = 1 := by
  obtain ⟨N, hN⟩ := norm_int (v : 𝓞 K)
  obtain ⟨N', hN'⟩ := norm_int ((v⁻¹ : (𝓞 K)ˣ) : 𝓞 K)
  have hvv : ((v : 𝓞 K) : K) * (((v⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hprod : (N : ℝ) * N' = 1 := by
    rw [← hN, ← hN']
    have h1 := congrArg σp hvv
    have h2 := congrArg σm hvv
    rw [map_mul, map_one] at h1 h2
    linear_combination (σm ((v : 𝓞 K) : K) * σm (((v⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K)) * h1 + h2
  have hZ : N * N' = 1 := by exact_mod_cast hprod
  rw [hN]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hZ with h | h <;> simp [h]

/-- A unit with `1 ≤ σ₊(y) < φ` is `1`. -/
theorem unit_eq_one_of_bounds (y : (𝓞 K)ˣ) (h1 : 1 ≤ σp ((y : 𝓞 K) : K))
    (h2 : σp ((y : 𝓞 K) : K) < Real.goldenRatio) : y = 1 := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := coe_mem (y : 𝓞 K)
  have hp : σp ((y : 𝓞 K) : K) = a + b * Real.goldenRatio := by rw [σp_apply, ha, hb]; push_cast; ring
  have hm : σm ((y : 𝓞 K) : K) = a + b * Real.goldenConj := by rw [σm_apply, ha, hb]; push_cast; ring
  have hn := unit_norm y
  rw [abs_mul, abs_of_pos (by linarith)] at hn
  have hσm : |σm ((y : 𝓞 K) : K)| ≤ 1 := by nlinarith [abs_nonneg (σm ((y : 𝓞 K) : K))]
  obtain ⟨hlo, hhi⟩ := abs_le.mp hσm
  have hs := Real.goldenRatio_sub_goldenConj
  have ha1 := Real.goldenRatio_add_goldenConj
  have hlt2 := Real.goldenRatio_lt_two
  have h5 : (2 : ℝ) < Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hdiff : (b : ℝ) * Real.sqrt 5 = σp ((y : 𝓞 K) : K) - σm ((y : 𝓞 K) : K) := by
    rw [hp, hm, ← hs]; ring
  have hb0 : (0 : ℝ) ≤ b := by
    by_contra hneg; rw [not_le] at hneg
    nlinarith
  have hb1 : (b : ℝ) < 2 := by nlinarith
  have hbZ : b = 0 ∨ b = 1 := by
    have : (0 : ℤ) ≤ b := by exact_mod_cast hb0
    have : b < 2 := by exact_mod_cast hb1
    omega
  apply Units.ext
  apply RingOfIntegers.ext
  rcases hbZ with rfl | rfl
  · -- `y = a` with `a² = 1`, `a ≥ 1`
    have hpa : σp ((y : 𝓞 K) : K) = a := by rw [hp]; simp
    have hma : σm ((y : 𝓞 K) : K) = a := by rw [hm]; simp
    have haa : (a : ℝ) * a = 1 := by
      have hn' := unit_norm y
      rw [hpa, hma] at hn'
      rw [abs_of_nonneg (by nlinarith)] at hn'
      exact hn'
    have ha1' : (a : ℝ) = 1 := by nlinarith [hpa ▸ h1]
    have : a = 1 := by exact_mod_cast ha1'
    ext <;> simp [ha, hb, this]
  · -- `b = 1`: `2a + 1 = σ₊ + σ₋ ∈ [0, 3)` forces `a = 0`, so `σ₊(y) = φ`
    have hsum : (2 * a + 1 : ℝ) = σp ((y : 𝓞 K) : K) + σm ((y : 𝓞 K) : K) := by
      rw [hp, hm]; push_cast; linear_combination ha1
    have hlo' : (0 : ℝ) ≤ 2 * a + 1 := by linarith
    have hhi' : (2 * a + 1 : ℝ) < 3 := by linarith
    have : a = 0 := by
      have : (0 : ℤ) ≤ 2 * a + 1 := by exact_mod_cast hlo'
      have : 2 * a + 1 < 3 := by exact_mod_cast hhi'
      omega
    subst this
    exfalso
    rw [hp] at h2
    simp at h2

/-- `σ₊` on units, as a group homomorphism to `ℝˣ`. -/
noncomputable def G : (𝓞 K)ˣ →* ℝˣ :=
  Units.map ((σp : K →+* ℝ).comp (algebraMap (𝓞 K) K)).toMonoidHom

theorem G_apply (v : (𝓞 K)ˣ) : ((G v : ℝˣ) : ℝ) = σp ((v : 𝓞 K) : K) := rfl

theorem G_φu : ((G φu : ℝˣ) : ℝ) = Real.goldenRatio := by rw [G_apply, σp_φu]

theorem G_neg (v : (𝓞 K)ˣ) : ((G (-v) : ℝˣ) : ℝ) = -((G v : ℝˣ) : ℝ) := by
  rw [G_apply, G_apply, Units.val_neg]
  show σp (algebraMap (𝓞 K) K (-(v : 𝓞 K))) = -σp (algebraMap (𝓞 K) K (v : 𝓞 K))
  rw [map_neg, map_neg]

theorem G_zpow (k : ℤ) : ((G (φu ^ k) : ℝˣ) : ℝ) = Real.goldenRatio ^ k := by
  rw [map_zpow, Units.val_zpow_eq_zpow_val, G_φu]

/-- Every unit of `𝓞 K` is `±φᵏ`. -/
theorem unit_eq (v : (𝓞 K)ˣ) : ∃ k : ℤ, v = φu ^ k ∨ v = -(φu ^ k) := by
  set s := ((G v : ℝˣ) : ℝ) with hs
  have hs0 : s ≠ 0 := (G v).ne_zero
  have ht : 0 < |s| := abs_pos.mpr hs0
  have hl : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hφ0 := Real.goldenRatio_pos
  set k : ℤ := ⌊Real.log |s| / Real.log Real.goldenRatio⌋ with hk
  have hk1 : (k : ℝ) * Real.log Real.goldenRatio ≤ Real.log |s| := by
    have := Int.floor_le (Real.log |s| / Real.log Real.goldenRatio)
    rw [← hk] at this
    rwa [le_div_iff₀ hl] at this
  have hk2 : Real.log |s| < ((k : ℝ) + 1) * Real.log Real.goldenRatio := by
    have := Int.lt_floor_add_one (Real.log |s| / Real.log Real.goldenRatio)
    rw [← hk] at this
    rwa [div_lt_iff₀ hl] at this
  have hlo : Real.goldenRatio ^ k ≤ |s| := by
    rw [← Real.log_le_log_iff (zpow_pos hφ0 _) ht, Real.log_zpow]; exact hk1
  have hhi : |s| < Real.goldenRatio ^ (k + 1) := by
    rw [← Real.log_lt_log_iff ht (zpow_pos hφ0 _), Real.log_zpow]; push_cast; exact hk2
  set y := v * φu ^ (-k) with hy
  have hGy : ((G y : ℝˣ) : ℝ) = s * Real.goldenRatio ^ (-k) := by
    rw [hy, map_mul, Units.val_mul, G_zpow]
  have hpos : 0 < Real.goldenRatio ^ (-k) := zpow_pos hφ0 _
  have hb1 : 1 ≤ |((G y : ℝˣ) : ℝ)| := by
    rw [hGy, abs_mul, abs_of_pos hpos]
    calc (1 : ℝ) = Real.goldenRatio ^ k * Real.goldenRatio ^ (-k) := by
          rw [← zpow_add₀ hφ0.ne']; simp
      _ ≤ |s| * Real.goldenRatio ^ (-k) := by gcongr
  have hb2 : |((G y : ℝˣ) : ℝ)| < Real.goldenRatio := by
    rw [hGy, abs_mul, abs_of_pos hpos]
    calc |s| * Real.goldenRatio ^ (-k) < Real.goldenRatio ^ (k + 1) * Real.goldenRatio ^ (-k) := by
          gcongr
      _ = Real.goldenRatio := by rw [← zpow_add₀ hφ0.ne']; simp
  have hvy : v = y * φu ^ k := by rw [hy, mul_assoc, ← zpow_add]; simp
  refine ⟨k, ?_⟩
  rcases le_or_gt 0 ((G y : ℝˣ) : ℝ) with hge | hlt
  · rw [abs_of_nonneg hge] at hb1 hb2
    have := unit_eq_one_of_bounds y (by rwa [← G_apply]) (by rwa [← G_apply])
    left; rw [hvy, this, one_mul]
  · rw [abs_of_neg hlt] at hb1 hb2
    have := unit_eq_one_of_bounds (-y) (by rw [← G_apply, G_neg]; exact hb1)
      (by rw [← G_apply, G_neg]; exact hb2)
    right
    have hy' : y = -1 := by rw [← neg_neg y, this]
    rw [hvy, hy', neg_one_mul]

/-! ## The regulator is `log φ` -/

/-- The family `(φ)` of rank `1`. -/
noncomputable def u : Fin (Units.rank K) → (𝓞 K)ˣ := fun _ => φu

theorem closure_sup_torsion : Subgroup.closure (Set.range u) ⊔ Units.torsion K = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hφ : φu ∈ Subgroup.closure (Set.range u) ⊔ Units.torsion K := by
    apply Subgroup.mem_sup_left
    apply Subgroup.subset_closure
    have : 0 < Units.rank K := by
      rw [Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, nrRealPlaces_K,
        nrComplexPlaces_K]; norm_num
    exact ⟨⟨0, this⟩, rfl⟩
  obtain ⟨k, h | h⟩ := unit_eq v
  · rw [h]; exact zpow_mem hφ k
  · rw [h, ← neg_one_mul]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_right neg_one_mem_torsion) (zpow_mem hφ k)

theorem rank_K : Units.rank K = 1 := by
  rw [Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, nrRealPlaces_K,
    nrComplexPlaces_K]

noncomputable instance : Unique {w : InfinitePlace K // w ≠ wm} where
  default := ⟨wp, wp_ne_wm⟩
  uniq := fun ⟨w, hw⟩ => by
    apply Subtype.ext
    rcases place_eq w with h | h
    · exact h
    · exact absurd h hw

theorem regOfFamily_u : Units.regOfFamily u = Real.log Real.goldenRatio := by
  classical
  have hc : Fintype.card {w : InfinitePlace K // w ≠ wm} = Fintype.card (Fin (Units.rank K)) := by
    rw [Fintype.card_unique, Fintype.card_fin, rank_K]
  rw [Units.regOfFamily_eq_det u wm (Fintype.equivOfCardEq hc), Matrix.det_unique]
  simp only [Matrix.of_apply]
  have hw : ((default : {w : InfinitePlace K // w ≠ wm}) : InfinitePlace K) = wp := rfl
  rw [hw, InfinitePlace.mult_isReal ⟨wp, wp_isReal⟩]
  simp only [u, wp_apply, Nat.cast_one, one_mul]
  rw [σp_φu, abs_of_pos Real.goldenRatio_pos, abs_of_pos (Real.log_pos Real.one_lt_goldenRatio)]

theorem regulator_K : Units.regulator K = Real.log Real.goldenRatio := by
  have h := Units.regOfFamily_div_regulator u
  rw [closure_sup_torsion, Subgroup.index_top, Nat.cast_one,
    div_eq_one_iff_eq (Units.regulator_ne_zero K)] at h
  rw [← h, regOfFamily_u]

/-! ## The residue -/

/-- **The golden photon.** `Res_{s=1} ζ_{ℚ(√5)} = 2 log φ / √5`. -/
theorem residue : dedekindZeta_residue K = 2 * Real.log Real.goldenRatio / Real.sqrt 5 := by
  rw [dedekindZeta_residue_def, nrRealPlaces_K, nrComplexPlaces_K, regulator_K, classNumber_K,
    torsionOrder_K, discr_K]
  norm_num
  ring

/-- The class number formula for `ℚ(√5)`: `(s − 1) ζ_{ℚ(√5)}(s) → 2 log φ / √5` as `s → 1⁺`. -/
theorem tendsto_residue :
    Filter.Tendsto (fun s : ℝ ↦ (s - 1) * dedekindZeta K s) (nhdsWithin 1 (Set.Ioi 1))
      (nhds ((2 * Real.log Real.goldenRatio / Real.sqrt 5 : ℝ) : ℂ)) := by
  rw [← residue]
  exact tendsto_sub_one_mul_dedekindZeta_nhdsGT K

end RH.GoldenResidue
namespace RH.GoldenResidue

open NumberField QuadraticAlgebra

/-! ## §2. `𝓞 K ≅ ℤ[ω]` and the reductions `𝓞 K → ℤ/p` -/

theorem ω'_rel : ω' * ω' = (1 : ℤ) • (1 : 𝓞 K) + (1 : ℤ) • ω' := by
  apply RingOfIntegers.ext
  simp only [map_mul, map_add, map_one, coe_ω', one_smul]
  ext <;> simp

/-- `ℤ[ω] → 𝓞 K`, `ω ↦ ω`. -/
noncomputable def ι : QuadraticAlgebra ℤ 1 1 →ₐ[ℤ] 𝓞 K := QuadraticAlgebra.lift ⟨ω', ω'_rel⟩

theorem coe_ι (z : QuadraticAlgebra ℤ 1 1) : ((ι z : 𝓞 K) : K) = ⟨(z.re : ℚ), (z.im : ℚ)⟩ := by
  show ((z.re • (1 : 𝓞 K) + z.im • ω' : 𝓞 K) : K) = _
  simp only [map_add, map_zsmul, map_one, coe_ω']
  ext <;> simp

theorem ι_bijective : Function.Bijective ι := by
  constructor
  · intro z w h
    have h1 := congrArg (fun x : 𝓞 K => (x : K)) h
    simp only [coe_ι] at h1
    have hre := congrArg QuadraticAlgebra.re h1
    have him := congrArg QuadraticAlgebra.im h1
    simp at hre him
    ext <;> assumption
  · intro x
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := coe_mem x
    refine ⟨⟨m, n⟩, RingOfIntegers.ext ?_⟩
    rw [coe_ι]; ext <;> simp [hm, hn]

/-- `𝓞 K ≃ ℤ[ω]`. -/
noncomputable def eZ : QuadraticAlgebra ℤ 1 1 ≃+* 𝓞 K := RingEquiv.ofBijective ι ι_bijective

theorem eZ_apply (z : QuadraticAlgebra ℤ 1 1) : eZ z = ι z := rfl

/-- The reduction `𝓞 K → ℤ/p`, `ω ↦ r`, for a root `r² = r + 1`. -/
noncomputable def red (p : ℕ) (r : ZMod p) (hr : r * r = (1 : ℤ) • 1 + (1 : ℤ) • r) : 𝓞 K →+* ZMod p :=
  ((QuadraticAlgebra.lift ⟨r, hr⟩ : QuadraticAlgebra ℤ 1 1 →ₐ[ℤ] ZMod p) : _ →+* ZMod p).comp
    (eZ.symm : 𝓞 K →+* QuadraticAlgebra ℤ 1 1)

theorem red_eZ (p : ℕ) (r : ZMod p) (hr) (z : QuadraticAlgebra ℤ 1 1) :
    red p r hr (eZ z) = (z.re : ZMod p) + (z.im : ZMod p) * r := by
  show (QuadraticAlgebra.lift ⟨r, hr⟩ : QuadraticAlgebra ℤ 1 1 →ₐ[ℤ] ZMod p) (eZ.symm (eZ z)) = _
  rw [RingEquiv.symm_apply_apply]
  show z.re • (1 : ZMod p) + z.im • r = _
  simp [zsmul_eq_mul]

theorem red_surjective (p : ℕ) (r : ZMod p) (hr) : Function.Surjective (red p r hr) := by
  intro a
  refine ⟨eZ ⟨(a.cast : ℤ), 0⟩, ?_⟩
  rw [red_eZ]; simp

/-- Every ring hom `𝓞 K → ℤ/p` is a reduction `ω ↦ r`. -/
theorem eq_red (p : ℕ) (ψ : 𝓞 K →+* ZMod p) :
    ∃ r hr, ψ = red p r hr := by
  refine ⟨ψ ω', ?_, ?_⟩
  · have := congrArg ψ ω'_rel
    simpa [map_add, map_mul, map_zsmul] using this
  · apply RingHom.ext
    intro x
    obtain ⟨z, rfl⟩ := eZ.surjective x
    rw [red_eZ]
    have hz : eZ z = (z.re : 𝓞 K) + (z.im : 𝓞 K) * ω' := by
      apply RingOfIntegers.ext
      rw [eZ_apply, coe_ι]
      simp only [map_add, map_mul, map_intCast, coe_ω']
      ext <;> simp
    rw [hz, map_add, map_mul, map_intCast, map_intCast]

/-! ## §3. Ideals: norms, the primes above `p` -/

/-- Two nested ideals of the same nonzero norm are equal. -/
theorem eq_of_le_of_absNorm_eq {I J : Ideal (𝓞 K)} (h : I ≤ J) (hn : Ideal.absNorm I = Ideal.absNorm J)
    (h0 : Ideal.absNorm I ≠ 0) : I = J := by
  apply le_antisymm h
  have h1 := AddSubgroup.relIndex_mul_index (H := I.toAddSubgroup) (K := J.toAddSubgroup) h
  rw [← Ideal.absNorm_eq_index, ← Ideal.absNorm_eq_index, ← hn] at h1
  have h2 : I.toAddSubgroup.relIndex J.toAddSubgroup = 1 := by
    have := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h0) (h1.trans (one_mul _).symm)
    exact this
  exact (AddSubgroup.relIndex_eq_one.mp h2 : J.toAddSubgroup ≤ I.toAddSubgroup)

theorem absNorm_span_nat (p : ℕ) : Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ 2 := by
  rw [Ideal.absNorm_span_singleton]
  have : ((p : 𝓞 K)) = algebraMap ℤ (𝓞 K) (p : ℤ) := by simp
  rw [this, Algebra.norm_algebraMap, RingOfIntegers.rank, finrank_K]
  simp

/-- The kernel of a reduction. -/
noncomputable def P (p : ℕ) (r : ZMod p) (hr : r * r = (1 : ℤ) • 1 + (1 : ℤ) • r) : Ideal (𝓞 K) :=
  RingHom.ker (red p r hr)

theorem absNorm_P (p : ℕ) [Fact p.Prime] (r : ZMod p) (hr) : Ideal.absNorm (P p r hr) = p := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, P,
    Nat.card_congr (RingHom.quotientKerEquivOfSurjective (red_surjective p r hr)).toEquiv, Nat.card_zmod]

theorem P_isMaximal (p : ℕ) [Fact p.Prime] (r : ZMod p) (hr) : (P p r hr).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (red_surjective p r hr)

theorem mem_P (p : ℕ) (r : ZMod p) (hr) (x : 𝓞 K) : x ∈ P p r hr ↔ red p r hr x = 0 := RingHom.mem_ker

/-- A maximal ideal of norm `p` is a reduction kernel. -/
theorem eq_P_of_absNorm (p : ℕ) [hp : Fact p.Prime] (M : Ideal (𝓞 K)) [M.IsMaximal]
    (hM : Ideal.absNorm M = p) : ∃ r hr, M = P p r hr := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hM
  have : Finite (𝓞 K ⧸ M) := Nat.finite_of_card_ne_zero (by rw [hM]; exact hp.out.ne_zero)
  let := Fintype.ofFinite (𝓞 K ⧸ M)
  let e := ZMod.ringEquivOfPrime (𝓞 K ⧸ M) hp.out (by rw [← Nat.card_eq_fintype_card, hM])
  obtain ⟨r, hr, hψ⟩ := eq_red p ((e.symm : (𝓞 K ⧸ M) →+* ZMod p).comp (Ideal.Quotient.mk M))
  refine ⟨r, hr, ?_⟩
  rw [P, ← hψ, RingHom.ker_comp_of_injective _ e.symm.injective, Ideal.mk_ker]

theorem root_cases (p : ℕ) [Fact p.Prime] (r s : ZMod p) (hr : r * r = (1 : ℤ) • 1 + (1 : ℤ) • r)
    (hs : s * s = (1 : ℤ) • 1 + (1 : ℤ) • s) : s = r ∨ s = 1 - r := by
  have h : (s - r) * (s - (1 - r)) = 0 := by
    simp only [one_smul] at hr hs
    linear_combination hs - hr
  rcases mul_eq_zero.mp h with h | h
  · left; exact sub_eq_zero.mp h
  · right; exact sub_eq_zero.mp h

theorem other_root (p : ℕ) (r : ZMod p) (hr : r * r = (1 : ℤ) • 1 + (1 : ℤ) • r) :
    (1 - r) * (1 - r) = (1 : ℤ) • 1 + (1 : ℤ) • (1 - r) := by
  simp only [one_smul] at hr ⊢
  linear_combination hr

/-- A maximal ideal containing `p` has norm `p` or `p²`. -/
theorem absNorm_of_mem (p : ℕ) [hp : Fact p.Prime] (M : Ideal (𝓞 K)) [hM : M.IsMaximal]
    (hpM : (p : 𝓞 K) ∈ M) : Ideal.absNorm M = p ∨ Ideal.absNorm M = p ^ 2 := by
  have hle : Ideal.span {(p : 𝓞 K)} ≤ M := (Ideal.span_singleton_le_iff_mem M).mpr hpM
  have hd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [absNorm_span_nat] at hd
  obtain ⟨i, hi, hiM⟩ := (Nat.dvd_prime_pow hp.out).mp hd
  have h1 : Ideal.absNorm M ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact hM.ne_top
  interval_cases i
  · simp at hiM; exact absurd hiM hM.ne_top
  · left; simpa using hiM
  · right; exact hiM

/-- A maximal ideal containing `p` with norm `p²` is `(p)`. -/
theorem eq_span_of_absNorm_sq (p : ℕ) [hp : Fact p.Prime] (M : Ideal (𝓞 K))
    (hpM : (p : 𝓞 K) ∈ M) (h : Ideal.absNorm M = p ^ 2) : M = Ideal.span {(p : 𝓞 K)} := by
  have hle : Ideal.span {(p : 𝓞 K)} ≤ M := (Ideal.span_singleton_le_iff_mem M).mpr hpM
  refine (eq_of_le_of_absNorm_eq hle (by rw [absNorm_span_nat, h]) ?_).symm
  rw [absNorm_span_nat]; exact pow_ne_zero _ hp.out.ne_zero

/-! ## §4. Counting ideals of a given norm -/

/-- The ideals of norm `n`. -/
def S (n : ℕ) : Set (Ideal (𝓞 K)) := {I | Ideal.absNorm I = n}

theorem S_finite (n : ℕ) : (S n).Finite := Ideal.finite_setOf_absNorm_eq n

/-- The number of ideals of norm `n` (the coefficient of `dedekindZeta K`). -/
noncomputable def c (n : ℕ) : ℕ := Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

theorem c_eq_ncard (n : ℕ) : c n = (S n).ncard := by
  rw [c, ← Nat.card_coe_set_eq]; rfl

theorem c_one : c 1 = 1 := by
  rw [c_eq_ncard, Set.ncard_eq_one]
  exact ⟨⊤, by ext I; simp [S, Ideal.absNorm_eq_one_iff]⟩

/-- Ideals of norm `q m` inside `P` (norm `q > 0`) are `P` times ideals of norm `m`. -/
theorem ncard_le (Q : Ideal (𝓞 K)) {q : ℕ} (hQ : Ideal.absNorm Q = q) (hq : 0 < q) (m : ℕ) :
    {I | I ∈ S (q * m) ∧ I ≤ Q}.ncard = (S m).ncard := by
  have hQ0 : Q ≠ ⊥ := by
    intro h; rw [h, Ideal.absNorm_bot] at hQ; omega
  have himg : {I | I ∈ S (q * m) ∧ I ≤ Q} = (fun J => Q * J) '' S m := by
    ext I
    simp only [S, Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨hI, hle⟩
      obtain ⟨J, rfl⟩ := Ideal.dvd_iff_le.mpr hle
      refine ⟨J, ?_, rfl⟩
      rw [map_mul, hQ] at hI
      exact Nat.eq_of_mul_eq_mul_left hq hI
    · rintro ⟨J, hJ, rfl⟩
      exact ⟨by rw [map_mul, hQ, hJ], Ideal.mul_le_right⟩
  rw [himg, Set.ncard_image_of_injective _ (fun J J' h => mul_left_cancel₀ hQ0 h)]

/-- An ideal of norm `pᵏ`, `k ≥ 1`, lies in a maximal ideal containing `p`. -/
theorem exists_maximal (p : ℕ) [hp : Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) (I : Ideal (𝓞 K))
    (hI : Ideal.absNorm I = p ^ k) : ∃ M : Ideal (𝓞 K), M.IsMaximal ∧ I ≤ M ∧ (p : 𝓞 K) ∈ M := by
  have hne : I ≠ ⊤ := by
    intro h; rw [h, Ideal.absNorm_top] at hI
    have := Nat.one_lt_pow (by omega : k ≠ 0) hp.out.one_lt
    omega
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hne
  refine ⟨M, hM, hIM, ?_⟩
  have hmem : ((p ^ k : ℕ) : 𝓞 K) ∈ M := hIM (by rw [← hI]; exact Ideal.absNorm_mem I)
  push_cast at hmem
  exact hM.isPrime.mem_of_pow_mem k hmem

/-- `p` lies in the kernel of every reduction mod `p`. -/
theorem natCast_mem_P (p : ℕ) (r : ZMod p) (hr) : (p : 𝓞 K) ∈ P p r hr := by
  rw [mem_P, map_natCast, ZMod.natCast_self]

theorem sep_eq_of_forall {n : ℕ} {Q : Ideal (𝓞 K)} (h : ∀ I ∈ S n, I ≤ Q) :
    {I | I ∈ S n ∧ I ≤ Q} = S n :=
  Set.ext fun I => ⟨fun h' => h'.1, fun h' => ⟨h', h I h'⟩⟩

theorem not_le_span_of_absNorm_eq (p : ℕ) [hp : Fact p.Prime] (I : Ideal (𝓞 K))
    (hI : Ideal.absNorm I = p) : ¬ I ≤ Ideal.span {(p : 𝓞 K)} := by
  intro hle
  have hd : p ^ 2 ∣ p := by
    have h := Ideal.absNorm_dvd_absNorm_of_le hle
    rwa [absNorm_span_nat, hI] at h
  have := Nat.le_of_dvd hp.out.pos hd
  have h2 := hp.out.two_le
  nlinarith

/-! ### Inert primes: no root of `x² = 1 + x` -/

theorem maximal_inert (p : ℕ) [Fact p.Prime] (hno : ∀ r : ZMod p, r * r ≠ (1 : ℤ) • 1 + (1 : ℤ) • r)
    (M : Ideal (𝓞 K)) [M.IsMaximal] (hpM : (p : 𝓞 K) ∈ M) : M = Ideal.span {(p : 𝓞 K)} := by
  rcases absNorm_of_mem p M hpM with h | h
  · obtain ⟨r, hr, -⟩ := eq_P_of_absNorm p M h
    exact absurd hr (hno r)
  · exact eq_span_of_absNorm_sq p M hpM h

theorem c_inert (p : ℕ) [hp : Fact p.Prime] (hno : ∀ r : ZMod p, r * r ≠ (1 : ℤ) • 1 + (1 : ℤ) • r)
    (k : ℕ) : c (p ^ k) = if Even k then 1 else 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  have hall : ∀ k, 1 ≤ k → ∀ I ∈ S (p ^ k), I ≤ Ideal.span {(p : 𝓞 K)} := by
    intro k hk I hI
    obtain ⟨M, hM, hIM, hpM⟩ := exists_maximal p hk I hI
    rwa [maximal_inert p hno M hpM] at hIM
  match k with
  | 0 => simp [c_one]
  | 1 =>
    rw [if_neg (by decide), c_eq_ncard, Set.ncard_eq_zero (S_finite _)]
    ext I
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hI
    exact not_le_span_of_absNorm_eq p I (by simpa [S] using hI) (hall 1 le_rfl I hI)
  | k + 2 =>
    have hk : p ^ (k + 2) = p ^ 2 * p ^ k := by ring
    rw [c_eq_ncard, ← sep_eq_of_forall (hall (k + 2) (by omega)), hk,
      ncard_le _ (absNorm_span_nat p) (pow_pos hp.out.pos 2) (p ^ k), ← c_eq_ncard, ih k (by omega)]
    simp [parity_simps]

/-! ### The ramified prime `5` -/

theorem root_three : (3 : ZMod 5) * 3 = (1 : ℤ) • 1 + (1 : ℤ) • 3 := by
  simp only [one_smul]; decide

instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

theorem maximal_ram (M : Ideal (𝓞 K)) [hM : M.IsMaximal] (h5 : ((5 : ℕ) : 𝓞 K) ∈ M) :
    M = P 5 3 root_three := by
  rcases absNorm_of_mem 5 M h5 with h | h
  · obtain ⟨s, hs, rfl⟩ := eq_P_of_absNorm 5 M h
    have : s = 3 := by
      rcases root_cases 5 3 s root_three hs with h | h
      · exact h
      · rw [h]; decide
    subst this; rfl
  · have hle : M ≤ P 5 3 root_three := by
      rw [eq_span_of_absNorm_sq 5 M h5 h, Ideal.span_singleton_le_iff_mem]
      exact natCast_mem_P 5 3 root_three
    exact hM.eq_of_le (P_isMaximal 5 3 root_three).ne_top hle

theorem c_ram (k : ℕ) : c (5 ^ k) = 1 := by
  induction k with
  | zero => simp [c_one]
  | succ k ih =>
    have hall : ∀ I ∈ S (5 ^ (k + 1)), I ≤ P 5 3 root_three := by
      intro I hI
      obtain ⟨M, hM, hIM, hpM⟩ := exists_maximal 5 (by omega) I hI
      rwa [maximal_ram M hpM] at hIM
    rw [c_eq_ncard, ← sep_eq_of_forall hall, pow_succ', ncard_le _ (absNorm_P 5 3 root_three)
      (by norm_num) (5 ^ k), ← c_eq_ncard, ih]

/-! ### Split primes: two distinct roots -/

section split

variable (p : ℕ) [hp : Fact p.Prime] (r : ZMod p) (hr : r * r = (1 : ℤ) • 1 + (1 : ℤ) • r)
  (hneq : r ≠ 1 - r)

theorem maximal_split (M : Ideal (𝓞 K)) [hM : M.IsMaximal] (hpM : (p : 𝓞 K) ∈ M) :
    M = P p r hr ∨ M = P p (1 - r) (other_root p r hr) := by
  rcases absNorm_of_mem p M hpM with h | h
  · obtain ⟨s, hs, rfl⟩ := eq_P_of_absNorm p M h
    rcases root_cases p r s hr hs with h | h
    · subst h; left; rfl
    · subst h; right; rfl
  · left
    have hle : M ≤ P p r hr := by
      rw [eq_span_of_absNorm_sq p M hpM h, Ideal.span_singleton_le_iff_mem]
      exact natCast_mem_P p r hr
    exact hM.eq_of_le (P_isMaximal p r hr).ne_top hle

include hneq in
theorem P_ne : P p r hr ≠ P p (1 - r) (other_root p r hr) := by
  intro h
  have hx : eZ ⟨-(r.cast : ℤ), 1⟩ ∈ P p r hr := by
    rw [mem_P, red_eZ]; simp
  rw [h, mem_P, red_eZ] at hx
  simp at hx
  exact hneq (by linear_combination -hx)

include hneq in
theorem inf_eq_span : P p r hr ⊓ P p (1 - r) (other_root p r hr) = Ideal.span {(p : 𝓞 K)} := by
  have hcop : P p r hr ⊔ P p (1 - r) (other_root p r hr) = ⊤ :=
    Ideal.IsMaximal.coprime_of_ne (P_isMaximal p r hr) (P_isMaximal p (1 - r) _) (P_ne p r hr hneq)
  have hle : Ideal.span {(p : 𝓞 K)} ≤ P p r hr ⊓ P p (1 - r) (other_root p r hr) := by
    rw [le_inf_iff, Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem]
    exact ⟨natCast_mem_P p r hr, natCast_mem_P p (1 - r) _⟩
  refine (eq_of_le_of_absNorm_eq hle ?_ ?_).symm
  · rw [← Ideal.mul_eq_inf_of_coprime hcop, map_mul, absNorm_P, absNorm_P, absNorm_span_nat]; ring
  · rw [absNorm_span_nat]; exact pow_ne_zero _ hp.out.ne_zero

include hr hneq in
theorem c_split (k : ℕ) : c (p ^ k) = k + 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  set P1 := P p r hr
  set P2 := P p (1 - r) (other_root p r hr)
  have hcover : ∀ k, 1 ≤ k → S (p ^ k) = {I | I ∈ S (p ^ k) ∧ I ≤ P1} ∪ {I | I ∈ S (p ^ k) ∧ I ≤ P2} := by
    intro k hk
    ext I
    simp only [Set.mem_union, Set.mem_setOf_eq]
    constructor
    · intro hI
      obtain ⟨M, hM, hIM, hpM⟩ := exists_maximal p hk I hI
      rcases maximal_split p r hr M hpM with h | h
      · left; exact ⟨hI, by rw [h] at hIM; exact hIM⟩
      · right; exact ⟨hI, by rw [h] at hIM; exact hIM⟩
    · rintro (h | h) <;> exact h.1
  have hinter : ∀ k, {I | I ∈ S (p ^ k) ∧ I ≤ P1} ∩ {I | I ∈ S (p ^ k) ∧ I ≤ P2} =
      {I | I ∈ S (p ^ k) ∧ I ≤ Ideal.span {(p : 𝓞 K)}} := by
    intro k
    rw [← inf_eq_span p r hr hneq]
    ext I
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, le_inf_iff]
    tauto
  have hfin : ∀ k Q, ({I | I ∈ S (p ^ k) ∧ I ≤ Q} : Set (Ideal (𝓞 K))).Finite :=
    fun k Q => (S_finite _).subset fun I h => h.1
  match k with
  | 0 => simp [c_one]
  | 1 =>
    have h1 := Set.ncard_union_add_ncard_inter _ _ (hfin 1 P1) (hfin 1 P2)
    rw [← hcover 1 le_rfl, hinter] at h1
    simp only [pow_one] at h1 ⊢
    have h0 : {I | I ∈ S p ∧ I ≤ Ideal.span {(p : 𝓞 K)}}.ncard = 0 := by
      rw [Set.ncard_eq_zero ((S_finite p).subset fun I h => h.1)]
      ext I
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hI
      exact not_le_span_of_absNorm_eq p I hI
    have hA1 : {I | I ∈ S p ∧ I ≤ P1}.ncard = 1 := by
      have := ncard_le P1 (absNorm_P p r hr) hp.out.pos 1
      rw [mul_one] at this; rw [this, ← c_eq_ncard, c_one]
    have hB1 : {I | I ∈ S p ∧ I ≤ P2}.ncard = 1 := by
      have := ncard_le P2 (absNorm_P p (1 - r) (other_root p r hr)) hp.out.pos 1
      rw [mul_one] at this; rw [this, ← c_eq_ncard, c_one]
    rw [h0, hA1, hB1] at h1
    rw [c_eq_ncard]; omega
  | k + 2 =>
    have h1 := Set.ncard_union_add_ncard_inter _ _ (hfin (k + 2) P1) (hfin (k + 2) P2)
    rw [← hcover (k + 2) (by omega), hinter] at h1
    have hA2 : {I | I ∈ S (p ^ (k + 2)) ∧ I ≤ P1}.ncard = c (p ^ (k + 1)) := by
      rw [show p ^ (k + 2) = p * p ^ (k + 1) by ring, ncard_le _ (absNorm_P p r hr) hp.out.pos,
        c_eq_ncard]
    have hB2 : {I | I ∈ S (p ^ (k + 2)) ∧ I ≤ P2}.ncard = c (p ^ (k + 1)) := by
      rw [show p ^ (k + 2) = p * p ^ (k + 1) by ring,
        ncard_le _ (absNorm_P p (1 - r) (other_root p r hr)) hp.out.pos, c_eq_ncard]
    have hC2 : {I | I ∈ S (p ^ (k + 2)) ∧ I ≤ Ideal.span {(p : 𝓞 K)}}.ncard = c (p ^ k) := by
      rw [show p ^ (k + 2) = p ^ 2 * p ^ k by ring,
        ncard_le _ (absNorm_span_nat p) (pow_pos hp.out.pos 2), c_eq_ncard]
    rw [hA2, hB2, hC2, ih k (by omega), ih (k + 1) (by omega)] at h1
    rw [c_eq_ncard]; omega

end split

/-! ### Coprime norms multiply -/

theorem natCast_mem_of_absNorm {I : Ideal (𝓞 K)} {n : ℕ} (h : Ideal.absNorm I = n) : (n : 𝓞 K) ∈ I := by
  rw [← h]; exact Ideal.absNorm_mem I

theorem coprime_one {m n : ℕ} (h : Nat.Coprime m n) :
    ∃ u v : 𝓞 K, u * (m : 𝓞 K) + v * (n : 𝓞 K) = 1 := by
  obtain ⟨u, v, huv⟩ := (Nat.isCoprime_iff_coprime.mpr h)
  exact ⟨u, v, by have h2 := congrArg (Int.cast : ℤ → 𝓞 K) huv; push_cast at h2; exact h2⟩

theorem sup_eq_top_of_mem {m n : ℕ} (h : Nat.Coprime m n) {A B : Ideal (𝓞 K)} (hm : (m : 𝓞 K) ∈ A)
    (hn : (n : 𝓞 K) ∈ B) : A ⊔ B = ⊤ := by
  obtain ⟨u, v, huv⟩ := coprime_one h
  rw [Ideal.eq_top_iff_one, ← huv]
  exact Ideal.add_mem _ (Ideal.mem_sup_left (A.mul_mem_left u hm))
    (Ideal.mem_sup_right (B.mul_mem_left v hn))

theorem mul_sup_span_left {m n : ℕ} (h : Nat.Coprime m n) {J J' : Ideal (𝓞 K)}
    (hJ : Ideal.absNorm J = m) (hJ' : Ideal.absNorm J' = n) :
    J * J' ⊔ Ideal.span {(m : 𝓞 K)} = J := by
  apply le_antisymm
  · exact sup_le Ideal.mul_le_right ((Ideal.span_singleton_le_iff_mem J).mpr (natCast_mem_of_absNorm hJ))
  · have htop : J' ⊔ Ideal.span {(m : 𝓞 K)} = ⊤ :=
      sup_eq_top_of_mem h.symm (natCast_mem_of_absNorm hJ') (Ideal.mem_span_singleton_self _)
    calc J = J * (J' ⊔ Ideal.span {(m : 𝓞 K)}) := by rw [htop, Ideal.mul_top]
      _ = J * J' ⊔ J * Ideal.span {(m : 𝓞 K)} := Ideal.mul_sup _ _ _
      _ ≤ J * J' ⊔ Ideal.span {(m : 𝓞 K)} := sup_le_sup_left Ideal.mul_le_left _

theorem inf_le_of_coprime {m n : ℕ} (h : Nat.Coprime m n) {I : Ideal (𝓞 K)}
    (hI : Ideal.absNorm I = m * n) :
    (I ⊔ Ideal.span {(m : 𝓞 K)}) ⊓ (I ⊔ Ideal.span {(n : 𝓞 K)}) ≤ I := by
  intro x hx
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨y1, hy1, z1, hz1, hx1⟩ := Submodule.mem_sup.mp hx1
  obtain ⟨y2, hy2, z2, hz2, hx2⟩ := Submodule.mem_sup.mp hx2
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hz1
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hz2
  obtain ⟨u, v, huv⟩ := coprime_one h
  have hmn : ((m : 𝓞 K) * n) ∈ I := by
    have := natCast_mem_of_absNorm hI; push_cast at this; exact this
  have : x = (u * m) * y2 + (v * n) * y1 + (u * b + v * a) * ((m : 𝓞 K) * n) := by
    linear_combination (-(v * (n : 𝓞 K))) * hx1 + (-(u * (m : 𝓞 K))) * hx2 + (-x) * huv
  rw [this]
  exact I.add_mem (I.add_mem (I.mul_mem_left _ hy2) (I.mul_mem_left _ hy1)) (I.mul_mem_left _ hmn)

theorem c_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) : c (m * n) = c m * c n := by
  let f : {J : Ideal (𝓞 K) // Ideal.absNorm J = m} × {J : Ideal (𝓞 K) // Ideal.absNorm J = n} →
      {I : Ideal (𝓞 K) // Ideal.absNorm I = m * n} :=
    fun x => ⟨x.1.1 * x.2.1, by rw [map_mul, x.1.2, x.2.2]⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨J1, h1⟩, ⟨J1', h1'⟩⟩ ⟨⟨J2, h2⟩, ⟨J2', h2'⟩⟩ he
      have he' : J1 * J1' = J2 * J2' := congrArg Subtype.val he
      have e1 : J1 = J2 := by
        rw [← mul_sup_span_left h h1 h1', he', mul_sup_span_left h h2 h2']
      have e2 : J1' = J2' := by
        rw [← mul_sup_span_left h.symm h1' h1, mul_comm, he', mul_comm, mul_sup_span_left h.symm h2' h2]
      simp [e1, e2]
    · rintro ⟨I, hI⟩
      set A := I ⊔ Ideal.span {(m : 𝓞 K)}
      set B := I ⊔ Ideal.span {(n : 𝓞 K)}
      have hAB : A * B = I := by
        rw [Ideal.mul_eq_inf_of_coprime (sup_eq_top_of_mem h (Ideal.mem_sup_right
          (Ideal.mem_span_singleton_self _)) (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))]
        exact le_antisymm (inf_le_of_coprime h hI) (le_inf le_sup_left le_sup_left)
      have hdA : Ideal.absNorm A ∣ m := by
        have d1 : Ideal.absNorm A ∣ m * m := by
          have := Ideal.absNorm_dvd_absNorm_of_le (le_sup_right : Ideal.span {(m : 𝓞 K)} ≤ A)
          rwa [absNorm_span_nat, sq] at this
        have d2 : Ideal.absNorm A ∣ m * n := by
          have := Ideal.absNorm_dvd_absNorm_of_le (le_sup_left : I ≤ A); rwa [hI] at this
        have := Nat.dvd_gcd d1 d2
        rwa [Nat.gcd_mul_left, h, mul_one] at this
      have hdB : Ideal.absNorm B ∣ n := by
        have d1 : Ideal.absNorm B ∣ n * n := by
          have := Ideal.absNorm_dvd_absNorm_of_le (le_sup_right : Ideal.span {(n : 𝓞 K)} ≤ B)
          rwa [absNorm_span_nat, sq] at this
        have d2 : Ideal.absNorm B ∣ n * m := by
          have := Ideal.absNorm_dvd_absNorm_of_le (le_sup_left : I ≤ B); rwa [hI, mul_comm] at this
        have := Nat.dvd_gcd d1 d2
        rwa [Nat.gcd_mul_left, h.symm, mul_one] at this
      have hprod : Ideal.absNorm A * Ideal.absNorm B = m * n := by rw [← map_mul, hAB, hI]
      obtain ⟨a, ha⟩ := hdA
      obtain ⟨b, hb⟩ := hdB
      have hpos : 0 < Ideal.absNorm A * Ideal.absNorm B := by rw [hprod]; exact Nat.mul_pos hm hn
      have hab : a * b = 1 := by
        have : Ideal.absNorm A * Ideal.absNorm B * (a * b) = Ideal.absNorm A * Ideal.absNorm B * 1 := by
          rw [mul_one]
          calc Ideal.absNorm A * Ideal.absNorm B * (a * b)
              = (Ideal.absNorm A * a) * (Ideal.absNorm B * b) := by ring
            _ = m * n := by rw [← ha, ← hb]
            _ = Ideal.absNorm A * Ideal.absNorm B := hprod.symm
        exact Nat.eq_of_mul_eq_mul_left hpos this
      obtain rfl : a = 1 := Nat.eq_one_of_mul_eq_one_right hab
      obtain rfl : b = 1 := Nat.eq_one_of_mul_eq_one_left hab
      rw [mul_one] at ha hb
      exact ⟨⟨⟨A, ha.symm⟩, ⟨B, hb.symm⟩⟩, Subtype.ext hAB⟩
  rw [c, c, c, ← Nat.card_prod]
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

/-! ## §5. The splitting law: `x² = 1 + x` mod `p` and `χ₅(p)` -/

open RH.Golden in
theorem chi5_apply (a : ZMod 5) : chi5 a = ((quadraticChar (ZMod 5) a : ℤ) : ℂ) := rfl

open RH.Golden in
theorem chi5_eq_zero_iff (n : ℕ) : chi5 n = 0 ↔ 5 ∣ n := by
  rw [chi5_apply, Int.cast_eq_zero, quadraticChar_eq_zero_iff, ZMod.natCast_eq_zero_iff]

open RH.Golden in
theorem chi5_of_isSquare {n : ℕ} (h0 : ¬ 5 ∣ n) (h : IsSquare (n : ZMod 5)) : chi5 n = 1 := by
  rw [chi5_apply, (quadraticChar_one_iff_isSquare (by rwa [Ne, ZMod.natCast_eq_zero_iff])).mpr h]
  simp

open RH.Golden in
theorem chi5_of_not_isSquare {n : ℕ} (h : ¬ IsSquare (n : ZMod 5)) : chi5 n = -1 := by
  rw [chi5_apply, quadraticChar_neg_one_iff_not_isSquare.mpr h]
  simp

theorem root_iff_sq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (∃ r : ZMod p, r * r = (1 : ℤ) • 1 + (1 : ℤ) • r) ↔ IsSquare (5 : ZMod p) := by
  simp only [one_smul]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨2 * r - 1, by linear_combination (-4) * hr⟩
  · rintro ⟨t, ht⟩
    have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hp2)
    set i := (2 : ZMod p)⁻¹
    have hi : 2 * i = 1 := mul_inv_cancel₀ h2
    exact ⟨(t + 1) * i, by linear_combination (-(i ^ 2)) * ht + ((t + 3) * i + 1) * hi⟩

theorem no_root_two : ∀ r : ZMod 2, r * r ≠ (1 : ℤ) • 1 + (1 : ℤ) • r := by
  simp only [one_smul]; decide

theorem five_of_double_root (p : ℕ) [hp : Fact p.Prime] (r : ZMod p)
    (hr : r * r = (1 : ℤ) • 1 + (1 : ℤ) • r) (h : r = 1 - r) : p = 5 := by
  simp only [one_smul] at hr
  have h' : 2 * r = 1 := by linear_combination h
  have h5 : ((5 : ℕ) : ZMod p) = 0 := by
    push_cast; linear_combination (-4) * hr + (2 * r - 1) * h'
  rw [ZMod.natCast_eq_zero_iff] at h5
  exact ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_five).mp h5)

open RH.Golden in
/-- The splitting law: a root of `x² = 1 + x` mod a prime `p ≠ 5` exists iff `χ₅(p) = 1`, else `χ₅(p) = −1`. -/
theorem chi5_of_root (p : ℕ) [hp : Fact p.Prime] (hp5 : p ≠ 5) :
    ((∃ r : ZMod p, r * r = (1 : ℤ) • 1 + (1 : ℤ) • r) → chi5 p = 1) ∧
    ((¬ ∃ r : ZMod p, r * r = (1 : ℤ) • 1 + (1 : ℤ) • r) → chi5 p = -1) := by
  have h05 : ¬ 5 ∣ p := fun h => hp5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp.out).mp h).symm
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨fun ⟨r, hr⟩ => absurd hr (no_root_two r), fun _ => chi5_of_not_isSquare (by decide)⟩
  · have hrec : IsSquare ((p : ℕ) : ZMod 5) ↔ IsSquare (((5 : ℕ) : ℕ) : ZMod p) :=
      ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by norm_num) hp2
    have h5 : (((5 : ℕ) : ℕ) : ZMod p) = 5 := by norm_num
    rw [h5, ← root_iff_sq p hp2] at hrec
    exact ⟨fun h => chi5_of_isSquare h05 (hrec.mpr h),
      fun h => chi5_of_not_isSquare (fun h' => h (hrec.mp h'))⟩

/-! ## §6. `c(n) = Σ_{d ∣ n} χ₅(d)`, and `ζ_K = ζ · L(χ₅)` -/

theorem sum_neg_one_pow (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), ((-1 : ℂ)) ^ j = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd k with h | h
    · rw [if_pos h, if_neg (by rw [Nat.even_add_one]; exact not_not.mpr h), (h.add_one).neg_one_pow]
      ring
    · rw [if_neg (Nat.not_even_iff_odd.mpr h), if_pos (by rw [Nat.even_add_one]; exact Nat.not_even_iff_odd.mpr h),
        (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr h)).neg_one_pow]
      ring

open RH.Golden in
/-- The local factor: `c(pᵏ) = Σ_{j ≤ k} χ₅(p)ʲ`. -/
theorem local_sum (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    (c (p ^ k) : ℂ) = ∑ j ∈ Finset.range (k + 1), (chi5 p) ^ j := by
  by_cases hp5 : p = 5
  · subst hp5
    rw [c_ram, (chi5_eq_zero_iff 5).mpr dvd_rfl, Finset.sum_range_succ']
    simp
  · by_cases hroot : ∃ r : ZMod p, r * r = (1 : ℤ) • 1 + (1 : ℤ) • r
    · obtain ⟨r, hr⟩ := hroot
      have hneq : r ≠ 1 - r := fun h => hp5 (five_of_double_root p r hr h)
      rw [c_split p r hr hneq k, (chi5_of_root p hp5).1 ⟨r, hr⟩]
      simp
    · rw [c_inert p (fun r h => hroot ⟨r, h⟩) k, (chi5_of_root p hp5).2 hroot, sum_neg_one_pow]
      split_ifs <;> simp

open scoped LSeries.notation

theorem toAF_apply (f : ℕ → ℂ) (n : ℕ) : toArithmeticFunction f n = if n = 0 then 0 else f n := rfl

/-- `ζ` as `toArithmeticFunction 1`. -/
theorem toAF_one : toArithmeticFunction (fun _ : ℕ => (1 : ℂ)) = (ArithmeticFunction.zeta : ArithmeticFunction ℂ) := by
  ext n
  by_cases hn : n = 0 <;> simp [toArithmeticFunction, hn, ArithmeticFunction.natCoe_apply]

open RH.Golden in
theorem chiAF_mult : (toArithmeticFunction (fun n : ℕ => chi5 n)).IsMultiplicative := by
  refine ⟨by simp [toArithmeticFunction], fun {m n} _ => ?_⟩
  by_cases hm : m = 0
  · simp [toArithmeticFunction, hm]
  by_cases hn : n = 0
  · simp [toArithmeticFunction, hn]
  simp [toArithmeticFunction, hm, hn, Nat.cast_mul, map_mul]

theorem cAF_mult : (toArithmeticFunction (fun n : ℕ => (c n : ℂ))).IsMultiplicative := by
  refine ⟨by simp [toArithmeticFunction, c_one], fun {m n} hmn => ?_⟩
  by_cases hm : m = 0
  · simp [toArithmeticFunction, hm]
  by_cases hn : n = 0
  · simp [toArithmeticFunction, hn]
  rw [toAF_apply, toAF_apply, toAF_apply, if_neg (mul_ne_zero hm hn), if_neg hm, if_neg hn,
    c_mul (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) hmn]
  push_cast; ring

open RH.Golden in
/-- **The ideal count is `1 ⋆ χ₅`.** -/
theorem cAF_eq : toArithmeticFunction (fun n : ℕ => (c n : ℂ)) =
    toArithmeticFunction (fun _ : ℕ => (1 : ℂ)) * toArithmeticFunction (fun n : ℕ => chi5 n) := by
  rw [toAF_one]
  refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ cAF_mult _
    ((ArithmeticFunction.isMultiplicative_zeta.natCast).mul chiAF_mult)).mpr ?_
  intro p i hp
  have := Fact.mk hp
  rw [ArithmeticFunction.coe_zeta_mul_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [toAF_apply, pow_ne_zero _ hp.ne_zero, if_false, Function.Embedding.coeFn_mk,
    Nat.cast_pow, map_pow]
  exact local_sum p i

open RH.Golden in
/-- **`ζ_{ℚ(√5)} = ζ · L(χ₅)`** for `Re s > 1`: the function of `GoldenRH` is the Dedekind zeta function of the golden
field. -/
theorem dedekindZeta_eq (s : ℂ) (hs : 1 < s.re) :
    dedekindZeta K s = riemannZeta s * DirichletCharacter.LFunction chi5 s := by
  have h1 : dedekindZeta K s = LSeries 1 s * LSeries (fun n : ℕ => chi5 n) s := by
    rw [← LSeries_convolution' (LSeriesSummable_one_iff.mpr hs)
      (DirichletCharacter.LSeriesSummable_of_one_lt_re chi5 hs)]
    unfold dedekindZeta
    apply LSeries_congr
    intro n hn
    show ((c n : ℕ) : ℂ) = ⇑(toArithmeticFunction (fun _ : ℕ => (1 : ℂ)) *
      toArithmeticFunction (fun n : ℕ => chi5 n)) n
    rw [← cAF_eq, toAF_apply, if_neg hn]
  rw [h1, DirichletCharacter.LFunction_eq_LSeries chi5 hs]
  congr 1
  exact LSeries_one_eq_riemannZeta hs

/-! ## §7. `L(1, χ₅) = 2 log φ / √5` -/

open RH.Golden in
theorem chi5_ne_one : chi5 ≠ 1 := by
  intro h
  have h2 := congrArg (fun χ : DirichletCharacter ℂ 5 => χ ((2 : ℕ) : ZMod 5)) h
  rw [chi5_of_not_isSquare (by decide),
    MulChar.one_apply ((ZMod.isUnit_iff_coprime 2 5).mpr (by norm_num))] at h2
  norm_num at h2

open RH.Golden Filter Topology in
/-- **`L(1, χ₅) = 2 log φ / √5`**: the pole of `ζ · L(χ₅)` (the function of `GoldenRH`) is made of the golden unit. -/
theorem LFunction_chi5_one :
    DirichletCharacter.LFunction chi5 1 = ((2 * Real.log Real.goldenRatio / Real.sqrt 5 : ℝ) : ℂ) := by
  have hT := tendsto_residue
  have hZ : Tendsto (fun s : ℝ => ((s : ℂ) - 1) * riemannZeta s) (𝓝[>] 1) (𝓝 1) := by
    refine riemannZeta_residue_one.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have := (Complex.continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h; have := congrArg Complex.re h; simp at this; exact (ne_of_gt hs) this
  have hL : Tendsto (fun s : ℝ => DirichletCharacter.LFunction chi5 s) (𝓝[>] 1)
      (𝓝 (DirichletCharacter.LFunction chi5 1)) := by
    have := ((DirichletCharacter.differentiable_LFunction chi5_ne_one).continuous.tendsto 1).comp
      ((Complex.continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ))))
    simpa [Function.comp_def] using this
  have hprod := hZ.mul hL
  rw [one_mul] at hprod
  have heq : (fun s : ℝ => ((s : ℂ) - 1) * riemannZeta s * DirichletCharacter.LFunction chi5 s) =ᶠ[𝓝[>] 1]
      (fun s : ℝ => ((s - 1 : ℝ) : ℂ) * dedekindZeta K s) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [dedekindZeta_eq s (by simpa using hs)]
    push_cast; ring
  have hT' := hprod.congr' heq
  have hT'' : Tendsto (fun s : ℝ => ((s - 1 : ℝ) : ℂ) * dedekindZeta K s) (𝓝[>] 1)
      (𝓝 ((2 * Real.log Real.goldenRatio / Real.sqrt 5 : ℝ) : ℂ)) := by
    convert hT using 2 with s
    push_cast; ring
  exact tendsto_nhds_unique hT' hT''

end RH.GoldenResidue

#print axioms RH.GoldenResidue.no_rat_root
#print axioms RH.GoldenResidue.finrank_K
#print axioms RH.GoldenResidue.mk_eq
#print axioms RH.GoldenResidue.trace_one
#print axioms RH.GoldenResidue.trace_omega
#print axioms RH.GoldenResidue.trace_eq
#print axioms RH.GoldenResidue.norm_eq
#print axioms RH.GoldenResidue.rat_isIntegral_iff
#print axioms RH.GoldenResidue.int_of_sq_int
#print axioms RH.GoldenResidue.omega_isIntegral
#print axioms RH.GoldenResidue.isIntegral_iff
#print axioms RH.GoldenResidue.gold_rel
#print axioms RH.GoldenResidue.conj_rel
#print axioms RH.GoldenResidue.σp_apply
#print axioms RH.GoldenResidue.σm_apply
#print axioms RH.GoldenResidue.σp_mul_σm
#print axioms RH.GoldenResidue.ep_isReal
#print axioms RH.GoldenResidue.em_isReal
#print axioms RH.GoldenResidue.wp_apply
#print axioms RH.GoldenResidue.wm_apply
#print axioms RH.GoldenResidue.wp_isReal
#print axioms RH.GoldenResidue.wm_isReal
#print axioms RH.GoldenResidue.wp_ne_wm
#print axioms RH.GoldenResidue.nrRealPlaces_K
#print axioms RH.GoldenResidue.nrComplexPlaces_K
#print axioms RH.GoldenResidue.place_eq
#print axioms RH.GoldenResidue.coe_mem
#print axioms RH.GoldenResidue.li
#print axioms RH.GoldenResidue.sp
#print axioms RH.GoldenResidue.bZ_apply
#print axioms RH.GoldenResidue.discr_K
#print axioms RH.GoldenResidue.classNumber_K
#print axioms RH.GoldenResidue.torsion_pm_one
#print axioms RH.GoldenResidue.torsionOrder_K
#print axioms RH.GoldenResidue.σp_φu
#print axioms RH.GoldenResidue.norm_int
#print axioms RH.GoldenResidue.unit_norm
#print axioms RH.GoldenResidue.unit_eq_one_of_bounds
#print axioms RH.GoldenResidue.G_apply
#print axioms RH.GoldenResidue.G_φu
#print axioms RH.GoldenResidue.G_neg
#print axioms RH.GoldenResidue.G_zpow
#print axioms RH.GoldenResidue.unit_eq
#print axioms RH.GoldenResidue.closure_sup_torsion
#print axioms RH.GoldenResidue.rank_K
#print axioms RH.GoldenResidue.regOfFamily_u
#print axioms RH.GoldenResidue.regulator_K
#print axioms RH.GoldenResidue.residue
#print axioms RH.GoldenResidue.tendsto_residue
#print axioms RH.GoldenResidue.ω'_rel
#print axioms RH.GoldenResidue.coe_ι
#print axioms RH.GoldenResidue.ι_bijective
#print axioms RH.GoldenResidue.eZ_apply
#print axioms RH.GoldenResidue.red_eZ
#print axioms RH.GoldenResidue.red_surjective
#print axioms RH.GoldenResidue.eq_red
#print axioms RH.GoldenResidue.eq_of_le_of_absNorm_eq
#print axioms RH.GoldenResidue.absNorm_span_nat
#print axioms RH.GoldenResidue.absNorm_P
#print axioms RH.GoldenResidue.P_isMaximal
#print axioms RH.GoldenResidue.mem_P
#print axioms RH.GoldenResidue.eq_P_of_absNorm
#print axioms RH.GoldenResidue.root_cases
#print axioms RH.GoldenResidue.other_root
#print axioms RH.GoldenResidue.absNorm_of_mem
#print axioms RH.GoldenResidue.eq_span_of_absNorm_sq
#print axioms RH.GoldenResidue.S_finite
#print axioms RH.GoldenResidue.c_eq_ncard
#print axioms RH.GoldenResidue.c_one
#print axioms RH.GoldenResidue.ncard_le
#print axioms RH.GoldenResidue.exists_maximal
#print axioms RH.GoldenResidue.natCast_mem_P
#print axioms RH.GoldenResidue.sep_eq_of_forall
#print axioms RH.GoldenResidue.not_le_span_of_absNorm_eq
#print axioms RH.GoldenResidue.maximal_inert
#print axioms RH.GoldenResidue.c_inert
#print axioms RH.GoldenResidue.root_three
#print axioms RH.GoldenResidue.maximal_ram
#print axioms RH.GoldenResidue.c_ram
#print axioms RH.GoldenResidue.maximal_split
#print axioms RH.GoldenResidue.P_ne
#print axioms RH.GoldenResidue.inf_eq_span
#print axioms RH.GoldenResidue.c_split
#print axioms RH.GoldenResidue.natCast_mem_of_absNorm
#print axioms RH.GoldenResidue.coprime_one
#print axioms RH.GoldenResidue.sup_eq_top_of_mem
#print axioms RH.GoldenResidue.mul_sup_span_left
#print axioms RH.GoldenResidue.inf_le_of_coprime
#print axioms RH.GoldenResidue.c_mul
#print axioms RH.GoldenResidue.chi5_apply
#print axioms RH.GoldenResidue.chi5_eq_zero_iff
#print axioms RH.GoldenResidue.chi5_of_isSquare
#print axioms RH.GoldenResidue.chi5_of_not_isSquare
#print axioms RH.GoldenResidue.root_iff_sq
#print axioms RH.GoldenResidue.no_root_two
#print axioms RH.GoldenResidue.five_of_double_root
#print axioms RH.GoldenResidue.chi5_of_root
#print axioms RH.GoldenResidue.sum_neg_one_pow
#print axioms RH.GoldenResidue.local_sum
#print axioms RH.GoldenResidue.toAF_apply
#print axioms RH.GoldenResidue.toAF_one
#print axioms RH.GoldenResidue.chiAF_mult
#print axioms RH.GoldenResidue.cAF_mult
#print axioms RH.GoldenResidue.cAF_eq
#print axioms RH.GoldenResidue.dedekindZeta_eq
#print axioms RH.GoldenResidue.chi5_ne_one
#print axioms RH.GoldenResidue.LFunction_chi5_one
