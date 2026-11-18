import Mathlib
import E8Hodge

/-!
# The D-ladder: `Θ_{E8} = E₄`, `Z_{E8}(s) = 240·2^{-s} ζ(s) ζ(s−3)`, and the ℤⁿ rungs (2026-11-02)
Tom: "E8/D-ladder (Θ_E8 = E₄, then D = 4, 2) this is RH in my mind.. deploy"

Mathlib only; pure trio (`propext`, `Classical.choice`, `Quot.sound`) by `lean_verify` on the final theorem of each
block. No unproved steps, no native evaluation (`decide +kernel` only for `bernoulli 4 = -1/30`, as in Mathlib). Intake file:
the part of `E8Absorption.lean` that is needed (Gram equivalence, `ThetaData`/`thetaFE` machinery, `e8Z_thetaData`,
`hasMellin_P8reg`, `mellin_P8reg_eq_zero_iff`) is copied verbatim; the rest is new (`ThetaOnH` onwards).

## Straight note
These are classical identities (Jacobi, Dirichlet, `Θ_{E8} = E₄`). They put the zeros of `ζ`, shifted by `D/2 − 1`
(merging onto the critical line at `D = 2`), into the lattice absorption spectra. They do **not** by themselves constrain
where the zeros are: the functional equation is automatic from evenness and unimodularity, and the factorisation
`Z = (constant)·ζ(s)ζ(s−(D/2−1))` only says which zero set the lattice spectrum contains.
Tom's reading, recorded as his reading and not a theorem: the shift `(D−1)/2` matches the Myers–Perry rotation count
(D = 4 Kerr: 3/2; D = 8: 7/2).

## Rung D = 8 (`E₈`): everything closes (namespace `RH.Plans.DLadder`)
* **A1** `ThetaE8c τ = ∑_{v ∈ ℤ⁸} exp(π i τ vᵀE₈v)`; `differentiableOn_ThetaE8c` (holomorphic on `Im τ > 0`),
  `norm_ThetaE8c_le` / `ThetaH_bdd` (bounded at `i∞`).
* **A2** `ThetaE8c_add_one` (T-law, `Q` even), `ThetaE8c_S` (`Θ(−1/τ) = τ⁴Θ(τ)` on all of `ℍ`): from the imaginary-axis
  inversion `theta_E8_inversion` by the identity theorem (not via Jacobi forms: no branch of `√(−iτ)` needed).
  `thetaE8MF : ModularForm 𝒮ℒ 4` (via `slash_action_generators_SL2Z`).
* **A3** `thetaE8MF_eq_E4 : thetaE8MF = E₄` (Mathlib's `levelOne_weight_four_rank_one`, constant `q`-coefficient 1).
* **A4** `hasSum_theta_q` (`Θ(τ) = ∑ r(m) qᵐ`), `rE8_eq : rE8 n = 240 * σ₃ n` for `n ≥ 1`
  (`rE8 n = #{v : vᵀE₈v = 2n}`).
* **A5** `LSeriesHasSum_sigma3` (`L(σ₃, s) = ζ(s)ζ(s−3)`, `Re s > 4`), `ZE8_eq_zeta :
  ZE8 s = 240 * 2^(-s) * (ζ s * ζ (s-3))` for `Re s > 4`; analytic continuation `ZE8cont_eq_Zfun`
  (`π^w Λ_{E8}(w)/Γ(w) = 240·2^{-w}ζ(w)ζ(w−3)` for `w ∉ {0,1,4}`, identity theorem on `ℂ ∖ {0,1,4}`);
  `Λ_E8_eq_zero_iff` and **`mellin_P8reg_eq_zero_iff_zeta`**: for `0 < Re s < 8`, `s ≠ 2`,
  `𝓜(P₈ − u^{-8})(s) = 0 ↔ ζ(s/2) = 0 ∨ ζ(s/2 − 3) = 0`.
  The exclusion `s = 2` (`w = 1`) is genuine, not a convenience: there the pole of `ζ(w)` cancels the trivial zero
  `ζ(−2) = 0`, so the Mathlib-literal disjunction would be true while `Λ_{E8}(1) ∝ ζ'(−2) ≠ 0`. Not proved here.

## Rungs D = 4 and D = 2: only the Jacobi side closes
* `hasSum_Zpow`: `∑_{y ∈ ℤⁿ} e^{-πt|y|²} = θ₃(t)ⁿ` (so `Θ_{ℤ⁴} = θ₃⁴`, `Θ_{ℤ²} = θ₃²`), and the inversions
  `Z4_inversion` (`t²`, weight 2), `Z2_inversion` (`t`, weight 1), `Zpow_inversion` (general `n`).
* **Not proved, with reasons.** (B) Jacobi's four-square count `r₄(n) = 8 ∑_{d | n, 4 ∤ d} d` (hence
  `Z_{ℤ⁴}(s) = 8(1 − 4^{1−s}) ζ(s) ζ(s−1)`): Mathlib has Lagrange's `Nat.sum_four_squares` (existence) and no `r₄`;
  the modular route needs `M₂(Γ₀(4))` (dimension 2, Eisenstein basis), and Mathlib has `Γ₀(N)` only as a subgroup
  (`CongruenceSubgroup.Gamma0`), Eisenstein series only for weight `≥ 3` and `Γ(N)`, and the level-one dimension
  formula only. Note for when it is proved: the factor `1 − 4^{1−w}` has zeros `w = 1 + πik/ln 2` on `Re w = 1`
  (the `k = 0` one cancelled by the pole of `ζ(w)`), so the `D = 4` absorption iff has a third alternative
  `4^{1−w} = 1` beside `ζ(w) = 0 ∨ ζ(w−1) = 0`.
  (C) `r₂(n) = 4 ∑_{d | n} χ₋₄(d)` (hence `Z_{ℤ²}(s) = 4 ζ(s) L(χ₋₄, s)`): `ZMod.χ₄` exists, as do `GaussianInt` and
  `Nat.Prime.sq_add_sq`, but no count of representations / norm-`n` Gaussian integers / `ζ_{ℚ(i)} = ζ·L(χ₄)`;
  an elementary proof by unique factorisation in `ℤ[i]` is a multi-hundred-line project, not attempted. The modular
  route is again `Γ₀(4)` with character. The Mellin/Epstein half (`Λ_{ℤⁿ}(w) = π^{-w}Γ(w) Z_{ℤⁿ}(w)`, strip form, `w ↔ n/2 − w`)
  is the `Generic` section below with the weight `4` replaced by `n/2`; it is not instantiated here.
-/

namespace RH.Plans.DLadder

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

section Products

/-- `∑_{y ∈ ℤⁿ} ∏ᵢ g(yᵢ) = (∑_k g k)ⁿ` for absolutely summable `g`. -/
lemma hasSum_pi_prod (n : ℕ) : ∀ (g : ℤ → ℝ), (Summable fun k => ‖g k‖) →
    HasSum (fun y : Fin n → ℤ => ∏ i, g (y i)) ((∑' k, g k) ^ n) := by
  induction n with
  | zero =>
    intro g hg
    simp
  | succ n ih =>
    intro g hg
    have ih1 := ih g hg
    have ihn := ih (fun k => ‖g k‖) (by simp only [norm_norm]; exact hg)
    have hn : Summable fun y : Fin n → ℤ => ‖∏ i, g (y i)‖ := by
      refine ihn.summable.congr fun y => ?_
      exact (norm_prod Finset.univ fun i => g (y i)).symm
    have hsumm : Summable (fun p : ℤ × (Fin n → ℤ) => g p.1 * ∏ i, g (p.2 i)) :=
      summable_mul_of_summable_norm (f := g) (g := fun y : Fin n → ℤ => ∏ i, g (y i)) hg hn
    have hG := HasSum.mul hg.of_norm.hasSum ih1 hsumm
    have h2 : HasSum (fun y : Fin (n + 1) → ℤ => ∏ i, g (y i)) ((∑' k, g k) * (∑' k, g k) ^ n) := by
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)).hasSum_iff]
      refine hG.congr_fun ?_
      intro p
      simp [Fin.prod_univ_succ, Fin.consEquiv]
    rwa [← pow_succ'] at h2

end Products

section Theta1

open HurwitzZeta

/-- The shift `1/2` in `UnitAddCircle = ℝ/ℤ`. -/
noncomputable abbrev half : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)

/-- `θ₃(t) = ∑_{n ∈ ℤ} e^{-π n² t}` is Mathlib's `evenKernel 0`. -/
lemma hasSum_th3 {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ => rexp (-π * (n : ℝ) ^ 2 * t)) (evenKernel 0 t) := by
  have h := hasSum_int_evenKernel 0 ht
  have h0 : ((0 : ℝ) : UnitAddCircle) = 0 := by simp
  rw [h0] at h
  simpa using h

/-- `θ₂(t) = ∑_{n ∈ ℤ} e^{-π (n+1/2)² t}` is `evenKernel (1/2)`. -/
lemma hasSum_th2 {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ => rexp (-π * ((n : ℝ) + 1 / 2) ^ 2 * t)) (evenKernel half t) :=
  hasSum_int_evenKernel (1 / 2) ht

/-- `θ₄(t) = ∑_{n ∈ ℤ} (-1)ⁿ e^{-π n² t}` is `cosKernel (1/2)`. -/
lemma hasSum_th4 {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ => (-1 : ℝ) ^ n * rexp (-π * (n : ℝ) ^ 2 * t)) (cosKernel half t) := by
  have h := hasSum_int_cosKernel (1 / 2) ht
  rw [← Complex.hasSum_ofReal]
  refine h.congr_fun fun n => ?_
  have : Complex.exp (2 * π * Complex.I * ((1 / 2 : ℝ) : ℂ) * n) = (-1 : ℂ) ^ n := by
    rw [show 2 * (π : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) * n = n * (π * Complex.I) by push_cast; ring,
      Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [this]
  push_cast
  rfl

/-- The alternating half-shifted sum vanishes: `∑ₙ (-1)ⁿ e^{-π (n+1/2)² t} = 0` (the involution `n ↦ -1-n`
swaps the sign and fixes the Gaussian). -/
lemma hasSum_th2_alt {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ => (-1 : ℝ) ^ n * rexp (-π * ((n : ℝ) + 1 / 2) ^ 2 * t)) 0 := by
  set f : ℤ → ℝ := fun n => (-1 : ℝ) ^ n * rexp (-π * ((n : ℝ) + 1 / 2) ^ 2 * t) with hf
  have hs : Summable f := by
    refine Summable.of_norm ((hasSum_th2 ht).summable.congr fun n => ?_)
    simp only [hf, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Real.norm_eq_abs,
      Real.abs_exp]
  let e : ℤ ≃ ℤ := ⟨fun n => -1 - n, fun n => -1 - n, fun n => by ring, fun n => by ring⟩
  have h1 : ∀ n, f (e n) = - f n := by
    intro n
    have hsq : (((-1 - n : ℤ) : ℝ) + 1 / 2) ^ 2 = ((n : ℝ) + 1 / 2) ^ 2 := by push_cast; ring
    have hsg : (-1 : ℝ) ^ (-1 - n) = - (-1 : ℝ) ^ n := by
      obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
      · rw [Odd.neg_one_zpow ⟨-k - 1, by ring⟩, Even.neg_one_zpow ⟨k, by ring⟩]
      · rw [Even.neg_one_zpow ⟨-k - 1, by ring⟩, Odd.neg_one_zpow ⟨k, rfl⟩]
        ring
    simp only [hf, e, Equiv.coe_fn_mk, hsq, hsg]
    ring
  have h0 : ∑' n, f n = 0 := by
    have h := e.tsum_eq f
    simp only [h1, tsum_neg] at h
    linarith
  rw [← h0]
  exact hs.hasSum

/-- Jacobi inversion for the even kernel: `ϑ_a(1/t) = √t · ϑ^{cos}_a(t)`. -/
lemma even_fe (a : UnitAddCircle) {t : ℝ} (ht : 0 < t) :
    evenKernel a (1 / t) = t ^ (1 / 2 : ℝ) * cosKernel a t := by
  rw [evenKernel_functional_equation, one_div_one_div, Real.div_rpow zero_le_one ht.le, Real.one_rpow,
    one_div_one_div]

/-- Jacobi inversion for the cosine kernel: `ϑ^{cos}_a(1/t) = √t · ϑ_a(t)`. -/
lemma cos_fe (a : UnitAddCircle) {t : ℝ} (ht : 0 < t) :
    cosKernel a (1 / t) = t ^ (1 / 2 : ℝ) * evenKernel a t := by
  have h := evenKernel_functional_equation a t
  have hp : 0 < t ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht _
  rw [h]
  field_simp

/-- The E8 theta function in Jacobi form: `Θ_{E8}(t) = ½ (θ₃(t)⁸ + θ₄(t)⁸ + θ₂(t)⁸)`. -/
noncomputable def thetaE8 (t : ℝ) : ℝ :=
  (1 / 2) * (evenKernel 0 t ^ 8 + cosKernel half t ^ 8 + evenKernel half t ^ 8)

/-- **The weight-4 inversion `Θ_{E8}(1/t) = t⁴ Θ_{E8}(t)`**, from the three one-variable Jacobi inversions
`θ₃(1/t) = √t θ₃(t)`, `θ₂(1/t) = √t θ₄(t)`, `θ₄(1/t) = √t θ₂(t)`. -/
theorem thetaE8_inversion {t : ℝ} (ht : 0 < t) : thetaE8 (1 / t) = t ^ 4 * thetaE8 t := by
  have h3 := even_fe 0 ht
  have h2 := even_fe half ht
  have h4 := cos_fe half ht
  rw [← evenKernel_eq_cosKernel_of_zero] at h3
  have h8 : (t ^ (1 / 2 : ℝ)) ^ 8 = t ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_natCast]; norm_num
  unfold thetaE8
  rw [h3, h2, h4]
  simp only [mul_pow, h8]
  ring

end Theta1

section Lattice

open HurwitzZeta

/-- **The E8 lattice in doubled coordinates `y = 2x`.** The standard coordinate model of `E₈` is
`{x ∈ ℤ⁸ ∪ (ℤ+½)⁸ : ∑ xᵢ ∈ 2ℤ}` with norm `|x|²`; in `y = 2x` this is: all `yᵢ` of the same parity and
`∑ yᵢ ≡ 0 (mod 4)`. -/
def IsE8 (y : Fin 8 → ℤ) : Prop := (∀ i, y i % 2 = y 0 % 2) ∧ (∑ i, y i) % 4 = 0

instance : DecidablePred IsE8 := fun y => by unfold IsE8; infer_instance

/-- `4|x|² = |y|²` in doubled coordinates (an integer). -/
def nrm (y : Fin 8 → ℤ) : ℤ := ∑ i, y i ^ 2

/-- The E8 norm `|x|² = |y|²/4` of the lattice vector with doubled coordinates `y`. -/
noncomputable def Qe (y : Fin 8 → ℤ) : ℝ := (nrm y : ℝ) / 4

/-- The Gaussian `e^{-π t |x|²}`. -/
noncomputable def gau (t : ℝ) (y : Fin 8 → ℤ) : ℝ := rexp (-π * Qe y * t)

lemma prod_negOne_zpow {α : Type*} (s : Finset α) (n : α → ℤ) :
    ∏ i ∈ s, (-1 : ℝ) ^ (n i) = (-1 : ℝ) ^ (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ (by norm_num)]

lemma negOne_zpow_eq (m : ℤ) : (-1 : ℝ) ^ m = if m % 2 = 0 then 1 else -1 := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' m
  · rw [Even.neg_one_zpow ⟨k, by ring⟩]
    have : (2 * k) % 2 = 0 := by omega
    simp [this]
  · rw [Odd.neg_one_zpow ⟨k, rfl⟩]
    have : (2 * k + 1) % 2 = 1 := by omega
    simp [this]

lemma exp_sum_form {n : ℕ} (a : Fin n → ℝ) (t : ℝ) :
    rexp (-π * (∑ i, a i) * t) = ∏ i, rexp (-π * a i * t) := by
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]

lemma gau_even (t : ℝ) (n : Fin 8 → ℤ) :
    gau t (fun i => 2 * n i) = ∏ i, rexp (-π * ((n i : ℤ) : ℝ) ^ 2 * t) := by
  have h : Qe (fun i => 2 * n i) = ∑ i, ((n i : ℤ) : ℝ) ^ 2 := by
    simp only [Qe, nrm]
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [gau, h, exp_sum_form]

lemma gau_odd (t : ℝ) (n : Fin 8 → ℤ) :
    gau t (fun i => 2 * n i + 1) = ∏ i, rexp (-π * (((n i : ℤ) : ℝ) + 1 / 2) ^ 2 * t) := by
  have h : Qe (fun i => 2 * n i + 1) = ∑ i, (((n i : ℤ) : ℝ) + 1 / 2) ^ 2 := by
    simp only [Qe, nrm]
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [gau, h, exp_sum_form]

lemma sum_even (n : Fin 8 → ℤ) : ∑ i, 2 * n i = 2 * ∑ i, n i := by
  rw [Finset.mul_sum]

lemma sum_odd (n : Fin 8 → ℤ) : ∑ i, (2 * n i + 1) = 2 * ∑ i, n i + 8 := by
  rw [Finset.sum_add_distrib, Finset.mul_sum]
  simp

/-- Absolute summability of the four one-variable theta series. -/
lemma summ3 {t : ℝ} (ht : 0 < t) : Summable fun k : ℤ => ‖rexp (-π * (k : ℝ) ^ 2 * t)‖ := by
  simpa only [Real.norm_eq_abs] using (hasSum_th3 ht).summable.abs

lemma summ4 {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℤ => ‖(-1 : ℝ) ^ k * rexp (-π * (k : ℝ) ^ 2 * t)‖ := by
  refine (summ3 ht).congr fun k => ?_
  simp [norm_mul, norm_zpow]

lemma summ2 {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℤ => ‖rexp (-π * ((k : ℝ) + 1 / 2) ^ 2 * t)‖ := by
  simpa only [Real.norm_eq_abs] using (hasSum_th2 ht).summable.abs

lemma summ2' {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℤ => ‖(-1 : ℝ) ^ k * rexp (-π * ((k : ℝ) + 1 / 2) ^ 2 * t)‖ := by
  refine (summ2 ht).congr fun k => ?_
  simp [norm_mul, norm_zpow]

/-- The E8 summand: `e^{-π t |x|²}` on lattice vectors, `0` off the lattice. -/
noncomputable def E8ind (t : ℝ) (y : Fin 8 → ℤ) : ℝ := if IsE8 y then gau t y else 0

/-- The all-even half (`y = 2n`, `∑ n` even). -/
noncomputable def Ev (t : ℝ) (y : Fin 8 → ℤ) : ℝ :=
  if (∀ i, y i % 2 = 0) ∧ (∑ i, y i) % 4 = 0 then gau t y else 0

/-- The all-odd half (`y = 2n+1`, `∑ n` even). -/
noncomputable def Od (t : ℝ) (y : Fin 8 → ℤ) : ℝ :=
  if (∀ i, y i % 2 = 1) ∧ (∑ i, y i) % 4 = 0 then gau t y else 0

lemma E8ind_eq (t : ℝ) (y : Fin 8 → ℤ) : E8ind t y = Ev t y + Od t y := by
  unfold E8ind Ev Od
  by_cases hE : (∀ i, y i % 2 = 0) ∧ (∑ i, y i) % 4 = 0
  · have h8 : IsE8 y := ⟨fun i => by rw [hE.1 i, hE.1 0], hE.2⟩
    have hO : ¬ ((∀ i, y i % 2 = 1) ∧ (∑ i, y i) % 4 = 0) := fun h => by
      have := hE.1 0; have := h.1 0; omega
    rw [if_pos h8, if_pos hE, if_neg hO, add_zero]
  · by_cases hO : (∀ i, y i % 2 = 1) ∧ (∑ i, y i) % 4 = 0
    · have h8 : IsE8 y := ⟨fun i => by rw [hO.1 i, hO.1 0], hO.2⟩
      rw [if_pos h8, if_neg hE, if_pos hO, zero_add]
    · have h8 : ¬ IsE8 y := by
        rintro ⟨h1, h2⟩
        rcases Int.emod_two_eq_zero_or_one (y 0) with h | h
        · exact hE ⟨fun i => by rw [h1 i, h], h2⟩
        · exact hO ⟨fun i => by rw [h1 i, h], h2⟩
      rw [if_neg h8, if_neg hE, if_neg hO, add_zero]

lemma hasSum_Ev {t : ℝ} (ht : 0 < t) :
    HasSum (Ev t) ((1 / 2) * (evenKernel 0 t ^ 8 + cosKernel half t ^ 8)) := by
  have hinj : Function.Injective (fun (n : Fin 8 → ℤ) i => 2 * n i) := by
    intro a b h; funext i; have := congrFun h i; simp only at this; omega
  rw [← hinj.hasSum_iff (fun y hy => ?_)]
  · have hA := hasSum_pi_prod 8 _ (summ3 ht)
    have hA' := hasSum_pi_prod 8 _ (summ4 ht)
    rw [(hasSum_th3 ht).tsum_eq] at hA
    rw [(hasSum_th4 ht).tsum_eq] at hA'
    refine ((hA.add hA').mul_left (1 / 2)).congr_fun fun n => ?_
    simp only [Function.comp, Ev, gau_even, Finset.prod_mul_distrib, prod_negOne_zpow, sum_even]
    rw [negOne_zpow_eq]
    by_cases h : (∑ i, n i) % 2 = 0
    · have : (2 * ∑ i, n i) % 4 = 0 := by omega
      simp [h, this]
      ring
    · have : ¬ (2 * ∑ i, n i) % 4 = 0 := by omega
      simp [h, this]
  · unfold Ev
    rw [if_neg]
    rintro ⟨h1, -⟩
    exact hy ⟨fun i => y i / 2, by funext i; have := h1 i; simp only; omega⟩

lemma hasSum_Od {t : ℝ} (ht : 0 < t) :
    HasSum (Od t) ((1 / 2) * (evenKernel half t ^ 8 + 0 ^ 8)) := by
  have hinj : Function.Injective (fun (n : Fin 8 → ℤ) i => 2 * n i + 1) := by
    intro a b h; funext i; have := congrFun h i; simp only at this; omega
  rw [← hinj.hasSum_iff (fun y hy => ?_)]
  · have hB := hasSum_pi_prod 8 _ (summ2 ht)
    have hB' := hasSum_pi_prod 8 _ (summ2' ht)
    rw [(hasSum_th2 ht).tsum_eq] at hB
    rw [(hasSum_th2_alt ht).tsum_eq] at hB'
    refine ((hB.add hB').mul_left (1 / 2)).congr_fun fun n => ?_
    simp only [Function.comp, Od, gau_odd, Finset.prod_mul_distrib, prod_negOne_zpow, sum_odd]
    rw [negOne_zpow_eq]
    by_cases h : (∑ i, n i) % 2 = 0
    · have : (2 * ∑ i, n i + 8) % 4 = 0 := by omega
      have h1 : ∀ i, (2 * n i + 1) % 2 = 1 := fun i => by omega
      simp [h, this, h1]
      ring
    · have : ¬ (2 * ∑ i, n i + 8) % 4 = 0 := by omega
      simp [h, this]
  · unfold Od
    rw [if_neg]
    rintro ⟨h1, -⟩
    exact hy ⟨fun i => y i / 2, by funext i; have := h1 i; simp only; omega⟩

/-- **The E8 lattice sum is the Jacobi expression.** For `t > 0`,
`∑_{x ∈ E8} e^{-π t |x|²} = Θ_{E8}(t) = ½(θ₃⁸ + θ₄⁸ + θ₂⁸)(t)`. -/
theorem hasSum_E8ind {t : ℝ} (ht : 0 < t) : HasSum (E8ind t) (thetaE8 t) := by
  have h := (hasSum_Ev ht).add (hasSum_Od ht)
  have e : E8ind t = fun y => Ev t y + Od t y := funext (E8ind_eq t)
  rw [e]
  convert h using 1
  unfold thetaE8
  ring

end Lattice

section Gram

open Matrix CartanMatrix

/-- **The Bourbaki basis of E8 in doubled coordinates.** `Φ v = ∑ⱼ vⱼ · (2αⱼ)` where `αⱼ` are the simple roots,
labelled so that the Dynkin diagram is Mathlib's `CartanMatrix.E₈` (edges `0–2, 1–3, 2–3, 3–4, 4–5, 5–6, 6–7`):
`α₀ = ½(e₁−e₂−⋯−e₇+e₈)`, `α₁ = e₁+e₂`, `α₂ = e₂−e₁`, `α₃ = e₃−e₂`, `α₄ = e₄−e₃`, `α₅ = e₅−e₄`, `α₆ = e₆−e₅`,
`α₇ = e₇−e₆`. -/
def Φ (v : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![v 0 + 2 * v 1 - 2 * v 2, -v 0 + 2 * v 1 + 2 * v 2 - 2 * v 3, -v 0 + 2 * v 3 - 2 * v 4,
    -v 0 + 2 * v 4 - 2 * v 5, -v 0 + 2 * v 5 - 2 * v 6, -v 0 + 2 * v 6 - 2 * v 7, -v 0 + 2 * v 7, v 0]

/-- The integral inverse of `Φ` on the lattice (the divisions are exact on `IsE8` vectors). -/
def Ψ (y : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![y 7, (y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6 + 5 * y 7) / 4,
    (-y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6 + 7 * y 7) / 4,
    (y 2 + y 3 + y 4 + y 5 + y 6 + 5 * y 7) / 2, (y 3 + y 4 + y 5 + y 6 + 4 * y 7) / 2,
    (y 4 + y 5 + y 6 + 3 * y 7) / 2, (y 5 + y 6 + 2 * y 7) / 2, (y 6 + y 7) / 2]

lemma Φ_isE8 (v : Fin 8 → ℤ) : IsE8 (Φ v) := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [Φ]
  · simp [Φ, Fin.sum_univ_eight]; omega

lemma Ψ_Φ (v : Fin 8 → ℤ) : Ψ (Φ v) = v := by
  funext i
  fin_cases i <;> simp [Φ, Ψ] <;> omega

lemma Φ_Ψ {y : Fin 8 → ℤ} (h : IsE8 y) : Φ (Ψ y) = y := by
  have h1 := h.1 1; have h2 := h.1 2; have h3 := h.1 3; have h4 := h.1 4; have h5 := h.1 5
  have h6 := h.1 6; have h7 := h.1 7; have hs := h.2
  simp only [Fin.sum_univ_eight] at hs
  funext i
  fin_cases i <;> simp [Φ, Ψ] <;> omega

/-- The doubled-coordinate norm `|Φ v|²` is `4 vᵀ E₈ v`: the lattice `Φ(ℤ⁸)` has Gram matrix the E₈ Cartan matrix. -/
lemma nrm_Φ (v : Fin 8 → ℤ) : nrm (Φ v) = 4 * (v ⬝ᵥ (E₈ *ᵥ v)) := by
  simp [nrm, Φ, dotProduct, mulVec, E₈, Fin.sum_univ_succ]
  ring

end Gram

section Generic

variable {ι : Type*} [Countable ι]

/-- The nonzero part of the theta series of a family of norms `q`: `∑ₓ e^{-π q(x) t}`. -/
noncomputable def thetaP (q : ι → ℝ) (t : ℝ) : ℝ := ∑' x, rexp (-π * q x * t)

/-- Hypotheses on a family of norms `q` of the nonzero vectors of a lattice: every norm is `≥ 1`, the theta series
converges for every `t > 0`, and `Θ(1/t) = t^4 Θ(t)` where `Θ = 1 + thetaP`. -/
structure ThetaData (q : ι → ℝ) : Prop where
  one_le : ∀ x, 1 ≤ q x
  summable : ∀ t : ℝ, 0 < t → Summable fun x => rexp (-π * q x * t)
  feq : ∀ t : ℝ, 0 < t →
    1 + ∑' x, rexp (-π * q x * (1 / t)) = t ^ 4 * (1 + ∑' x, rexp (-π * q x * t))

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

/-- **The weak FE-pair of a lattice theta series**: `f = g = Θ = 1 + thetaP`, weight `k = 4`, root number `ε = 1`,
constant terms `f₀ = g₀ = 1`. -/
noncomputable def thetaFE (hd : ThetaData q) : WeakFEPair ℂ where
  f := fun t => ((1 + thetaP q t : ℝ) : ℂ)
  g := fun t => ((1 + thetaP q t : ℝ) : ℂ)
  k := 4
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
    have : (1 + thetaP q (1 / x) : ℝ) = x ^ (4 : ℝ) * (1 + thetaP q x) := by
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

/-- The Mellin integrand of the nonzero theta series is integrable for real `σ > 4` (from the weak FE-pair). -/
lemma integrableOn_G (hd : ThetaData q) {σ : ℝ} (hσ : 4 < σ) :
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

/-- **Summability of the Epstein series**, for real `σ > 4`: `∑ₓ q(x)^{-σ} < ∞`. No lattice-point counting: it
follows from the Mellin convergence given by the functional equation. -/
lemma summable_rpow (hd : ThetaData q) {σ : ℝ} (hσ : 4 < σ) : Summable fun x => 1 / q x ^ σ := by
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

/-- The Epstein zeta function of the family `q`: `Z(w) = ∑ₓ q(x)^{-w}` (absolutely convergent for `Re w > 4`
under `ThetaData`, `summable_rpow`). -/
noncomputable def epstein (q : ι → ℝ) (w : ℂ) : ℂ := ∑' x, ((q x : ℝ) : ℂ) ^ (-w)

/-- **Step 1, termwise Mellin identity.** For `Re s > 4`, the Mellin transform of the nonzero theta series, which is
`Λ(s)` of the weak FE-pair, is the termwise sum `∑ₓ π^{-s} Γ(s) q(x)^{-s}`. -/
theorem hasSum_mellin_thetaFE (hd : ThetaData q) {s : ℂ} (hs : 4 < s.re) :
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

/-- **Step 1.** For `Re s > 4`: `Λ(s) = π^{-s} Γ(s) Z(s)`, with `Z` the Epstein zeta function. -/
theorem Λ_eq_epstein (hd : ThetaData q) {s : ℂ} (hs : 4 < s.re) :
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

/-- The regularised periodized ground state: subtract the pole `u^{-8}` at `0`. -/
noncomputable def periodizedReg (q : ι → ℝ) (u : ℝ) : ℝ := periodized q u - (u ^ 8)⁻¹

/-- **Mellin transform of `P`, region of convergence.** For `Re s > 8`, `𝓜P(s) = ½ Λ(s/2)`. -/
theorem hasMellin_periodized (hd : ThetaData q) {s : ℂ} (hs : 8 < s.re) :
    HasMellin (fun u => ((periodized q u : ℝ) : ℂ)) s ((1 / 2 : ℂ) * (thetaFE hd).Λ (s / 2)) := by
  have hk : (thetaFE hd).k < (s / 2).re := by simp [thetaFE]; linarith
  have hM := (thetaFE hd).hasMellin hk
  refine hasMellin_comp_sq hM (fun u hu => ?_)
  simp [thetaFE, periodized]

/-- **Step 1 in the `u`-variable.** For `Re s > 8`: `𝓜P(s) = ½ π^{-s/2} Γ(s/2) Z(s/2)`, `Z` the Epstein zeta. -/
theorem mellin_periodized_eq_epstein (hd : ThetaData q) {s : ℂ} (hs : 8 < s.re) :
    mellin (fun u => ((periodized q u : ℝ) : ℂ)) s =
      (1 / 2 : ℂ) * ((π : ℂ) ^ (-(s / 2)) * Complex.Gamma (s / 2) * epstein q (s / 2)) := by
  rw [(hasMellin_periodized hd hs).2, Λ_eq_epstein hd (by simp; linarith)]

/-- **Strip form.** For `0 < Re s < 8`, the regularised ground state `P(u) − u^{-8}` has a convergent Mellin
transform, equal to `½ Λ(s/2)`, the analytic continuation of the Epstein–Mellin expression. -/
theorem hasMellin_periodizedReg (hd : ThetaData q) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 8) :
    HasMellin (fun u => ((periodizedReg q u : ℝ) : ℂ)) s ((1 / 2 : ℂ) * (thetaFE hd).Λ (s / 2)) := by
  have hs0 : 0 < (s / 2).re := by simpa using h0
  have hs1 : (s / 2).re < (thetaFE hd).k := by simp [thetaFE]; linarith
  have hM := hasMellin_strip (thetaFE hd) hs0 hs1
  refine hasMellin_comp_sq hM (fun u hu => ?_)
  have h8 : (u ^ (2 : ℝ)) ^ (-(4 : ℝ)) = (u ^ 8)⁻¹ := by
    rw [← Real.rpow_mul hu.le, show (2 : ℝ) * -4 = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu.le,
      Real.rpow_natCast]
  simp [thetaFE, periodizedReg, periodized]
  norm_cast; ring

/-- **Functional equation of the weak FE-pair**: `Λ(4 − w) = Λ(w)`. -/
theorem Λ_functional (hd : ThetaData q) (w : ℂ) : (thetaFE hd).Λ (4 - w) = (thetaFE hd).Λ w := by
  have h := (thetaFE hd).functional_equation w
  have hs : (thetaFE hd).symm.Λ w = (thetaFE hd).Λ w := by
    simp [WeakFEPair.Λ, WeakFEPair.Λ₀, WeakFEPair.f_modif, thetaFE]
  rw [hs] at h
  have hk : ((thetaFE hd).k : ℂ) = 4 := by simp [thetaFE]
  have he : (thetaFE hd).ε = 1 := rfl
  rw [hk, he, one_smul] at h
  exact h

/-- `Λ` is holomorphic away from its two simple poles `w = 0` and `w = 4`. -/
theorem Λ_differentiableAt (hd : ThetaData q) {w : ℂ} (h0 : w ≠ 0) (h4 : w ≠ 4) :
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

section E8Data

/-- The nonzero vectors of the E8 lattice (doubled coordinates). -/
abbrev E8Nz : Type := {y : Fin 8 → ℤ // IsE8 y ∧ y ≠ 0}

/-- Every nonzero E8 vector has norm `|x|² ≥ 1` (in fact `≥ 2`): `|y|² ≥ 4` in doubled coordinates. -/
lemma four_le_nrm {y : Fin 8 → ℤ} (h : IsE8 y) (hy : y ≠ 0) : 4 ≤ nrm y := by
  have hsq : ∀ i, 0 ≤ y i ^ 2 := fun i => sq_nonneg _
  rcases Int.emod_two_eq_zero_or_one (y 0) with h0 | h0
  · obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hy (funext hcon)
    have hev : y i % 2 = 0 := by rw [h.1 i, h0]
    have h4 : 4 ≤ y i ^ 2 := by
      obtain ⟨k, hk⟩ : ∃ k, y i = 2 * k := ⟨y i / 2, by omega⟩
      have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hi hk
      have : 0 < k ^ 2 := by positivity
      rw [hk]; nlinarith
    exact h4.trans (Finset.single_le_sum (fun j _ => hsq j) (Finset.mem_univ i))
  · have h1 : ∀ i, 1 ≤ y i ^ 2 := fun i => by
      have hi : y i ≠ 0 := fun h' => by have := h.1 i; omega
      have : 0 < y i ^ 2 := by positivity
      omega
    have : ∑ _i : Fin 8, (1 : ℤ) ≤ nrm y := Finset.sum_le_sum fun i _ => h1 i
    simp at this
    omega

lemma one_le_Qe {y : Fin 8 → ℤ} (h : IsE8 y) (hy : y ≠ 0) : 1 ≤ Qe y := by
  have := four_le_nrm h hy
  unfold Qe
  have : (4 : ℝ) ≤ (nrm y : ℝ) := by exact_mod_cast this
  linarith

lemma E8ind_zero (t : ℝ) : E8ind t 0 = 1 := by
  have : IsE8 (0 : Fin 8 → ℤ) := ⟨fun i => by simp, by simp⟩
  simp [E8ind, this, gau, Qe, nrm]

/-- The sum over the nonzero E8 vectors is `Θ_{E8}(t) − 1`. -/
lemma hasSum_E8Nz {t : ℝ} (ht : 0 < t) :
    HasSum (fun x : E8Nz => rexp (-π * Qe x.1 * t)) (thetaE8 t - 1) := by
  have h := hasSum_ite_sub_hasSum (hasSum_E8ind ht) 0
  rw [E8ind_zero] at h
  have hS : (fun y : Fin 8 → ℤ => if y = 0 then 0 else E8ind t y) =
      {y : Fin 8 → ℤ | IsE8 y ∧ y ≠ 0}.indicator (gau t) := by
    funext y
    by_cases h0 : y = 0
    · simp [h0]
    · by_cases h8 : IsE8 y <;> simp [h0, h8, E8ind, Set.indicator]
  rw [hS] at h
  exact (hasSum_subtype_iff_indicator (f := gau t)
    (s := {y : Fin 8 → ℤ | IsE8 y ∧ y ≠ 0})).mpr h

/-- **Step 2 package.** The nonzero E8 vectors with their norms `|x|²` satisfy `ThetaData`: norms `≥ 1`, convergent
theta series, and the weight-4 inversion `Θ(1/t) = t⁴ Θ(t)`. -/
theorem e8_thetaData : ThetaData (fun x : E8Nz => Qe x.1) where
  one_le := fun x => one_le_Qe x.2.1 x.2.2
  summable := fun t ht => (hasSum_E8Nz ht).summable
  feq := fun t ht => by
    have h1 := (hasSum_E8Nz (one_div_pos.mpr ht)).tsum_eq
    have h2 := (hasSum_E8Nz ht).tsum_eq
    rw [h1, h2, thetaE8_inversion ht]
    ring

end E8Data

section Main

open Matrix CartanMatrix

/-- The nonzero vectors of `ℤ⁸`, the index set of the E8 Epstein series in Cartan coordinates. -/
abbrev ZNz : Type := {v : Fin 8 → ℤ // v ≠ 0}

/-- **The E8 quadratic form** `Q(v) = vᵀ E₈ v`, `E₈ = CartanMatrix.E₈` (even, unimodular, positive definite). -/
noncomputable def Qz (v : ZNz) : ℝ := ((v.1 ⬝ᵥ (E₈ *ᵥ v.1) : ℤ) : ℝ)

lemma Φ_zero : Φ (0 : Fin 8 → ℤ) = 0 := by funext i; fin_cases i <;> simp [Φ]

lemma Ψ_zero : Ψ (0 : Fin 8 → ℤ) = 0 := by funext i; fin_cases i <;> simp [Ψ]

/-- **The Gram equivalence.** `v ↦ Φ v` identifies the nonzero vectors of `ℤ⁸` with the nonzero vectors of the
coordinate model of E8, and `Qe (Φ v) = vᵀ E₈ v`. -/
def eZ : ZNz ≃ E8Nz where
  toFun v := ⟨Φ v.1, Φ_isE8 _, fun h => v.2 (by
    have := Ψ_Φ v.1; rw [h, Ψ_zero] at this; exact this.symm)⟩
  invFun y := ⟨Ψ y.1, fun h => y.2.2 (by
    have := Φ_Ψ y.2.1; rw [h, Φ_zero] at this; exact this.symm)⟩
  left_inv v := Subtype.ext (Ψ_Φ v.1)
  right_inv y := Subtype.ext (Φ_Ψ y.2.1)

lemma Qe_eZ (v : ZNz) : Qe (eZ v).1 = Qz v := by
  simp only [eZ, Equiv.coe_fn_mk, Qe, nrm_Φ, Qz]
  push_cast
  ring

/-- **Step 2.** The nonzero vectors of `ℤ⁸` with the E8 form `Q = vᵀE₈v` satisfy `ThetaData`: `Q ≥ 1`, convergent
theta series, and `Θ(1/t) = t⁴ Θ(t)` for `Θ(t) = ∑_{v ∈ ℤ⁸} e^{-π t Q(v)}`. -/
theorem e8Z_thetaData : ThetaData Qz := by
  have h := e8_thetaData.comp_equiv eZ
  have e : (fun k : ZNz => Qe (eZ k).1) = Qz := funext Qe_eZ
  rwa [e] at h

/-- **Even norms.** `vᵀ E₈ v` is an even integer for every `v ∈ ℤ⁸` (explicitly `2(∑ vᵢ² − ∑_{edges} vᵢvⱼ)`). -/
theorem Qz_even (v : Fin 8 → ℤ) : ∃ m : ℤ, v ⬝ᵥ (E₈ *ᵥ v) = 2 * m :=
  ⟨v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2 + v 7 ^ 2
    - (v 0 * v 2 + v 1 * v 3 + v 2 * v 3 + v 3 * v 4 + v 4 * v 5 + v 5 * v 6 + v 6 * v 7), by
    simp [dotProduct, mulVec, E₈, Fin.sum_univ_succ]
    ring⟩

/-- **Minimal norm.** Every nonzero `v ∈ ℤ⁸` has `vᵀ E₈ v ≥ 2` (from the coordinate model and evenness). -/
theorem two_le_Qz (v : ZNz) : 2 ≤ v.1 ⬝ᵥ (E₈ *ᵥ v.1) := by
  have h := four_le_nrm (Φ_isE8 v.1) ((eZ v).2.2)
  rw [nrm_Φ] at h
  obtain ⟨m, hm⟩ := Qz_even v.1
  omega

/-- **Unimodularity** (covolume `1`): `det E₈ = 1` (Mathlib's `CartanMatrix.E₈_det`; at the ym_gap pin, `E8Hodge.E₈_det`). -/
theorem e8_det : E₈.det = 1 := RH.Plans.E8Hodge.E₈_det

/-- The E8 weak FE-pair. -/
noncomputable def E8FE : WeakFEPair ℂ := thetaFE e8Z_thetaData

/-- **The E8 Epstein zeta function** `Z_{E8}(w) = ∑_{v ∈ ℤ⁸∖0} (vᵀ E₈ v)^{-w}` (convergent for `Re w > 4`). -/
noncomputable def ZE8 (w : ℂ) : ℂ := epstein Qz w

/-- **The E8 absorption state** `P₈(u) = ∑_{v ∈ ℤ⁸∖0} e^{-π u² Q(v)}`, the periodization of the 8-dimensional
Gaussian ground state over the E8 lattice (without the normalisation `2^{8/4}` of `ξ₈`, a constant factor `4`). -/
noncomputable def P8 (u : ℝ) : ℝ := periodized Qz u

/-- The regularised absorption state `P₈(u) − u^{-8}`. -/
noncomputable def P8reg (u : ℝ) : ℝ := periodizedReg Qz u

/-- `P₈(u) = ∑_{v ≠ 0} e^{-π u² Q(v)}`. -/
theorem P8_eq (u : ℝ) : P8 u = ∑' v : ZNz, rexp (-π * Qz v * u ^ 2) := rfl

/-- **The theta function of E8 is the Jacobi expression**: `1 + ∑_{v ≠ 0} e^{-π t Q(v)} = ½(θ₃⁸ + θ₄⁸ + θ₂⁸)(t)`. -/
theorem theta_E8_eq_jacobi {t : ℝ} (ht : 0 < t) : 1 + thetaP Qz t = thetaE8 t := by
  have h := (hasSum_E8Nz ht).tsum_eq
  have := eZ.tsum_eq (fun y : E8Nz => rexp (-π * Qe y.1 * t))
  have e : (fun v : ZNz => rexp (-π * Qe (eZ v).1 * t)) = fun v => rexp (-π * Qz v * t) := by
    funext v; rw [Qe_eZ]
  simp only [e] at this
  unfold thetaP
  rw [this, h]; ring

/-- **Step 2: the weight-4 theta functional equation of E8**, `Θ(1/t) = t⁴ Θ(t)`, with `Θ = 1 + ∑_{v≠0}`. -/
theorem theta_E8_inversion {t : ℝ} (ht : 0 < t) :
    1 + thetaP Qz (1 / t) = t ^ 4 * (1 + thetaP Qz t) := by
  rw [theta_E8_eq_jacobi ht, theta_E8_eq_jacobi (one_div_pos.mpr ht), thetaE8_inversion ht]

/-- **Step 1 (convergence).** `∑_{v ≠ 0} Q(v)^{-σ}` converges for real `σ > 4`, i.e. the Epstein zeta
`Z_{E8}(s/2)` for `Re s > 8`. -/
theorem summable_E8_epstein {σ : ℝ} (hσ : 4 < σ) : Summable fun v : ZNz => 1 / Qz v ^ σ :=
  summable_rpow e8Z_thetaData hσ

/-- **Step 1 (termwise Mellin identity).** For `Re s > 4`, `∑_{v ≠ 0} π^{-s} Γ(s) Q(v)^{-s}` converges to `Λ(s)`. -/
theorem hasSum_mellin_E8 {s : ℂ} (hs : 4 < s.re) :
    HasSum (fun v : ZNz => (π : ℂ) ^ (-s) * Complex.Gamma s * 1 / ((Qz v : ℝ) : ℂ) ^ s) (E8FE.Λ s) :=
  hasSum_mellin_thetaFE e8Z_thetaData hs

/-- **Step 1.** `Λ_{E8}(s) = π^{-s} Γ(s) Z_{E8}(s)` for `Re s > 4`. -/
theorem Λ_E8_eq_epstein {s : ℂ} (hs : 4 < s.re) :
    E8FE.Λ s = (π : ℂ) ^ (-s) * Complex.Gamma s * ZE8 s :=
  Λ_eq_epstein e8Z_thetaData hs

/-- **Step 1, in the `u`-variable.** For `Re s > 8`: the Mellin transform of the E8 absorption state is
`𝓜P₈(s) = ½ π^{-s/2} Γ(s/2) ∑_{v ≠ 0} Q(v)^{-s/2}`; the integral converges. -/
theorem hasMellin_P8_epstein {s : ℂ} (hs : 8 < s.re) :
    HasMellin (fun u => ((P8 u : ℝ) : ℂ)) s
      ((1 / 2 : ℂ) * ((π : ℂ) ^ (-(s / 2)) * Complex.Gamma (s / 2) * ZE8 (s / 2))) := by
  have h := hasMellin_periodized e8Z_thetaData hs
  rwa [Λ_eq_epstein e8Z_thetaData (by simp; linarith)] at h

/-- **The absorption-spectrum functional.** `Λ₈(s) := ½ Λ_{E8}(s/2)`, so `𝓜P₈ = Λ₈` for `Re s > 8`. -/
noncomputable def Λ8 (s : ℂ) : ℂ := (1 / 2 : ℂ) * E8FE.Λ (s / 2)

/-- **Step 3, symmetry.** `Λ₈(8 − s) = Λ₈(s)`: the Mellin spectrum of the absorption state is symmetric about
`Re s = 4`, i.e. `Λ_{E8}(4 − w) = Λ_{E8}(w)` for `w = s/2` (weight `4`: `k ↔ 4 − k`). -/
theorem Λ8_functional (s : ℂ) : Λ8 (8 - s) = Λ8 s := by
  unfold Λ8
  have : (8 - s) / 2 = 4 - s / 2 := by ring
  rw [this]
  exact congrArg _ (Λ_functional e8Z_thetaData (s / 2))

/-- **Step 3, strip form.** For `0 < Re s < 8` the regularised state `P₈(u) − u^{-8}` has a convergent Mellin
transform equal to `Λ₈(s)`, the analytic continuation of the Epstein–Mellin expression across the critical strip. -/
theorem hasMellin_P8reg {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 8) :
    HasMellin (fun u => ((P8reg u : ℝ) : ℂ)) s (Λ8 s) :=
  hasMellin_periodizedReg e8Z_thetaData h0 h1

/-- **Step 3, absorption statement.** In the strip, the regularised Mellin spectrum of `P₈` vanishes exactly where
the continued Epstein–theta transform `Λ_{E8}(s/2)` does. -/
theorem mellin_P8reg_eq_zero_iff {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 8) :
    mellin (fun u => ((P8reg u : ℝ) : ℂ)) s = 0 ↔ E8FE.Λ (s / 2) = 0 := by
  rw [(hasMellin_P8reg h0 h1).2, Λ8]
  simp

end Main

section ThetaOnH

open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

/-- The E8 quadratic form `Q(v) = vᵀ E₈ v` on all of `ℤ⁸` (an even nonnegative integer). -/
def Qi (v : Fin 8 → ℤ) : ℤ := v ⬝ᵥ (E₈ *ᵥ v)

lemma Qi_even (v : Fin 8 → ℤ) : Qi v = 2 * (Qi v / 2) := by
  obtain ⟨m, hm⟩ := Qz_even v
  have : Qi v = 2 * m := hm
  omega

lemma Qi_nonneg (v : Fin 8 → ℤ) : 0 ≤ Qi v := by
  by_cases h : v = 0
  · simp [Qi, h]
  · have : 2 ≤ v ⬝ᵥ (E₈ *ᵥ v) := two_le_Qz ⟨v, h⟩
    unfold Qi
    omega

lemma Qz_eq_Qi (v : ZNz) : Qz v = ((Qi v.1 : ℤ) : ℝ) := rfl

/-- Summability of the real theta series over all of `ℤ⁸` (the zero vector added back). -/
lemma summable_Qi {t : ℝ} (ht : 0 < t) :
    Summable fun v : Fin 8 → ℤ => rexp (-π * (Qi v : ℝ) * t) := by
  have h := e8Z_thetaData.summable t ht
  simp only [Qz_eq_Qi] at h
  refine summable_subtype_and_compl (s := {v : Fin 8 → ℤ | v ≠ 0}) |>.mp ⟨h, ?_⟩
  have hfin : ({v : Fin 8 → ℤ | v ≠ 0}ᶜ : Set (Fin 8 → ℤ)).Finite :=
    (Set.finite_singleton (0 : Fin 8 → ℤ)).subset (fun x hx => by simpa using hx)
  have := hfin.to_subtype
  exact Summable.of_finite

/-- **The E8 theta function on `ℍ`**: `Θ(τ) = ∑_{v ∈ ℤ⁸} exp(π i τ Q(v))`, `Q(v) = vᵀ E₈ v` (as a function on `ℂ`,
meaningful for `Im τ > 0`; in `q = e^{2πiτ}` it is `∑ r(n) qⁿ`, `r(n) = #{Q = 2n}`). -/
noncomputable def ThetaE8c (τ : ℂ) : ℂ := ∑' v : Fin 8 → ℤ, cexp (π * I * (Qi v : ℂ) * τ)

lemma norm_theta_term (v : Fin 8 → ℤ) (τ : ℂ) :
    ‖cexp (π * I * (Qi v : ℂ) * τ)‖ = rexp (-π * (Qi v : ℝ) * τ.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

lemma summable_theta_term {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun v : Fin 8 → ℤ => cexp (π * I * (Qi v : ℂ) * τ) :=
  Summable.of_norm (by simpa only [norm_theta_term] using summable_Qi hτ)

/-- `Θ` is holomorphic on the upper half plane. -/
theorem differentiableOn_ThetaE8c : DifferentiableOn ℂ ThetaE8c {τ : ℂ | 0 < τ.im} := by
  intro τ hτ
  have hτ' : 0 < τ.im := hτ
  have hε : 0 < τ.im / 2 := by linarith
  have hU : IsOpen {w : ℂ | τ.im / 2 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have h := differentiableOn_tsum_of_summable_norm
    (u := fun v : Fin 8 → ℤ => rexp (-π * (Qi v : ℝ) * (τ.im / 2)))
    (F := fun v w => cexp (π * I * (Qi v : ℂ) * w)) (U := {w : ℂ | τ.im / 2 < w.im})
    (summable_Qi hε) (fun v => by fun_prop) hU (fun v w hw => by
      rw [norm_theta_term]
      apply Real.exp_le_exp.mpr
      have h0 : (0 : ℝ) ≤ Qi v := by exact_mod_cast Qi_nonneg v
      have : (τ.im / 2 : ℝ) < w.im := hw
      nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le h0])
  exact (h.differentiableAt (hU.mem_nhds (by show τ.im / 2 < τ.im; linarith))).differentiableWithinAt

/-- The real theta series `Θ(t) = ∑_{v ∈ ℤ⁸} e^{-π t Q(v)}`. -/
noncomputable def thetaR (t : ℝ) : ℝ := ∑' v : Fin 8 → ℤ, rexp (-π * (Qi v : ℝ) * t)

lemma thetaR_eq {t : ℝ} (ht : 0 < t) : thetaR t = 1 + thetaP Qz t := by
  have h := (summable_Qi ht).tsum_eq_add_tsum_ite (0 : Fin 8 → ℤ)
  have h0 : rexp (-π * (Qi 0 : ℝ) * t) = 1 := by simp [Qi]
  unfold thetaR
  rw [h, h0]
  congr 1
  have e : (fun v : Fin 8 → ℤ => if v = 0 then 0 else rexp (-π * (Qi v : ℝ) * t)) =
      {v : Fin 8 → ℤ | v ≠ 0}.indicator (fun v => rexp (-π * (Qi v : ℝ) * t)) := by
    funext v; by_cases hv : v = 0 <;> simp [Set.indicator, hv]
  rw [e, ← tsum_subtype]
  rfl

lemma ThetaE8c_imag {t : ℝ} (ht : 0 < t) : ThetaE8c (I * t) = (thetaR t : ℂ) := by
  unfold ThetaE8c thetaR
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun v => ?_
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

lemma thetaR_inv {t : ℝ} (ht : 0 < t) : thetaR (1 / t) = t ^ 4 * thetaR t := by
  rw [thetaR_eq ht, thetaR_eq (one_div_pos.mpr ht)]
  exact theta_E8_inversion ht

lemma neg_inv_im_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  have hn : 0 < Complex.normSq τ := Complex.normSq_pos.mpr (fun h => by simp [h] at hτ)
  have : (-1 / τ).im = τ.im / Complex.normSq τ := by
    rw [neg_div, one_div, Complex.neg_im, Complex.inv_im]; ring
  rw [this]; positivity

lemma ThetaE8c_S_imag {t : ℝ} (ht : 0 < t) :
    ThetaE8c (-1 / (I * t)) = (I * t) ^ 4 * ThetaE8c (I * t) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have e : -1 / (I * (t : ℂ)) = I * ((1 / t : ℝ) : ℂ) := by
    push_cast
    field_simp
    rw [Complex.I_sq]
  rw [e, ThetaE8c_imag (one_div_pos.mpr ht), ThetaE8c_imag ht, thetaR_inv ht]
  have : (I * (t : ℂ)) ^ 4 = (t : ℂ) ^ 4 := by
    rw [mul_pow]
    have : I ^ 4 = (1 : ℂ) := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
    rw [this, one_mul]
  rw [this]
  push_cast
  ring

/-- **The S-law**: `Θ(−1/τ) = τ⁴ Θ(τ)` for all `τ` in the upper half plane, from the inversion on the
imaginary axis by the identity theorem. -/
theorem ThetaE8c_S {τ : ℂ} (hτ : 0 < τ.im) : ThetaE8c (-1 / τ) = τ ^ 4 * ThetaE8c τ := by
  set U : Set ℂ := {τ : ℂ | 0 < τ.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hne : ∀ z ∈ U, z ≠ 0 := fun z hz h => by
    have : 0 < z.im := hz
    simp [h] at this
  have h1 : DifferentiableOn ℂ (fun z : ℂ => -1 / z) U :=
    (differentiableOn_const _).div differentiableOn_id hne
  have h2 : DifferentiableOn ℂ (fun z : ℂ => ThetaE8c (-1 / z)) U :=
    differentiableOn_ThetaE8c.comp h1 (fun z hz => neg_inv_im_pos hz)
  have h3 : DifferentiableOn ℂ (fun z : ℂ => ThetaE8c (-1 / z) - z ^ 4 * ThetaE8c z) U :=
    h2.sub ((differentiableOn_id.pow 4).mul differentiableOn_ThetaE8c)
  have hA := h3.analyticOnNhd hUo
  have hI : (I : ℂ) ∈ U := by show 0 < (I : ℂ).im; simp
  have hfreq : ∃ᶠ z in 𝓝[≠] (I : ℂ), (fun z : ℂ => ThetaE8c (-1 / z) - z ^ 4 * ThetaE8c z) z = 0 := by
    have hT : Filter.Tendsto (fun t : ℝ => I * (t : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (I : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous fun t : ℝ => I * (t : ℂ) := by fun_prop
        have := hc.tendsto 1
        simp only [Complex.ofReal_one, mul_one] at this
        exact tendsto_nhdsWithin_of_tendsto_nhds this
      · refine eventually_nhdsWithin_of_forall fun t ht => ?_
        intro h
        simp only [Set.mem_singleton_iff] at h ⊢
        have : (t : ℂ) = 1 := by
          have := mul_left_cancel₀ Complex.I_ne_zero (h.trans (mul_one I).symm)
          exact this
        exact ht (by exact_mod_cast this)
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] (1 : ℝ),
        (fun z : ℂ => ThetaE8c (-1 / z) - z ^ 4 * ThetaE8c z) (I * (t : ℂ)) = 0 := by
      have hpos : ∀ᶠ t : ℝ in 𝓝[≠] (1 : ℝ), 0 < t :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
      filter_upwards [hpos] with t ht
      simp only [ThetaE8c_S_imag ht, sub_self]
    exact hT.frequently hev.frequently
  have hP : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  have := hA.eqOn_zero_of_preconnected_of_frequently_eq_zero hP hI hfreq
  have h := this (show τ ∈ U from hτ)
  simp only [Pi.zero_apply] at h
  exact sub_eq_zero.mp h

/-- **The T-law**: `Θ(τ + 1) = Θ(τ)` (termwise, because `Q(v)` is even). -/
theorem ThetaE8c_add_one (τ : ℂ) : ThetaE8c (τ + 1) = ThetaE8c τ := by
  unfold ThetaE8c
  refine tsum_congr fun v => ?_
  have h : (π : ℂ) * I * (Qi v : ℂ) * (τ + 1) =
      π * I * (Qi v : ℂ) * τ + ((Qi v / 2 : ℤ) : ℂ) * (2 * π * I) := by
    have h2 : (Qi v : ℂ) = 2 * ((Qi v / 2 : ℤ) : ℂ) := by exact_mod_cast Qi_even v
    rw [h2]; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `Θ` as a function on `ℍ`. -/
noncomputable def ThetaH : UpperHalfPlane → ℂ := fun τ => ThetaE8c τ

set_option backward.isDefEq.respectTransparency.types false in
open ModularForm UpperHalfPlane in
lemma ThetaH_T : ThetaH ∣[(4 : ℤ)] ModularGroup.T = ThetaH := by
  ext z
  rw [SL_slash_apply, denom, modular_T_smul, ModularGroup.T]
  simp [ThetaH]
  rw [add_comm, ThetaE8c_add_one]

set_option backward.isDefEq.respectTransparency.types false in
open ModularForm UpperHalfPlane in
lemma ThetaH_S : ThetaH ∣[(4 : ℤ)] ModularGroup.S = ThetaH := by
  ext z
  rw [SL_slash_apply, modular_S_smul]
  simp [ThetaH, denom, ModularGroup.S]
  have h := ThetaE8c_S z.im_pos
  rw [neg_div, one_div] at h
  rw [h]
  have : (z : ℂ) ≠ 0 := z.ne_zero
  field_simp

lemma norm_ThetaE8c_le {τ : ℂ} (h1 : 1 ≤ τ.im) : ‖ThetaE8c τ‖ ≤ thetaR 1 := by
  have hpos : 0 < τ.im := lt_of_lt_of_le one_pos h1
  have hs : Summable fun v : Fin 8 → ℤ => ‖cexp (π * I * (Qi v : ℂ) * τ)‖ := by
    simpa only [norm_theta_term] using summable_Qi hpos
  unfold ThetaE8c thetaR
  refine (norm_tsum_le_tsum_norm hs).trans (Summable.tsum_le_tsum (fun v => ?_) hs (by
    simpa using summable_Qi (one_pos : (0 : ℝ) < 1)))
  rw [norm_theta_term]
  apply Real.exp_le_exp.mpr
  have h0 : (0 : ℝ) ≤ Qi v := by exact_mod_cast Qi_nonneg v
  nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le h0]

lemma ThetaH_bdd : UpperHalfPlane.IsBoundedAtImInfty ThetaH := by
  rw [UpperHalfPlane.IsBoundedAtImInfty, Filter.BoundedAtFilter]
  refine Asymptotics.IsBigO.of_bound (thetaR 1) ?_
  rw [Filter.Eventually, UpperHalfPlane.atImInfty_mem]
  refine ⟨1, fun z hz => ?_⟩
  simpa [ThetaH] using norm_ThetaE8c_le (τ := z) hz

open ModularForm UpperHalfPlane in
/-- **`Θ_{E8}` is a modular form of weight 4 for `SL₂(ℤ)`**, with `Θ(τ) = ∑_{v ∈ ℤ⁸} exp(π i τ vᵀE₈v)`:
holomorphic on `ℍ` (locally uniform convergence), bounded at `i∞`, invariant under `T` (the form is even) and under
`S` with factor `τ⁴` (the inversion `Θ(1/t) = t⁴Θ(t)` of `theta_E8_inversion`, extended off the imaginary axis
by the identity theorem). -/
noncomputable def thetaE8MF : ModularForm 𝒮ℒ 4 where
  toFun := ThetaH
  slash_action_eq' A hA := by
    obtain ⟨A, rfl⟩ := hA
    exact SlashInvariantForm.slash_action_generators_SL2Z ThetaH_S ThetaH_T A
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine differentiableOn_ThetaE8c.congr (fun z hz => ?_)
    simp [ThetaH, ofComplex_apply_of_im_pos hz]
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [SlashInvariantForm.slash_action_generators_SL2Z ThetaH_S ThetaH_T]
    exact ThetaH_bdd

/-- `r(m) = #{v ∈ ℤ⁸ : vᵀ E₈ v = 2m}`, the number of lattice vectors of norm `2m`. -/
noncomputable def rE8 (m : ℕ) : ℕ := Nat.card {v : Fin 8 → ℤ // Qi v = 2 * (m : ℤ)}

/-- The half-norm `m = Q(v)/2` as a natural number. -/
def Qh (v : Fin 8 → ℤ) : ℕ := (Qi v / 2).toNat

lemma Qh_eq_iff (v : Fin 8 → ℤ) (m : ℕ) : Qh v = m ↔ Qi v = 2 * (m : ℤ) := by
  have h1 := Qi_even v
  have h2 := Qi_nonneg v
  unfold Qh
  omega

lemma Qi_eq_zero {v : Fin 8 → ℤ} (h : Qi v = 0) : v = 0 := by
  by_contra hv
  have : 2 ≤ v ⬝ᵥ (E₈ *ᵥ v) := two_le_Qz ⟨v, hv⟩
  unfold Qi at h
  omega

lemma rE8_zero : rE8 0 = 1 := by
  unfold rE8
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨0, by simp [Qi]⟩⟩⟩
  have ha := Qi_eq_zero (by simpa using a.2)
  have hb := Qi_eq_zero (by simpa using b.2)
  rw [ha, hb]

/-- Grouping a summable family on `ℤ⁸` by the half-norm: `∑_v φ(Q(v)/2) = ∑_m r(m) φ(m)`. -/
lemma hasSum_fibre {a : ℂ} (φ : ℕ → ℂ) (h : HasSum (fun v : Fin 8 → ℤ => φ (Qh v)) a) :
    HasSum (fun m : ℕ => (rE8 m : ℂ) * φ m) a := by
  have h2 := h.tsum_fiberwise Qh
  have key : ∀ m : ℕ, ∑' b : (Qh ⁻¹' {m}), φ (Qh b) = (rE8 m : ℂ) * φ m := fun m => by
    have e : ∑' b : (Qh ⁻¹' {m}), φ (Qh b) = ∑' _ : (Qh ⁻¹' {m}), φ m :=
      tsum_congr fun b => by rw [show Qh b = m from b.2]
    rw [e, tsum_const, nsmul_eq_mul]
    congr 2
    exact Nat.card_congr (Equiv.subtypeEquivRight fun v => Qh_eq_iff v m)
  simpa only [key] using h2

/-- **The q-expansion of `Θ_{E8}`**: for `τ ∈ ℍ`, `Θ(τ) = ∑_m r(m) qᵐ` with `q = e^{2πiτ}`. -/
theorem hasSum_theta_q (τ : UpperHalfPlane) :
    HasSum (fun m : ℕ => (rE8 m : ℂ) • Function.Periodic.qParam (1 : ℝ) τ ^ m) (ThetaH τ) := by
  have hs := (summable_theta_term τ.im_pos).hasSum
  have e : (fun v : Fin 8 → ℤ => cexp (π * I * (Qi v : ℂ) * τ)) =
      fun v => (cexp (2 * π * I * τ)) ^ (Qh v) := by
    funext v
    rw [← Complex.exp_nat_mul]
    congr 1
    have h2 : (Qi v : ℂ) = 2 * (Qh v : ℂ) := by
      have := (Qh_eq_iff v (Qh v)).mp rfl
      exact_mod_cast this
    rw [h2]; ring
  have hs' : HasSum (fun v : Fin 8 → ℤ => (cexp (2 * π * I * τ)) ^ (Qh v)) (ThetaE8c τ) := by
    rw [← e]; exact hs
  have := hasSum_fibre (fun m => (cexp (2 * π * I * τ)) ^ m) hs'
  simpa [Function.Periodic.qParam, ThetaH, smul_eq_mul, nsmul_eq_mul] using this

open ModularForm EisensteinSeries UpperHalfPlane in
/-- **`Θ_{E8} = E₄`.** The lattice theta function of `E₈`, a weight-4 modular form for `SL₂(ℤ)`, equals the
normalised Eisenstein series `E₄` of Mathlib: the space `M₄(SL₂(ℤ))` is one-dimensional
(`levelOne_weight_four_rank_one`) and both have constant `q`-coefficient `1`. -/
theorem thetaE8MF_eq_E4 : thetaE8MF = E₄ := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c • (E₄ : ModularForm 𝒮ℒ 4) = thetaE8MF :=
    (finrank_eq_one_iff_of_nonzero' E₄ (E_ne_zero _ ⟨2, rfl⟩)).mp
      (Module.rank_eq_one_iff_finrank_eq_one.mp levelOne_weight_four_rank_one) _
  have h0 : (rE8 0 : ℂ) = (qExpansion 1 (thetaE8MF : ℍ → ℂ)).coeff 0 :=
    ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL (f := thetaE8MF)
      (fun τ => hasSum_theta_q τ) 0
  have e : ((c • E₄ : ModularForm 𝒮ℒ 4) : ℍ → ℂ) = c • (E₄ : ℍ → ℂ) := rfl
  rw [← hc, e, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c E₄,
    rE8_zero] at h0
  have h1 := E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩
  simp only [PowerSeries.coeff_smul, h1, smul_eq_mul, mul_one, Nat.cast_one] at h0
  rw [← hc, ← h0, one_smul]

open ModularForm EisensteinSeries UpperHalfPlane ArithmeticFunction in
/-- **`r(n) = 240 σ₃(n)`**: the number of vectors of `E₈` with `vᵀE₈v = 2n` is `240 · ∑_{d | n} d³` for `n ≥ 1`
(`240` roots at `n = 1`, `2160` vectors at `n = 2`). From `Θ_{E8} = E₄` and Mathlib's `q`-expansion of `E₄`. -/
theorem rE8_eq (n : ℕ) (hn : 1 ≤ n) : rE8 n = 240 * ArithmeticFunction.sigma 3 n := by
  have h : (rE8 n : ℂ) = (qExpansion 1 (E₄ : ℍ → ℂ)).coeff n := by
    have := ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
      (f := thetaE8MF) (fun τ => hasSum_theta_q τ) n
    rw [thetaE8MF_eq_E4] at this
    exact this
  rw [E_qExpansion_coeff (by norm_num : 3 ≤ 4) ⟨2, rfl⟩ n, if_neg (by omega),
    show bernoulli 4 = -1 / 30 by decide +kernel] at h
  have h' : (rE8 n : ℂ) = 240 * (ArithmeticFunction.sigma 3 n : ℂ) := by
    rw [h]; norm_num
  exact_mod_cast h'

end ThetaOnH

section LSeriesSigma3

open ArithmeticFunction Complex

/-- `L(n ↦ n³, s) = ζ(s − 3)` for `Re s > 4`. -/
theorem LSeries_cube_eq_riemannZeta {s : ℂ} (hs : 4 < s.re) :
    LSeries (fun n : ℕ => (n : ℂ) ^ 3) s = riemannZeta (s - 3) := by
  have hs1 : 1 < (s - 3).re := by rw [Complex.sub_re]; norm_num; linarith
  rw [← LSeries_one_eq_riemannZeta hs1]
  unfold LSeries
  refine tsum_congr (fun n => ?_)
  rcases eq_or_ne n 0 with hn | hn
  · subst hn; simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Pi.one_apply,
        Complex.cpow_sub _ _ (Nat.cast_ne_zero.mpr hn)]
    have : (n : ℂ) ^ (3 : ℂ) = (n : ℂ) ^ 3 := by exact_mod_cast Complex.cpow_natCast (n : ℂ) 3
    rw [this]
    have h3 : (n : ℂ) ^ 3 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hn)
    have h4 : (n : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exact absurd h (Nat.cast_ne_zero.mpr hn)
    field_simp

theorem LSeriesSummable_cube {s : ℂ} (hs : 4 < s.re) :
    LSeriesSummable (fun n : ℕ => (n : ℂ) ^ 3) s := by
  refine LSeriesSummable_of_le_const_mul_rpow (x := 4) hs ⟨1, fun n _ => ?_⟩
  simp [show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- **`L(σ₃, s) = ζ(s) ζ(s − 3)` for `Re s > 4`**, as a `HasSum` over the terms `σ₃(n)/nˢ`. -/
theorem LSeriesHasSum_sigma3 {s : ℂ} (hs : 4 < s.re) :
    LSeriesHasSum (fun n => (ArithmeticFunction.sigma 3 n : ℂ)) s
      (riemannZeta s * riemannZeta (s - 3)) := by
  have hs1 : 1 < s.re := by linarith
  have hz : LSeriesHasSum (fun n => (ArithmeticFunction.zeta n : ℂ)) s (riemannZeta s) :=
    LSeriesHasSum_zeta hs1
  have hc : LSeriesHasSum (fun n : ℕ => (n : ℂ) ^ 3) s (riemannZeta (s - 3)) := by
    have := (LSeriesSummable_cube hs).LSeriesHasSum
    rwa [LSeries_cube_eq_riemannZeta hs] at this
  have hzc : (fun n => (ArithmeticFunction.zeta n : ℂ))
      = ⇑(↑ArithmeticFunction.zeta : ArithmeticFunction ℂ) := by
    funext n; simp [ArithmeticFunction.natCoe_apply]
  have hpc : (fun n : ℕ => (n : ℂ) ^ 3)
      = ⇑(↑(ArithmeticFunction.pow 3) : ArithmeticFunction ℂ) := by
    funext n; simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.pow_apply]
  have hconv : LSeries.convolution (fun n => (ArithmeticFunction.zeta n : ℂ))
        (fun n : ℕ => (n : ℂ) ^ 3) = (fun n => (ArithmeticFunction.sigma 3 n : ℂ)) := by
    rw [hzc, hpc, ArithmeticFunction.coe_mul, ← ArithmeticFunction.natCoe_mul,
        zeta_mul_pow_eq_sigma]
    funext n; simp [ArithmeticFunction.natCoe_apply]
  rw [← hconv]
  exact hz.convolution hc

end LSeriesSigma3

section EpsteinE8

open Matrix CartanMatrix Complex

lemma norm_epstein_term {s : ℂ} (x : ZNz) :
    ‖((Qz x : ℝ) : ℂ) ^ (-s)‖ = 1 / Qz x ^ s.re := by
  have hq : 0 < Qz x := by
    have := two_le_Qz x
    rw [Qz_eq_Qi]; unfold Qi
    exact_mod_cast (by omega : (0 : ℤ) < x.1 ⬝ᵥ (E₈ *ᵥ x.1))
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hq, Complex.neg_re, Real.rpow_neg hq.le, one_div]

lemma hasSum_epstein_all {s : ℂ} (hs : 4 < s.re) :
    HasSum (fun v : Fin 8 → ℤ => ((Qi v : ℝ) : ℂ) ^ (-s)) (ZE8 s) := by
  have hZ : Summable fun x : ZNz => ((Qz x : ℝ) : ℂ) ^ (-s) :=
    Summable.of_norm (by simpa only [norm_epstein_term] using summable_E8_epstein hs)
  have h1 : HasSum (fun x : ZNz => ((Qz x : ℝ) : ℂ) ^ (-s)) (ZE8 s) := hZ.hasSum
  have h2 := (hasSum_subtype_iff_indicator (f := fun v : Fin 8 → ℤ => ((Qi v : ℝ) : ℂ) ^ (-s))
    (s := {v : Fin 8 → ℤ | v ≠ 0})).mp h1
  have e : {v : Fin 8 → ℤ | v ≠ 0}.indicator (fun v : Fin 8 → ℤ => ((Qi v : ℝ) : ℂ) ^ (-s)) =
      fun v : Fin 8 → ℤ => ((Qi v : ℝ) : ℂ) ^ (-s) := by
    funext v
    by_cases hv : v = 0
    · have hs0 : -s ≠ 0 := by
        intro h; have : s = 0 := neg_eq_zero.mp h
        rw [this] at hs; simp at hs; linarith
      simp [hv, Qi, Complex.zero_cpow hs0]
    · simp [Set.indicator, hv]
  rwa [e] at h2

/-- Grouping the Epstein series by the half-norm: `Z_{E8}(s) = ∑_m r(m) (2m)^{-s}`. -/
theorem hasSum_ZE8_fibre {s : ℂ} (hs : 4 < s.re) :
    HasSum (fun m : ℕ => (rE8 m : ℂ) * (((2 * m : ℕ) : ℝ) : ℂ) ^ (-s)) (ZE8 s) := by
  have h := hasSum_epstein_all hs
  have e : (fun v : Fin 8 → ℤ => ((Qi v : ℝ) : ℂ) ^ (-s)) =
      fun v => (fun m : ℕ => (((2 * m : ℕ) : ℝ) : ℂ) ^ (-s)) (Qh v) := by
    funext v
    have := (Qh_eq_iff v (Qh v)).mp rfl
    simp only
    congr 2
    push_cast
    exact_mod_cast this
  rw [e] at h
  exact hasSum_fibre _ h

/-- **`Z_{E8}(s) = 240 · 2^{-s} · ζ(s) · ζ(s − 3)` for `Re s > 4`.** The Epstein zeta function
`Z_{E8}(s) = ∑_{v ≠ 0} (vᵀE₈v)^{-s}` of the lattice `E₈`, via `r(n) = 240 σ₃(n)` and `L(σ₃, s) = ζ(s)ζ(s−3)`. -/
theorem ZE8_eq_zeta {s : ℂ} (hs : 4 < s.re) :
    ZE8 s = 240 * (2 : ℂ) ^ (-s) * (riemannZeta s * riemannZeta (s - 3)) := by
  have h1 := hasSum_ZE8_fibre hs
  have h2 := (LSeriesHasSum_sigma3 hs).mul_left (240 * (2 : ℂ) ^ (-s))
  have hs0 : -s ≠ 0 := by
    intro h; have : s = 0 := neg_eq_zero.mp h
    rw [this] at hs; simp at hs; linarith
  have key : ∀ m : ℕ, (rE8 m : ℂ) * (((2 * m : ℕ) : ℝ) : ℂ) ^ (-s) =
      240 * (2 : ℂ) ^ (-s) * LSeries.term (fun n => (ArithmeticFunction.sigma 3 n : ℂ)) s m := by
    intro m
    rcases eq_or_ne m 0 with hm | hm
    · subst hm; simp [Complex.zero_cpow hs0, LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hm, rE8_eq m (Nat.one_le_iff_ne_zero.mpr hm)]
      have e1 : (((2 * m : ℕ) : ℝ) : ℂ) = ((2 : ℝ) : ℂ) * ((m : ℝ) : ℂ) := by push_cast; ring
      rw [e1, Complex.mul_cpow_ofReal_nonneg (by norm_num) (Nat.cast_nonneg m), Complex.cpow_neg ((m : ℝ) : ℂ)]
      push_cast
      field_simp
  have h3 : HasSum (fun m : ℕ => (rE8 m : ℂ) * (((2 * m : ℕ) : ℝ) : ℂ) ^ (-s))
      (240 * (2 : ℂ) ^ (-s) * (riemannZeta s * riemannZeta (s - 3))) := by
    have : (fun m : ℕ => (rE8 m : ℂ) * (((2 * m : ℕ) : ℝ) : ℂ) ^ (-s)) =
        fun i => 240 * (2 : ℂ) ^ (-s) *
          LSeries.term (fun n => (ArithmeticFunction.sigma 3 n : ℂ)) s i := funext key
    rw [this]; exact h2
  exact h1.unique h3

end EpsteinE8

section Continuation

open Complex

/-- The continued E8 Epstein zeta function `π^w Λ_{E8}(w) / Γ(w)`. -/
noncomputable def ZE8cont (w : ℂ) : ℂ := (π : ℂ) ^ w * (Complex.Gamma w)⁻¹ * E8FE.Λ w

/-- The closed form `240 · 2^{-w} · ζ(w) · ζ(w − 3)`. -/
noncomputable def Zfun (w : ℂ) : ℂ := 240 * (2 : ℂ) ^ (-w) * (riemannZeta w * riemannZeta (w - 3))

lemma ZE8cont_differentiableAt {w : ℂ} (h0 : w ≠ 0) (h4 : w ≠ 4) : DifferentiableAt ℂ ZE8cont w := by
  have h1 : DifferentiableAt ℂ (fun w : ℂ => (π : ℂ) ^ w) w :=
    (differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast Real.pi_ne_zero)))
  have h2 : DifferentiableAt ℂ (fun w : ℂ => (Complex.Gamma w)⁻¹) w := by
    have := (Complex.differentiable_one_div_Gamma w)
    simpa [one_div] using this
  exact (h1.mul h2).mul (Λ_differentiableAt e8Z_thetaData h0 h4)

lemma Zfun_differentiableAt {w : ℂ} (h1 : w ≠ 1) (h4 : w ≠ 4) : DifferentiableAt ℂ Zfun w := by
  have a : DifferentiableAt ℂ (fun w : ℂ => (2 : ℂ) ^ (-w)) w :=
    (differentiableAt_id.neg).const_cpow (Or.inl two_ne_zero)
  have b : DifferentiableAt ℂ riemannZeta w := differentiableAt_riemannZeta h1
  have c : DifferentiableAt ℂ (fun w : ℂ => riemannZeta (w - 3)) w := by
    have h : w - 3 ≠ 1 := fun h => h4 (by linear_combination h)
    exact (differentiableAt_riemannZeta h).comp w (differentiableAt_id.sub_const 3)
  exact ((differentiableAt_const _).mul a).mul (b.mul c)

lemma ZE8cont_eq_Zfun_of_re {w : ℂ} (hw : 4 < w.re) : ZE8cont w = Zfun w := by
  have hG : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hp : (π : ℂ) ^ w ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exact absurd h (by exact_mod_cast Real.pi_ne_zero)
  unfold ZE8cont Zfun
  rw [Λ_E8_eq_epstein hw, ZE8_eq_zeta hw, Complex.cpow_neg]
  field_simp

/-- **Analytic continuation of the E8 Epstein zeta.** For `w ∉ {0, 1, 4}`,
`π^w Λ_{E8}(w) / Γ(w) = 240 · 2^{-w} · ζ(w) · ζ(w − 3)`: both sides are holomorphic on the connected open set
`ℂ ∖ {0, 1, 4}` and agree for `Re w > 4`. -/
theorem ZE8cont_eq_Zfun {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) (hw4 : w ≠ 4) : ZE8cont w = Zfun w := by
  set S : Set ℂ := {0, 1, 4} with hS
  have hSf : S.Finite := Set.toFinite _
  have hUo : IsOpen Sᶜ := hSf.isClosed.isOpen_compl
  have hUc : IsPreconnected Sᶜ :=
    (hSf.countable.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  have hf : AnalyticOnNhd ℂ ZE8cont Sᶜ := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUo
    have hz' : z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 4 := by simpa [hS] using hz
    exact (ZE8cont_differentiableAt hz'.1 hz'.2.2).differentiableWithinAt
  have hg : AnalyticOnNhd ℂ Zfun Sᶜ := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUo
    have hz' : z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 4 := by simpa [hS] using hz
    exact (Zfun_differentiableAt hz'.2.1 hz'.2.2).differentiableWithinAt
  have h5 : (5 : ℂ) ∈ Sᶜ := by simp [hS]
  have hfreq : ∃ᶠ z in 𝓝[≠] (5 : ℂ), ZE8cont z = Zfun z := by
    refine Filter.Eventually.frequently ?_
    have : ∀ᶠ z in 𝓝 (5 : ℂ), 4 < z.re :=
      (continuous_re.tendsto 5).eventually (lt_mem_nhds (by norm_num : (4 : ℝ) < (5 : ℂ).re))
    exact Filter.Eventually.filter_mono nhdsWithin_le_nhds (this.mono fun z hz => ZE8cont_eq_Zfun_of_re hz)
  have := hf.eqOn_of_preconnected_of_frequently_eq hg hUc h5 hfreq
  exact this (show w ∈ Sᶜ by simp [hS, hw0, hw1, hw4])

/-- **The Λ_{E8} zero set in the strip is the zero set of `ζ(w) ζ(w − 3)`.** For `0 < Re w < 4`, `w ≠ 1`:
`Λ_{E8}(w) = 0 ↔ ζ(w) = 0 ∨ ζ(w − 3) = 0`. (At `w = 1` the pole of `ζ(w)` cancels the trivial zero `ζ(−2) = 0`
of `ζ(w − 3)`; `Λ_{E8}(1) ≠ 0` would need `ζ'(−2) ≠ 0`, not proved here.) -/
theorem Λ_E8_eq_zero_iff {w : ℂ} (h0 : 0 < w.re) (h4 : w.re < 4) (h1 : w ≠ 1) :
    E8FE.Λ w = 0 ↔ riemannZeta w = 0 ∨ riemannZeta (w - 3) = 0 := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at h0
  have hw4 : w ≠ 4 := fun h => by rw [h] at h4; norm_num at h4
  have hE := ZE8cont_eq_Zfun hw0 h1 hw4
  have hG : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos h0
  have hp : (π : ℂ) ^ w ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exact absurd h (by exact_mod_cast Real.pi_ne_zero)
  have h2 : (2 : ℂ) ^ (-w) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exact absurd h two_ne_zero
  unfold ZE8cont Zfun at hE
  constructor
  · intro h
    rw [h, mul_zero] at hE
    have : (240 : ℂ) * (2 : ℂ) ^ (-w) * (riemannZeta w * riemannZeta (w - 3)) = 0 := hE.symm
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' (mul_ne_zero (by norm_num) h2)
    · exact mul_eq_zero.mp h'
  · intro h
    have : (240 : ℂ) * (2 : ℂ) ^ (-w) * (riemannZeta w * riemannZeta (w - 3)) = 0 := by
      rcases h with h | h <;> simp [h]
    rw [this] at hE
    have h3 : (π : ℂ) ^ w * (Complex.Gamma w)⁻¹ ≠ 0 := mul_ne_zero hp (inv_ne_zero hG)
    exact (mul_eq_zero.mp hE).resolve_left h3

/-- **D = 8 absorption statement.** In the strip `0 < Re s < 8`, `s ≠ 2`, the regularised Mellin spectrum of the
E8 absorption state `P₈(u) − u^{-8}` vanishes exactly when `ζ(s/2) = 0` or `ζ(s/2 − 3) = 0`; with `w = s/2`
this is the two lines `Re w = 1/2` and `Re w = 7/2` (nontrivial zeros of `ζ(w)`, resp. of `ζ(w − 3)`) under RH. -/
theorem mellin_P8reg_eq_zero_iff_zeta {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 8) (h2 : s ≠ 2) :
    mellin (fun u => ((P8reg u : ℝ) : ℂ)) s = 0 ↔
      riemannZeta (s / 2) = 0 ∨ riemannZeta (s / 2 - 3) = 0 := by
  rw [mellin_P8reg_eq_zero_iff h0 h1]
  refine Λ_E8_eq_zero_iff (by simpa using h0) (by simp; linarith) (fun h => h2 ?_)
  linear_combination 2 * h

end Continuation

section ZPowers

open HurwitzZeta

/-- **`Θ_{ℤⁿ} = θ₃ⁿ`** (the rungs `D = n`, `Q(y) = |y|²`): for `t > 0`,
`∑_{y ∈ ℤⁿ} e^{-π t |y|²} = θ₃(t)ⁿ`, `θ₃ = evenKernel 0`. -/
theorem hasSum_Zpow (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun y : Fin n → ℤ => rexp (-π * (∑ i, ((y i : ℤ) : ℝ) ^ 2) * t)) (evenKernel 0 t ^ n) := by
  have h := hasSum_pi_prod n (fun k : ℤ => rexp (-π * (k : ℝ) ^ 2 * t)) (summ3 ht)
  rw [(hasSum_th3 ht).tsum_eq] at h
  refine h.congr_fun fun y => ?_
  rw [exp_sum_form (fun i => ((y i : ℤ) : ℝ) ^ 2) t]

/-- The Jacobi inversion for `ℤⁿ`: `θ₃(1/t)ⁿ = (√t)ⁿ θ₃(t)ⁿ`, i.e. weight `n/2`
(`n = 4`: `t²`; `n = 2`: `t`; `n = 8`: `t⁴`, the same weight as `E₈`). -/
theorem Zpow_inversion (n : ℕ) {t : ℝ} (ht : 0 < t) :
    evenKernel 0 (1 / t) ^ n = (t ^ (1 / 2 : ℝ)) ^ n * evenKernel 0 t ^ n := by
  have h3 := even_fe 0 ht
  rw [← evenKernel_eq_cosKernel_of_zero] at h3
  rw [h3, mul_pow]

/-- `D = 4`: `Θ_{ℤ⁴}(1/t) = t² Θ_{ℤ⁴}(t)`, weight 2. -/
theorem Z4_inversion {t : ℝ} (ht : 0 < t) : evenKernel 0 (1 / t) ^ 4 = t ^ 2 * evenKernel 0 t ^ 4 := by
  rw [Zpow_inversion 4 ht]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_natCast]; norm_num

/-- `D = 2`: `Θ_{ℤ²}(1/t) = t Θ_{ℤ²}(t)`, weight 1. -/
theorem Z2_inversion {t : ℝ} (ht : 0 < t) : evenKernel 0 (1 / t) ^ 2 = t * evenKernel 0 t ^ 2 := by
  rw [Zpow_inversion 2 ht]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num

end ZPowers

section E8Lines

/-! ## The critical line in E8 coordinates (Tom: "is the D 8 and then quasi at 1/8 7/8", "okay")

In the normalized variable `u = s/8` of the E8 absorption strip `0 < Re s < 8`, a zero `ρ` of `ζ` appears at `u = ρ/4` and at
`u = (ρ + 3)/4`. Under RH these are the two lines `Re u = 1/8` and `Re u = 7/8`.
* `e8_lines_of_rh`: RH ⇒ every zero of the E8 absorption spectrum in the strip (`s ≠ 2`) has `Re s = 1` or `Re s = 7`.
* `rh_strip_of_e8_lines`: conversely, if every such zero has `Re s ∈ {1, 7}`, then every zero of `ζ` in the critical strip
  `0 < Re ρ < 1` is on `Re ρ = ½`.
Straight: this is RH rescaled by the lattice, not a weaker statement; OpenAI's quasi-RH "no zeros with `Re s > 7/8`" for `ζ`
itself is a different (and unproved) statement that happens to share the number at `D = 8`. -/

open Complex

/-- **RH puts the E8 absorption spectrum on `Re(s/8) ∈ {1/8, 7/8}`.** -/
theorem e8_lines_of_rh (hRH : RiemannHypothesis) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 8) (h2 : s ≠ 2)
    (hz : mellin (fun u => ((P8reg u : ℝ) : ℂ)) s = 0) : s.re = 1 ∨ s.re = 7 := by
  rcases (mellin_P8reg_eq_zero_iff_zeta h0 h1 h2).mp hz with h | h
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
    have hre := hRH (s / 2 - 3) h (by
        rintro ⟨n, hn⟩
        have hr := congrArg Complex.re hn
        have hi := congrArg Complex.im hn
        simp at hr hi
        rcases n with _ | n
        · apply h2
          apply Complex.ext <;> simp <;> linarith
        · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          push_cast at hr
          linarith) (by
        intro h1'
        rw [h1'] at h
        exact riemannZeta_one_ne_zero h)
    have : (s / 2 - 3).re = s.re / 2 - 3 := by simp
    linarith

/-- **Conversely**, the E8 lines force every zero of `ζ` in the critical strip onto `Re ρ = ½`. -/
theorem rh_strip_of_e8_lines
    (hlines : ∀ s : ℂ, 0 < s.re → s.re < 8 → s ≠ 2 →
      mellin (fun u => ((P8reg u : ℝ) : ℂ)) s = 0 → s.re = 1 ∨ s.re = 7)
    {ρ : ℂ} (hρ : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) : ρ.re = 1 / 2 := by
  have hs0 : 0 < (2 * ρ).re := by simp; linarith
  have hs1 : (2 * ρ).re < 8 := by simp; linarith
  have hs2 : 2 * ρ ≠ 2 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hz : mellin (fun u => ((P8reg u : ℝ) : ℂ)) (2 * ρ) = 0 :=
    (mellin_P8reg_eq_zero_iff_zeta hs0 hs1 hs2).mpr (Or.inl (by simpa using hρ))
  rcases hlines _ hs0 hs1 hs2 hz with h | h <;> simp at h <;> linarith

end E8Lines

end RH.Plans.DLadder
