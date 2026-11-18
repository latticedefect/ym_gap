import Mathlib
import E8Hodge

/-!
# The E8 absorption spectrum (2026-11-02)
Tom: "Hartnoll's absorption spectrum is BKTheta, this is pretty big, what about the E8 spec".

`BKTheta.lean` shows that the `ℤ`-periodized Berry–Keating ground state `P(u) = ∑_{n ≥ 1} ξ(n u)` has regularised Mellin
spectrum `∝ Λ(s)`, the completed Riemann zeta. Here the same construction is run for the lattice `E₈`: the
8-dimensional Gaussian ground state is periodized over `ℤ⁸` with the E8 quadratic form `Q(v) = vᵀ E₈ v`
(`E₈ = CartanMatrix.E₈`, even, unimodular, positive definite),

  `P₈(u) = ∑_{v ∈ ℤ⁸ ∖ 0} e^{-π u² Q(v)}`   (`P8`; the normalisation `2^{8/4} = 4` of `ξ₈` is a constant factor, omitted).

Mathlib only; pure trio (`propext`, `Classical.choice`, `Quot.sound`). No unproved steps, no native evaluation.
Intake file: nothing is imported from the repository (the strip-form lemmas of `BKTheta.lean` are copied).

## What is proved (namespace `RH.Plans.E8Absorption`)

**Step 2, the E8 theta functional equation (the engine).**
Mathlib has no multi-dimensional Poisson summation for a general lattice, so the route is the second one: the standard
coordinate model `E8 = {x ∈ ℤ⁸ ∪ (ℤ+½)⁸ : ∑ xᵢ ∈ 2ℤ}` (norm `|x|²`) is `D₈ ∪ (D₈ + (½,…,½))`, hence
`Θ_{E8} = ½(θ₃⁸ + θ₄⁸ + θ₂⁸)`, and the one-variable Jacobi inversions of Mathlib's `evenKernel` / `cosKernel`
(`θ₃(1/t) = √t θ₃(t)`, `θ₂(1/t) = √t θ₄(t)`, `θ₄(1/t) = √t θ₂(t)`) give the weight-4 law.
* `IsE8`, `nrm`, `Qe`, `gau`: the model in doubled coordinates `y = 2x ∈ ℤ⁸` (all `yᵢ` of one parity, `∑ yᵢ ≡ 0 mod 4`,
  norm `|y|²/4`).
* `hasSum_pi_prod`: `∑_{y ∈ ℤⁿ} ∏ g(yᵢ) = (∑ g)ⁿ` for absolutely summable `g`.
* `hasSum_th3`, `hasSum_th2`, `hasSum_th4`, `hasSum_th2_alt` (the half-shifted alternating sum vanishes),
  `even_fe`, `cos_fe`.
* `hasSum_E8ind`: for `t > 0`, `∑_{x ∈ E8} e^{-π t |x|²} = thetaE8 t = ½(θ₃⁸ + θ₄⁸ + θ₂⁸)(t)` (as a `HasSum` over `ℤ⁸`
  with the lattice indicator; the all-even and all-odd halves are summed separately).
* `thetaE8_inversion`: `thetaE8 (1/t) = t⁴ · thetaE8 t` for `t > 0`.
* **Gram equivalence** with `CartanMatrix.E₈`: `Φ : ℤ⁸ → ℤ⁸` (the Bourbaki simple-root basis in doubled coordinates, labelled
  to match Mathlib's Dynkin diagram), its integral inverse `Ψ`, `Φ_isE8`, `Ψ_Φ`, `Φ_Ψ`, and **`nrm_Φ : |Φ v|² = 4 · vᵀ E₈ v`**;
  `eZ : {v : ℤ⁸ // v ≠ 0} ≃ {y // IsE8 y ∧ y ≠ 0}` with `Qe_eZ`. So the model is exactly the lattice with Gram
  matrix `E₈`, and everything below is stated for `ℤ⁸` with `Q(v) = vᵀ E₈ v`.
* `Qz_even` (`Q(v)` is even), `two_le_Qz` (`Q(v) ≥ 2` for `v ≠ 0`), `e8_det` (`det E₈ = 1`, covolume `1`).
* `theta_E8_eq_jacobi`, **`theta_E8_inversion`**: `Θ(t) = 1 + ∑_{v≠0} e^{-π t Q(v)}` satisfies `Θ(1/t) = t⁴ Θ(t)`.

**Step 1, Mellin = Epstein (generic part, any lattice-like family `q` with `ThetaData q`).**
`ThetaData q` = norms `≥ 1`, theta series convergent for all `t > 0`, and `Θ(1/t) = t^4 Θ(t)`.
* `thetaFE : WeakFEPair ℂ` (`f = g = Θ`, `k = 4`, `ε = 1`, `f₀ = g₀ = 1`): Mathlib's abstract Mellin machinery applies.
* `summable_rpow`: `∑ q(x)^{-σ} < ∞` for `σ > 4`. **No lattice-point counting**: the sum of the Mellin integrals of
  finite sub-sums is bounded by the (finite) Mellin integral of the whole series, which converges by the functional equation.
* `hasSum_mellin_thetaFE`, `Λ_eq_epstein`: for `Re s > 4`, `Λ(s) = π^{-s} Γ(s) Z(s)`, `Z(s) = ∑ q(x)^{-s}`.

E8 instances: `e8Z_thetaData : ThetaData Qz`, `summable_E8_epstein` (`∑_{v≠0} Q(v)^{-σ} < ∞` for real `σ > 4`),
`hasSum_mellin_E8`, `Λ_E8_eq_epstein`, and in the `u`-variable
* **`hasMellin_P8_epstein`**: for `Re s > 8`, the Mellin integral of `P₈` converges and
  `𝓜P₈(s) = ½ π^{-s/2} Γ(s/2) ∑_{v ≠ 0} Q(v)^{-s/2}`  (the E8 Epstein zeta `Z_{E8}(s/2)`; `Γℝ(s) = π^{-s/2}Γ(s/2)`).

**Step 3, continuation and symmetry.**
* **`Λ8_functional`**: `Λ₈(8 − s) = Λ₈(s)` for all `s ∈ ℂ`, where `Λ₈(s) = ½ Λ_{E8}(s/2)` and `Λ_{E8} = E8FE.Λ` is the
  Mathlib continuation of the weak FE-pair (centre `Re s = 4`, i.e. `w ↔ 4 − w` for `w = s/2`: weight 4).
* **`hasMellin_P8reg`**: for `0 < Re s < 8`, the regularised state `P₈(u) − u^{-8}` (subtract the pole of `P₈` at `0`)
  has a convergent Mellin transform equal to `Λ₈(s)`; `mellin_P8reg_eq_zero_iff`: in the strip,
  `𝓜(P₈ − u^{-8})(s) = 0 ↔ Λ_{E8}(s/2) = 0`.
* `Λ8_differentiableAt` (holomorphic except at `s = 0, 8`), `Λ_E8_residue_four` (`(w−4)Λ(w) → 1`),
  `Λ_E8_residue_zero` (`wΛ(w) → −1`), `ZE8_eq_cont` / `epsteinCont` (`Z(w) = π^w Λ(w)/Γ(w)` is the meromorphic continuation).

## What this does and does not show (straight)

* **The E8 absorption spectrum exists and has the BKTheta shape**: a regularised Mellin transform, a symmetry
  `s ↔ 8 − s`, two simple poles, and (Step 1) it is the E8 Epstein zeta times the Gamma factor.
* **Not proved here**: the classical identification `Θ_{E8} = E₄` (the weight-4 Eisenstein series), which needs the
  dimension theory of modular forms. Through it, `Z_{E8}(s) = 240 · 2^{-s} · ζ(s) ζ(s − 3)`
  (first shells: 240 roots at `Q = 2`, `240 · σ₃(2) = 2160` vectors at `Q = 4`; not counted here: `E8Hodge.lean` has the
  240 by a kernel computation, `two_le_Qz` and `Qz_even` here give the shell structure `Q ∈ {2, 4, 6, …}` only).
  With that identification `Λ_{E8}` carries the zeros of `ζ` twice, as `ζ(w)` (critical line `Re w = ½`) and as `ζ(w − 3)`
  (`Re w = 7/2`), mirrored about the centre `w = 2` by the functional equation `w ↔ 4 − w`.
  That is a statement about a *different* object than BKTheta's `Λ_ℤ`: it does **not** by itself constrain the zeros of
  `ζ`. The functional equation proved here is automatic from the evenness and unimodularity of `E₈` (no arithmetic input),
  (`E₈` is the only even unimodular lattice of rank 8), and it says nothing about where the zeros lie.
* **Not here**: any Berry–Keating boundary condition or self-adjoint operator for `P₈`; the Hartnoll reading of the
  zeros as an absorption spectrum; a lattice-general Poisson summation (the proof is specific to `E₈ ⊃ D₈`).
* The normalisation `2^{8/4} = 4` of `ξ₈` (so the literal periodized `ξ₈` is `4 · P₈`) is not carried.
-/

namespace RH.Plans.E8Absorption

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

/-- The cut-off (pole-free) transform `Λ₀ = 𝓜(f_modif)` is entire. -/
theorem Λ₀_differentiable (hd : ThetaData q) : Differentiable ℂ (thetaFE hd).Λ₀ :=
  (thetaFE hd).differentiable_Λ₀

/-- Residue of `Λ` at `w = 4`: `(w − 4) Λ(w) → 1`. -/
theorem Λ_residue_four (hd : ThetaData q) :
    Tendsto (fun w : ℂ => (w - 4) * (thetaFE hd).Λ w) (𝓝[≠] 4) (𝓝 1) := by
  have h := (thetaFE hd).Λ_residue_k
  simpa [thetaFE] using h

/-- Residue of `Λ` at `w = 0`: `w Λ(w) → −1`. -/
theorem Λ_residue_zero (hd : ThetaData q) :
    Tendsto (fun w : ℂ => w * (thetaFE hd).Λ w) (𝓝[≠] 0) (𝓝 (-1)) := by
  have h := (thetaFE hd).Λ_residue_zero
  simpa [thetaFE] using h

/-- The meromorphic continuation of the Epstein zeta function, `Z(w) = π^w Λ(w)/Γ(w)`. -/
noncomputable def epsteinCont (hd : ThetaData q) (w : ℂ) : ℂ :=
  (π : ℂ) ^ w * (Complex.Gamma w)⁻¹ * (thetaFE hd).Λ w

/-- The continuation agrees with the Epstein series for `Re w > 4`. -/
theorem epstein_eq_cont (hd : ThetaData q) {w : ℂ} (hw : 4 < w.re) : epstein q w = epsteinCont hd w := by
  have hG : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hp : (π : ℂ) ^ w ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exact absurd h (by exact_mod_cast Real.pi_ne_zero)
  rw [epsteinCont, Λ_eq_epstein hd hw, Complex.cpow_neg]
  field_simp

/-- The continued Epstein zeta function is holomorphic away from `w = 0, 4`. -/
theorem epsteinCont_differentiableAt (hd : ThetaData q) {w : ℂ} (h0 : w ≠ 0) (h4 : w ≠ 4) :
    DifferentiableAt ℂ (epsteinCont hd) w := by
  have h1 : DifferentiableAt ℂ (fun w : ℂ => (π : ℂ) ^ w) w :=
    (differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast Real.pi_ne_zero)))
  have h2 : DifferentiableAt ℂ (fun w : ℂ => (Complex.Gamma w)⁻¹) w := by
    have := (Complex.differentiable_one_div_Gamma w)
    simpa [one_div] using this
  exact (h1.mul h2).mul (Λ_differentiableAt hd h0 h4)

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

/-- **Entire modulo poles.** `Λ₈` is holomorphic except for simple poles at `s = 0` and `s = 8`. -/
theorem Λ8_differentiableAt {s : ℂ} (h0 : s ≠ 0) (h8 : s ≠ 8) : DifferentiableAt ℂ Λ8 s := by
  have h : DifferentiableAt ℂ (fun s : ℂ => E8FE.Λ (s / 2)) s := by
    have hd : DifferentiableAt ℂ E8FE.Λ (s / 2) :=
      Λ_differentiableAt e8Z_thetaData (by simpa using h0) (by
        intro h; apply h8; linear_combination 2 * h)
    have hs2 : DifferentiableAt ℂ (fun s : ℂ => s / 2) s := differentiableAt_id.div_const (2 : ℂ)
    exact hd.comp s hs2
  exact h.const_mul _

/-- The pole at `w = 4` (`s = 8`) of the E8 completed zeta has residue `1`. -/
theorem Λ_E8_residue_four : Tendsto (fun w : ℂ => (w - 4) * E8FE.Λ w) (𝓝[≠] 4) (𝓝 1) :=
  Λ_residue_four e8Z_thetaData

/-- The pole at `w = 0` has residue `−1`. -/
theorem Λ_E8_residue_zero : Tendsto (fun w : ℂ => w * E8FE.Λ w) (𝓝[≠] 0) (𝓝 (-1)) :=
  Λ_residue_zero e8Z_thetaData

/-- **Meromorphic continuation of `Z_{E8}`**: `Z(w) = π^w Λ(w)/Γ(w)` for `Re w > 4`, holomorphic away from `0, 4`. -/
theorem ZE8_eq_cont {w : ℂ} (hw : 4 < w.re) : ZE8 w = epsteinCont e8Z_thetaData w :=
  epstein_eq_cont e8Z_thetaData hw

end Main

end RH.Plans.E8Absorption
