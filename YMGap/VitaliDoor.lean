import YMGap.CompressionDoor
import YMGap.TorusExtension
import YMGap.VortexBlock
import YM.EveryPhase.Vitali

/-!
# The Vitali door: the strong base carried up by analytic continuation in the coupling (2026-11-23)

Tom, 2026-11-23: "sure go mine the rh-lean for what we need to close the gaps", then "Build it" (the Vitali door at
one group). Mined (read here, not by an agent): rh-lean `intake/raw/plans_2026-11-11/vitali_leeyang` splits each
Lee–Yang door's convergence into `hbd` (local bounds on a complex region, uniform on a tail) and `hseg` (convergence
on one real segment). The engine is theirs and already in this library: `YM.EveryPhase.propagate_limit` and
`YM.EveryPhase.equi_on` (`YM/EveryPhase/Vitali.lean`), which ym_gap had not used. `thesis_final` (read on Tom's ask,
nothing written there) has nothing on complex couplings for gauge fields: its Lee–Yang Lean is for Ising spins, and its
crossover notes (`09_strong_yangmills_qed_precision/review_checks_2026-10-30/`) are a heat-bath run and a
Migdal–Kadanoff blocking, the same picture as `scratch_mkflow`.

## The object

The own-period time defect `P_β(n) = 2 log Z(n) − log Z(n; 2n)` (`CompressionDoor.P`) is a ratio of partition
functions: `e^{−P_β(n)} = Z(n; 2n)/Z(n)²`, `Z(n)` the torus of side `n` and `Z(n; 2n)` the one with time period `2n`
(`ratio_real`). Each `Z` is an integral of `e^{−β E}` over a compact group, so it extends to every complex `β`
(`Zc`) and is entire (`differentiable_Zc`). The ratio is holomorphic wherever `Z(n) ≠ 0`. On the flip's segment
`[0, 1/20]` (`WilsonFlip`) it tends to `1` at the rate `e^{−r n}`, for every gauge group.

## What is here

* **The three-line step on an ellipse** (`ellipse_step`): `s ↦ c + r cosh s` maps the vertical strip
  `0 ≤ Re s ≤ 1` onto a filled ellipse whose left edge `Re s = 0` is the real segment `[c − r, c + r]`
  (`cosh(iy) = cos y`). Hadamard's three-line theorem (Mathlib, `norm_le_interp_of_mem_verticalClosedStrip₀₁'`)
  then gives `‖G(c + r cosh x)‖ ≤ a^{1−x} M^x` from `‖G‖ ≤ a` on the segment and `‖G‖ ≤ M` on the ellipse. Only
  the real segment needs the small bound.
* **The bound carried along the axis** (`rate_continuation`): ellipses of one size, stepped along the real axis inside
  the strip of half-width `h` round `[0, B]`, each halving the exponent: `‖G‖ ≤ M` on the strip and `≤ ε` on
  `[0, β₀]` give `‖G‖ ≤ M^{1−θ} ε^θ` on all of `[0, B]`, with one `θ = 2^{−k} > 0` that depends only on `B`, `β₀`,
  `h`. With `ε = K e^{−r n}` the rate survives: `e^{−θ r n}`.
* **The Vitali door** (`tendsto_of_localBound`): if, on an open preconnected `U` containing the flip's segment, the
  `Z(n)` do not vanish on a tail and the ratios are locally bounded on tails (`LocalBoundAt`, the `hbd` of rh-lean),
  then `P_β(n) → 0` at every real `β ≥ 0` in `U`. No rate: their `propagate_limit` with the flip as `hseg`.
* **The rate door** (`baseRateAt_of_stripBound`): if on the strip round `[0, B]` the `Z(n)` do not vanish and the
  ratios are bounded by one `M`, for all large `n` (`StripBoundAt`, open), then the defect has one rate on the whole
  of `[0, B]` (`BaseRateAt g B`). `localBoundAt_of_stripBound`: the rate door's input contains the Vitali door's.
* **R10 on the larger base** (`periodRateAt_of_compressionCorr_base`): the corrected compression door with any base
  that has a rate; `baseRateAt_flip_range` is the old base. With the strip: `periodRateAt_of_stripCompression`,
  `FamilyStripCompression`, `jointExistenceWithGapConnected_of_stripCompression`.

## What it does not give

* `StripBoundAt` is not proved anywhere. It says the partition functions of the torus have no zeros close to the
  real segment `[0, B]`, uniformly in the size, with the finite-size ratio bounded: the free energy is analytic there.
  Lattice studies report a first-order bulk transition for `SU(N)`, `N ≥ 5`, with the Wilson action; there the zeros
  approach the real axis as the volume grows and the input fails on any strip round that coupling. So this is a door
  at a group, not at every group.
* The compression itself (`CompressionCorrAt`) and the descent (`DescentQAt`) stay open. With `B` at their reference
  coupling `6.5·10⁵` the descent need only reach their level 0, but the compression inequality above it is the
  renormalisation group, untouched here.
* The rate degrades with the number of ellipses (`θ = 2^{−k}`, `k ≈ (B − 1/20)/d`, `d` of the order of
  `min(1/80, h/2)/8`): existence of a rate, not a useful one.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.VitaliDoor

open MeasureTheory Filter Complex Complex.HadamardThreeLines Set
open scoped Topology
open YM YM.Lattice YangMills.TorusLattice YangMills.CompressionDoor YangMills.ConnectedStart

/-! ## 1. The three-line step on an ellipse, and the bound carried along the axis -/

lemma cosh_one_lt_two : Real.cosh 1 < 2 := by
  rw [Real.cosh_eq]
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp (-1) < 1 := by
    have := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num); rwa [Real.exp_zero] at this
  linarith

lemma sinh_one_lt_two : Real.sinh 1 < 2 := (Real.sinh_lt_cosh 1).trans cosh_one_lt_two

lemma cosh_re_im (s : ℂ) : (Complex.cosh s).re = Real.cosh s.re * Real.cos s.im ∧
    (Complex.cosh s).im = Real.sinh s.re * Real.sin s.im := by
  obtain ⟨x, y, rfl⟩ : ∃ x y : ℝ, s = x + y * I := ⟨s.re, s.im, (re_add_im s).symm⟩
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  constructor <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sinh_ofReal_re,
    Complex.cosh_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im, Complex.sinh_ofReal_im,
    Complex.cosh_ofReal_im]

/-- The strip of half-width `h` round `[−h, B + h]`. -/
def strip (B h : ℝ) : Set ℂ := {z | -h < z.re ∧ z.re < B + h ∧ |z.im| < h}

lemma isOpen_strip (B h : ℝ) : IsOpen (strip B h) := by
  have h1 : IsOpen {z : ℂ | -h < z.re} := isOpen_lt continuous_const continuous_re
  have h2 : IsOpen {z : ℂ | z.re < B + h} := isOpen_lt continuous_re continuous_const
  have h3 : IsOpen {z : ℂ | |z.im| < h} := isOpen_lt (continuous_abs.comp continuous_im) continuous_const
  exact h1.inter (h2.inter h3)

lemma ellipse_mem_strip {B h β₀ b : ℝ} (hβ₀ : 0 < β₀) (hh : 0 < h) (hb0 : β₀ ≤ b) (hbB : b ≤ B)
    (s : ℂ) (hs0 : 0 ≤ s.re) (hs1 : s.re ≤ 1) :
    ((b - min (β₀ / 4) (h / 2) : ℝ) : ℂ) + (min (β₀ / 4) (h / 2) : ℝ) * Complex.cosh s ∈ strip B h := by
  set r := min (β₀ / 4) (h / 2) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  have hr1 : r ≤ β₀ / 4 := min_le_left _ _
  have hr2 : r ≤ h / 2 := min_le_right _ _
  obtain ⟨hre, him⟩ := cosh_re_im s
  have hc1 : Real.cosh s.re ≤ Real.cosh 1 := by
    rw [Real.cosh_le_cosh]; rw [abs_of_nonneg hs0, abs_one]; exact hs1
  have hc0 : 0 < Real.cosh s.re := Real.cosh_pos _
  have hsh0 : 0 ≤ Real.sinh s.re := Real.sinh_nonneg_iff.mpr hs0
  have hsh1 : Real.sinh s.re ≤ Real.sinh 1 := Real.sinh_le_sinh.mpr hs1
  have hcos := Real.abs_cos_le_one s.im
  have hsin := Real.abs_sin_le_one s.im
  have hRe : |(Complex.cosh s).re| < 2 := by
    rw [hre, abs_mul, abs_of_pos hc0]
    calc Real.cosh s.re * |Real.cos s.im| ≤ Real.cosh 1 * 1 :=
          mul_le_mul hc1 hcos (abs_nonneg _) (Real.cosh_pos _).le
      _ < 2 := by linarith [cosh_one_lt_two]
  have hIm : |(Complex.cosh s).im| < 2 := by
    rw [him, abs_mul, abs_of_nonneg hsh0]
    calc Real.sinh s.re * |Real.sin s.im| ≤ Real.sinh 1 * 1 :=
          mul_le_mul hsh1 hsin (abs_nonneg _) ((Real.sinh_nonneg_iff.mpr zero_le_one))
      _ < 2 := by linarith [sinh_one_lt_two]
  have e1 : (((b - r : ℝ) : ℂ) + (r : ℝ) * Complex.cosh s).re = b - r + r * (Complex.cosh s).re := by simp
  have e2 : (((b - r : ℝ) : ℂ) + (r : ℝ) * Complex.cosh s).im = r * (Complex.cosh s).im := by simp
  have hR := abs_lt.mp hRe
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; nlinarith
  · rw [e1]; nlinarith
  · rw [e2, abs_mul, abs_of_pos hr0]; nlinarith

theorem ellipse_step {Ω : Set ℂ} (hΩ : IsOpen Ω) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G Ω)
    {c r a M : ℝ}
    (hsub : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → (c : ℂ) + r * Complex.cosh s ∈ Ω)
    (hM : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → ‖G ((c : ℂ) + r * Complex.cosh s)‖ ≤ M)
    (ha : ∀ t : ℝ, c - r ≤ t → t ≤ c + r → ‖G (t : ℂ)‖ ≤ a) (hr : 0 ≤ r)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖G ((c + r * Real.cosh x : ℝ) : ℂ)‖ ≤ a ^ (1 - x) * M ^ x := by
  set f : ℂ → ℂ := fun s => G ((c : ℂ) + r * Complex.cosh s) with hf
  have hdiff : DifferentiableOn ℂ f (verticalClosedStrip 0 1) := by
    intro s hs
    have hs' : 0 ≤ s.re ∧ s.re ≤ 1 := hs
    have h1 : DifferentiableAt ℂ G ((c : ℂ) + r * Complex.cosh s) :=
      hG.differentiableAt (hΩ.mem_nhds (hsub s hs'.1 hs'.2))
    have h2 : DifferentiableAt ℂ (fun s : ℂ => (c : ℂ) + r * Complex.cosh s) s := by fun_prop
    exact (h1.comp s h2).differentiableWithinAt
  have hcl : closure (verticalStrip 0 1) = verticalClosedStrip 0 1 := by
    rw [verticalStrip, verticalClosedStrip, ← closure_Ioo zero_ne_one, ← closure_preimage_re]
  have hd : DiffContOnCl ℂ f (verticalStrip 0 1) := by
    rw [← hcl] at hdiff
    exact hdiff.diffContOnCl
  have hB : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 1) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hM s hs.1 hs.2
  have hza : ∀ z ∈ re ⁻¹' {(0 : ℝ)}, ‖f z‖ ≤ a := by
    intro z hz
    have hz0 : z.re = 0 := hz
    have hcos : (c : ℂ) + r * Complex.cosh z = ((c + r * Real.cos z.im : ℝ) : ℂ) := by
      set y := z.im with hy
      have hzI : z = (y : ℂ) * I := by
        apply Complex.ext <;> simp [hz0, hy]
      rw [hzI, Complex.cosh_mul_I, ← Complex.ofReal_cos]; push_cast; ring
    show ‖G ((c : ℂ) + r * Complex.cosh z)‖ ≤ a
    rw [hcos]
    apply ha
    · nlinarith [Real.cos_le_one z.im, Real.neg_one_le_cos z.im]
    · nlinarith [Real.cos_le_one z.im, Real.neg_one_le_cos z.im]
  have hzb : ∀ z ∈ re ⁻¹' {(1 : ℝ)}, ‖f z‖ ≤ M := by
    intro z hz
    have hz1 : z.re = 1 := hz
    exact hM z (by rw [hz1]; norm_num) (by rw [hz1])
  have hxz : (x : ℂ) ∈ verticalClosedStrip 0 1 := by
    show 0 ≤ (x : ℂ).re ∧ (x : ℂ).re ≤ 1
    simp [hx0, hx1]
  have key := norm_le_interp_of_mem_verticalClosedStrip₀₁' f hxz hd hB hza hzb
  have hfx : f (x : ℂ) = G ((c + r * Real.cosh x : ℝ) : ℂ) := by
    simp only [hf]; congr 1; push_cast; rw [← Complex.ofReal_cosh]
  rw [hfx] at key
  simpa using key

lemma interp_le_half {a M x : ℝ} (ha : 0 ≤ a) (haM : a ≤ M) (hM : 0 < M) (_hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    a ^ (1 - x) * M ^ x ≤ a ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) := by
  rcases ha.eq_or_lt with h0 | hpos
  · subst h0
    rw [Real.zero_rpow (by linarith), Real.zero_rpow (by norm_num)]
    simp
  · have e1 : a ^ (1 - x) = a ^ (1 / 2 : ℝ) * a ^ (1 / 2 - x) := by
      rw [← Real.rpow_add hpos]; congr 1; ring
    have e2 : M ^ (1 / 2 : ℝ) = M ^ (1 / 2 - x) * M ^ x := by
      rw [← Real.rpow_add hM]; congr 1; ring
    rw [e1, e2]
    have h3 : a ^ (1 / 2 - x) ≤ M ^ (1 / 2 - x) := Real.rpow_le_rpow ha haM (by linarith)
    have h4 : 0 ≤ a ^ (1 / 2 : ℝ) := Real.rpow_nonneg ha _
    have h5 : 0 ≤ M ^ x := Real.rpow_nonneg hM.le _
    calc a ^ (1 / 2 : ℝ) * a ^ (1 / 2 - x) * M ^ x ≤ a ^ (1 / 2 : ℝ) * M ^ (1 / 2 - x) * M ^ x := by
          gcongr
      _ = a ^ (1 / 2 : ℝ) * (M ^ (1 / 2 - x) * M ^ x) := by ring

lemma half_closed {M ε θ : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) :
    (M ^ (1 - θ) * ε ^ θ) ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) = M ^ (1 - θ / 2) * ε ^ (θ / 2) := by
  rw [Real.mul_rpow (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg hε _), ← Real.rpow_mul hM.le,
    ← Real.rpow_mul hε]
  have : M ^ ((1 - θ) * (1 / 2)) * M ^ (1 / 2 : ℝ) = M ^ (1 - θ / 2) := by
    rw [← Real.rpow_add hM]; congr 1; ring
  rw [show θ * (1 / 2) = θ / 2 by ring, ← this]
  ring

lemma interp_le_self {M ε θ : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (hεM : ε ≤ M) (hθ : 0 ≤ θ) :
    M ^ (1 - θ) * ε ^ θ ≤ M := by
  calc M ^ (1 - θ) * ε ^ θ ≤ M ^ (1 - θ) * M ^ θ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε hεM hθ) (Real.rpow_nonneg hM.le _)
    _ = M := by rw [← Real.rpow_add hM]; simp

lemma interp_mono {M ε θ : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (hεM : ε ≤ M) (hθ : 0 < θ) :
    M ^ (1 - θ) * ε ^ θ ≤ M ^ (1 - θ / 2) * ε ^ (θ / 2) := by
  have e1 : ε ^ θ = ε ^ (θ / 2) * ε ^ (θ / 2) := by
    rw [← Real.rpow_add' hε (by linarith)]; congr 1; ring
  have e2 : M ^ (1 - θ / 2) = M ^ (1 - θ) * M ^ (θ / 2) := by
    rw [← Real.rpow_add hM]; congr 1; ring
  rw [e1, e2]
  have h3 : ε ^ (θ / 2) ≤ M ^ (θ / 2) := Real.rpow_le_rpow hε hεM (by linarith)
  have h4 : 0 ≤ ε ^ (θ / 2) := Real.rpow_nonneg hε _
  have h5 : 0 ≤ M ^ (1 - θ) := Real.rpow_nonneg hM.le _
  calc M ^ (1 - θ) * (ε ^ (θ / 2) * ε ^ (θ / 2)) ≤ M ^ (1 - θ) * (M ^ (θ / 2) * ε ^ (θ / 2)) := by
        gcongr
    _ = M ^ (1 - θ) * M ^ (θ / 2) * ε ^ (θ / 2) := by ring

/-- **The bound carried along the real axis.** A function holomorphic and bounded by `M` on the strip of
half-width `h` round `[0, B]`, and at most `ε ≤ M` on the real segment `[0, β₀]`, is at most
`M^{1−θ} ε^θ` on the whole real segment `[0, B]`, with one exponent `θ = 2^{−k} > 0` that depends only on `B`,
`β₀` and `h`. -/
theorem rate_continuation {B β₀ h M : ℝ} (hβ₀ : 0 < β₀) (hh : 0 < h) (hM : 0 < M) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∀ (G : ℂ → ℂ) (ε : ℝ), 0 ≤ ε → ε ≤ M →
      DifferentiableOn ℂ G (strip B h) → (∀ z ∈ strip B h, ‖G z‖ ≤ M) →
      (∀ t : ℝ, 0 ≤ t → t ≤ β₀ → ‖G (t : ℂ)‖ ≤ ε) →
      ∀ t : ℝ, 0 ≤ t → t ≤ B → ‖G (t : ℂ)‖ ≤ M ^ (1 - θ) * ε ^ θ := by
  set r := min (β₀ / 4) (h / 2) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  have hr1 : r ≤ β₀ / 4 := min_le_left _ _
  set d := r * (Real.cosh (1 / 2) - 1) with hd
  have hd0 : 0 < d := mul_pos hr0 (by linarith [Real.one_lt_cosh.mpr (show (1 / 2 : ℝ) ≠ 0 by norm_num)])
  set k := ⌈(B - β₀) / d⌉₊ with hk
  refine ⟨(1 / 2) ^ k, by positivity, pow_le_one₀ (by norm_num) (by norm_num), ?_⟩
  intro G ε hε hεM hG hGM hbase
  -- the induction on the number of ellipses
  have step : ∀ j : ℕ, ∀ t : ℝ, 0 ≤ t → t ≤ β₀ + j * d → t ≤ B →
      ‖G (t : ℂ)‖ ≤ M ^ (1 - (1 / 2 : ℝ) ^ j) * ε ^ ((1 / 2 : ℝ) ^ j) := by
    intro j
    induction j with
    | zero =>
      intro t ht0 ht1 _
      simp only [pow_zero, sub_self, Real.rpow_zero, Real.rpow_one, one_mul]
      exact hbase t ht0 (by simpa using ht1)
    | succ j ih =>
      intro t ht0 ht1 htB
      set θ := (1 / 2 : ℝ) ^ j with hθ
      have hθ0 : 0 < θ := by positivity
      have hθ' : (1 / 2 : ℝ) ^ (j + 1) = θ / 2 := by rw [pow_succ]; ring
      rw [hθ']
      set b := β₀ + j * d with hb
      have hbβ : β₀ ≤ b := by have : (0 : ℝ) ≤ j * d := by positivity
                              linarith
      by_cases htb : t ≤ b
      · exact (ih t ht0 htb htB).trans (interp_mono hM hε hεM hθ0)
      · push Not at htb
        have hbB : b ≤ B := by linarith
        set a := M ^ (1 - θ) * ε ^ θ with ha
        have ha0 : 0 ≤ a := mul_nonneg (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg hε _)
        have haM : a ≤ M := interp_le_self hM hε hεM hθ0.le
        -- the point `t` on the ellipse's axis
        have hcosh : Real.cosh 0 ≤ (t - (b - r)) / r ∧ (t - (b - r)) / r ≤ Real.cosh (1 / 2) := by
          rw [Real.cosh_zero]
          constructor
          · rw [le_div_iff₀ hr0]; linarith
          · rw [div_le_iff₀ hr0]
            have : t ≤ b + d := by push_cast at ht1; linarith
            rw [hd] at this; linarith
        obtain ⟨x, ⟨hx0, hx1⟩, hxt⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
          Real.continuous_cosh.continuousOn hcosh
        have htx : t = (b - r) + r * Real.cosh x := by
          rw [hxt]; field_simp; ring
        have hstep := ellipse_step (isOpen_strip B h) hG (c := b - r) (r := r) (a := a) (M := M)
          (fun s hs0 hs1 => ellipse_mem_strip hβ₀ hh hbβ hbB s hs0 hs1)
          (fun s hs0 hs1 => hGM _ (ellipse_mem_strip hβ₀ hh hbβ hbB s hs0 hs1))
          (fun t' ht'0 ht'1 => ih t' (by linarith) (by linarith) (by linarith)) hr0.le hx0
          (by linarith)
        rw [← htx] at hstep
        calc ‖G (t : ℂ)‖ ≤ a ^ (1 - x) * M ^ x := hstep
          _ ≤ a ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) := interp_le_half ha0 haM hM hx0 hx1
          _ = M ^ (1 - θ / 2) * ε ^ (θ / 2) := half_closed hM hε
  intro t ht0 htB
  refine step k t ht0 ?_ htB
  have h1 : (B - β₀) / d ≤ k := Nat.le_ceil _
  have h2 : B - β₀ ≤ k * d := by rwa [div_le_iff₀ hd0] at h1
  linarith

/-! ## 2. The partition function at a complex coupling -/

section Complexified

variable {G : Gauge} {x : YangMills.Axis → Side}

lemma continuous_xenergy : Continuous (xenergy (G := G) (x := x)) := by
  unfold xenergy xface; fun_prop

lemma abs_xenergy_le (U : XConfig G x) :
    |xenergy U| ≤ 2 * (Fintype.card (XSite x × AxPair) : ℝ) := by
  have h0 : 0 ≤ xenergy U := Finset.sum_nonneg fun f _ => (G.price_range (xface U f)).1
  rw [abs_of_nonneg h0]
  unfold xenergy
  calc ∑ f : XSite x × AxPair, G.price (xface U f) ≤ ∑ _f : XSite x × AxPair, (2 : ℝ) :=
        Finset.sum_le_sum fun f _ => (G.price_range (xface U f)).2
    _ = 2 * (Fintype.card (XSite x × AxPair) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- **The partition function at a complex coupling**: `Z(z) = ∫ e^{−z E}` over the Haar product. -/
def Zc (G : Gauge) (x : YangMills.Axis → Side) (z : ℂ) : ℂ :=
  ∫ U, Complex.exp (-(z * (xenergy U : ℂ))) ∂(xprior G x)

lemma Zc_ofReal (β : ℝ) : Zc G x β = (boxZ G x β : ℂ) := by
  unfold Zc boxZ xbare
  rw [← integral_complex_ofReal]
  congr 1
  funext U
  rw [Complex.ofReal_exp]
  push_cast
  ring_nf

/-- **The complex partition function is entire.** -/
theorem differentiable_Zc : Differentiable ℂ (Zc G x) := by
  set E : XConfig G x → ℝ := xenergy with hE
  set B := 2 * (Fintype.card (XSite x × AxPair) : ℝ) with hB
  have hEc : Continuous E := continuous_xenergy
  have hEB : ∀ U, |E U| ≤ B := abs_xenergy_le
  have hB0 : 0 ≤ B := by positivity
  have hcont : ∀ z : ℂ, Continuous fun U : XConfig G x => Complex.exp (-(z * (E U : ℂ))) := fun z => by
    fun_prop
  have hnorm : ∀ (w : ℂ) (U : XConfig G x), ‖Complex.exp (-(w * (E U : ℂ)))‖ ≤ Real.exp (‖w‖ * B) := by
    intro w U
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have h1 : (-(w * (E U : ℂ))).re = -(w.re * E U) := by simp
    rw [h1]
    calc -(w.re * E U) ≤ |w.re * E U| := neg_le_abs _
      _ = |w.re| * |E U| := abs_mul _ _
      _ ≤ ‖w‖ * B := mul_le_mul (Complex.abs_re_le_norm w) (hEB U) (abs_nonneg _) (norm_nonneg _)
  intro z₀
  have hint : ∀ z : ℂ, Integrable (fun U : XConfig G x => Complex.exp (-(z * (E U : ℂ)))) (xprior G x) :=
    fun z => Integrable.of_bound (hcont z).aestronglyMeasurable (Real.exp (‖z‖ * B))
      (ae_of_all _ fun U => hnorm z U)
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := xprior G x)
    (F := fun z U => Complex.exp (-(z * (E U : ℂ))))
    (F' := fun z U => -(E U : ℂ) * Complex.exp (-(z * (E U : ℂ))))
    (x₀ := z₀) (s := Metric.ball z₀ 1) (bound := fun _ => B * Real.exp ((‖z₀‖ + 1) * B))
    (Metric.ball_mem_nhds z₀ one_pos)
    (Filter.Eventually.of_forall fun z => (hcont z).aestronglyMeasurable)
    (hint z₀) (by fun_prop : Continuous fun U : XConfig G x => -(E U : ℂ) * Complex.exp (-(z₀ * (E U : ℂ)))).aestronglyMeasurable
    ?_ (integrable_const _) ?_
  · exact hderiv.2.differentiableAt
  · refine ae_of_all _ fun U z hz => ?_
    have hz' : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have h1 := Metric.mem_ball.mp hz
      rw [dist_eq_norm] at h1
      have := norm_le_norm_add_norm_sub' z z₀
      have h2 : ‖z - z₀‖ = ‖z₀ - z‖ := norm_sub_rev _ _
      linarith [norm_sub_norm_le z z₀]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul (hEB U) ((hnorm z U).trans (Real.exp_le_exp.mpr ?_)) (norm_nonneg _) hB0
    exact mul_le_mul_of_nonneg_right hz' hB0
  · refine ae_of_all _ fun U z _ => ?_
    have h : HasDerivAt (fun w : ℂ => Complex.exp (-(w * (E U : ℂ))))
        (Complex.exp (-(z * (E U : ℂ))) * -(1 * (E U : ℂ))) z :=
      ((hasDerivAt_id' z).mul_const (E U : ℂ)).neg.cexp
    exact h.congr_deriv (by ring)


end Complexified

/-! ## 3. The defect as a ratio of partition functions -/

section Ratio

variable {g : GaugeGroup}

lemma box_pos {N m : ℕ} (hN : 0 < N) (hm : 0 < m) : ∀ i, 0 < CubicRoute.box N m i := by
  intro i
  unfold CubicRoute.box
  by_cases h : i = 0
  · subst h; simpa using hN
  · rw [Function.update_of_ne h]; exact hm

/-- The periods of the torus of side `n`. -/
def cubeT (n : Side) : YangMills.Axis → Side :=
  TorusExtension.periodsOf (CubicRoute.box n n) (box_pos n.pos n.pos)

/-- The periods of the torus of side `n` with time period `2n`. -/
def longT (n : Side) : YangMills.Axis → Side :=
  TorusExtension.periodsOf (CubicRoute.box (2 * n) n) (box_pos (by positivity) n.pos)

lemma log_periodZ (G : Gauge) (β : ℝ) (m : Side) {N : ℕ} (hN : 0 < N) :
    Real.log (SliceGaussLaw.periodZ (G := G) (n := m) YM.timeAxis β N).re =
      Real.log (boxZ G (TorusExtension.periodsOf (CubicRoute.box N m) (box_pos hN m.pos)) β) := by
  rw [← TorusExtension.torus_agrees G β m N hN]
  unfold TorusExtension.torusL
  rw [dif_pos (box_pos hN m.pos)]

/-- **The defect in the partition functions of the two tori.** -/
theorem P_eq (β : ℝ) (n : Side) :
    P g β n = 2 * Real.log (boxZ g.core (cubeT n) β) - Real.log (boxZ g.core (longT n) β) := by
  unfold P SliceDoubling.defect
  rw [log_periodZ g.core β n n.pos, log_periodZ g.core β n (by positivity : 0 < 2 * (n : ℕ))]
  rfl

/-- **The ratio** `Z(n; 2n)/Z(n)²` at a complex coupling. -/
def ratio (g : GaugeGroup) (n : Side) (z : ℂ) : ℂ := Zc g.core (longT n) z / Zc g.core (cubeT n) z ^ 2

/-- **On the real axis the ratio is `e^{−P}`.** -/
theorem ratio_real {β : ℝ} (hβ : 0 ≤ β) (n : Side) : ratio g n β = (Real.exp (-P g β n) : ℂ) := by
  have h1 := VortexBlock.boxZ_pos (G := g.core) YM.timeAxis hβ (cubeT n)
  have h2 := VortexBlock.boxZ_pos (G := g.core) YM.timeAxis hβ (longT n)
  unfold ratio
  rw [Zc_ofReal, Zc_ofReal, P_eq]
  have e : Real.exp (-(2 * Real.log (boxZ g.core (cubeT n) β) - Real.log (boxZ g.core (longT n) β))) =
      boxZ g.core (longT n) β / boxZ g.core (cubeT n) β ^ 2 := by
    rw [show -(2 * Real.log (boxZ g.core (cubeT n) β) - Real.log (boxZ g.core (longT n) β)) =
        Real.log (boxZ g.core (longT n) β) - Real.log (boxZ g.core (cubeT n) β ^ 2) by
      rw [Real.log_pow]; push_cast; ring]
    rw [Real.exp_sub, Real.exp_log h2, Real.exp_log (pow_pos h1 2)]
  rw [e]
  push_cast
  rfl

lemma P_nonneg {β : ℝ} (hβ : 0 ≤ β) (n : Side) : 0 ≤ P g β n :=
  SliceDoubling.defect_nonneg YM.timeAxis β hβ n.pos

/-- **On the real axis `‖ratio − 1‖ = 1 − e^{−P}`.** -/
lemma norm_ratio_sub_one {β : ℝ} (hβ : 0 ≤ β) (n : Side) :
    ‖ratio g n β - 1‖ = 1 - Real.exp (-P g β n) := by
  rw [ratio_real hβ, show ((Real.exp (-P g β n) : ℝ) : ℂ) - 1 = ((Real.exp (-P g β n) - 1 : ℝ) : ℂ) by
    push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos]
  · ring
  · have : Real.exp (-P g β n) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [P_nonneg (g := g) hβ n])
    linarith

lemma differentiableOn_ratio {U : Set ℂ} {n : Side} (h : ∀ z ∈ U, Zc g.core (cubeT n) z ≠ 0) :
    DifferentiableOn ℂ (ratio g n) U :=
  differentiable_Zc.differentiableOn.div (differentiable_Zc.differentiableOn.pow 2)
    fun z hz => pow_ne_zero 2 (h z hz)

end Ratio

/-! ## 4. The base, the Vitali door and the rate door -/

section Doors

variable {g : GaugeGroup}

/-- **A base with a rate**: one `K e^{−r n}` bounds the defect at every coupling of `[0, B]`, at all large sides. -/
def BaseRateAt (g : GaugeGroup) (B : ℝ) : Prop :=
  ∃ K r : ℝ, 0 < K ∧ 0 < r ∧ ∃ N : ℕ, ∀ β : ℝ, 0 ≤ β → β ≤ B →
    ∀ n : Side, N ≤ n.val → P g β n ≤ K * Real.exp (-(r * n.val))

/-- **The flip's base** (`WilsonFlip`, through `CompressionDoor.timeDefect_le_uniform`). -/
theorem baseRateAt_flip_range {b₁ : ℝ} (hb0 : 0 ≤ b₁) (hb₁ : 18 * Real.tanh b₁ < 1) : BaseRateAt g b₁ := by
  obtain ⟨K, r, hK, hr, h⟩ := timeDefect_le_uniform (g := g) hb0 hb₁
  exact ⟨K, r, hK, hr, 2, fun β hβ hβb n hn => h β hβ hβb n hn⟩

theorem baseRateAt_flip : BaseRateAt g (1 / 20) :=
  baseRateAt_flip_range (by norm_num) (WilsonFlip.flip_range_of_le le_rfl)

/-- **On the flip's segment the ratio tends to `1`.** -/
lemma tendsto_ratio_flip {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 20) :
    Tendsto (fun n : Side => ratio g n t) atTop (𝓝 1) := by
  obtain ⟨K, r, hK, hr, N, h⟩ := baseRateAt_flip (g := g)
  have hP : Tendsto (fun n : Side => P g t n) atTop (𝓝 0) := by
    have hup : Tendsto (fun n : Side => K * Real.exp (-(r * (n.val : ℝ)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : Side => ((n.val : ℕ) : ℝ)) atTop atTop := by
        refine Filter.tendsto_atTop_atTop.mpr fun b => ⟨⟨⌈b⌉₊ + 1, Nat.succ_pos _⟩, fun n hn => ?_⟩
        have hn' : ⌈b⌉₊ + 1 ≤ n.val := hn
        have h2 : b ≤ ⌈b⌉₊ := Nat.le_ceil b
        have h3 : ((⌈b⌉₊ : ℕ) : ℝ) ≤ n.val := by exact_mod_cast (by omega : ⌈b⌉₊ ≤ n.val)
        linarith
      have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (h1.const_mul_atTop hr))
      simpa using h2.const_mul K
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · exact Eventually.of_forall fun n => P_nonneg ht0 n
    · rw [eventually_atTop]
      exact ⟨⟨N + 1, Nat.succ_pos N⟩, fun n hn => h t ht0 ht1 n (by
        have : N + 1 ≤ n.val := hn
        omega)⟩
  have h3 : Tendsto (fun n : Side => Real.exp (-P g t n)) atTop (𝓝 1) := by
    have hneg : Tendsto (fun n : Side => -P g t n) atTop (𝓝 0) := by simpa using hP.neg
    have h := (Real.continuous_exp.tendsto 0).comp hneg
    rw [Real.exp_zero] at h
    exact h
  have h4 := (Complex.continuous_ofReal.tendsto 1).comp h3
  simp only [Complex.ofReal_one] at h4
  refine h4.congr' (Eventually.of_forall fun n => ?_)
  simp [ratio_real ht0]

/-- A real segment accumulates at each of its interior points. -/
lemma frequently_real {a b x : ℝ} (hax : a < x) (hxb : x < b) {Q : ℂ → Prop}
    (hQ : ∀ t : ℝ, a < t → t < b → Q t) : ∃ᶠ z in 𝓝[≠] (x : ℂ), Q z := by
  rw [Filter.frequently_iff]
  intro S hS
  obtain ⟨V, hV, hxV, hsub⟩ := mem_nhdsWithin.mp hS
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV _ hxV
  set δ := min (ε / 2) ((b - x) / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by linarith)
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδb : δ < b - x := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨((x + δ : ℝ) : ℂ), hsub ⟨hball ?_, ?_⟩, hQ _ (by linarith) (by linarith)⟩
  · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [show x + δ - x = δ by ring, abs_of_pos hδ0]; exact hδε
  · intro hx
    have : x + δ = x := by exact_mod_cast (Set.mem_singleton_iff.mp hx)
    linarith

/-- **The Vitali door's input** (open), on a complex region `U` round the flip's segment: `U` open and preconnected
and containing `(0, 1/20)`; on a tail the torus's partition function does not vanish on `U`; and near every point
of `U` the ratios are bounded on a tail (rh-lean's `hbd`). -/
def LocalBoundAt (g : GaugeGroup) (U : Set ℂ) : Prop :=
  IsOpen U ∧ IsPreconnected U ∧ (∀ t : ℝ, 0 < t → t < 1 / 20 → (t : ℂ) ∈ U) ∧
    (∀ᶠ n : Side in atTop, ∀ z ∈ U, Zc g.core (cubeT n) z ≠ 0) ∧
    ∀ x ∈ U, YM.EveryPhase.boundedHere (fun n : Side => ratio g n) atTop x

/-- **The Vitali door**: under `LocalBoundAt g U` the defect tends to `0` at every real coupling `β ≥ 0` of `U`.
Their `propagate_limit`, with the flip's segment as the segment of convergence. -/
theorem tendsto_of_localBound {U : Set ℂ} (hU : LocalBoundAt g U) {β : ℝ} (hβ : 0 ≤ β) (hβU : (β : ℂ) ∈ U) :
    Tendsto (fun n : Side => P g β n) atTop (𝓝 0) := by
  obtain ⟨hUo, hUc, hseg, hne, hbd⟩ := hU
  have he : ∀ᶠ n : Side in atTop, DifferentiableOn ℂ (ratio g n) U :=
    hne.mono fun n hn => differentiableOn_ratio hn
  have hx : ((1 / 40 : ℝ) : ℂ) ∈ U := hseg _ (by norm_num) (by norm_num)
  have hf : ∃ᶠ z in 𝓝[≠] ((1 / 40 : ℝ) : ℂ),
      z ∈ U ∧ Tendsto (fun n : Side => ratio g n z) atTop (𝓝 ((fun _ : ℂ => (1 : ℂ)) z)) :=
    frequently_real (a := 0) (b := 1 / 20) (by norm_num) (by norm_num)
      fun t ht0 ht1 => ⟨hseg t ht0 ht1, tendsto_ratio_flip ht0.le ht1.le⟩
  have hlim := YM.EveryPhase.propagate_limit (F := fun n : Side => ratio g n) (f := fun _ => (1 : ℂ)) hUo hUc he
    (differentiableOn_const 1) hbd hx hf hβU
  have hre : Tendsto (fun n : Side => Real.exp (-P g β n)) atTop (𝓝 1) := by
    have := (Complex.continuous_re.tendsto 1).comp hlim
    simp only [Complex.one_re] at this
    refine this.congr' (Eventually.of_forall fun n => ?_)
    show (ratio g n β).re = _
    rw [ratio_real hβ, Complex.ofReal_re]
  have hlog := ((Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hre).neg
  simp only [Real.log_one, neg_zero] at hlog
  refine hlog.congr' (Eventually.of_forall fun n => ?_)
  simp [Real.log_exp]

/-- **The rate door's input** (open): on the strip of half-width `h` round `[0, B]`, at all large sides, the
torus's partition function does not vanish and the ratio `Z(n; 2n)/Z(n)²` is bounded by one `M`. -/
def StripBoundAt (g : GaugeGroup) (B h : ℝ) : Prop :=
  ∃ M : ℝ, ∀ᶠ n : Side in atTop, ∀ z ∈ strip B h, Zc g.core (cubeT n) z ≠ 0 ∧ ‖ratio g n z‖ ≤ M

lemma convex_strip (B h : ℝ) : Convex ℝ (strip B h) := by
  have e : strip B h = {z : ℂ | -h < z.re} ∩ ({z : ℂ | z.re < B + h} ∩ ({z : ℂ | -h < z.im} ∩
      {z : ℂ | z.im < h})) := by
    ext z
    simp only [strip, mem_setOf_eq, mem_inter_iff, abs_lt]
  rw [e]
  exact (convex_halfSpace_re_gt _).inter ((convex_halfSpace_re_lt _).inter
    ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)))

/-- **The rate door's input contains the Vitali door's.** -/
theorem localBoundAt_of_stripBound {B h : ℝ} (hB : 1 / 20 ≤ B) (hh : 0 < h) (hS : StripBoundAt g B h) :
    LocalBoundAt g (strip B h) := by
  obtain ⟨M, hM⟩ := hS
  refine ⟨isOpen_strip B h, (convex_strip B h).isPreconnected, fun t ht0 ht1 => ?_,
    hM.mono fun n hn z hz => (hn z hz).1, fun x hx => ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_strip B h) x hx
    exact ⟨ε, hε, M, hM.mono fun n hn z hz => (hn z (hball hz)).2⟩

/-- **The rate door**: the strip's bound and the flip's base give one rate on the whole of `[0, B]`. -/
theorem baseRateAt_of_stripBound {B h : ℝ} (hh : 0 < h) (hS : StripBoundAt g B h) : BaseRateAt g B := by
  obtain ⟨M, hM⟩ := hS
  set M' := |M| + 1 with hM'
  have hM'0 : 0 < M' := by positivity
  have hM'1 : 1 ≤ M' := by have := abs_nonneg M; linarith
  obtain ⟨θ, hθ0, hθ1, hcont⟩ := rate_continuation (B := B) (β₀ := 1 / 20) (h := h) (M := M') (by norm_num) hh hM'0
  obtain ⟨K, r, hK, hr, N₀, hbase⟩ := baseRateAt_flip (g := g)
  set A := M' ^ (1 - θ) * K ^ θ with hA
  have hA0 : 0 < A := mul_pos (Real.rpow_pos_of_pos hM'0 _) (Real.rpow_pos_of_pos hK _)
  set ρ := r * θ with hρ
  have hρ0 : 0 < ρ := mul_pos hr hθ0
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (Real.log (2 * A) / ρ)
  obtain ⟨a, ha⟩ := eventually_atTop.mp hM
  refine ⟨2 * A, ρ, by positivity, hρ0, max (max N₀ N₁) a.val, fun β hβ hβB n hn => ?_⟩
  have hnN₀ : N₀ ≤ n.val := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN₁ : N₁ ≤ n.val := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hna : a ≤ n := by
    have : a.val ≤ n.val := le_trans (le_max_right _ _) hn
    exact this
  have hstrip := ha n hna
  set nn : ℝ := ((n.val : ℕ) : ℝ) with hnn
  -- the function carried along the axis
  set Gf : ℂ → ℂ := fun z => ratio g n z - 1 with hGf
  have hGd : DifferentiableOn ℂ Gf (strip B h) :=
    (differentiableOn_ratio fun z hz => (hstrip z hz).1).sub (differentiableOn_const 1)
  have hGM : ∀ z ∈ strip B h, ‖Gf z‖ ≤ M' := by
    intro z hz
    calc ‖Gf z‖ ≤ ‖ratio g n z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ |M| + 1 := by rw [norm_one]; linarith [(hstrip z hz).2, le_abs_self M]
  set ε := min (K * Real.exp (-(r * nn))) 1 with hε
  have hε0 : 0 ≤ ε := le_min (by positivity) zero_le_one
  have hεM : ε ≤ M' := (min_le_right _ _).trans hM'1
  have hGb : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 20 → ‖Gf (t : ℂ)‖ ≤ ε := by
    intro t ht0 ht1
    show ‖ratio g n t - 1‖ ≤ ε
    rw [norm_ratio_sub_one ht0]
    have hP := hbase t ht0 ht1 n hnN₀
    have h1 : 1 - Real.exp (-P g t n) ≤ P g t n := by linarith [Real.add_one_le_exp (-P g t n)]
    exact le_min (h1.trans hP) (by linarith [Real.exp_pos (-P g t n)])
  have hGβ := hcont Gf ε hε0 hεM hGd hGM hGb β hβ hβB
  -- the bound at `β`
  have hu : 1 - Real.exp (-P g β n) ≤ A * Real.exp (-(ρ * nn)) := by
    have e1 : ‖Gf (β : ℂ)‖ = 1 - Real.exp (-P g β n) := norm_ratio_sub_one hβ n
    rw [e1] at hGβ
    have h2 : ε ^ θ ≤ (K * Real.exp (-(r * nn))) ^ θ :=
      Real.rpow_le_rpow hε0 (min_le_left _ _) hθ0.le
    have h3 : (K * Real.exp (-(r * nn))) ^ θ = K ^ θ * Real.exp (-(ρ * nn)) := by
      rw [Real.mul_rpow hK.le (Real.exp_pos _).le, ← Real.exp_mul, hρ]
      congr 2; ring
    calc 1 - Real.exp (-P g β n) ≤ M' ^ (1 - θ) * ε ^ θ := hGβ
      _ ≤ M' ^ (1 - θ) * (K ^ θ * Real.exp (-(ρ * nn))) := by
          rw [← h3]; exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hM'0.le _)
      _ = A * Real.exp (-(ρ * nn)) := by rw [hA]; ring
  have hsmall : A * Real.exp (-(ρ * nn)) ≤ 1 / 2 := by
    have h1 : Real.log (2 * A) < ρ * nn := by
      have := (div_lt_iff₀ hρ0).mp hN₁
      have h2 : (N₁ : ℝ) ≤ nn := by rw [hnn]; exact_mod_cast hnN₁
      nlinarith
    have h2 : 2 * A * Real.exp (-(ρ * nn)) ≤ 1 := by
      calc 2 * A * Real.exp (-(ρ * nn)) = Real.exp (Real.log (2 * A) + -(ρ * nn)) := by
            rw [Real.exp_add, Real.exp_log (by positivity)]
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
        _ = 1 := Real.exp_zero
    linarith
  -- `P ≤ e^P − 1 = u / e^{−P} ≤ 2u`
  set u := 1 - Real.exp (-P g β n) with hu'
  have he : Real.exp (-P g β n) = 1 - u := by rw [hu']; ring
  have he2 : 1 / 2 ≤ Real.exp (-P g β n) := by rw [he]; linarith
  have hPu : P g β n ≤ 2 * u := by
    have h1 := Real.add_one_le_exp (P g β n)
    have h2 : Real.exp (P g β n) * Real.exp (-P g β n) = 1 := by rw [← Real.exp_add]; simp
    have hu0 : 0 ≤ u := by
      rw [hu']; linarith [Real.exp_le_one_iff.mpr (by linarith [P_nonneg (g := g) hβ n] : -P g β n ≤ 0)]
    nlinarith
  calc P g β n ≤ 2 * u := hPu
    _ ≤ 2 * (A * Real.exp (-(ρ * nn))) := by linarith
    _ = 2 * A * Real.exp (-(ρ * nn)) := by ring

end Doors

/-! ## 5. The compression door on the larger base -/

section Route

variable {g : GaugeGroup}

/-- **The corrected compression door with any base that has a rate.** -/
theorem periodRateAt_of_compressionCorr_base {q : ℕ+} (hq : 2 ≤ (q : ℕ)) {R : ℝ → ℝ} {Cv a B c : ℝ}
    (hCv : 0 ≤ Cv) (ha : 0 < a) (hc : 0 < c) (hbase : BaseRateAt g B)
    (hR : CompressionCorrAt g q R Cv a) (hD : DescentQAt g q R B c) : PeriodRateConnected.PeriodRateAt g := by
  obtain ⟨K, r, hK, hr, N, hbase⟩ := hbase
  have hlogφ : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  set s := a * Real.log Real.goldenRatio with hs
  have hs0 : 0 < s := mul_pos ha hlogφ
  set r' := min r s with hr'
  have hr'0 : 0 < r' := lt_min hr hs0
  set K' := K + 2 * Cv with hK'
  have hK'0 : 0 < K' := by rw [hK']; linarith
  intro C hm hpen o S F
  have hrc : 0 < r' * c := mul_pos hr'0 hc
  have hsc : 0 < s * c := mul_pos hs0 hc
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt (max (max (2 * Real.log K' / (r' * c)) (Real.log 2 / (s * c))) (N / c))
  refine ⟨r' * c / 2, by positivity, ?_⟩
  filter_upwards [hD C hm hpen o S F, YangMills.eventually_period_ge C o P₀] with x hx hper
  obtain ⟨j, m, hside, hm2, hRj, hcm⟩ := hx
  have hβ : 0 ≤ C.beta x.1 x.2 := TimeDefectRoute.beta_nonneg hm x.1 x.2
  set Pp : ℝ := (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) with hPp
  have hper' : (P₀ : ℝ) ≤ Pp := by rw [hPp]; exact_mod_cast hper
  set mm : ℝ := ((m : ℕ) : ℝ) with hmm
  have hmm0 : 0 ≤ mm := Nat.cast_nonneg _
  have hcm' : c * Pp ≤ mm := hcm
  have hmN : N ≤ m.val := by
    have h1 : (N : ℝ) / c < P₀ := lt_of_le_of_lt (le_max_right _ _) hP₀
    have h2 : (N : ℝ) < c * Pp := by
      rw [div_lt_iff₀ hc] at h1
      have := mul_le_mul_of_nonneg_left hper' hc.le
      linarith
    have h3 : (N : ℝ) ≤ mm := by linarith
    rw [hmm] at h3
    exact_mod_cast h3
  have hρeq : Real.goldenRatio ^ (-(a * mm)) = Real.exp (-(s * mm)) := by
    rw [Real.rpow_def_of_pos Real.goldenRatio_pos, hs]
    congr 1
    ring
  have hρ : Real.goldenRatio ^ (-(a * mm)) ≤ 1 / 2 := by
    rw [hρeq]
    have h1 : Real.log 2 / (s * c) < P₀ :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hP₀
    have h2 : Real.log 2 < s * c * Pp := by
      rw [div_lt_iff₀ hsc] at h1
      have := mul_le_mul_of_nonneg_right hper' hsc.le
      linarith
    have h3 : s * c * Pp ≤ s * mm := by
      have := mul_le_mul_of_nonneg_left hcm' hs0.le
      linarith
    calc Real.exp (-(s * mm)) ≤ Real.exp (-(Real.log 2)) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hP1 : periodDefect C x = P g (C.beta x.1 x.2) (q ^ j * m) := by
    show P g (C.beta x.1 x.2) (C.side x.1 x.2) = _
    rw [hside]
  have hP2 := corr_iterate hR j hβ m
  have hP3 := hbase _ (iterate_nonneg_corr hR j hβ) hRj m hmN
  have hP4 := corr_sum_le hq hCv ha m j hρ
  rw [hρeq] at hP4
  have hA : Real.exp (-(r * mm)) ≤ Real.exp (-(r' * mm)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left r s) hmm0))
  have hB : Real.exp (-(s * mm)) ≤ Real.exp (-(r' * mm)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right r s) hmm0))
  have hC : K' * Real.exp (-(r' * mm)) ≤ K' * Real.exp (-(r' * c * Pp)) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK'0.le
    have := mul_le_mul_of_nonneg_left hcm' hr'0.le
    linarith
  have hE : K' * Real.exp (-(r' * c * Pp)) ≤ Real.exp (-(r' * c / 2 * Pp)) := by
    have hlogK : Real.log K' ≤ r' * c / 2 * Pp := by
      have h1 := (div_lt_iff₀ hrc).mp
        (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hP₀)
      have := mul_le_mul_of_nonneg_right hper' hrc.le
      linarith
    calc K' * Real.exp (-(r' * c * Pp)) = Real.exp (Real.log K' + -(r' * c * Pp)) := by
          rw [Real.exp_add, Real.exp_log hK'0]
      _ ≤ Real.exp (-(r' * c / 2 * Pp)) := Real.exp_le_exp.mpr (by linarith)
  rw [hP1]
  calc P g (C.beta x.1 x.2) (q ^ j * m)
      ≤ P g (R^[j] (C.beta x.1 x.2)) m + ∑ i ∈ Finset.range j, corr Cv a (q ^ i * m) := hP2
    _ ≤ K * Real.exp (-(r * mm)) + 2 * Cv * Real.exp (-(s * mm)) := add_le_add hP3 hP4
    _ ≤ K * Real.exp (-(r' * mm)) + 2 * Cv * Real.exp (-(r' * mm)) :=
        add_le_add (mul_le_mul_of_nonneg_left hA hK.le) (mul_le_mul_of_nonneg_left hB (by positivity))
    _ = K' * Real.exp (-(r' * mm)) := by rw [hK']; ring
    _ ≤ K' * Real.exp (-(r' * c * Pp)) := hC
    _ ≤ Real.exp (-(r' * c / 2 * Pp)) := hE

/-- **The strip, the compression and the descent to `[0, B]` give the own-period rate at one group.** -/
theorem periodRateAt_of_stripCompression {q : ℕ+} (hq : 2 ≤ (q : ℕ)) {R : ℝ → ℝ} {Cv a B h c : ℝ}
    (hCv : 0 ≤ Cv) (ha : 0 < a) (hh : 0 < h) (hc : 0 < c) (hS : StripBoundAt g B h)
    (hR : CompressionCorrAt g q R Cv a) (hD : DescentQAt g q R B c) : PeriodRateConnected.PeriodRateAt g :=
  periodRateAt_of_compressionCorr_base hq hCv ha hc (baseRateAt_of_stripBound hh hS) hR hD

/-- **The terminal at one group, through the strip.** -/
theorem jointExistenceWithGapAt_of_stripCompression (hg : g.IsSimple) {q : ℕ+} (hq : 2 ≤ (q : ℕ)) {R : ℝ → ℝ}
    {Cv a B h c : ℝ} (hCv : 0 ≤ Cv) (ha : 0 < a) (hh : 0 < h) (hc : 0 < c) (hS : StripBoundAt g B h)
    (hR : CompressionCorrAt g q R Cv a) (hD : DescentQAt g q R B c) : JointExistenceWithGapAt g :=
  PeriodRateConnected.jointExistenceWithGapAt_of_periodRateAt g hg
    (periodRateAt_of_stripCompression hq hCv ha hh hc hS hR hD)

/-- **The strip with the corrected compression, for every simple connected group** (open). -/
def FamilyStripCompression : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g →
    ∃ (q : ℕ+) (R : ℝ → ℝ) (Cv a B h c : ℝ), 2 ≤ (q : ℕ) ∧ 0 ≤ Cv ∧ 0 < a ∧ 0 < h ∧ 0 < c ∧
      StripBoundAt g B h ∧ CompressionCorrAt g q R Cv a ∧ DescentQAt g q R B c

theorem familyPeriodRateConnected_of_stripCompression (h : FamilyStripCompression) :
    PeriodRateConnected.FamilyPeriodRateConnected := by
  intro g hg hc
  obtain ⟨q, R, Cv, a, B, w, c, hq, hCv, ha, hw, hc0, hS, hR, hD⟩ := h g hg hc
  exact periodRateAt_of_stripCompression hq hCv ha hw hc0 hS hR hD

/-- **The strip door: the terminal at every simple connected group.** -/
theorem jointExistenceWithGapConnected_of_stripCompression (h : FamilyStripCompression) :
    JointExistenceWithGapConnected :=
  PeriodRateConnected.jointExistenceWithGapConnected_of_periodRate
    (familyPeriodRateConnected_of_stripCompression h)

/-- **The old corrected door is the flip's base.** -/
theorem periodRateAt_of_compressionCorr' {q : ℕ+} (hq : 2 ≤ (q : ℕ)) {R : ℝ → ℝ} {Cv a b₁ c : ℝ}
    (hCv : 0 ≤ Cv) (ha : 0 < a) (hb0 : 0 ≤ b₁) (hb₁ : 18 * Real.tanh b₁ < 1) (hc : 0 < c)
    (hR : CompressionCorrAt g q R Cv a) (hD : DescentQAt g q R b₁ c) : PeriodRateConnected.PeriodRateAt g :=
  periodRateAt_of_compressionCorr_base hq hCv ha hc (baseRateAt_flip_range hb0 hb₁) hR hD

end Route

end YangMills.VitaliDoor
