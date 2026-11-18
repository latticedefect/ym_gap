import YMGap.VortexMerge

/-!
# The Tomboulis–Yaffe chain with the vortex carried through (2026-11-18)

Tom, 2026-11-18: "Build the chain". `VortexMerge.vortex_doubling_step` doubles a rectangle in time once, with the
vortex projection `F^{[m]}[V]` inserted. This file iterates it: the corner of the doubled rectangle is moved back to time
`0` by a translation (which moves the vortex with it), the space direction is reached through the axis swap of time
and `i` (which carries the vortex of the plane (`i`, time) to itself, its two coordinates exchanged), and the two
iterations give the chessboard estimate with the vortex inserted.

## What is here

* Translations: `shiftTwist`, `twistCost_shiftConfig`, `vortexObs_shiftConfig`, `electricObs_shiftConfig`,
  `shiftTwist_sheet` (the translate of the sheet at `(s₁, c)` by `b` is the sheet at `(s₁ + bᵢ, c + b_t)`).
* `vortexLoop`: `|⟨F^{[m]}[V(b, a)] W(R × T)⟩|`, corner at the origin, vortex at (`xᵢ = b`, time `a`).
* **`vortex_time_step`**: for `a < T ≤ L`, `vortexLoop(R, T, b, a)² ≤ vortexLoop(R, 2T, b, a + T)`
  (`VortexMerge.vortex_doubling_step`, then the corner moved back to time `0`).
* The axis swap: `pull_perm_apply`, `plaquette_pull`, `plaquette_flip`, `twistCost_pull_sheet` (under the swap of `i`
  and time the sheet at `(b, a)` becomes the sheet at `(a, b)`, orientation reversed), `electricObs_pull_sheet`
  (`F^{[m]} ↦ F^{[−m]}`), `conj_electricObs` (`conj F^{[m]} = F^{[−m]}`), `rect_pull`.
* **`vortexLoop_symm`**: `vortexLoop(R, T, b, a) = vortexLoop(T, R, a, b)` (their `moment_pull` and
  `WilsonDoubling.rect_reverse`; the two sign changes of `m` cancel).
* **`vortex_space_step`**: for `b < R ≤ L`, `vortexLoop(R, T, b, a)² ≤ vortexLoop(2R, T, b + R, a)`.
* `vortex_time_iter`, `vortex_space_iter`, and **`vortex_chessboard`**, **`vortex_chessboard_rpow`**: on the torus of side
  `n = 2L = 2^p R = 2^q T`, with the vortex inside the rectangle (`b < R`, `a < T`),
  `|⟨F^{[m]}[V] W(R × T)⟩| ≤ |⟨F^{[m]}[V′] W(n × n)⟩|^{RT/n²}`, `V′` at `(b + n − R, a + n − T)`.

## What is not here

* The closing: `|⟨F^{[m]}[V′] W(n × n)⟩|` against `⟨F^{[m]}[V′]⟩`, the filled-plane loop being the commutator
  `(1/d) tr(Q P Q⁻¹ P⁻¹)` (`WilsonDoubling.rect_filled`).
* The rest of Kanazawa's Theorem 2 around the chain: the split `⟨W⟩ = ⟨(1 − F^{[0]}) W⟩ + ⟨F^{[0]} W⟩`, the chain for
  the projection `1 − F^{[0]} = Σ_{m ≠ 0} F^{[m]}` (a sum of the projections here; the merge holds for it by
  linearity, not written), and the move of `V` across the loop in the second term.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.VortexChain

open MeasureTheory YangMills.FluxSectors YangMills.VortexMerge YangMills.WilsonDoubling
open scoped BigOperators ComplexConjugate

variable {g : GaugeGroup} {l : ℕ+}

/-! ## Translations of a vortex -/

/-- The twist moved by `b`. -/
def shiftTwist (b : Site l) (n : Site l × Directions → ℤ) (p : Site l × Directions) : ℤ := n (p.1 - b, p.2)

lemma twistCost_shiftConfig (ω : ℂ) (n : Site l × Directions → ℤ) (b : Site l) (U : Configuration g l) :
    twistCost ω n (shiftConfig b U) = twistCost ω (shiftTwist b n) U := by
  rw [twistCost_eq, twistCost_eq]
  have hW : ∀ (x : Site l) (i j : Axis),
      wilsonLoop (shiftConfig b U) (square x i j) = wilsonLoop U (square (x + b) i j) := fun x i j => by
    rw [wilsonLoop_square, wilsonLoop_square, plaquette_shiftConfig]
  simp_rw [hW]
  refine Fintype.sum_equiv ((Equiv.addRight b).prodCongr (Equiv.refl _)) _ _ fun p => ?_
  simp [shiftTwist]

lemma vortexObs_shiftConfig (β : ℝ) (ω : ℂ) (n : Site l × Directions → ℤ) (b : Site l)
    (U : Configuration g l) :
    vortexObs β ω n (shiftConfig b U) = vortexObs β ω (shiftTwist b n) U := by
  unfold vortexObs
  rw [twistCost_shiftConfig]

lemma shiftTwist_smul (b : Site l) (k : ℤ) (n : Site l × Directions → ℤ) :
    shiftTwist b (k • n) = k • shiftTwist b n := rfl

lemma electricObs_shiftConfig (β : ℝ) (ω : ℂ) (q : ℕ) [NeZero q] (n : Site l × Directions → ℤ) (m : ZMod q)
    (b : Site l) (U : Configuration g l) :
    electricObs β ω q n m (shiftConfig b U) = electricObs β ω q (shiftTwist b n) m U := by
  unfold electricObs
  simp_rw [vortexObs_shiftConfig, shiftTwist_smul]

/-- **The translate of the sheet** at `(s₁, c)` by `b` is the sheet at `(s₁ + bᵢ, c + b_t)`. -/
lemma shiftTwist_sheet (b : Site l) (i : Axis) (s₁ c : ZMod l.val) :
    shiftTwist b (sheet (l := l) i s₁ c) = sheet i (s₁ + b i) (c + b timeAxis) := by
  funext ⟨y, d⟩
  simp only [shiftTwist, sheet, Pi.sub_apply, sub_eq_iff_eq_add]

/-! ## The time step, with the corner moved back to time `0` -/

/-- The size of the expectation of the vortex projection times the rectangle `R × T` in the plane (`i`, time) with
its corner at the origin, the vortex at `xᵢ = b`, time `a`. -/
def vortexLoop (l : ℕ+) (haar : Measure g.image) (β : ℝ) (ω : ℂ) (q : ℕ) [NeZero q] (m : ZMod q) (i : Axis)
    (R T : ℕ) (b a : ZMod l.val) : ℝ :=
  ‖∫ U, electricObs β ω q (sheet i b a) m U * rect U 0 i timeAxis R T ∂wilsonLaw g l β haar‖

/-- **The time step of the chain**: for the vortex at time `a < T ≤ L`,
`|⟨F^{[m]}[V] W(R × T)⟩|² ≤ |⟨F^{[m]}[V′] W(R × 2T)⟩|`, with `V′` the vortex at time `a + T` (the corner moved back to
time `0`). -/
theorem vortex_time_step {L : ℕ} (hL : l.val = 2 * L) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsInvInvariant] [haar.IsMulLeftInvariant] (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω)
    {q : ℕ} [NeZero q] (hωq : ω ^ q = 1) {i : Axis} (hi : i ≠ timeAxis) (R T a : ℕ) (haT : a < T) (hT : T ≤ L)
    (b : ZMod l.val) (m : ZMod q) :
    vortexLoop l haar β ω q m i R T b (a : ZMod l.val) ^ 2
      ≤ vortexLoop l haar β ω q m i R (2 * T) b ((a + T : ℕ) : ZMod l.val) := by
  have h := vortex_doubling_step hL haar β hz hωq hi (x := 0) rfl R T a haT hT b m
  have htr := integral_wilsonLaw_shiftConfig β haar (0 - T • YM.Lattice.step timeAxis)
    (fun U => electricObs β ω q (sheet i b ((a + T : ℕ) : ZMod l.val)) m U * rect U 0 i timeAxis R (2 * T))
    ((continuous_electricObs β ω q _ m).mul (continuous_rect _ _ _ _ _)).measurable
  simp only [electricObs_shiftConfig, shiftTwist_sheet, rect_shiftConfig, zero_add] at htr
  have e1 : b + (0 - T • YM.Lattice.step timeAxis : Site l) i = b := by simp [hi]
  have e2 : ((a + T : ℕ) : ZMod l.val) + (0 - T • YM.Lattice.step timeAxis : Site l) timeAxis = (a : ZMod l.val) := by
    simp
  rw [e1, e2] at htr
  unfold vortexLoop
  calc _ ≤ _ := h
    _ ≤ _ := Complex.re_le_norm _
    _ = _ := by rw [htr]

lemma vortexLoop_nonneg (l : ℕ+) (haar : Measure g.image) (β : ℝ) (ω : ℂ) (q : ℕ) [NeZero q] (m : ZMod q)
    (i : Axis) (R T : ℕ) (b a : ZMod l.val) : 0 ≤ vortexLoop l haar β ω q m i R T b a := norm_nonneg _

/-! ## The axis swap of a vortex -/

instance (g : GaugeGroup) : (coreHaar g).IsMulLeftInvariant :=
  inferInstanceAs (g.core.probHaar.IsMulLeftInvariant)

lemma pull_perm_apply (σ : Equiv.Perm Axis) (U : YM.Wilson.Config g.core l) (e : Site l × Axis) :
    YM.Lattice.pull (K := g.core.El) (perm σ) (0 : Site l) U e = U ((perm σ).act e.1, σ e.2) := by
  simp [YM.Lattice.pull, YM.Lattice.Step.rotate, YM.Lattice.Step.read, YM.Lattice.Step.used, perm,
    YM.Lattice.posDir, YM.Lattice.affine]

lemma act_perm_apply (σ : Equiv.Perm Axis) (y : Site l) (j : Axis) : (perm σ).act y j = y (σ.symm j) := by
  simp [YM.Signed.act, perm]

lemma act_perm_single (σ : Equiv.Perm Axis) (j : Axis) :
    (perm σ).act (Pi.single j (1 : ZMod l.val) : Site l) = Pi.single (σ j) 1 := by
  funext k
  rw [act_perm_apply]
  simp only [Pi.single_apply, Equiv.symm_apply_eq]

lemma plaquette_pull (σ : Equiv.Perm Axis) (U : YM.Wilson.Config g.core l) (y : Site l) (j k : Axis) :
    plaquette (g := g) (YM.Lattice.pull (K := g.core.El) (perm σ) (0 : Site l) U) y j k
      = plaquette (g := g) U ((perm σ).act y) (σ j) (σ k) := by
  unfold plaquette
  simp only [pull_perm_apply, YM.Signed.act_add, act_perm_single]

/-- A plaquette walked the other way round is the inverse. -/
lemma plaquette_flip (U : Configuration g l) (x : Site l) (j k : Axis) :
    plaquette U x j k = (plaquette U x k j)⁻¹ := by
  unfold plaquette
  group

lemma wilsonLoop_square_flip (U : Configuration g l) (x : Site l) (j k : Axis) :
    wilsonLoop U (square x j k) = conj (wilsonLoop U (square x k j)) := by
  rw [wilsonLoop_square, wilsonLoop_square, plaquette_flip U x j k, trace_inv, map_div₀, Complex.conj_natCast]

/-- **The vortex under the swap of `i` and time**: the sheet at (`xᵢ = b`, time `a`) becomes the sheet at
(`xᵢ = a`, time `b`), its orientation reversed. -/
lemma twistCost_pull_sheet {ω : ℂ} (hω : ‖ω‖ = 1) (i : Axis) (k : ℤ) (b a : ZMod l.val)
    (U : YM.Wilson.Config g.core l) :
    twistCost ω (k • sheet i b a)
        (YM.Lattice.pull (K := g.core.El) (perm (Equiv.swap i timeAxis)) (0 : Site l) U)
      = twistCost ω ((-k) • sheet i a b) U := by
  rw [twistCost_eq, twistCost_eq]
  refine Fintype.sum_equiv ((YM.Signed.actEquiv (perm (Equiv.swap i timeAxis))).toEquiv.prodCongr
    (Equiv.refl _)) _ _ fun p => ?_
  obtain ⟨y, d⟩ := p
  simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, AddEquiv.toEquiv_eq_coe,
    AddEquiv.coe_toEquiv]
  have hact : (YM.Signed.actEquiv (perm (Equiv.swap i timeAxis))) y = (perm (Equiv.swap i timeAxis)).act y := rfl
  rw [hact]
  have hyi : (perm (Equiv.swap i timeAxis)).act y i = y timeAxis := by
    rw [act_perm_apply, Equiv.symm_swap, Equiv.swap_apply_left]
  have hyt : (perm (Equiv.swap i timeAxis)).act y timeAxis = y i := by
    rw [act_perm_apply, Equiv.symm_swap, Equiv.swap_apply_right]
  by_cases hd : d.val = (i, timeAxis)
  · have hd1 : d.val.1 = i := by rw [hd]
    have hd2 : d.val.2 = timeAxis := by rw [hd]
    have hW : wilsonLoop (g := g)
        (YM.Lattice.pull (K := g.core.El) (perm (Equiv.swap i timeAxis)) (0 : Site l) U) (square y d.val.1 d.val.2)
        = conj (wilsonLoop (g := g) U (square ((perm (Equiv.swap i timeAxis)).act y) d.val.1 d.val.2)) := by
      rw [hd1, hd2, wilsonLoop_square, plaquette_pull, Equiv.swap_apply_left, Equiv.swap_apply_right,
        ← wilsonLoop_square, wilsonLoop_square_flip]
    have hs : sheet i b a (y, d) = sheet i a b ((perm (Equiv.swap i timeAxis)).act y, d) := by
      simp only [sheet, hd, true_and, hyi, hyt]
      congr 1
      exact propext and_comm
    rw [hW, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hs, Complex.conj_re, re_zpow_mul_conj hω,
      neg_mul]
  · have h1 : sheet i b a (y, d) = 0 := by simp [sheet, hd]
    have h2 : sheet i a b ((perm (Equiv.swap i timeAxis)).act y, d) = 0 := by simp [sheet, hd]
    simp [h1, h2]

lemma vortexObs_pull_sheet {ω : ℂ} (hω : ‖ω‖ = 1) (β : ℝ) (i : Axis) (k : ℤ)
    (b a : ZMod l.val) (U : YM.Wilson.Config g.core l) :
    vortexObs β ω (k • sheet i b a)
        (YM.Lattice.pull (K := g.core.El) (perm (Equiv.swap i timeAxis)) (0 : Site l) U)
      = vortexObs β ω ((-k) • sheet i a b) U := by
  unfold vortexObs
  rw [twistCost_pull_sheet hω i]

/-- The electric projection under the swap: `F^{[m]}[sheet (b, a)] ∘ pull = F^{[−m]}[sheet (a, b)]`. -/
lemma electricObs_pull_sheet {ω : ℂ} (hω : ‖ω‖ = 1) (hω0 : ω ≠ 0) {q : ℕ} [NeZero q] (hωq : ω ^ q = 1)
    (β : ℝ) (i : Axis) (b a : ZMod l.val) (m : ZMod q) (U : YM.Wilson.Config g.core l) :
    electricObs β ω q (sheet i b a) m
        (YM.Lattice.pull (K := g.core.El) (perm (Equiv.swap i timeAxis)) (0 : Site l) U)
      = electricObs β ω q (sheet i a b) (-m) U := by
  unfold electricObs
  simp_rw [vortexObs_pull_sheet hω β i]
  congr 1
  rw [← Equiv.sum_comp (Equiv.neg (ZMod q))]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Equiv.neg_apply]
  congr 1
  · congr 1; ring
  · exact congrFun (vortexObs_smul_congr (g := g) hω0 hωq β (sheet (l := l) i a b) (dvd_neg_val k)) U

/-- `conj F^{[m]} = F^{[−m]}`. -/
lemma conj_electricObs (β : ℝ) (ω : ℂ) (q : ℕ) [NeZero q] (n : Site l × Directions → ℤ) (m : ZMod q)
    (U : Configuration g l) : conj (electricObs β ω q n m U) = electricObs β ω q n (-m) U := by
  unfold electricObs
  rw [map_mul, map_inv₀, Complex.conj_natCast, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, conj_vortexObs, show (starRingEnd ℂ) (chi q (m * k)) = chi q (-(m * k)) from chi_star _]
  congr 2
  ring

lemma rect_pull (σ : Equiv.Perm Axis) (U : YM.Wilson.Config g.core l) (y : Site l) (μ ν : Axis) (R T : ℕ) :
    rect (YM.Lattice.pull (K := g.core.El) (perm σ) (0 : Site l) U) y μ ν R T
      = rect U ((perm σ).act y) (σ μ) (σ ν) R T := by
  unfold rect YangMills.TomboulisYaffe.wilsonRect
  rw [YM.Lattice.travel_pull, rectWalk_map_perm]
  simp [YM.Lattice.affine]

/-- **The symmetry of the vortex loop**: exchanging time and `i` exchanges the two legs of the rectangle and the two
coordinates of the vortex, `|⟨F^{[m]}[V(b, a)] W(R × T)⟩| = |⟨F^{[m]}[V(a, b)] W(T × R)⟩|`. -/
theorem vortexLoop_symm (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω) {q : ℕ} [NeZero q] (hωq : ω ^ q = 1)
    (i : Axis) (R T : ℕ) (b a : ZMod l.val) (m : ZMod q) :
    vortexLoop l (coreHaar g) β ω q m i R T b a = vortexLoop l (coreHaar g) β ω q m i T R a b := by
  have hω := hz.norm_eq_one
  have hω0 := hz.ne_zero
  unfold vortexLoop
  have hF := YM.Wilson.moment_pull (G := g.core) (n := l) β (perm (Equiv.swap i timeAxis)) 0
    (fun U : YM.Wilson.Config g.core l => electricObs β ω q (sheet i b a) m U * rect U 0 i timeAxis R T)
    (YM.Wilson.continuous_integrable β ((continuous_electricObs β ω q _ m).mul (continuous_rect _ _ _ _ _)))
  unfold YM.Wilson.moment at hF
  have hpt : ∀ U : YM.Wilson.Config g.core l,
      ((fun U : YM.Wilson.Config g.core l => electricObs β ω q (sheet i b a) m U * rect U 0 i timeAxis R T)
        ∘ YM.Lattice.pull (K := g.core.El) (perm (Equiv.swap i timeAxis)) (0 : Site l)) U
      = electricObs β ω q (sheet i a b) (-m) U * conj (rect U 0 i timeAxis T R) := fun U => by
    simp only [Function.comp_apply]
    rw [electricObs_pull_sheet hω hω0 hωq β i, rect_pull, YM.Signed.act_zero, Equiv.swap_apply_left,
      Equiv.swap_apply_right, rect_reverse]
  have hmain : ∫ U, electricObs β ω q (sheet i b a) m U * rect U 0 i timeAxis R T ∂wilsonLaw g l β (coreHaar g)
      = ∫ U, electricObs β ω q (sheet i a b) (-m) U * conj (rect U 0 i timeAxis T R)
          ∂wilsonLaw g l β (coreHaar g) := by
    rw [law_coreHaar]
    exact hF.symm.trans (integral_congr_ae (ae_of_all _ hpt))
  have hpt2 : ∀ U : Configuration g l, electricObs β ω q (sheet i a b) (-m) U * conj (rect U 0 i timeAxis T R)
      = conj (electricObs β ω q (sheet i a b) m U * rect U 0 i timeAxis T R) := fun U => by
    rw [map_mul, conj_electricObs]
  rw [hmain, integral_congr_ae (ae_of_all _ hpt2), integral_conj, RCLike.norm_conj]

/-- **The space step of the chain**, through the symmetry: for the vortex at `xᵢ = b < R ≤ L`,
`|⟨F^{[m]}[V] W(R × T)⟩|² ≤ |⟨F^{[m]}[V′] W(2R × T)⟩|`, `V′` at `xᵢ = b + R`. -/
theorem vortex_space_step {L : ℕ} (hL : l.val = 2 * L) (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω)
    {q : ℕ} [NeZero q] (hωq : ω ^ q = 1) {i : Axis} (hi : i ≠ timeAxis) (R T b : ℕ) (hbR : b < R) (hR : R ≤ L)
    (a : ZMod l.val) (m : ZMod q) :
    vortexLoop l (coreHaar g) β ω q m i R T (b : ZMod l.val) a ^ 2
      ≤ vortexLoop l (coreHaar g) β ω q m i (2 * R) T ((b + R : ℕ) : ZMod l.val) a := by
  rw [vortexLoop_symm β hz hωq i R T, vortexLoop_symm β hz hωq i (2 * R) T]
  exact vortex_time_step hL (coreHaar g) β hz hωq hi T R b hbR hR a m

/-! ## The chain -/

theorem vortex_time_iter {L : ℕ} (hL : l.val = 2 * L) (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω)
    {q : ℕ} [NeZero q] (hωq : ω ^ q = 1) {i : Axis} (hi : i ≠ timeAxis) (R T a : ℕ) (haT : a < T)
    (b : ZMod l.val) (m : ZMod q) :
    ∀ k : ℕ, 2 ^ k * T ≤ l.val →
      vortexLoop l (coreHaar g) β ω q m i R T b (a : ZMod l.val) ^ (2 ^ k)
        ≤ vortexLoop l (coreHaar g) β ω q m i R (2 ^ k * T) b ((a + (2 ^ k * T - T) : ℕ) : ZMod l.val)
  | 0, _ => by simp
  | k + 1, hk => by
    obtain ⟨hL', hk'⟩ := two_pow_le hL hk
    have ih := vortex_time_iter hL β hz hωq hi R T a haT b m k hk'
    have hTM : T ≤ 2 ^ k * T := Nat.le_mul_of_pos_left T (by positivity)
    have hM2 : 2 ^ (k + 1) * T = 2 * (2 ^ k * T) := by rw [pow_succ]; ring
    have hlt : a + (2 ^ k * T - T) < 2 ^ k * T := by
      generalize 2 ^ k * T = M at hTM ⊢
      omega
    have hstep := vortex_time_step hL (coreHaar g) β hz hωq hi R (2 ^ k * T) _ hlt hL' b m
    have harg : a + (2 ^ k * T - T) + 2 ^ k * T = a + (2 ^ (k + 1) * T - T) := by
      rw [hM2]
      generalize 2 ^ k * T = M at hTM ⊢
      omega
    rw [harg, ← hM2] at hstep
    calc vortexLoop l (coreHaar g) β ω q m i R T b (a : ZMod l.val) ^ (2 ^ (k + 1))
        = (vortexLoop l (coreHaar g) β ω q m i R T b (a : ZMod l.val) ^ (2 ^ k)) ^ 2 := by
          rw [← pow_mul, pow_succ]
      _ ≤ vortexLoop l (coreHaar g) β ω q m i R (2 ^ k * T) b ((a + (2 ^ k * T - T) : ℕ) : ZMod l.val) ^ 2 :=
          pow_le_pow_left₀ (pow_nonneg (vortexLoop_nonneg _ _ _ _ _ _ _ _ _ _ _) _) ih 2
      _ ≤ _ := hstep

theorem vortex_space_iter {L : ℕ} (hL : l.val = 2 * L) (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω)
    {q : ℕ} [NeZero q] (hωq : ω ^ q = 1) {i : Axis} (hi : i ≠ timeAxis) (R T b : ℕ) (hbR : b < R)
    (a : ZMod l.val) (m : ZMod q) (k : ℕ) (hk : 2 ^ k * R ≤ l.val) :
    vortexLoop l (coreHaar g) β ω q m i R T (b : ZMod l.val) a ^ (2 ^ k)
      ≤ vortexLoop l (coreHaar g) β ω q m i (2 ^ k * R) T ((b + (2 ^ k * R - R) : ℕ) : ZMod l.val) a := by
  rw [vortexLoop_symm β hz hωq i R T, vortexLoop_symm β hz hωq i (2 ^ k * R) T]
  exact vortex_time_iter hL β hz hωq hi T R b hbR a m k hk

/-- **The chessboard estimate with the vortex carried through.** On the cubic torus of side `n = 2L = 2^p R = 2^q T`,
for the rectangle `R × T` in the plane (`i`, time) and the vortex of that plane at (`xᵢ = b`, time `a`) inside it
(`b < R`, `a < T`):
`|⟨F^{[m]}[V] W(R × T)⟩|^{2^{p+q}} ≤ |⟨F^{[m]}[V′] W(n × n)⟩|`, `V′` at (`b + n − R`, `a + n − T`). -/
theorem vortex_chessboard {L : ℕ} (hL : l.val = 2 * L) (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω)
    {q : ℕ} [NeZero q] (hωq : ω ^ q = 1) {i : Axis} (hi : i ≠ timeAxis) (p q' R T a b : ℕ)
    (hR : 2 ^ p * R = l.val) (hT : 2 ^ q' * T = l.val) (haT : a < T) (hbR : b < R) (m : ZMod q) :
    vortexLoop l (coreHaar g) β ω q m i R T (b : ZMod l.val) (a : ZMod l.val) ^ (2 ^ (p + q'))
      ≤ vortexLoop l (coreHaar g) β ω q m i l.val l.val ((b + (l.val - R) : ℕ) : ZMod l.val)
          ((a + (l.val - T) : ℕ) : ZMod l.val) := by
  have h1 := vortex_time_iter hL β hz hωq hi R T a haT (b : ZMod l.val) m q' hT.le
  rw [hT] at h1
  have h2 := vortex_space_iter hL β hz hωq hi R l.val b hbR ((a + (l.val - T) : ℕ) : ZMod l.val) m p hR.le
  rw [hR] at h2
  calc vortexLoop l (coreHaar g) β ω q m i R T (b : ZMod l.val) (a : ZMod l.val) ^ (2 ^ (p + q'))
      = (vortexLoop l (coreHaar g) β ω q m i R T (b : ZMod l.val) (a : ZMod l.val) ^ (2 ^ q')) ^ (2 ^ p) := by
        rw [← pow_mul, pow_add, mul_comm]
    _ ≤ vortexLoop l (coreHaar g) β ω q m i R l.val (b : ZMod l.val) ((a + (l.val - T) : ℕ) : ZMod l.val)
          ^ (2 ^ p) := pow_le_pow_left₀ (pow_nonneg (vortexLoop_nonneg _ _ _ _ _ _ _ _ _ _ _) _) h1 _
    _ ≤ _ := h2

/-- **The chessboard with the vortex, as an area law**: `|⟨F^{[m]}[V] W(R × T)⟩| ≤ |⟨F^{[m]}[V′] W(n × n)⟩|^{RT/n²}`. -/
theorem vortex_chessboard_rpow {L : ℕ} (hL : l.val = 2 * L) (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω)
    {q : ℕ} [NeZero q] (hωq : ω ^ q = 1) {i : Axis} (hi : i ≠ timeAxis) (p q' R T a b : ℕ)
    (hR : 2 ^ p * R = l.val) (hT : 2 ^ q' * T = l.val) (haT : a < T) (hbR : b < R) (m : ZMod q) :
    vortexLoop l (coreHaar g) β ω q m i R T (b : ZMod l.val) (a : ZMod l.val)
      ≤ vortexLoop l (coreHaar g) β ω q m i l.val l.val ((b + (l.val - R) : ℕ) : ZMod l.val)
          ((a + (l.val - T) : ℕ) : ZMod l.val) ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) := by
  have h := vortex_chessboard hL β hz hωq hi p q' R T a b hR hT haT hbR m
  have hN0 : (2 ^ (p + q') : ℕ) ≠ 0 := by positivity
  have hprod : ((2 ^ (p + q') : ℕ) : ℝ) * (R * T) = (l.val : ℝ) * l.val := by
    have : (2 ^ p * R) * (2 ^ q' * T) = l.val * l.val := by rw [hR, hT]
    have h' : ((2 ^ p * R : ℕ) : ℝ) * ((2 ^ q' * T : ℕ) : ℝ) = (l.val : ℝ) * l.val := by exact_mod_cast this
    push_cast at h' ⊢
    rw [← h', pow_add]
    ring
  have hexp : (R * T : ℝ) / ((l.val : ℝ) * l.val) = (((2 ^ (p + q') : ℕ) : ℝ))⁻¹ := by
    rw [← hprod]
    have : (R : ℝ) * T ≠ 0 := by
      intro h0
      have hl0 : (0 : ℝ) < l.val := by exact_mod_cast l.pos
      rw [h0, mul_zero] at hprod
      nlinarith
    field_simp
    exact div_self this
  rw [hexp]
  calc _ = (vortexLoop l (coreHaar g) β ω q m i R T (b : ZMod l.val) (a : ZMod l.val) ^ (2 ^ (p + q')))
        ^ (((2 ^ (p + q') : ℕ) : ℝ))⁻¹ :=
        (Real.pow_rpow_inv_natCast (vortexLoop_nonneg _ _ _ _ _ _ _ _ _ _ _) hN0).symm
    _ ≤ _ := Real.rpow_le_rpow (pow_nonneg (vortexLoop_nonneg _ _ _ _ _ _ _ _ _ _ _) _) h (by positivity)

end YangMills.VortexChain
