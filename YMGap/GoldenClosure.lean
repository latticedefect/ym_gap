import YMGap.FoldBlock

/-!
# The golden closure of the defect: the Vitali door's input, and S5, from `φ` (2026-11-24)

Tom, 2026-11-23: "what happens if it is bounded by the phi closure the quasi crystal of the e8 node with the eslcer
sloan projecition why its confied"; 2026-11-24: "I told you the phi closure the eschler sloan projection complex time
through e8 bounds it"; "Yes, build it".

`VortexPlane.golden_closure_area_law` is the closure for Wilson loops (`|W_{k+1}| ≤ |W_k|^{φ²}`, the area). This file
puts it on the defect the doors ask for, the doubling ratio `r = Z(2n × n³)/Z(n⁴)²` (`VitaliDoor.ratio`, `e^{−P}` on the
real axis). A mass is linear in the size, so the exponent is `φ` (length), not `φ²` (area): `e^{−μn}` meets the closure
with equality (`closure_of_exp`).

## What is here

1. **The closure on a sequence** (`closure_bound`, `closure_tendsto`). If `0 ≤ w`, `w n ≤ q ≤ 1` on `[n₀, 2n₀]`, and
   `w m ≤ (w n)^φ` whenever `n ≥ n₀` and `m ≥ φ n`, then `w m ≤ q^{φ^k}` once `m ≥ n₀ 2^k`; for `q < 1`, `w → 0`.
   `closure_of_exp`: a mass, `w n = e^{−μ n}`, meets it. **`not_closure_of_plateau`**: a plateau, `w m = w n ∈ (0, 1)`,
   breaks it.
2. **At one coupling: the closure gives S5** (`GoldenClosureAt g β`, open: beyond some side, a side `m ≥ φ n` has
   `1 − e^{−P(m)} ≤ (1 − e^{−P(n)})^φ`). **`defect_tendsto_of_goldenClosure`**: then `P(β, n) → 0`. At a real coupling
   the seed is free (`1 − e^{−P} < 1`), so the whole content is the closure.
3. **At complex coupling: the closure bounds the Vitali door's input** (`GoldenClosureOn g U`, open: seeds
   `‖1 − r‖ ≤ q < 1` on `[n₀, 2n₀]` and the closure, on `U`). **`closureOn_bound`**: `‖1 − r(n; z)‖ ≤ q` for every
   `n ≥ n₀`, `z ∈ U`. **`localBoundAt_of_goldenClosure`**: for `U` open, preconnected, containing the flip's segment, it
   is `VitaliDoor.LocalBoundAt g U`: the partition function has no zeros (a zero would make `r = 0`, `‖1 − r‖ = 1`) and
   `‖r‖ ≤ 1 + q`.
4. **Doors.** `periodDefectAt_of_trajectoryClosure` (`TrajectoryCompressionAt` and the closure at `bar`),
   `FamilyTrajectoryClosure`, **`periodDefectConnected_of_trajectoryClosure`** (S5),
   **`jointExistenceWithGapConnected_of_closure_foldCorr`** (with `FoldBlock.FamilyFoldCorrStar` for the gap of the
   spectra); **`familyTrajectoryLocal_of_closureOn`**: the complex form gives `TrajectoryDoor.FamilyTrajectoryLocal`.

## Where it has to start (`scratch_strip`)

On SU(2) the defect plateaus at `P ≈ 3–4` on every torus below its own deconfinement point (`β ≈ 1.75, 2.25, 2.5` at
`n = 2, 4, 6`), and a plateau breaks the closure (`not_closure_of_plateau`: `1 − e^{−3.5} = 0.970 > 0.970^φ = 0.952`).
So `n₀` lies past the deconfinement side of the coupling; at their reference coupling that side is very large, and
only its existence is asked.

## Complex time through `E₈`

The model in which all of this is exact is the theta series of `E₈` as a partition function in complex time,
`Θ_{E₈}(τ) = E₄(τ)`: by the valence formula (classical, not proved here) its only zeros in the upper half-plane are the
`SL(2, ℤ)`-orbit of `ρ = e^{2πi/3}`, and the Wick fold is its modularity, `Θ(−1/τ) = τ⁴ Θ(τ)` (`scratch_fold`, §4). The
Elser–Sloane projection (`H4Fold.esR_eq_fold`) carries its golden inflation to `H₄`; on integer sides the golden
inflation is the Fibonacci ladder, the one-dimensional cut-and-project. Nothing here maps their partition function onto
the `E₈` one.

## What it does not

`GoldenClosureAt` at `bar` and `GoldenClosureOn` round `bar` are open. At a real coupling the closure with a power
prefactor (`A n³ e^{−μn}`) holds for large `n`, so it is a self-similar form of the defect's decay, not weaker than it.

Standard axioms (checked 2026-11-24).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.GoldenClosure

open Filter
open scoped Topology goldenRatio
open YM YM.Lattice YangMills.CompressionDoor YangMills.ConnectedStart YangMills.VitaliDoor YangMills.TrajectoryDoor

/-! ## 1. The closure on a sequence -/

lemma rpow_phi_le_self {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ^ (φ : ℝ) ≤ x := by
  rcases h0.eq_or_lt with h | h
  · subst h; rw [Real.zero_rpow (by linarith [Real.goldenRatio_pos])]
  · calc x ^ (φ : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge h h1 Real.one_lt_goldenRatio.le
      _ = x := Real.rpow_one x

/-- **The golden closure bounds the sequence**: `w m ≤ q^{φ^k}` once `m ≥ n₀ 2^k`. -/
theorem closure_bound {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) {n₀ : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hseed : ∀ n, n₀ ≤ n → n ≤ 2 * n₀ → w n ≤ q)
    (hcl : ∀ n m : ℕ, n₀ ≤ n → φ * n ≤ m → w m ≤ w n ^ (φ : ℝ)) :
    ∀ k m, n₀ * 2 ^ k ≤ m → w m ≤ q ^ (φ ^ k) := by
  have hhalf : ∀ m : ℕ, φ * ((m / 2 : ℕ) : ℝ) ≤ m := by
    intro m
    have h1 : ((m / 2 : ℕ) : ℝ) * 2 ≤ m := by exact_mod_cast Nat.div_mul_le_self m 2
    have h2 := Real.goldenRatio_lt_two
    have h3 : (0 : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have base : ∀ m, n₀ ≤ m → w m ≤ q := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      by_cases hm2 : m ≤ 2 * n₀
      · exact hseed m hm hm2
      · have hn : n₀ ≤ m / 2 := by omega
        have hlt : m / 2 < m := by omega
        have h1 := hcl (m / 2) m hn (hhalf m)
        have h2 := ih (m / 2) hlt hn
        calc w m ≤ w (m / 2) ^ (φ : ℝ) := h1
          _ ≤ w (m / 2) := rpow_phi_le_self (hw _) (h2.trans hq1)
          _ ≤ q := h2
  intro k
  induction k with
  | zero => intro m hm; simpa using base m (by simpa using hm)
  | succ k ih =>
    intro m hm
    have hn : n₀ * 2 ^ k ≤ m / 2 := by
      rw [pow_succ, ← mul_assoc] at hm
      exact (Nat.le_div_iff_mul_le (by norm_num)).mpr hm
    have hn0 : n₀ ≤ m / 2 := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hn
    have h1 := hcl (m / 2) m hn0 (hhalf m)
    have h2 := ih (m / 2) hn
    calc w m ≤ w (m / 2) ^ (φ : ℝ) := h1
      _ ≤ (q ^ (φ ^ k)) ^ (φ : ℝ) := Real.rpow_le_rpow (hw _) h2 Real.goldenRatio_pos.le
      _ = q ^ (φ ^ (k + 1)) := by rw [← Real.rpow_mul hq0, pow_succ]

/-- **The golden closure drives the sequence to zero** when the seed is below `1`. -/
theorem closure_tendsto {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) {n₀ : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hseed : ∀ n, n₀ ≤ n → n ≤ 2 * n₀ → w n ≤ q)
    (hcl : ∀ n m : ℕ, n₀ ≤ n → φ * n ≤ m → w m ≤ w n ^ (φ : ℝ)) : Tendsto w atTop (𝓝 0) := by
  have hb := closure_bound hw hq0 hq1.le hseed hcl
  have hlim : Tendsto (fun k : ℕ => q ^ (φ ^ k)) atTop (𝓝 0) :=
    (tendsto_rpow_atTop_of_base_lt_one q (by linarith) hq1).comp
      (tendsto_pow_atTop_atTop_of_one_lt Real.one_lt_goldenRatio)
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun n => lt_of_lt_of_le ha (hw n), fun a ha => ?_⟩
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds ha)).exists
  exact eventually_atTop.mpr ⟨n₀ * 2 ^ k, fun m hm => lt_of_le_of_lt (hb k m hm) hk⟩

/-- **A mass meets the closure**: `w n = e^{−μ n}`, `μ ≥ 0`, has `w m ≤ (w n)^φ` whenever `m ≥ φ n`. -/
theorem closure_of_exp {μ : ℝ} (hμ : 0 ≤ μ) (n m : ℕ) (h : φ * n ≤ m) :
    Real.exp (-(μ * m)) ≤ Real.exp (-(μ * n)) ^ (φ : ℝ) := by
  rw [← Real.exp_mul]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- **A plateau breaks the closure**: if `w m = w n ∈ (0, 1)` the closure fails. -/
theorem not_closure_of_plateau {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : ¬ x ≤ x ^ (φ : ℝ) := by
  intro h
  have : x ^ (φ : ℝ) < x ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_gt h0 h1 Real.one_lt_goldenRatio
  rw [Real.rpow_one] at this
  linarith

/-! ## 2. At one coupling: the closure gives S5 -/

variable {g : GaugeGroup}

/-- **The golden closure of the defect at one coupling** (open): beyond some side `n₀`, every side `m ≥ φ n` has
`1 − e^{−P(m)} ≤ (1 − e^{−P(n)})^φ`. -/
def GoldenClosureAt (g : GaugeGroup) (β : ℝ) : Prop :=
  ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n m : Side, n₀ ≤ (n : ℕ) → φ * (n : ℕ) ≤ (m : ℕ) →
    1 - Real.exp (-P g β m) ≤ (1 - Real.exp (-P g β n)) ^ (φ : ℝ)

/-- The defect read on `ℕ`. -/
def wd (g : GaugeGroup) (β : ℝ) (n : ℕ) : ℝ := if h : 0 < n then 1 - Real.exp (-P g β ⟨n, h⟩) else 0

lemma wd_nonneg {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) : 0 ≤ wd g β n := by
  unfold wd
  split_ifs with h
  · have := P_nonneg (g := g) hβ ⟨n, h⟩
    have : Real.exp (-P g β ⟨n, h⟩) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  · exact le_rfl

lemma wd_lt_one (β : ℝ) (n : ℕ) : wd g β n < 1 := by
  unfold wd
  split_ifs
  · linarith [Real.exp_pos (-P g β ⟨n, ‹_›⟩)]
  · norm_num

lemma tendsto_pnat_coe : Tendsto (fun n : Side => (n : ℕ)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b => ⟨⟨b + 1, Nat.succ_pos b⟩, fun n hn => by
    have : b + 1 ≤ (n : ℕ) := hn
    omega⟩

/-- **The golden closure at a coupling gives S5 there**: `P(β, n) → 0`. -/
theorem defect_tendsto_of_goldenClosure {β : ℝ} (hβ : 0 ≤ β) (h : GoldenClosureAt g β) :
    Tendsto (fun n : Side => P g β n) atTop (𝓝 0) := by
  obtain ⟨n₀, hn₀, hcl⟩ := h
  set s := Finset.Icc n₀ (2 * n₀)
  have hs : s.Nonempty := ⟨n₀, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  set q := s.sup' hs (wd g β)
  have hseed : ∀ n, n₀ ≤ n → n ≤ 2 * n₀ → wd g β n ≤ q := fun n h1 h2 =>
    Finset.le_sup' (wd g β) (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  have hq1 : q < 1 := (Finset.sup'_lt_iff hs).mpr fun n _ => wd_lt_one β n
  have hq0 : 0 ≤ q := le_trans (wd_nonneg hβ n₀) (hseed n₀ le_rfl (by omega))
  have hcl' : ∀ n m : ℕ, n₀ ≤ n → φ * n ≤ m → wd g β m ≤ wd g β n ^ (φ : ℝ) := by
    intro n m hn hm
    have hn0 : 0 < n := by omega
    have hm0 : 0 < m := by
      have : (0 : ℝ) < m := lt_of_lt_of_le (mul_pos Real.goldenRatio_pos (by exact_mod_cast hn0)) hm
      exact_mod_cast this
    unfold wd
    rw [dif_pos hn0, dif_pos hm0]
    exact hcl ⟨n, hn0⟩ ⟨m, hm0⟩ hn hm
  have hw := closure_tendsto (wd_nonneg hβ) hq0 hq1 hseed hcl'
  have hw' : Tendsto (fun n : Side => 1 - Real.exp (-P g β n)) atTop (𝓝 0) := by
    have := hw.comp tendsto_pnat_coe
    refine this.congr fun n => ?_
    simp only [Function.comp, wd, dif_pos n.pos]
    rfl
  have he : Tendsto (fun n : Side => Real.exp (-P g β n)) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub hw'
    simpa using this
  have hl := he.log one_ne_zero
  rw [Real.log_one] at hl
  have := hl.neg
  rw [neg_zero] at this
  refine this.congr fun n => ?_
  simp [Real.log_exp]

/-! ## 3. At complex coupling: the closure bounds the Vitali door's input -/

/-- **The golden closure at complex coupling** (open): seeds `‖1 − r‖ ≤ q < 1` on `[n₀, 2n₀]` and the closure, on `U`. -/
def GoldenClosureOn (g : GaugeGroup) (U : Set ℂ) : Prop :=
  ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∃ q : ℝ, q < 1 ∧
    (∀ n : Side, n₀ ≤ (n : ℕ) → (n : ℕ) ≤ 2 * n₀ → ∀ z ∈ U, ‖1 - ratio g n z‖ ≤ q) ∧
    ∀ n m : Side, n₀ ≤ (n : ℕ) → φ * (n : ℕ) ≤ (m : ℕ) → ∀ z ∈ U,
      ‖1 - ratio g m z‖ ≤ ‖1 - ratio g n z‖ ^ (φ : ℝ)

/-- **The closure keeps `r` within `q` of `1` at every side beyond `n₀`, on all of `U`.** -/
theorem closureOn_bound {U : Set ℂ} {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {q : ℝ} (hq1 : q < 1)
    (hseed : ∀ n : Side, n₀ ≤ (n : ℕ) → (n : ℕ) ≤ 2 * n₀ → ∀ z ∈ U, ‖1 - ratio g n z‖ ≤ q)
    (hcl : ∀ n m : Side, n₀ ≤ (n : ℕ) → φ * (n : ℕ) ≤ (m : ℕ) → ∀ z ∈ U,
      ‖1 - ratio g m z‖ ≤ ‖1 - ratio g n z‖ ^ (φ : ℝ)) :
    ∀ n : Side, n₀ ≤ (n : ℕ) → ∀ z ∈ U, ‖1 - ratio g n z‖ ≤ q := by
  intro n hn z hz
  let w : ℕ → ℝ := fun k => if h : 0 < k then ‖1 - ratio g ⟨k, h⟩ z‖ else 0
  have hw : ∀ k, 0 ≤ w k := fun k => by simp only [w]; split_ifs <;> simp
  have hn₀p : 0 < n₀ := by omega
  have hq0 : 0 ≤ q := le_trans (norm_nonneg _) (hseed ⟨n₀, hn₀p⟩ le_rfl (by simp; omega) z hz)
  have hs : ∀ k, n₀ ≤ k → k ≤ 2 * n₀ → w k ≤ q := fun k h1 h2 => by
    have hk : 0 < k := by omega
    simp only [w, dif_pos hk]
    exact hseed ⟨k, hk⟩ h1 h2 z hz
  have hc : ∀ k l : ℕ, n₀ ≤ k → φ * k ≤ l → w l ≤ w k ^ (φ : ℝ) := by
    intro k l hk hl
    have hk0 : 0 < k := by omega
    have hl0 : 0 < l := by
      have : (0 : ℝ) < l := lt_of_lt_of_le (mul_pos Real.goldenRatio_pos (by exact_mod_cast hk0)) hl
      exact_mod_cast this
    simp only [w, dif_pos hk0, dif_pos hl0]
    exact hcl ⟨k, hk0⟩ ⟨l, hl0⟩ hk hl z hz
  have := closure_bound hw hq0 hq1.le hs hc 0 n (by simpa using hn)
  simp only [w, dif_pos n.pos, pow_zero, Real.rpow_one] at this
  exact this

/-- **The golden closure at complex coupling is the Vitali door's input**: no zeros and a bounded ratio on `U`. -/
theorem localBoundAt_of_goldenClosure {U : Set ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hseg : ∀ t : ℝ, 0 < t → t < 1 / 20 → (t : ℂ) ∈ U) (h : GoldenClosureOn g U) : LocalBoundAt g U := by
  obtain ⟨n₀, hn₀, q, hq1, hseed, hcl⟩ := h
  have hb := closureOn_bound hn₀ hq1 hseed hcl
  have hev : ∀ᶠ n : Side in atTop, n₀ ≤ (n : ℕ) :=
    eventually_atTop.mpr ⟨⟨n₀, by omega⟩, fun n hn => hn⟩
  refine ⟨hUo, hUc, hseg, ?_, fun x hx => ?_⟩
  · filter_upwards [hev] with n hn z hz hZ
    have h1 := hb n hn z hz
    have h0 : ratio g n z = 0 := by
      unfold ratio; rw [hZ]; simp
    rw [h0, sub_zero, norm_one] at h1
    linarith
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo x hx
    refine ⟨r, hr, 1 + q, ?_⟩
    filter_upwards [hev] with n hn z hz
    have h1 := hb n hn z (hball hz)
    calc ‖ratio g n z‖ = ‖1 - (1 - ratio g n z)‖ := by ring_nf
      _ ≤ ‖(1 : ℂ)‖ + ‖1 - ratio g n z‖ := norm_sub_le _ _
      _ ≤ 1 + q := by rw [norm_one]; linarith

/-! ## 4. Doors -/

/-- **S5 at one group from the trajectory and the golden closure at each family's reference coupling.** -/
theorem periodDefectAt_of_trajectoryClosure {Cv a : ℝ} (hCv : 0 ≤ Cv) (ha : 0 < a)
    (hT : TrajectoryCompressionAt g Cv a)
    (hG : ∀ C : YM.Family g.core, C.Makes → GoldenClosureAt g C.path.levels.clock.bar) :
    DoorWiring.PeriodDefectAt g := by
  intro C hm hpen o S F ε hε
  have hbar : 0 ≤ C.path.levels.clock.bar := C.path.levels.clock.bar_pos.le
  have hlim := defect_tendsto_of_goldenClosure hbar (hG C hm)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨P₁, hdef⟩ := defect_le_bar hT C hm hpen
  obtain ⟨T, hTc⟩ := corr_bound_small hCv ha (half_pos hε)
  filter_upwards [YangMills.eventually_period_ge C o (max (max P₁ n₀.val) T)] with x hx
  have hP₁ : P₁ ≤ (C.S.period x.2).val := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hn : n₀ ≤ C.S.period x.2 := by
    have : n₀.val ≤ (C.S.period x.2).val := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
    exact this
  have hTx : (T : ℝ) ≤ ((C.S.period x.2).val : ℝ) := by
    have : T ≤ (C.S.period x.2).val := le_trans (le_max_right _ _) hx
    exact_mod_cast this
  have h1 := hdef x.1 x.2 hP₁
  have h2 := hn₀ _ hn
  have h3 := (corr_sum_side_le C.S hCv ha x.1 x.2).trans (hTc _ hTx).le
  show P g (C.beta x.1 x.2) (C.side x.1 x.2) < ε
  linarith

/-- **The trajectory and the golden closure at every simple connected group** (open). -/
def FamilyTrajectoryClosure : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g →
    ∃ Cv a : ℝ, 0 ≤ Cv ∧ 0 < a ∧ TrajectoryCompressionAt g Cv a ∧
      ∀ C : YM.Family g.core, C.Makes → GoldenClosureAt g C.path.levels.clock.bar

/-- **S5 for connected groups from the golden closure.** -/
theorem periodDefectConnected_of_trajectoryClosure (h : FamilyTrajectoryClosure) :
    DoorWiring.FamilyPeriodDefectConnected := by
  intro g hg hc
  obtain ⟨Cv, a, hCv, ha, hT, hG⟩ := h g hg hc
  exact periodDefectAt_of_trajectoryClosure hCv ha hT hG

/-- **The connected terminal from the golden closure and the lossy fold**: S5 from the closure along their trajectory,
the gap of the spectra from `FoldBlock`. -/
theorem jointExistenceWithGapConnected_of_closure_foldCorr (h : FamilyTrajectoryClosure)
    (hF : FoldBlock.FamilyFoldCorrStar) : JointExistenceWithGapConnected :=
  DoorWiring.jointExistenceWithGapConnected_of_defect_gap (periodDefectConnected_of_trajectoryClosure h)
    fun g hg hc => FoldBlock.sliceGapAt_of_foldCorr (hF g hg hc).1 (FoldBlock.ratioBaseAt_iff_starBase.mpr (hF g hg hc).2)

/-- **The complex form gives the Vitali door's input along their trajectory.** -/
theorem familyTrajectoryLocal_of_closureOn
    (h : ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g →
      ∃ Cv a : ℝ, 0 ≤ Cv ∧ 0 < a ∧ TrajectoryCompressionAt g Cv a ∧
        ∀ C : YM.Family g.core, C.Makes → ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧
          (∀ t : ℝ, 0 < t → t < 1 / 20 → (t : ℂ) ∈ U) ∧ GoldenClosureOn g U ∧
          ((C.path.levels.clock.bar : ℝ) : ℂ) ∈ U) :
    FamilyTrajectoryLocal := by
  intro g hg hc
  obtain ⟨Cv, a, hCv, ha, hT, hU⟩ := h g hg hc
  refine ⟨Cv, a, hCv, ha, hT, fun C hm => ?_⟩
  obtain ⟨U, hUo, hUc, hseg, hG, hbar⟩ := hU C hm
  exact ⟨U, localBoundAt_of_goldenClosure hUo hUc hseg hG, hbar⟩

end YangMills.GoldenClosure
