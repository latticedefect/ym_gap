import YMGap.TimeCompression

/-!
# Holographic growth closes the golden closure: the constant is explicit (2026-11-24)

Tom, 2026-11-24: "it's holographic growth" (of the excited levels, against `TimeCompression`'s "the growth of the
excited levels with the volume is the constant").

`TimeCompression` proved the closure in time for every spectrum and left the space as a constant: at the torus's own
period the spatial side grows with the period. If the excited weight grows with the spatial side like the area, the
holographic count, `ex_m(T) ≤ (m/n)² ex_n(T)`, or like any power `(m/n)^d`, the constant is finite and explicit, and the
closure, hence S5, follows from a small seed.

## What is here

1. **The constant.** `holoConst q₀ d = max 1 (d! (2/a)^d e^{aφ})`, `a = −log q₀`. **`tpow_le_holoConst`**: for
   `0 < q₀ < 1` and `t ≥ 0`, `t^d q₀^{t−φ} ≤ holoConst q₀ d` (from `x^d/d! ≤ eˣ` at `x = at/2`).
2. **Growth and compression give the closure.** `GrowthFrom S d n₀`: along a family of spectra, one per spatial side,
   `ex_{S m}(T) ≤ (m/n)^d ex_{S n}(T)` for `n₀ ≤ n ≤ m` and every period `T`. **`growth_closure`**: with
   `TimeCompression.excited_closure`, the excited weight at the torus's own period has
   `ex_m(m) ≤ holoConst q₀ d · ex_n(n)^φ` for `m ≥ φ n` once `ex_n(n) ≤ q₀`.
3. **The closure gives the decay.** **`tendsto_of_condClosure`**: a closure with constant `C ≥ 1`, asked only below
   `q₀`, and seeds `C^φ w ≤ q₀` on `[n₀, 2n₀]` give `w → 0`. **`ownDefect_tendsto`**: the defect at the torus's own
   period, `p_n(n) ≤ 2 ex_n(n)`, tends to `0`.
4. **On their lattice.** **`HolographicAt g β`** (open): finite spectra, one per side, matching their partition
   functions at the two periods of the defect (`boxZ` of `cubeT n` and `longT n`), with holographic growth (`d = 2`) and
   a seed below `holoConst^{−φ} q₀`. **`defect_tendsto_of_holographic`**: `P(β, n) → 0`. Doors:
   **`periodDefectConnected_of_trajectoryHolographic`** (with `TrajectoryCompressionAt`), and with `FoldBlock`,
   **`jointExistenceWithGapConnected_of_holographic_foldCorr`**.

## What it says

Holographic growth is polynomial, and the golden closure absorbs any polynomial: `t^d q₀^{t−φ}` is bounded, so the
constant is finite. What would break it is exponential growth of the count with the side (a deconfined, Hagedorn-type
count, `LevelCount`), which no constant absorbs. The mass is the seed below `holoConst^{−φ} q₀`, past the deconfinement
plateau (`GoldenClosure.not_closure_of_plateau`).

## What it does not

`HolographicAt` at `bar` is open. The spectra it asks are finite models matched to their partition functions at the two
periods of each defect; their growth across sides is asked of the models, not proved of their transfer.

Standard axioms (checked 2026-11-24).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.HolographicGrowth

open Filter Finset
open scoped Topology goldenRatio
open YM YM.Lattice YangMills.TorusLattice YangMills.CompressionDoor YangMills.ConnectedStart YangMills.VitaliDoor
open YangMills.TrajectoryDoor YangMills.TraceConcentration YangMills.GoldenClosure YangMills.TimeCompression

/-! ## 1. The constant -/

/-- The constant of a growth `(m/n)^d` against a seed `q₀`. -/
def holoConst (q₀ : ℝ) (d : ℕ) : ℝ :=
  max 1 (d.factorial * (2 / (-Real.log q₀)) ^ d * Real.exp (-Real.log q₀ * φ))

lemma one_le_holoConst (q₀ : ℝ) (d : ℕ) : 1 ≤ holoConst q₀ d := le_max_left _ _

/-- **A power against the seed is bounded**: `t^d q₀^{t−φ} ≤ holoConst q₀ d` for `t ≥ 0`. -/
theorem tpow_le_holoConst {q₀ : ℝ} (h0 : 0 < q₀) (h1 : q₀ < 1) (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t ^ d * q₀ ^ (t - φ) ≤ holoConst q₀ d := by
  set a := -Real.log q₀ with ha
  have ha0 : 0 < a := by rw [ha]; exact neg_pos.mpr (Real.log_neg h0 h1)
  have hq : q₀ ^ (t - φ) = Real.exp (-(a * t) + a * φ) := by
    rw [Real.rpow_def_of_pos h0, ha]; ring_nf
  have hx : 0 ≤ a * t / 2 := by positivity
  have hfac := Real.pow_div_factorial_le_exp (a * t / 2) hx d
  have hf0 : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
  have htd : t ^ d ≤ d.factorial * (2 / a) ^ d * Real.exp (a * t / 2) := by
    have e : t ^ d = (2 / a) ^ d * (a * t / 2) ^ d := by
      rw [← mul_pow]; congr 1; field_simp
    rw [e]
    have := (div_le_iff₀ hf0).mp hfac
    have h2 : (0 : ℝ) ≤ (2 / a) ^ d := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this h2]
  calc t ^ d * q₀ ^ (t - φ) ≤ (d.factorial * (2 / a) ^ d * Real.exp (a * t / 2)) *
        Real.exp (-(a * t) + a * φ) := by
        rw [hq]; exact mul_le_mul_of_nonneg_right htd (Real.exp_pos _).le
    _ = d.factorial * (2 / a) ^ d * Real.exp (a * φ) * Real.exp (-(a * t / 2)) := by
        rw [mul_assoc, ← Real.exp_add, mul_assoc, mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ d.factorial * (2 / a) ^ d * Real.exp (a * φ) * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [Real.exp_le_one_iff]; linarith
    _ ≤ holoConst q₀ d := by rw [mul_one, holoConst, ← ha, mul_comm a φ]; exact le_max_right _ _

/-! ## 2. Growth and compression give the closure -/

section family

variable {k : Side → ℕ} (S : ∀ n : Side, Spectrum (Fin (k n)))

/-- **Growth of the excited weight with the spatial side** (`d = 2`: holographic, the area; `d = 3`: the volume). -/
def GrowthFrom (d n₀ : ℕ) : Prop :=
  ∀ n m : Side, n₀ ≤ (n : ℕ) → (n : ℕ) ≤ (m : ℕ) → ∀ T : ℕ,
    LevelCount.excited (S m) T ≤ ((m : ℝ) / n) ^ d * LevelCount.excited (S n) T

/-- **Growth and the compression in time give the closure at the torus's own period, with an explicit constant.** -/
theorem growth_closure {d n₀ : ℕ} (hG : GrowthFrom S d n₀) {q₀ : ℝ} (h0 : 0 < q₀) (h1 : q₀ < 1)
    {n m : Side} (hn : n₀ ≤ (n : ℕ)) (hm : φ * (n : ℕ) ≤ (m : ℕ))
    (hx : LevelCount.excited (S n) n ≤ q₀) :
    LevelCount.excited (S m) m ≤ holoConst q₀ d * LevelCount.excited (S n) n ^ (φ : ℝ) := by
  have hnr : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have hnm : (n : ℕ) ≤ (m : ℕ) := by
    have : ((n : ℕ) : ℝ) ≤ (m : ℕ) := le_trans (by nlinarith [Real.one_lt_goldenRatio]) hm
    exact_mod_cast this
  set t : ℝ := ((m : ℕ) : ℝ) / (n : ℕ) with ht
  have htφ : φ ≤ t := by rw [ht, le_div_iff₀ hnr]; linarith
  have ht0 : 0 ≤ t := le_trans Real.goldenRatio_pos.le htφ
  set x := LevelCount.excited (S n) n with hxdef
  have hx0 : 0 ≤ x := excited_nonneg (S n) n
  have h1' := hG n m hn hnm m
  have h2 := excited_closure (S n) n.pos hnm
  have h3 : x ^ t ≤ x ^ (φ : ℝ) * q₀ ^ (t - φ) := by
    rcases hx0.eq_or_lt with h | h
    · rw [← h, Real.zero_rpow (by linarith [Real.goldenRatio_pos]),
        Real.zero_rpow (by linarith [Real.goldenRatio_pos]), zero_mul]
    · rw [show t = φ + (t - φ) by ring, Real.rpow_add h, show φ + (t - φ) - φ = t - φ by ring]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h.le hx (by linarith)) (Real.rpow_nonneg hx0 _)
  have h4 := tpow_le_holoConst h0 h1 d ht0
  calc LevelCount.excited (S m) m ≤ t ^ d * LevelCount.excited (S n) m := h1'
    _ ≤ t ^ d * x ^ t := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ t ^ d * (x ^ (φ : ℝ) * q₀ ^ (t - φ)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = x ^ (φ : ℝ) * (t ^ d * q₀ ^ (t - φ)) := by ring
    _ ≤ x ^ (φ : ℝ) * holoConst q₀ d := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hx0 _)
    _ = holoConst q₀ d * x ^ (φ : ℝ) := by ring

end family

/-! ## 3. The closure gives the decay -/

/-- **A closure with a constant, asked only below `q₀`, drives the sequence to zero** from seeds `C^φ w ≤ q₀`. -/
theorem tendsto_of_condClosure {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) {n₀ : ℕ} {C q₀ : ℝ} (hC : 1 ≤ C) (hq0 : 0 < q₀)
    (hq1 : q₀ < 1) (hseed : ∀ n, n₀ ≤ n → n ≤ 2 * n₀ → C ^ (φ : ℝ) * w n ≤ q₀)
    (hcl : ∀ n m : ℕ, n₀ ≤ n → φ * n ≤ m → w n ≤ q₀ → w m ≤ C * w n ^ (φ : ℝ)) : Tendsto w atTop (𝓝 0) := by
  set K := C ^ (φ : ℝ) with hK
  have hC0 : 0 < C := by linarith
  have hK1 : 1 ≤ K := Real.one_le_rpow hC Real.goldenRatio_pos.le
  have hKC : K * C = K ^ (φ : ℝ) := by
    rw [hK, ← Real.rpow_mul hC0.le, ← Real.rpow_add_one hC0.ne']
    congr 1
    nlinarith [Real.goldenRatio_sq]
  have hhalf : ∀ m : ℕ, φ * ((m / 2 : ℕ) : ℝ) ≤ m := by
    intro m
    have h1 : ((m / 2 : ℕ) : ℝ) * 2 ≤ m := by exact_mod_cast Nat.div_mul_le_self m 2
    have h2 := Real.goldenRatio_lt_two
    have h3 : (0 : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have below : ∀ m, n₀ ≤ m → K * w m ≤ q₀ := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      by_cases hm2 : m ≤ 2 * n₀
      · exact hseed m hm hm2
      · have hn : n₀ ≤ m / 2 := by omega
        have hKw := ih (m / 2) (by omega) hn
        have hwq : w (m / 2) ≤ q₀ := le_trans (le_mul_of_one_le_left (hw _) hK1) hKw
        have h1 := hcl (m / 2) m hn (hhalf m) hwq
        calc K * w m ≤ K * (C * w (m / 2) ^ (φ : ℝ)) := mul_le_mul_of_nonneg_left h1 (by linarith)
          _ = (K * w (m / 2)) ^ (φ : ℝ) := by
              rw [← mul_assoc, hKC, Real.mul_rpow (by linarith) (hw _)]
          _ ≤ K * w (m / 2) := rpow_phi_le_self (mul_nonneg (by linarith) (hw _)) (hKw.trans hq1.le)
          _ ≤ q₀ := hKw
  exact closure_tendsto_const hw hC0 hq0.le hq1 hseed fun n m hn hm =>
    hcl n m hn hm (le_trans (le_mul_of_one_le_left (hw n) hK1) (below n hn))

section family

variable {k : Side → ℕ} (S : ∀ n : Side, Spectrum (Fin (k n)))

/-- The excited weight at the torus's own period, read on `ℕ`. -/
def xo (n : ℕ) : ℝ := if h : 0 < n then LevelCount.excited (S ⟨n, h⟩) n else 0

lemma xo_nonneg (n : ℕ) : 0 ≤ xo S n := by
  unfold xo; split_ifs
  · exact excited_nonneg _ n
  · exact le_rfl

/-- **Growth and a small seed drive the excited weight at the own period to zero.** -/
theorem xo_tendsto {d n₀ : ℕ} (hn₀ : 1 ≤ n₀) (hG : GrowthFrom S d n₀) {q₀ : ℝ} (h0 : 0 < q₀) (h1 : q₀ < 1)
    (hseed : ∀ n : Side, n₀ ≤ (n : ℕ) → (n : ℕ) ≤ 2 * n₀ →
      holoConst q₀ d ^ (φ : ℝ) * LevelCount.excited (S n) n ≤ q₀) :
    Tendsto (xo S) atTop (𝓝 0) := by
  refine tendsto_of_condClosure (n₀ := n₀) (xo_nonneg S) (one_le_holoConst q₀ d) h0 h1 (fun n hn1 hn2 => ?_)
    (fun n m hn hm hx => ?_)
  · have hn0 : 0 < n := by omega
    unfold xo; rw [dif_pos hn0]
    exact hseed ⟨n, hn0⟩ hn1 hn2
  · have hn0 : 0 < n := by omega
    have hm0 : 0 < m := by
      have : (0 : ℝ) < m := lt_of_lt_of_le (mul_pos Real.goldenRatio_pos (by exact_mod_cast hn0)) hm
      exact_mod_cast this
    unfold xo at hx ⊢
    rw [dif_pos hn0] at hx
    rw [dif_pos hn0, dif_pos hm0]
    exact growth_closure S hG h0 h1 (n := ⟨n, hn0⟩) (m := ⟨m, hm0⟩) hn hm hx

/-- **The defect at the torus's own period tends to `0`** (`p ≤ 2 ex`, `LevelCount.p_le_two_excited`). -/
theorem ownDefect_tendsto {d n₀ : ℕ} (hn₀ : 1 ≤ n₀) (hG : GrowthFrom S d n₀) {q₀ : ℝ} (h0 : 0 < q₀) (h1 : q₀ < 1)
    (hseed : ∀ n : Side, n₀ ≤ (n : ℕ) → (n : ℕ) ≤ 2 * n₀ →
      holoConst q₀ d ^ (φ : ℝ) * LevelCount.excited (S n) n ≤ q₀)
    (hp0 : ∀ n : Side, 0 ≤ (S n).p n) :
    Tendsto (fun n : Side => (S n).p n) atTop (𝓝 0) := by
  have hx := (xo_tendsto S hn₀ hG h0 h1 hseed).comp tendsto_pnat_coe
  have hx' : Tendsto (fun n : Side => 2 * LevelCount.excited (S n) n) atTop (𝓝 0) := by
    have := hx.const_mul 2
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    simp only [Function.comp, xo, dif_pos n.pos]
    rfl
  exact squeeze_zero hp0 (fun n => LevelCount.p_le_two_excited (S n) n) hx'

end family

/-! ## 4. On their lattice -/

variable {g : GaugeGroup}

/-- **Holographic growth at one coupling** (open): finite spectra, one per side, matching their partition functions at
the two periods of the defect, whose excited weight grows with the side like the area, with a seed below
`holoConst^{−φ} q₀`. -/
def HolographicAt (g : GaugeGroup) (β : ℝ) : Prop :=
  ∃ (k : Side → ℕ) (S : ∀ n : Side, Spectrum (Fin (k n))),
    (∀ n : Side, (S n).Z n = boxZ g.core (cubeT n) β ∧ (S n).Z (2 * (n : ℕ)) = boxZ g.core (longT n) β) ∧
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ GrowthFrom S 2 n₀ ∧ ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ < 1 ∧
      ∀ n : Side, n₀ ≤ (n : ℕ) → (n : ℕ) ≤ 2 * n₀ →
        holoConst q₀ 2 ^ (φ : ℝ) * LevelCount.excited (S n) n ≤ q₀

/-- **Holographic growth gives S5 at that coupling.** -/
theorem defect_tendsto_of_holographic {β : ℝ} (hβ : 0 ≤ β) (h : HolographicAt g β) :
    Tendsto (fun n : Side => P g β n) atTop (𝓝 0) := by
  obtain ⟨k, S, hZ, n₀, hn₀, hG, q₀, h0, h1, hseed⟩ := h
  have hP : ∀ n : Side, (S n).p n = P g β n := by
    intro n
    rw [P_eq, Spectrum.p, (hZ n).1, (hZ n).2]
  have hp0 : ∀ n : Side, 0 ≤ (S n).p n := fun n => by rw [hP]; exact P_nonneg hβ n
  have := ownDefect_tendsto S hn₀ hG h0 h1 hseed hp0
  exact this.congr hP

/-- **The trajectory and holographic growth at every simple connected group** (open). -/
def FamilyTrajectoryHolographic : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g →
    ∃ Cv a : ℝ, 0 ≤ Cv ∧ 0 < a ∧ TrajectoryCompressionAt g Cv a ∧
      ∀ C : YM.Family g.core, C.Makes → HolographicAt g C.path.levels.clock.bar

/-- **S5 for connected groups from holographic growth.** -/
theorem periodDefectConnected_of_trajectoryHolographic (h : FamilyTrajectoryHolographic) :
    DoorWiring.FamilyPeriodDefectConnected := by
  intro g hg hc
  obtain ⟨Cv, a, hCv, ha, hT, hG⟩ := h g hg hc
  exact periodDefectAt_of_barLimit hCv ha hT fun C hm =>
    defect_tendsto_of_holographic C.path.levels.clock.bar_pos.le (hG C hm)

/-- **The connected terminal from holographic growth and the lossy fold.** -/
theorem jointExistenceWithGapConnected_of_holographic_foldCorr (h : FamilyTrajectoryHolographic)
    (hF : FoldBlock.FamilyFoldCorrStar) : JointExistenceWithGapConnected :=
  DoorWiring.jointExistenceWithGapConnected_of_defect_gap (periodDefectConnected_of_trajectoryHolographic h)
    fun g hg hc => FoldBlock.sliceGapAt_of_foldCorr (hF g hg hc).1 (FoldBlock.ratioBaseAt_iff_starBase.mpr (hF g hg hc).2)

end YangMills.HolographicGrowth
