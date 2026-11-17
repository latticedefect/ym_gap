import YM.Spec.Closed
import YM.Shoot.Race
import YMGap.ReferenceLevel
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# How large the reference coupling is (2026-11-17)

Tom: "Plan order: F2, F3", "finish it up please properly". Fact F3 of `PLAN.md` "The attack": how large is the
coupling at the reference level of their renormalisation group, against the window `|β| ≲ 0.0039` in which the cluster
bound of `PlaquetteWeightClustering.lean` works.

Their small-field condition (`YM/RG/History.lean`, `Calendar.threshold`, asked by `Fits.smallField` at every level)
is `(√β)⁻¹ · exp((log log β)²) ≤ 1` at `β = hatBeta m = bar + slope · scale m`. With `u = log β` it reads
`(log u)² ≤ u/2`, which holds on `[1.7911…, 83.7689…]` and on `[896677.19…, ∞)` and fails in between (the receipt
`scratch_reading_F2_F3/F3_small_field_branches.sage`, 25 digits).

## What is here

* `smallField x = (√x)⁻¹ · exp((log log x)²)`, their quantity (`Calendar.threshold` is `smallField (hatBeta m)`,
  `Bar.threshold` is `smallField x ≤ 1` above the value).
* **`smallField_fails`**: `1 < smallField (exp (exp (13/5)))`. At that point `log log x = 13/5` exactly, and
  `exp(13/5) < 338/25` (from `e < 2.7183`, `e¹³ < (338/25)⁵`) gives `(log log x)² > ½ log x`.
* `lt_of_threshold`: if the condition holds at every `x ≥ v`, then `exp (exp (13/5)) < v`.
* `exp_exp_gt`: `6.5·10⁵ < exp (exp (13/5))` (from `e > 2.718`: `exp(13/5) > 67/5` and `exp(67/5) > 6.5·10⁵`).
* **`Bar.value_gt`**: the value of every `Bar` of their library exceeds `6.5·10⁵`.
* **`calibrated_bar_gt`**: for every family with their `Calibrated`, the reference coupling
  `C.path.levels.clock.bar` exceeds `6.5·10⁵`. The chain: `Calibrated` gives `C.path = B.bake.make F`, which is
  `⟨B.a, F⟩` (`Recipe.make`), and `B.valid : Paid I B.a` gives `B.a.clock.bar = Y.value` (`Paid.bar`).
  **`final_bar_gt`**: the same for every `Final`, the data of the families their theorem delivers.
* `Levels.smallField_bar`: for any history (only `Fits`), `smallField bar ≤ 1`: the condition at level `0`, where
  `hatBeta 0 = bar` because `scale 0 = 0`. So `bar` lies on one of the two branches; the lower one is not excluded
  by `Fits` (a single block step can cross the gap; see the receipt's notes).

## On the route

* **`ReferenceGapAbove`** (closed statement, open): `ReferenceGap` asked only for histories whose reference coupling
  exceeds `6.5·10⁵`. `referenceGapAbove_of_referenceGap`: it is weaker than `ReferenceGap`.
* **`constructedUniformClustering_of_referenceAbove`**, **`jointExistenceWithGap_of_referenceAbove`**,
  **`jointExistenceWithGap_of_descentAbove`**: the level route to the terminal with `ReferenceGapAbove` in place of
  `ReferenceGap`. The level route uses the reference-level gap only at the family their theorem returns
  (`YangMills.constructed`), which carries a `Final`, so `final_bar_gt` supplies the coupling bound. A proof of the
  reference-level gap need only work above `6.5·10⁵`.

## What it means

The families their theorem delivers start their renormalisation group at a coupling above `6.5·10⁵` (true value of
the threshold: `896677.2`), more than `10⁸` times the coupling below which the programme's cluster bound applies. A
route that ends in a cluster expansion has to cross that distance; `ReferenceGap` is a statement at that coupling.

## What is not here

* The sharp threshold `896677.2…` in Lean (the bound here is `exp(exp(13/5)) ≈ 7.0·10⁵`, certified below by
  `6.5·10⁵`).
* That a history with `Makes` alone has its `bar` on the upper branch: it does not follow from `Fits`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.ReferenceCoupling

/-- Their small-field quantity, `(√x)⁻¹ · exp((log log x)²)`. -/
def smallField (x : ℝ) : ℝ := (Real.sqrt x)⁻¹ * Real.exp ((Real.log (Real.log x)) ^ 2)

lemma exp_nat (n : ℕ) : Real.exp n = Real.exp 1 ^ n := by
  rw [← Real.exp_nat_mul, mul_one]

lemma exp_one_lt' : Real.exp 1 < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)

lemma exp_one_gt' : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9

lemma exp_fifth (y : ℝ) : Real.exp (y / 5) ^ 5 = Real.exp y := by
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- `exp(13/5) < 338/25`. -/
lemma exp_13_5_lt : Real.exp (13 / 5) < 338 / 25 := by
  have h13 : Real.exp 13 < (338 / 25 : ℝ) ^ 5 := by
    have e : Real.exp 13 = Real.exp 1 ^ 13 := by
      rw [← exp_nat]
      norm_num
    rw [e]
    calc Real.exp 1 ^ 13 < (2.7183 : ℝ) ^ 13 :=
          pow_lt_pow_left₀ exp_one_lt' (Real.exp_pos 1).le (by norm_num)
      _ < (338 / 25) ^ 5 := by norm_num
  rw [← exp_fifth 13] at h13
  exact (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num)).mp h13

/-- `67/5 < exp(13/5)`. -/
lemma exp_13_5_gt : (67 / 5 : ℝ) < Real.exp (13 / 5) := by
  have h13 : (67 / 5 : ℝ) ^ 5 < Real.exp 13 := by
    have e : Real.exp 13 = Real.exp 1 ^ 13 := by
      rw [← exp_nat]
      norm_num
    rw [e]
    calc (67 / 5 : ℝ) ^ 5 < (2.718 : ℝ) ^ 13 := by norm_num
      _ < Real.exp 1 ^ 13 := pow_lt_pow_left₀ exp_one_gt' (by norm_num) (by norm_num)
  rw [← exp_fifth 13] at h13
  exact (pow_lt_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by norm_num)).mp h13

/-- `6.5·10⁵ < exp(67/5)`. -/
lemma exp_67_5_gt : (650000 : ℝ) < Real.exp (67 / 5) := by
  have h67 : (650000 : ℝ) ^ 5 < Real.exp 67 := by
    have e : Real.exp 67 = Real.exp 1 ^ 67 := by
      rw [← exp_nat]
      norm_num
    rw [e]
    calc (650000 : ℝ) ^ 5 < (2.718 : ℝ) ^ 67 := by norm_num
      _ < Real.exp 1 ^ 67 := pow_lt_pow_left₀ exp_one_gt' (by norm_num) (by norm_num)
  rw [← exp_fifth 67] at h67
  exact (pow_lt_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by norm_num)).mp h67

/-- `6.5·10⁵ < exp(exp(13/5))`. -/
theorem exp_exp_gt : (650000 : ℝ) < Real.exp (Real.exp (13 / 5)) :=
  exp_67_5_gt.trans (Real.exp_lt_exp.mpr exp_13_5_gt)

lemma sqrt_exp (y : ℝ) : Real.sqrt (Real.exp y) = Real.exp (y / 2) := by
  have e : Real.exp y = Real.exp (y / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [e, Real.sqrt_sq (Real.exp_pos _).le]

/-- **The small-field condition fails at `exp(exp(13/5))`.** There `log log x = 13/5` exactly, and
`exp(13/5) < 338/25`, so `(log log x)² = 169/25 > exp(13/5)/2 = ½ log x`. -/
theorem smallField_fails : 1 < smallField (Real.exp (Real.exp (13 / 5))) := by
  unfold smallField
  rw [Real.log_exp, Real.log_exp, sqrt_exp, ← Real.exp_neg, ← Real.exp_add, Real.one_lt_exp_iff]
  have h := exp_13_5_lt
  nlinarith

/-- **The condition at every point above `v` forces `v > exp(exp(13/5))`.** -/
theorem lt_of_threshold {v : ℝ} (h : ∀ x : ℝ, v ≤ x → smallField x ≤ 1) :
    Real.exp (Real.exp (13 / 5)) < v := by
  rcases lt_or_ge (Real.exp (Real.exp (13 / 5))) v with hlt | hle
  · exact hlt
  · have h1 := h _ hle
    linarith [smallField_fails]

open YM.RG.Supply in
/-- **Every `Bar` of their library is above `6.5·10⁵`.** `Bar.threshold` asks the small-field condition at every
point above the value. -/
theorem Bar.value_gt {G : YM.Gauge} {p : Sheet G} {w : Rolls p} {T : Protection w} {W : Delays T}
    (Y : Bar W) : (650000 : ℝ) < Y.value :=
  exp_exp_gt.trans (lt_of_threshold fun x hx => Y.threshold x hx)

/-- **For every calibrated family, the reference coupling is above `6.5·10⁵`.** `Calibrated` gives
`C.path = B.bake.make F = ⟨B.a, F⟩`, and `B.valid.bar : B.a.clock.bar = Y.value`. -/
theorem calibrated_bar_gt {G : YM.Gauge} {C : YM.Family G} (h : YM.Spec.Calibrated C) :
    (650000 : ℝ) < C.path.levels.clock.bar := by
  obtain ⟨S, D, T, W, Y, I, O, K, P, B, F, -, hpath, -⟩ := h
  rw [hpath]
  show (650000 : ℝ) < B.a.clock.bar
  rw [B.valid.bar]
  exact Bar.value_gt Y

/-- **For the families their theorem delivers** (every `Final`), the reference coupling is above `6.5·10⁵`. -/
theorem final_bar_gt {G : YM.Gauge} {C : YM.Family G} {f : YM.Extraction.Order} {S : YM.Table C.book}
    (F : YM.Spec.Final C f S) : (650000 : ℝ) < C.path.levels.clock.bar :=
  calibrated_bar_gt F.calibration

/-- **For any history, the reference coupling satisfies the small-field condition**: the condition of `Fits` at
level `0`, where `hatBeta 0 = bar`. -/
theorem Levels.smallField_bar {G : YM.Gauge} (L : YM.RG.Levels G) : smallField L.clock.bar ≤ 1 := by
  have h := L.fits.smallField 0
  have h0 : L.clock.hatBeta 0 = L.clock.bar := by
    unfold YM.RG.Calendar.hatBeta YM.Schedule.scale
    simp
  unfold YM.RG.Calendar.threshold YM.RG.Calendar.hatCoupling YM.RG.Calendar.monitor at h
  rw [h0] at h
  exact h

end YangMills.ReferenceCoupling

/-! ### The reference-level gap, asked where their families start -/

namespace YangMills

open YangMills.ReferenceCoupling

/-- **The gap of the reference-level theory, above the coupling where their families start (physics; open).**
`ReferenceGap` asked only for histories whose reference coupling exceeds `6.5·10⁵`. Every family their theorem
delivers is of this kind (`ReferenceCoupling.final_bar_gt`), so the level route needs no more than this. -/
def ReferenceGapAbove : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes → (650000 : ℝ) < C.path.levels.clock.bar →
    ∃ Δ : ℝ, 0 < Δ ∧ C.path.ReferenceClusters Δ

/-- `ReferenceGapAbove` is weaker than `ReferenceGap`. -/
theorem referenceGapAbove_of_referenceGap (h : ReferenceGap) : ReferenceGapAbove :=
  fun g hg C hm _ => h g hg C hm

/-- **Their theorem, keeping the history it returns, with the reference-level gap asked only above `6.5·10⁵`.**
The family `YangMills.constructed` returns carries a `Final` for every extraction, and `final_bar_gt` bounds its
reference coupling. -/
theorem constructedUniformClustering_of_referenceAbove (hA : ReferenceGapAbove) (hB : ReferenceBridge) :
    ConstructedUniformClustering := by
  intro g hg
  obtain ⟨C, -, hmakes, hreg, orders⟩ := YangMills.constructed.{0, 0} g hg 1 zero_lt_one
  obtain ⟨q₀, S₀, F₀, -⟩ := orders ⟨.full, ⟨id, strictMono_id⟩⟩
  obtain ⟨Δ, hΔ, hcl⟩ := hA g hg C hmakes (final_bar_gt F₀)
  obtain ⟨Δ', hΔ', hcl'⟩ := hB g hg C hmakes Δ hΔ hcl
  refine ⟨C, hreg, Δ', hΔ', hcl', fun p hp => ?_⟩
  obtain ⟨q, S, F, L, Q, M, X, core, -⟩ := orders ⟨.full, ⟨p, hp⟩⟩
  exact ⟨q.per, q.per.monotone, _, S, F, Q, core⟩

/-- **The terminal from the reference-level gap above `6.5·10⁵` and the bridge.** -/
theorem jointExistenceWithGap_of_referenceAbove (hA : ReferenceGapAbove) (hB : ReferenceBridge) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_uniformClustering (constructedUniformClustering_of_referenceAbove hA hB)

/-- **The terminal from the reference-level gap above `6.5·10⁵` and the two decay statements.** -/
theorem jointExistenceWithGap_of_descentAbove (hA : ReferenceGapAbove) (h1 : ProjectedInputRef)
    (h2 : ConditionalInput) : JointExistenceWithGap :=
  jointExistenceWithGap_of_referenceAbove hA (referenceBridge_of_descent h1 h2)

end YangMills
