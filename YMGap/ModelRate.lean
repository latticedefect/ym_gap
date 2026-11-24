import YMGap.MixCount

/-!
# Their lattice against the hierarchical model: `ModelBound` is the area law, refuted by a mass; the model's rate,
linear in the coarse side and above a coupling, is what is left (2026-11-23)

Tom, 2026-11-23: "please in order": the third open item of the line. The renormalisation-group step of the
hierarchical line: `HierarchicalDoor.ModelBound`, the one input there that is about their lattice. Drafted by a session
started from the one that built `HierarchicalMK` … `HeatSlope`, stopped, and checked and finished there (2026-11-24: the
door from the actual heat-kernel family, `jointExistenceWithGapAt₂_of_heatKernelRate`, and its block at the matched
start, `heatKernelRate_blocked`).

## Where it stood

* **`HierarchicalDoor.ModelBound F w c d C₁`** (open): at every `β ≥ 0`, on every torus of side `n ≥ scale(2β)`, their
  `SO(3) ⊕ 1₄` time defect `2 log Z(n³ × n) − log Z(n³ × 2n)` is at most `C₁` times the model's defect at level
  `k = ⌈2cβ + d⌉` and coarse side `L = ⌊n/scale(2β)⌋`. `HeatSlope` asks it of the stopped heat-kernel flow
  (`jointExistenceWithGapAt₂_of_logTilts`, `_of_tiltSlope`).
* `BondMoving`: a two-sided bond-moving sandwich bounds the defect only up to `2(c₁ − c₂) n⁴`
  (`D_sandwich_sharp`). `CompressionDoor.CompressionAt` is open.

## The known inequalities do not bound the defect, in either direction

Recalled from the literature, not checked against the papers here. Kadanoff (1976): `log Z` is convex in the plaquette
couplings, and a bond move that keeps translation invariance has no first-order term. So bond moving raises `log Z`,
and Migdal's recursion bounds each partition function from above: `Z ≤ Z_MK`, a lower bound on the free energy. Ito
and Tomboulis (2007) bound it from below by decimations with weakened coefficients. Tomboulis then interpolates
between the two for the vortex ratio `Z⁻/Z`, and Ito and Seiler objected that the interpolation parameter depends on
the box.

Each of these bounds `log Z` of one box, with an error extensive in the volume. The time defect is a second difference
of `log Z`, of size `e^{−mn}`. A bound of either sign on each `log Z` says nothing about it (`BondMoving.D_add_vol`,
`D_sandwich_sharp`). No Migdal–Kadanoff inequality in the record or, as far as I know, in the literature gives
`ModelBound` or its reverse.

## `ModelBound` asks the area law; a mass refutes it

* The model's level is a two-dimensional torus, `Z(A) = Σ a_j^A`. Its defect falls in the area,
  `P(L) ≤ 2 q^{L² − 1} s₁` (`TorusTwoD.Weights.P_le`): one sheet of flux around the coarse torus.
* On `ℤ⁴`, the surfaces of the strong-coupling expansion that do not wind around the time circle cancel in the defect
  (`BondMoving.D_add_vol`). Two kinds wind:
  * tubes: the four time-like plaquettes around a spatial plaquette, stacked along the time circle. There are `3n³`
    positions, each of weight `u^{4N}` (a torus surface, so no dimension factor).
  * sheets: the `3n²` planes `(t, xᵢ)`, of weight `u^{nN}`.

  So `D ≈ 6 n³ u₁^{4n} + 6 n² u₁^{n²}`, exponential in `n`. The model keeps one sheet and no tube.
* `MassAt β` (physics, not Lean: the lightest glueball): at one coupling, their defect is at least `c₀ e^{−M n}` on
  arbitrarily large sides. **`not_modelBound_of_mass`**: given `MassAt β` at any one `β ≥ 0`,
  `ModelBound F w c d C₁` is false for **every** flow, weight, `c`, `d` and `C₁` (`gauss_lt`: a Gaussian in `L`
  beats an exponential in `n ≤ scale · (L + 1)`).
* Laboratory `scratch_modelrate/strong.py` (leading strong-coupling terms against the model's exact `P` at levels 0, 1
  and 2). At `β = 2` and `n = 32` the constant `ModelBound` needs is `10^{870}` at level 0 and `10^{194}` at level 1.
  It grows like `10^{n²}`.

## What is left: the model's rate, linear in the coarse side, above a coupling

* **`ModelRateAbove β₀ F w c d C₁`** (open): for `β ≥ β₀` and `n ≥ scale(2β)`, their defect is at most
  `C₁ q_k^{L − 1}`, with `q_k` the excited bound of the model's level. That is a mass of at least `−log q_k` per model
  spacing. The model gives the scale and the rate, not the shape of the defect.
* **`modelRate_of_modelBound`**: `ModelBound` and `SBounded` give it with `2 C₁ S`, so it asks less. It is also
  consistent with the strong-coupling tubes: the laboratory's last column, the constant it needs at level 0, stays
  below `1`.
* **`soTimeMixingAbove_of_modelRate`**: with `DescentCount`, it gives `SOTimeMixingAbove β₀ (mixScale c d q_b)
  (C₁ q_b^{−2})`. `SBounded` is no longer needed.
* **`soTimeDefectAt_of_mixingAbove`** (`β₀ ≤ 875`): the couplings of the families of `SO(3) × ℤ/2` are at least `875`
  (`CycleDoor.beta_ge`), so `SO3Defect`'s door needs the mixing only there. The terminal at `SO(3) × ℤ/2`:
  **`jointExistenceWithGapAt₂_of_mixingAbove`**, **`_of_modelRate`**; and **`_of_logTiltsRate`**,
  **`_of_tiltSlopeRate`**, which are `HeatSlope`'s two terminals with `ModelBound` replaced by `ModelRateAbove β₀`.
* A reading, not proved. `ModelRateAbove` is asked of the stopped flow (`HeatSlope.Rcap`), which holds the parameter
  near the base. An unstopped Migdal–Kadanoff flow at strong coupling falls like `u^{4ᵏ}` (the 2D decimation), while
  a blocking of the 4D theory doubles the mass, `u^{2ᵏ}`. So the rate of an unstopped flow would outrun their defect
  after three strong-coupling steps.

## Why above a coupling: coexisting phases

* Their `SO` action at `β` is the `SU(2)` adjoint action at `β_A = 3β/7` (`SO3Lift.price_ad_adj`). That action has a
  first-order bulk transition near `β_A ≈ 2.5` (Greensite–Lautrup and Bhanot–Creutz, 1981; Datta–Gavai,
  hep-lat/9708026), driven by the `ℤ₂` monopoles of `SO3Lift`. Where two phases coexist, the torus of side `n` has two
  nearly degenerate vacua at a coupling `β_n → β_c`, and the time defect stays near `log 2`.
* `CoexistenceOn b₁ b₂ ε` (physics, not Lean). **`not_soTimeMixing_of_coexistence`**: `SOTimeMixing X K` is false at
  every scale `X` bounded on the interval. **`not_soTimeMixing_mixScale_of_coexistence`**: in particular it is false
  at the output scale of `HierarchicalDoor.soTimeMixing_of_model` (`mixScale`, `c ≥ 0`).
  **`not_modelRate_zero_of_coexistence`**: `ModelRateAbove 0` is false for every flow with a descent. So the input is
  asked above `β₀`, with `β₀` between the transition and `875`. The default is `875`, far above `β ≈ 5.8–6`.
* Laboratory `scratch_modelrate/bulk.py` (Metropolis with their action, on `L⁴` tori, cold and hot starts). Between
  `β = 5.7` and `6.0`, `⟨χ₁⟩/3` jumps from `0.41` to `0.63` and the monopole density from `0.27` to `0.02`. At
  `L = 6` and `β = 6.0` the two starts stay `0.12` apart (hysteresis); FINE.

## Refuted, open, named

* **Refuted, given a mass at one coupling**: `ModelBound`, as stated, for every flow
  (`not_modelBound_of_mass`). So `HierarchicalDoor.jointExistenceWithGapAt₂_of_model`, `HeatDescent`'s `_of_heatGain`
  and `HeatSlope`'s `_of_logTilts` and `_of_tiltSlope` carry a false input. Their replacements are here.
* **Refuted, given coexistence**: every version asked at all `β ≥ 0` at a locally bounded scale, including
  `HierarchicalDoor`'s output `SOTimeMixing (mixScale c d q_b) K`.
* **Open**: `ModelRateAbove β₀ (heatFlow (Rcap D)) w c d C₁` with `β₀ ≤ 875`, the renormalisation-group step. It says
  that the model's count of steps bounds their correlation length: their defect falls at least like `q_b^{n/X(2β)}`
  above `β₀`. No known inequality gives it. Also open: `MassAt` and `CoexistenceOn` (the physics inputs to the
  refutations), and the rest of the line (`TiltLogSlope`, `HeatMeasureFacts`, `MixingLengthAt`).

Standard axioms (checked 2026-11-23).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.ModelRate

open Filter
open YM YM.Lattice YM.Wilson
open YangMills.TwoComponent YangMills.MixingExponent YangMills.StiffnessDoor
open YangMills.HierarchicalMK YangMills.TorusTwoD YangMills.HierarchicalDoor

/-! ## 1. `ModelBound` asks the area law; a mass refutes it -/

/-- **A Gaussian beats an exponential**: for `0 < r < 1`, `ρ ≥ 1`, `A ≥ 0` and `c₀ > 0`, at every large `L`,
`A ρ^{L+1} r^{L²} < c₀ r`. -/
lemma gauss_lt {r ρ A c₀ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hρ : 1 ≤ ρ) (hA : 0 ≤ A) (hc₀ : 0 < c₀) :
    ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L → A * ρ ^ (L + 1) * r ^ (L * L) < c₀ * r := by
  have hρ0 : 0 < ρ := lt_of_lt_of_le one_pos hρ
  obtain ⟨L₀, hL₀⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (2 * ρ) by positivity) hr1
  have hB : 0 < A * ρ + 1 := by positivity
  obtain ⟨L₂, hL₂⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < c₀ * r / (A * ρ + 1) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨max L₀ L₂, fun L hL => ?_⟩
  have h1 : r ^ L ≤ r ^ L₀ := pow_le_pow_of_le_one hr0.le hr1.le (le_of_max_le_left hL)
  have h2 : ρ * r ^ L ≤ 1 / 2 :=
    calc ρ * r ^ L ≤ ρ * r ^ L₀ := by gcongr
      _ ≤ ρ * (1 / (2 * ρ)) := by gcongr
      _ = 1 / 2 := by field_simp
  have h3 : (ρ * r ^ L) ^ L ≤ (1 / 2) ^ L := pow_le_pow_left₀ (by positivity) h2 L
  have h4 : (1 / 2 : ℝ) ^ L ≤ (1 / 2) ^ L₂ :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_max_le_right hL)
  have e : A * ρ ^ (L + 1) * r ^ (L * L) = A * ρ * (ρ * r ^ L) ^ L := by
    rw [mul_pow, ← pow_mul, pow_succ]
    ring
  have hp : (0 : ℝ) ≤ (1 / 2) ^ L := by positivity
  calc A * ρ ^ (L + 1) * r ^ (L * L) = A * ρ * (ρ * r ^ L) ^ L := e
    _ ≤ A * ρ * (1 / 2) ^ L := by gcongr
    _ ≤ (A * ρ + 1) * (1 / 2) ^ L := by nlinarith
    _ ≤ (A * ρ + 1) * (1 / 2) ^ L₂ := by gcongr
    _ < (A * ρ + 1) * (c₀ * r / (A * ρ + 1)) := by gcongr
    _ = c₀ * r := by field_simp

/-- **A mass at one coupling** (physics, not Lean: the lightest glueball, a tube of four plaquettes per unit of
time): at `β`, on arbitrarily large sides, their `SO(3) ⊕ 1₄` time defect is at least `c₀ e^{−M n}`. -/
def MassAt (β : ℝ) : Prop :=
  ∃ M c₀ : ℝ, 0 < c₀ ∧ ∀ N₀ : ℕ, ∃ n : Side, N₀ ≤ (n : ℕ) ∧
    c₀ * Real.exp (-(M * ((n : ℕ) : ℝ))) ≤ SliceDoubling.defect (G := SO) (n := n) YM.timeAxis β n.val

/-- **`ModelBound` is false at every flow, every weight and every constant, given a mass at one coupling.** The
model's level is a two-dimensional torus, whose defect falls in the area, `P(L) ≤ 2 q^{L² − 1} s₁`
(`TorusTwoD.Weights.P_le`); a defect at least `c₀ e^{−M n}` is not below `C₁` times that on a large side. -/
theorem not_modelBound_of_mass {β : ℝ} (hβ : 0 ≤ β) (hm : MassAt β) (F : Flow) (w : ℝ → Weights)
    (c d C₁ : ℝ) : ¬ ModelBound F w c d C₁ := by
  intro hB
  obtain ⟨M, c₀, hc₀, hfreq⟩ := hm
  set X := scale c d (2 * β) with hXdef
  have hX : 0 < X := scale_pos _ _ _
  set W := F.iter (w (2 * β)) (Flow.steps c d (2 * β)) with hWdef
  set r := max W.q (1 / 2) with hrdef
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr1 : r < 1 := max_lt W.q_lt_one (by norm_num)
  have hs := W.s_nonneg 1
  set A := max C₁ 0 * (2 * W.s 1) with hAdef
  have hA : 0 ≤ A := mul_nonneg (le_max_right _ _) (by linarith)
  set M' := max M 0 with hM'
  set ρ := Real.exp (M' * X) with hρdef
  have hρ : 1 ≤ ρ := Real.one_le_exp (mul_nonneg (le_max_right _ _) hX.le)
  obtain ⟨L₁, hL₁⟩ := gauss_lt hr0 hr1 hρ hA hc₀
  obtain ⟨n, hnN, hlow⟩ := hfreq ⌈X * (max L₁ 1 : ℕ)⌉₊
  set L := ⌊((n : ℕ) : ℝ) / X⌋₊ with hLdef
  have hn0 : (0 : ℝ) ≤ ((n : ℕ) : ℝ) := Nat.cast_nonneg _
  have hXLt : X * ((max L₁ 1 : ℕ) : ℝ) ≤ ((n : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hnN)
  have hLtL : max L₁ 1 ≤ L := by
    apply Nat.le_floor
    rw [le_div_iff₀ hX]
    linarith
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hLtL
  have hL₁L : L₁ ≤ L := (le_max_left _ _).trans hLtL
  have hXn : X ≤ ((n : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((max L₁ 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right L₁ 1
    nlinarith
  have hup := hB β hβ n hXn
  have hP0 : 0 ≤ W.P L := W.P_nonneg hL1
  have hPle : W.P L ≤ 2 * (W.q ^ (L * L - 1) * W.s 1) := W.P_le hL1
  have hqr : W.q ^ (L * L - 1) ≤ r ^ (L * L - 1) := pow_le_pow_left₀ W.q_nonneg (le_max_left _ _) _
  have hupper : C₁ * W.P L ≤ A * r ^ (L * L - 1) := by
    have hm0 : (0 : ℝ) ≤ max C₁ 0 := le_max_right _ _
    calc C₁ * W.P L ≤ max C₁ 0 * W.P L := mul_le_mul_of_nonneg_right (le_max_left _ _) hP0
      _ ≤ max C₁ 0 * (2 * (r ^ (L * L - 1) * W.s 1)) := by
          apply mul_le_mul_of_nonneg_left _ hm0
          have : W.q ^ (L * L - 1) * W.s 1 ≤ r ^ (L * L - 1) * W.s 1 := mul_le_mul_of_nonneg_right hqr hs
          linarith
      _ = A * r ^ (L * L - 1) := by rw [hAdef]; ring
  have hnlt : ((n : ℕ) : ℝ) < X * ((L : ℝ) + 1) := by
    have h := Nat.lt_floor_add_one (((n : ℕ) : ℝ) / X)
    rw [div_lt_iff₀ hX] at h
    linarith
  have hexp1 : Real.exp (-(M' * X * ((L : ℝ) + 1))) ≤ Real.exp (-(M * ((n : ℕ) : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have h1 : M * ((n : ℕ) : ℝ) ≤ M' * ((n : ℕ) : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) hn0
    have h2 : M' * ((n : ℕ) : ℝ) ≤ M' * (X * ((L : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hnlt.le (le_max_right _ _)
    nlinarith
  have hρpow : Real.exp (M' * X * ((L : ℝ) + 1)) = ρ ^ (L + 1) := by
    rw [hρdef, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hkey := hL₁ L hL₁L
  have hLL : 1 ≤ L * L := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hsplit : r ^ (L * L) = r ^ (L * L - 1) * r := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hsplit] at hkey
  have e1 : A * ρ ^ (L + 1) * (r ^ (L * L - 1) * r) = (A * r ^ (L * L - 1) * ρ ^ (L + 1)) * r := by ring
  rw [e1] at hkey
  have hkey' : A * r ^ (L * L - 1) * ρ ^ (L + 1) < c₀ := lt_of_mul_lt_mul_right hkey hr0.le
  have hfin : c₀ * Real.exp (-(M' * X * ((L : ℝ) + 1))) ≤ A * r ^ (L * L - 1) :=
    calc c₀ * Real.exp (-(M' * X * ((L : ℝ) + 1))) ≤ c₀ * Real.exp (-(M * ((n : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp1 hc₀.le
      _ ≤ SliceDoubling.defect (G := SO) (n := n) YM.timeAxis β n.val := hlow
      _ ≤ C₁ * F.hierP (w (2 * β)) (Flow.steps c d (2 * β)) L := hup
      _ = C₁ * W.P L := rfl
      _ ≤ A * r ^ (L * L - 1) := hupper
  have e2 : c₀ = c₀ * Real.exp (-(M' * X * ((L : ℝ) + 1))) * ρ ^ (L + 1) := by
    rw [← hρpow, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hc : c₀ ≤ A * r ^ (L * L - 1) * ρ ^ (L + 1) :=
    calc c₀ = c₀ * Real.exp (-(M' * X * ((L : ℝ) + 1))) * ρ ^ (L + 1) := e2
      _ ≤ A * r ^ (L * L - 1) * ρ ^ (L + 1) := mul_le_mul_of_nonneg_right hfin (by positivity)
  linarith

/-! ## 2. The model's rate: linear in the coarse side, above a coupling -/

/-- **Their time defect at the model's rate, above `β₀`** (open). At every coupling `β ≥ β₀`, on every torus of side
`n ≥ scale(2β)`, their `SO(3) ⊕ 1₄` time defect is at most `C₁ q_k^{L − 1}`: `q_k` the excited bound of the model's
level `k = ⌈2cβ + d⌉`, `L = ⌊n/scale(2β)⌋` the coarse side. A mass of at least `−log q_k` per model spacing. -/
def ModelRateAbove (β₀ : ℝ) (F : Flow) (w : ℝ → Weights) (c d C₁ : ℝ) : Prop :=
  ∀ β : ℝ, β₀ ≤ β → ∀ n : Side, scale c d (2 * β) ≤ ((n : ℕ) : ℝ) →
    SliceDoubling.defect (G := SO) (n := n) YM.timeAxis β n.val ≤
      C₁ * (F.iter (w (2 * β)) (Flow.steps c d (2 * β))).q ^ (⌊((n : ℕ) : ℝ) / scale c d (2 * β)⌋₊ - 1)

/-- **The old input gives the new one**: `ModelBound` and `SBounded` give `ModelRateAbove β₀` with `2 C₁ S`, at every
`β₀ ≥ 0`. -/
theorem modelRate_of_modelBound {F : Flow} {w : ℝ → Weights} {c d C₁ S β₀ : ℝ} (hB : ModelBound F w c d C₁)
    (hS : F.SBounded w S c d) (hC₁ : 0 ≤ C₁) (hβ₀ : 0 ≤ β₀) : ModelRateAbove β₀ F w c d (2 * C₁ * S) := by
  intro β hβ n hn
  have hβ0 : 0 ≤ β := hβ₀.trans hβ
  have hX : 0 < scale c d (2 * β) := scale_pos _ _ _
  set W := F.iter (w (2 * β)) (Flow.steps c d (2 * β)) with hWdef
  set L := ⌊((n : ℕ) : ℝ) / scale c d (2 * β)⌋₊ with hLdef
  have hL1 : 1 ≤ L := by
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ hX]
    linarith
  have h1 := hB β hβ0 n hn
  have hP := W.P_le hL1
  have hs : W.s 1 ≤ S := hS (2 * β) (by linarith)
  have hs0 := W.s_nonneg 1
  have hq : W.q ^ (L * L - 1) ≤ W.q ^ (L - 1) :=
    pow_le_pow_of_le_one W.q_nonneg W.q_lt_one.le (by have := Nat.le_mul_self L; omega)
  have hqp : 0 ≤ W.q ^ (L - 1) := pow_nonneg W.q_nonneg _
  calc SliceDoubling.defect (G := SO) (n := n) YM.timeAxis β n.val ≤ C₁ * W.P L := h1
    _ ≤ C₁ * (2 * (W.q ^ (L * L - 1) * W.s 1)) := by gcongr
    _ ≤ C₁ * (2 * (W.q ^ (L - 1) * S)) := by gcongr
    _ = 2 * C₁ * S * W.q ^ (L - 1) := by ring

/-- **The time mixing of `SO(3) ⊕ 1₄` above `β₀`** (open): `SO3Defect.SOTimeMixing` at the couplings `β ≥ β₀`. -/
def SOTimeMixingAbove (β₀ : ℝ) (X : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ β : ℝ, β₀ ≤ β → ∀ n : Side, X (2 * β) ≤ ((n : ℕ) : ℝ) →
    SliceDoubling.defect (G := SO) (n := n) YM.timeAxis β n.val ≤ K * Real.exp (-(((n : ℕ) : ℝ) / X (2 * β)))

theorem soTimeMixingAbove_of_soTimeMixing {β₀ : ℝ} {X : ℝ → ℝ} {K : ℝ} (hβ₀ : 0 ≤ β₀)
    (h : SO3Defect.SOTimeMixing X K) : SOTimeMixingAbove β₀ X K :=
  fun β hβ n hn => h β (hβ₀.trans hβ) n hn

/-- **The model's rate and its descent give the time mixing above `β₀`**, at the scale `mixScale c d q_b` and with
`K = C₁ q_b^{−2}`. `SBounded` is not needed. -/
theorem soTimeMixingAbove_of_modelRate {F : Flow} {w : ℝ → Weights} {qb c d C₁ β₀ : ℝ}
    (hD : F.DescentCount w qb c d) (hR : ModelRateAbove β₀ F w c d C₁) (hqb0 : 0 < qb) (hqb1 : qb < 1)
    (hC₁ : 0 ≤ C₁) (hβ₀ : 0 ≤ β₀) :
    SOTimeMixingAbove β₀ (mixScale c d qb) (C₁ * Real.exp (-(2 * Real.log qb))) := by
  intro β hβ n hn
  have hβ0 : 0 ≤ β := hβ₀.trans hβ
  have hlq : Real.log qb < 0 := Real.log_neg hqb0 hqb1
  have hΔ : 0 < -Real.log qb := neg_pos.mpr hlq
  have hμ0 : 0 < min (-Real.log qb) 1 := lt_min hΔ one_pos
  have hμ1 : min (-Real.log qb) 1 ≤ 1 := min_le_right _ _
  have hμΔ : min (-Real.log qb) 1 ≤ -Real.log qb := min_le_left _ _
  have hX : 0 < scale c d (2 * β) := scale_pos _ _ _
  have hXle : scale c d (2 * β) ≤ mixScale c d qb (2 * β) := by
    unfold mixScale
    rw [le_div_iff₀ hμ0]
    nlinarith
  have hn0 : (0 : ℝ) ≤ ((n : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnX : scale c d (2 * β) ≤ ((n : ℕ) : ℝ) := le_trans hXle hn
  set L := ⌊((n : ℕ) : ℝ) / scale c d (2 * β)⌋₊ with hLdef
  have hL1 : 1 ≤ L := by
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ hX]
    linarith
  have h1 := hR β hβ n hnX
  set W := F.iter (w (2 * β)) (Flow.steps c d (2 * β)) with hWdef
  have hq : W.q ≤ qb := hD (2 * β) (by linarith)
  have h2 : W.q ^ (L - 1) ≤ qb ^ (L - 1) := pow_le_pow_left₀ W.q_nonneg hq _
  have hLge : ((n : ℕ) : ℝ) / scale c d (2 * β) - 1 ≤ (L : ℝ) := (Nat.sub_one_lt_floor _).le
  have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub hL1, Nat.cast_one]
  have hq2 : ((n : ℕ) : ℝ) / mixScale c d qb (2 * β)
      = min (-Real.log qb) 1 * (((n : ℕ) : ℝ) / scale c d (2 * β)) := by
    unfold mixScale
    field_simp
  have hpow : qb ^ (L - 1) = Real.exp (((L - 1 : ℕ) : ℝ) * Real.log qb) := by
    rw [Real.exp_nat_mul, Real.exp_log hqb0]
  have h3 : qb ^ (L - 1)
      ≤ Real.exp (-(2 * Real.log qb)) * Real.exp (-(((n : ℕ) : ℝ) / mixScale c d qb (2 * β))) := by
    rw [hpow, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [hcast, hq2]
    have ht : 0 ≤ ((n : ℕ) : ℝ) / scale c d (2 * β) := div_nonneg hn0 hX.le
    have p1 : 0 ≤ ((L : ℝ) - 1 - (((n : ℕ) : ℝ) / scale c d (2 * β) - 2)) * (-Real.log qb) :=
      mul_nonneg (by linarith) hΔ.le
    have p2 : 0 ≤ (((n : ℕ) : ℝ) / scale c d (2 * β)) * (-Real.log qb - min (-Real.log qb) 1) :=
      mul_nonneg ht (by linarith)
    nlinarith
  have hWq : 0 ≤ W.q ^ (L - 1) := pow_nonneg W.q_nonneg _
  calc SliceDoubling.defect (G := SO) (n := n) YM.timeAxis β n.val ≤ C₁ * W.q ^ (L - 1) := h1
    _ ≤ C₁ * qb ^ (L - 1) := by gcongr
    _ ≤ C₁ * (Real.exp (-(2 * Real.log qb)) * Real.exp (-(((n : ℕ) : ℝ) / mixScale c d qb (2 * β)))) := by
        gcongr
    _ = C₁ * Real.exp (-(2 * Real.log qb)) * Real.exp (-(((n : ℕ) : ℝ) / mixScale c d qb (2 * β))) := by ring

/-! ## 3. The door: the families sit above `875` -/

/-- **The door above `β₀ ≤ 875`**: along every family of `SO(3) × ℤ/2` the coupling is at least `875`
(`CycleDoor.beta_ge`), so `SO3Defect.soTimeDefectAt_of_mixing` needs the time mixing only there. -/
theorem soTimeDefectAt_of_mixingAbove {β₀ : ℝ} (hβ₀ : β₀ ≤ 875) {X : ℝ → ℝ} {K : ℝ}
    (hM : SOTimeMixingAbove β₀ X K) (hLg : MixingLengthAt gauge₂ X) (C : YM.Family G₂) (hm : C.Makes)
    (o : YM.Extraction.Order) (S : YM.Table C.book) (F : YM.Spec.Final C o S) : SO3Defect.SOTimeDefectAt C o := by
  obtain ⟨L, hL0, hev⟩ := hLg C hm o S F
  obtain ⟨P, hP⟩ := exists_nat_ge (max L (2 * L * Real.log (max K 1 / 1)))
  refine ⟨1 / (2 * L), by positivity, ?_⟩
  filter_upwards [hev, YangMills.eventually_period_ge C o P] with x hx hper
  obtain ⟨hX0, hXL⟩ := hx
  have hβ : β₀ ≤ C.beta x.1 x.2 := hβ₀.trans (CycleDoor.beta_ge (g := gauge₂) isSimple₂ hm F x.1 x.2)
  have hper' : C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) = (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) :=
    C.S.span_side x.1 x.2
  have hPer : (P : ℝ) ≤ C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) := by
    rw [hper']
    exact_mod_cast hper
  have hPL := hP.trans hPer
  have hLan : L ≤ C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) := (le_max_left _ _).trans hPL
  have hlog : 2 * L * Real.log (max K 1 / 1) ≤ C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) :=
    (le_max_right _ _).trans hPL
  have ha0 : 0 < C.S.a x.1 := C.S.a_pos x.1
  have hXn : X (2 * C.beta x.1 x.2) ≤ (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) := by nlinarith
  have hmix := hM (C.beta x.1 x.2) hβ (C.side x.1 x.2) hXn
  have h12 : C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) / L
      ≤ (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) / X (2 * C.beta x.1 x.2) := by
    rw [div_le_div_iff₀ hL0 hX0]
    nlinarith
  have hl2 : Real.log (max K 1 / 1) ≤ C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) / L / 2 := by
    rw [div_div, le_div_iff₀ (by positivity)]
    linarith
  have hc := exp_chain (c := 1) one_pos h12 hl2
  rw [one_mul] at hc
  refine hmix.trans (hc.trans_eq ?_)
  rw [hper']
  congr 1
  field_simp

/-- **The terminal at `SO(3) × ℤ/2` from the time mixing above `β₀ ≤ 875`** and the mixing length; the `ℤ/2`
sectors are `CycleDoor`'s, proved. -/
theorem jointExistenceWithGapAt₂_of_mixingAbove {β₀ : ℝ} (hβ₀ : β₀ ≤ 875) {X : ℝ → ℝ} {K : ℝ}
    (hM : SOTimeMixingAbove β₀ X K) (hL : MixingLengthAt gauge₂ X) :
    ConnectedStart.JointExistenceWithGapAt gauge₂ :=
  CycleDoor.jointExistenceWithGapAt₂_of_SO fun C hm _ o S F => soTimeDefectAt_of_mixingAbove hβ₀ hM hL C hm o S F

/-- **The terminal at `SO(3) × ℤ/2` from the model's rate above `β₀ ∈ [0, 875]`**, the model's descent and the mixing
length. -/
theorem jointExistenceWithGapAt₂_of_modelRate {F : Flow} {w : ℝ → Weights} {qb c d C₁ β₀ : ℝ}
    (hD : F.DescentCount w qb c d) (hR : ModelRateAbove β₀ F w c d C₁) (hqb0 : 0 < qb) (hqb1 : qb < 1)
    (hC₁ : 0 ≤ C₁) (hβ₀ : 0 ≤ β₀) (hβ₀' : β₀ ≤ 875) (hL : MixingLengthAt gauge₂ (mixScale c d qb)) :
    ConnectedStart.JointExistenceWithGapAt gauge₂ :=
  jointExistenceWithGapAt₂_of_mixingAbove hβ₀' (soTimeMixingAbove_of_modelRate hD hR hqb0 hqb1 hC₁ hβ₀) hL

open YangMills.HeatDescent YangMills.HeatSlope in
/-- **The terminal at `SO(3) × ℤ/2` from tilts in log form on `(0, c_s]` and the stopped heat-kernel model's rate**:
`HeatSlope.jointExistenceWithGapAt₂_of_logTilts` with `ModelBound` replaced by `ModelRateAbove β₀`. -/
theorem jointExistenceWithGapAt₂_of_logTiltsRate {cs lam : ℝ} (D : HeatLogTiltBelow cs lam) (hlam : 0 < lam)
    (hcs : 0 < cs) {c d C₁ β₀ : ℝ} {w : ℝ → Weights}
    (hw : ∀ β, 0 ≤ β → 0 < cOf (w β) ∧ HeatShaped (w β))
    (hcd : ∀ β, 0 ≤ β → (1 + kappa cs lam * cs) / (kappa cs lam * cOf (w β)) ≤ c * β + d) (hC₁ : 0 ≤ C₁)
    (hβ₀ : 0 ≤ β₀) (hβ₀' : β₀ ≤ 875) (hR : ModelRateAbove β₀ (heatFlow (Rcap D)) w c d C₁)
    (hL : MixingLengthAt gauge₂ (mixScale c d (Real.exp (-(cs / 4 * 3))))) :
    ConnectedStart.JointExistenceWithGapAt gauge₂ := by
  have hq0 : 0 < Real.exp (-(cs / 4 * 3)) := Real.exp_pos _
  have hq1 : Real.exp (-(cs / 4 * 3)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  exact jointExistenceWithGapAt₂_of_modelRate
    (descentCount_heat (kappa_pos hcs.le hlam) hcs (Rcap_gain D hlam.le) (Rcap_mono D hlam.le) (Rcap_pos D hlam.le)
      hw hcd) hR hq0 hq1 hC₁ hβ₀ hβ₀' hL

open YangMills.HeatDescent YangMills.HeatSlope in
/-- **The terminal at `SO(3) × ℤ/2` from the slope of the actual tilt and the stopped model's rate**:
`HeatSlope.jointExistenceWithGapAt₂_of_tiltSlope` with `ModelBound` replaced by `ModelRateAbove β₀`. -/
theorem jointExistenceWithGapAt₂_of_tiltSlopeRate {cs lam : ℝ} (hF : ∀ c, 0 < c → c ≤ cs → HeatMeasureFacts c)
    (hS : TiltLogSlope cs lam) (hlam : 0 < lam) (hcs : 0 < cs) {c d C₁ β₀ : ℝ} {w : ℝ → Weights}
    (hw : ∀ β, 0 ≤ β → 0 < cOf (w β) ∧ HeatShaped (w β))
    (hcd : ∀ β, 0 ≤ β → (1 + kappa cs lam * cs) / (kappa cs lam * cOf (w β)) ≤ c * β + d) (hC₁ : 0 ≤ C₁)
    (hβ₀ : 0 ≤ β₀) (hβ₀' : β₀ ≤ 875) (hR : ModelRateAbove β₀ (heatFlow (Rcap (ofHeat hF hS))) w c d C₁)
    (hL : MixingLengthAt gauge₂ (mixScale c d (Real.exp (-(cs / 4 * 3))))) :
    ConnectedStart.JointExistenceWithGapAt gauge₂ :=
  jointExistenceWithGapAt₂_of_logTiltsRate (ofHeat hF hS) hlam hcs hw hcd hC₁ hβ₀ hβ₀' hR hL

/-! ## 4. Coexisting phases: why the rate is asked above a coupling -/

/-- **Coexisting phases on `[b₁, b₂]`** (physics, not Lean: their `SO(3)` action is the `SU(2)` adjoint action at
`β_A = 3β/7`, `SO3Lift.price_ad_adj`, whose first-order bulk transition sits near `β_A ≈ 2.5`): on arbitrarily large
sides some coupling of the interval keeps the time defect at least `ε`. -/
def CoexistenceOn (b₁ b₂ ε : ℝ) : Prop :=
  ∀ N₀ : ℕ, ∃ n : Side, N₀ ≤ (n : ℕ) ∧ ∃ β : ℝ, b₁ ≤ β ∧ β ≤ b₂ ∧
    ε ≤ SliceDoubling.defect (G := SO) (n := n) YM.timeAxis β n.val

/-- **Coexistence refutes `SOTimeMixing` at every scale bounded on the interval.** -/
theorem not_soTimeMixing_of_coexistence {b₁ b₂ ε : ℝ} (hb : 0 ≤ b₁) (hε : 0 < ε) (hco : CoexistenceOn b₁ b₂ ε)
    {X : ℝ → ℝ} {Xm : ℝ} (hX : ∀ β, b₁ ≤ β → β ≤ b₂ → 0 < X (2 * β) ∧ X (2 * β) ≤ Xm) (K : ℝ) :
    ¬ SO3Defect.SOTimeMixing X K := by
  intro h
  set Kp := max K ε with hKpdef
  have hKp : 0 < Kp := lt_of_lt_of_le hε (le_max_right _ _)
  obtain ⟨_, _, β', hb1', hb2', _⟩ := hco 0
  have hXm0 : 0 < Xm := (hX β' hb1' hb2').1.trans_le (hX β' hb1' hb2').2
  have hlog0 : 0 ≤ Real.log (Kp / ε) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hε, one_mul]
    exact le_max_right _ _
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Xm * (Real.log (Kp / ε) + 1))
  obtain ⟨n, hnN, β, hb1, hb2, hlow⟩ := hco N₀
  obtain ⟨hX0, hXm⟩ := hX β hb1 hb2
  have hn0 : (0 : ℝ) ≤ ((n : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn : Xm * (Real.log (Kp / ε) + 1) < ((n : ℕ) : ℝ) :=
    lt_of_lt_of_le hN₀ (by exact_mod_cast hnN)
  have hXmn : Xm ≤ ((n : ℕ) : ℝ) := by nlinarith
  have hup := h β (hb.trans hb1) n (hXm.trans hXmn)
  have hdiv : ((n : ℕ) : ℝ) / Xm ≤ ((n : ℕ) : ℝ) / X (2 * β) := div_le_div_of_nonneg_left hn0 hX0 hXm
  have hlt : Real.log (Kp / ε) < ((n : ℕ) : ℝ) / Xm := by
    rw [lt_div_iff₀ hXm0]
    nlinarith
  have he : Real.exp (-(((n : ℕ) : ℝ) / X (2 * β))) < ε / Kp := by
    have h1 : Real.exp (-(((n : ℕ) : ℝ) / X (2 * β))) < Real.exp (-Real.log (Kp / ε)) :=
      Real.exp_lt_exp.mpr (by linarith)
    have e : Real.exp (-Real.log (Kp / ε)) = ε / Kp := by
      rw [Real.exp_neg, Real.exp_log (div_pos hKp hε), inv_div]
    rwa [e] at h1
  have hK : K * Real.exp (-(((n : ℕ) : ℝ) / X (2 * β))) < ε := by
    have h1 : K * Real.exp (-(((n : ℕ) : ℝ) / X (2 * β))) ≤ Kp * Real.exp (-(((n : ℕ) : ℝ) / X (2 * β))) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    have h2 : Kp * Real.exp (-(((n : ℕ) : ℝ) / X (2 * β))) < Kp * (ε / Kp) := mul_lt_mul_of_pos_left he hKp
    rw [mul_div_cancel₀ ε hKp.ne'] at h2
    linarith
  linarith

lemma scale_mono {c d b b' : ℝ} (hc : 0 ≤ c) (hb : b ≤ b') : scale c d b ≤ scale c d b' := by
  unfold scale Flow.steps
  exact pow_le_pow_right₀ (by norm_num) (Nat.ceil_mono (by nlinarith))

lemma mixScale_pos {c d qb b : ℝ} (hqb0 : 0 < qb) (hqb1 : qb < 1) : 0 < mixScale c d qb b :=
  div_pos (scale_pos _ _ _) (lt_min (neg_pos.mpr (Real.log_neg hqb0 hqb1)) one_pos)

lemma mixScale_mono {c d qb b b' : ℝ} (hc : 0 ≤ c) (hqb0 : 0 < qb) (hqb1 : qb < 1) (hb : b ≤ b') :
    mixScale c d qb b ≤ mixScale c d qb b' :=
  div_le_div_of_nonneg_right (scale_mono hc hb) (lt_min (neg_pos.mpr (Real.log_neg hqb0 hqb1)) one_pos).le

/-- **Coexistence refutes the model's time mixing at every coupling**, `SOTimeMixing (mixScale c d q_b) K` for
`c ≥ 0`: the output of `HierarchicalDoor.soTimeMixing_of_model`. -/
theorem not_soTimeMixing_mixScale_of_coexistence {b₁ b₂ ε : ℝ} (hb : 0 ≤ b₁) (hε : 0 < ε)
    (hco : CoexistenceOn b₁ b₂ ε) {c d qb : ℝ} (hc : 0 ≤ c) (hqb0 : 0 < qb) (hqb1 : qb < 1) (K : ℝ) :
    ¬ SO3Defect.SOTimeMixing (mixScale c d qb) K :=
  not_soTimeMixing_of_coexistence (Xm := mixScale c d qb (2 * b₂)) hb hε hco
    (fun β _ hβ2 => ⟨mixScale_pos hqb0 hqb1, mixScale_mono hc hqb0 hqb1 (by linarith)⟩) K

/-- **So the model's rate cannot be asked at every coupling**: under coexistence, `ModelRateAbove 0` is false for every
flow with a descent, `c ≥ 0`. -/
theorem not_modelRate_zero_of_coexistence {b₁ b₂ ε : ℝ} (hb : 0 ≤ b₁) (hε : 0 < ε) (hco : CoexistenceOn b₁ b₂ ε)
    {F : Flow} {w : ℝ → Weights} {qb c d C₁ : ℝ} (hc : 0 ≤ c) (hqb0 : 0 < qb) (hqb1 : qb < 1) (hC₁ : 0 ≤ C₁)
    (hD : F.DescentCount w qb c d) : ¬ ModelRateAbove 0 F w c d C₁ := fun hR =>
  not_soTimeMixing_mixScale_of_coexistence hb hε hco hc hqb0 hqb1 _
    fun β hβ n hn => soTimeMixingAbove_of_modelRate hD hR hqb0 hqb1 hC₁ le_rfl β hβ n hn

/-! ## 5. The actual heat-kernel family -/

open YangMills.HeatDescent YangMills.HeatGainEx YangMills.HeatFamily in
/-- **The terminal at `SO(3) × ℤ/2` from the actual heat-kernel flow and the model's rate**: the flow's gain is proved
(`HeatFamily.heatFamily`); `ModelBound` is replaced by `ModelRateAbove β₀`, `β₀ ≤ 875`. -/
theorem jointExistenceWithGapAt₂_of_heatKernelRate {c d C₁ β₀ : ℝ} {w : ℝ → Weights}
    (hw : ∀ β, 0 ≤ β → 0 < cOf (w β) ∧ HeatShaped (w β))
    (hcd : ∀ β, 0 ≤ β → (1 + kappaEx (1 / 1000) (1 / 5) * (1 / 1000)) / (kappaEx (1 / 1000) (1 / 5) * cOf (w β))
      ≤ c * β + d) (hC₁ : 0 ≤ C₁) (hβ₀ : 0 ≤ β₀) (hβ₀' : β₀ ≤ 875)
    (hR : ModelRateAbove β₀ (heatFlow (RcapEx heatFamily)) w c d C₁)
    (hL : MixingLengthAt gauge₂ (mixScale c d (Real.exp (-((1 / 1000 : ℝ) / 4 * 3))))) :
    ConnectedStart.JointExistenceWithGapAt gauge₂ := by
  have hq0 : 0 < Real.exp (-((1 / 1000 : ℝ) / 4 * 3)) := Real.exp_pos _
  have hq1 : Real.exp (-((1 / 1000 : ℝ) / 4 * 3)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  exact jointExistenceWithGapAt₂_of_modelRate
    (descentCount_heat (kappaEx_pos (by norm_num) (by norm_num)) (by norm_num) (RcapEx_gain heatFamily (by norm_num))
      (RcapEx_mono heatFamily (by norm_num)) (RcapEx_pos heatFamily (by norm_num)) hw hcd)
    hR hq0 hq1 hC₁ hβ₀ hβ₀' hL

/-- **At the matched start that door is blocked by its mixing input** (`MixCount.not_mixingLengthAt_heatKernel`): the
model's scale grows `1.030` times faster in the exponent than `1/a` along their families. -/
theorem heatKernelRate_blocked {c d : ℝ} {w : ℝ → Weights}
    (hw : ∀ β, 0 ≤ β → 0 < HeatDescent.cOf (w β) ∧ HeatDescent.HeatShaped (w β))
    (hcd : ∀ β, 0 ≤ β → (1 + HeatGainEx.kappaEx (1 / 1000) (1 / 5) * (1 / 1000))
      / (HeatGainEx.kappaEx (1 / 1000) (1 / 5) * HeatDescent.cOf (w β)) ≤ c * β + d)
    (hM : MixCount.MatchedStart w) :
    ¬ MixingLengthAt gauge₂ (mixScale c d (Real.exp (-((1 / 1000 : ℝ) / 4 * 3)))) :=
  MixCount.not_mixingLengthAt_heatKernel hw hcd hM

end YangMills.ModelRate
