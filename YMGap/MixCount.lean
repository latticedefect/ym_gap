import YMGap.HeatFamily

/-!
# The hierarchical model's count against their running coupling: 3% above asymptotic freedom (2026-11-23)

Tom, 2026-11-23: "please in order": the second open item of the line. Drafted by a session started from the one that
ran the line, stopped, and checked and finished there. The task: settle the mixing-length input of the `SO(3) × ℤ/2` line,
`MixingExponent.MixingLengthAt gauge₂ (HierarchicalDoor.mixScale c d q_b)`, taken by
`HierarchicalDoor.jointExistenceWithGapAt₂_of_model`, `HeatDescent.jointExistenceWithGapAt₂_of_heatGain`,
`HeatSlope.jointExistenceWithGapAt₂_of_logTilts` and `_of_tiltSlope`.

## Where it stood

`mixScale c d q_b b = 2^{⌈cb + d⌉}/min(−log q_b, 1)`. `MixingLengthAt gauge₂ X` asks, along every family of
`SO(3) × ℤ/2`, that `a · X(2β)` stay bounded. `MixingExponent`: an exponential `C₀ e^{κb}` passes below the
asymptotic-freedom exponent, `2κ · slope < 1`, and fails above it. The doors of `HeatDescent` and `HeatSlope` take the
count `(1 + κc_s)/(κ c₀(b)) ≤ cb + d`, with `c₀(b) = cOf (w b)` the heat parameter the model starts from at `b = 2β`.
`scratch_so3` put the count at `4.56 β`, 3% above asymptotic freedom, and called the input marginal.

## What is here

1. **Their slope at `SO(3) × ℤ/2`, in Lean.** The colours of `G₂` are orthonormal for `−(1/7) tr(XY)`. The rotation
   generators `A, B, C` (`Centreless`) give a basis of the colours (`bas`; `lie_eq` spans, the entries `(0,1)`,
   `(0,2)`, `(1,2)` separate). `‖A‖² = 2/7` (`inner_AA`), `tr(ad_A²) = −2` (`trace_adA`). Their
   `trace_adjoint` (`−tr(ad x ad y) = casimir · ⟨x, y⟩`) then gives **`casimir₂`: the Casimir of `SO(3) × ℤ/2` is 7**,
   and **`slope₂`**: `slopeConstant = 77/(24π²) ≈ 0.3251`. Asymptotic freedom along their families is
   `1/a ≈ e^{β/slope₂} = e^{3.076β}`, the `e^{3.08β}` of `scratch_so3/NOTES.md`.
2. **The pure exponential scale, both sides.** `mixScale_ge`, `mixScale_le`: `mixScale c d q_b` lies between two
   exponentials of rate `c log 2`. **`not_mixingLengthAt_mixScale`** (any simple group): above
   `2(c log 2) slope > 1` the input is false, on the family their construction returns.
   **`mixingLengthAt_mixScale`**: below, it is a theorem. At `gauge₂` the threshold is
   **`cStar = 12π²/(77 log 2) ≈ 2.219`** (`two_cStar`): **`mixingLengthAt₂_of_lt`**, **`not_mixingLengthAt₂_of_gt`**.
   In steps per unit of their `β` (`steps c d (2β) = ⌈2cβ + d⌉`) that is `4.438 β`.
3. **The count the door allows forces the slope.** **`slope_ge_of_count`**: if `K/c₀(b) ≤ cb + d` for all `b ≥ 0` and
   `c₀(b) ≤ A/b` for large `b`, then `c ≥ K/A`. `MatchedStart w`: the model's start has heat parameter at most
   `(7/2 + ε)/b` at large `b`, their weight's own (their price `(4/7) sin²θ` is the Gaussian `e^{−(4β/7)θ²}`, the heat
   weight of parameter `7/(4β) = 7/(2b)`). `heatStart A b = heat(A/(|b| + 1))`, **`matchedStart_heat`** at `A = 7/2`.
   **`not_mixingLengthAt_matched`**: with a gain `κ ≤ 1/8` and the matched start, **every** `(c, d)` the count
   allows has `MixingLengthAt gauge₂ (mixScale c d q_b)` false. The count is `≥ 8/c₀ = (16/7) b`, so
   `c ≥ 16/7 > cStar`: the ratio is `(32/7) log 2 · slope₂ = 44 log 2/(3π²) = 1.030` (`mk_above`: `3π² < 44 log 2`).
   **`kappa_le`**: `HeatSlope.kappa c_s λ ≤ 1/8` for `λ ≤ 1`. **`not_mixingLengthAt_tiltSlope`**: so the door
   `HeatSlope.jointExistenceWithGapAt₂_of_tiltSlope` cannot be entered at the matched start with `λ ≤ 1`: its count
   hypothesis and its mixing hypothesis contradict each other.

4. **The actual heat-kernel door** (`HeatFamily`). **`kappaEx_le`**: `HeatGainEx.kappaEx c_s λ ≤ 1/8` for `λ ≤ 1`.
   **`not_mixingLengthAt_heatKernel`**: at the matched start the door `HeatFamily.jointExistenceWithGapAt₂_of_heatKernel`
   cannot be entered either: its proved gain `κ = kappaEx (1/1000) (1/5) ≈ 1/85` makes the count about ten times
   `8/c₀`, and the mixing hypothesis is false.

## What it says

**Refuted, not marginal.** The 3% is the ratio of the Migdal–Kadanoff one-loop coefficient to the true one,
`44 log 2/(3π²)`. The normalisations cancel exactly: their price gives `c₀ = 7/(4β)` and their colours give
`slope₂ = 77/(24π²)`, and the 7s meet. Along their families `β = bar + slope₂ log(1/a) + o(log(1/a))`
(`History.Selected.running`), so `a · 2^{(32/7)β} ≈ a^{−0.030} → ∞`. The provable count makes it worse: `κ < 1/8` for
every `c_s > 0` (`scratch_mixcount`: the ratio is 1.50 at `c_s = 0.4`, 1.04 at `0.01`), and the true count is also
`8/c₀ + O(log)` (`R(c) − c = c²/8 + …`). The pure exponential door with a linear count is closed at the matched start.
`CountDoor` restates it with the count the model actually produces.

## The laboratory (`scratch_mixcount/mix_count.py`, `mix_count.out`)

`casimir = 7` from `A, B, C` numerically. The matched start (`a₂` of their weight against the heat family's
`e^{−2c}`): `β c₀ = 1.827` at `β = 64`, `1.752` at `2048`, so `7/4 + ≈ 5/β`, and `MatchedStart` holds for their
weight. The exact heat-kernel count from it to `c_s = 1`: `k log 2 · slope₂/β` is 0.954 at `β = 64`, crosses 1 near
`β ≈ 200`, and is 1.026 at `β = 2048`, tending to 1.030. Their families have `β > 3.25 · 10⁵` (`TwoComponent`).

## Not here

That their weight's matched start satisfies `MatchedStart` (the laboratory's, not Lean's). That `TiltLogSlope c_s λ`
forces `λ ≤ 1` (the laboratory: the actual log-slope's minimum is 1 at `θ → 0`). `HierarchicalMK`,
`HierarchicalDoor`, `HeatDescent`, `HeatGain`, `HeatSlope`, `MixingExponent` are not changed.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.MixCount

open Filter
open YM YM.Lattice
open YangMills.TwoComponent YangMills.MixingExponent
open YangMills.HierarchicalMK YangMills.TorusTwoD YangMills.HeatDescent

/-! ## 1. Their slope at `SO(3) × ℤ/2`: the Casimir is 7 -/

local notation "pc" => YM.Gauge.projectColor G₂

/-- The Lie algebra of `SO(3) × ℤ/2` is that of `O(3) ⊕ 1₄`. -/
lemma lie₂_eq_O : G₂.lie = Centreless.G.lie := lie₂_eq.trans Centreless.lieSO_eq

/-- The rotation generators `A`, `B`, `C` of `Centreless`, as matrices of `G₂`. -/
def Ag : G₂.Mat := Centreless.A
def Bg : G₂.Mat := Centreless.B
def Cg : G₂.Mat := Centreless.C

lemma memA : Ag ∈ G₂.lie := by rw [lie₂_eq_O]; exact Centreless.A_mem
lemma memB : Bg ∈ G₂.lie := by rw [lie₂_eq_O]; exact Centreless.B_mem
lemma memC : Cg ∈ G₂.lie := by rw [lie₂_eq_O]; exact Centreless.C_mem

lemma brAB : Ag * Bg - Bg * Ag = -Cg := Centreless.br_AB
lemma brAC : Ag * Cg - Cg * Ag = Bg := Centreless.br_AC

lemma colorMat_pc {X : G₂.Mat} (h : X ∈ G₂.lie) : G₂.colorMat (pc X) = X :=
  G₂.colorMat_project_self h

lemma ad_pc {X Y : G₂.Mat} (hX : X ∈ G₂.lie) (hY : Y ∈ G₂.lie) :
    G₂.ad (pc X) (pc Y) = pc (X * Y - Y * X) := by
  show pc (G₂.colorMat (pc X) * G₂.colorMat (pc Y) - G₂.colorMat (pc Y) * G₂.colorMat (pc X)) = _
  rw [colorMat_pc hX, colorMat_pc hY]

lemma adAA : G₂.ad (pc Ag) (pc Ag) = 0 := by
  rw [ad_pc memA memA, sub_self, map_zero]

lemma adAB : G₂.ad (pc Ag) (pc Bg) = -pc Cg := by
  rw [ad_pc memA memB, brAB, map_neg]

lemma adAC : G₂.ad (pc Ag) (pc Cg) = pc Bg := by
  rw [ad_pc memA memC, brAC]

/-- The colours of the three rotation generators. -/
def v : Fin 3 → G₂.Color := ![pc Ag, pc Bg, pc Cg]

/-- `A`, `B`, `C` are independent: the entries `(0,1)`, `(0,2)`, `(1,2)` separate them. -/
lemma indep7 {a b c : ℝ} (h : a • Centreless.A + b • Centreless.B + c • Centreless.C = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h01 := congrFun (congrFun h 0) 1
  have h02 := congrFun (congrFun h 0) 2
  have h12 := congrFun (congrFun h 1) 2
  simp [Centreless.A, Centreless.B, Centreless.C] at h01 h02 h12
  exact ⟨h01, h02, h12⟩

lemma v_li : LinearIndependent ℝ v := by
  apply LinearIndependent.of_comp G₂.colorMat
  have e : G₂.colorMat ∘ v = ![Ag, Bg, Cg] := by
    funext i
    fin_cases i
    · exact colorMat_pc memA
    · exact colorMat_pc memB
    · exact colorMat_pc memC
  rw [e, Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_three] at hg
  have hg' : g 0 • Centreless.A + g 1 • Centreless.B + g 2 • Centreless.C = 0 := hg
  obtain ⟨h0, h1, h2⟩ := indep7 hg'
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma v_span : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
  intro c _
  have hc : G₂.colorMat c ∈ Centreless.G.lie := by rw [← lie₂_eq_O]; exact G₂.colorMat_mem c
  obtain ⟨a, b, c', e⟩ : ∃ a b c' : ℝ, G₂.colorMat c = a • Ag + b • Bg + c' • Cg :=
    ⟨_, _, _, Centreless.lie_eq hc⟩
  rw [← G₂.project_colorMat c, e]
  simp only [map_add, map_smul]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_))
    (Submodule.smul_mem _ _ ?_)
  · exact Submodule.subset_span ⟨0, rfl⟩
  · exact Submodule.subset_span ⟨1, rfl⟩
  · exact Submodule.subset_span ⟨2, rfl⟩

/-- **A basis of the colours of `SO(3) × ℤ/2`**: the colours of `A`, `B`, `C`. -/
def bas : Module.Basis (Fin 3) ℝ G₂.Color := Module.Basis.mk v_li v_span

lemma bas_apply (i : Fin 3) : bas i = v i := Module.Basis.mk_apply _ _ _

/-- **`tr(ad_A²) = −2`**: `ad_A` fixes `A` and turns `B`, `C` into `−C`, `B`. -/
theorem trace_adA :
    LinearMap.trace ℝ G₂.Color (G₂.ad (pc Ag) * G₂.ad (pc Ag)) = -2 := by
  rw [LinearMap.trace_eq_matrix_trace ℝ bas, Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.End.mul_apply]
  have h0 : G₂.ad (pc Ag) (G₂.ad (pc Ag) (bas 0)) = 0 := by
    rw [bas_apply]
    show G₂.ad _ (G₂.ad _ (pc Ag)) = 0
    rw [adAA, map_zero]
  have h1 : G₂.ad (pc Ag) (G₂.ad (pc Ag) (bas 1)) = -bas 1 := by
    rw [bas_apply]
    show G₂.ad _ (G₂.ad _ (pc Bg)) = -pc Bg
    rw [adAB, map_neg, adAC]
  have h2 : G₂.ad (pc Ag) (G₂.ad (pc Ag) (bas 2)) = -bas 2 := by
    rw [bas_apply]
    show G₂.ad _ (G₂.ad _ (pc Cg)) = -pc Cg
    rw [adAC, adAB]
  rw [h0, h1, h2]
  simp only [map_zero, map_neg, Module.Basis.repr_self, Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_neg,
    Pi.neg_apply, Finsupp.single_eq_same]
  norm_num

lemma trace_AA : (Centreless.A * Centreless.A).trace = -2 := by
  simp [Centreless.A, sub_mul, mul_sub, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne,
    Matrix.trace_sub, Matrix.trace_single_eq_same]
  norm_num

/-- **`‖A‖² = 2/7`** in their colour metric `−(1/7) tr(XY)`. -/
lemma inner_AA : inner ℝ (pc Ag) (pc Ag) = 2 / 7 := by
  have h := G₂.trace_color (pc Ag) (pc Ag)
  rw [colorMat_pc memA] at h
  have hA : (Ag * Ag).trace = -2 := trace_AA
  have hr : (G₂.repDim : ℝ) = 7 := by
    show ((6 + 1 : ℕ) : ℝ) = 7
    norm_num
  rw [hA, hr] at h
  norm_num at h
  rw [real_inner_self_eq_norm_sq]
  linarith

lemma simple₂ : G₂.Simple := by
  rw [← core₂]
  exact GaugeGroup.coreSimple isSimple₂

/-- **The Casimir of `SO(3) × ℤ/2` is 7** (their `casimir`, through their `trace_adjoint`). -/
theorem casimir₂ : G₂.casimir = 7 := by
  have h := YM.Gauge.trace_adjoint simple₂ (pc Ag) (pc Ag)
  rw [trace_adA, inner_AA] at h
  linarith

/-- **Their slope at `SO(3) × ℤ/2`**: `11 · 7/(24π²)`. -/
theorem slope₂ : gauge₂.core.slopeConstant = 77 / (24 * Real.pi ^ 2) := by
  show 11 * G₂.casimir / (24 * Real.pi ^ 2) = _
  rw [casimir₂]
  ring

/-- **`3π² < 44 log 2`**: the Migdal–Kadanoff exponent is above asymptotic freedom's. -/
lemma mk_above : 3 * Real.pi ^ 2 < 44 * Real.log 2 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.pi_lt_d2
  have h3 := Real.pi_pos
  nlinarith

/-- `7/2 < 16 log 2 · slope₂`: the matched start is below the start at the exponent. -/
lemma seven_halves_lt : 7 / 2 < 16 * Real.log 2 * gauge₂.core.slopeConstant := by
  rw [slope₂]
  have hp : 0 < Real.pi ^ 2 := by positivity
  rw [show 16 * Real.log 2 * (77 / (24 * Real.pi ^ 2)) = (56 * (22 * Real.log 2)) / (24 * Real.pi ^ 2) by ring,
    lt_div_iff₀ (by positivity)]
  nlinarith [mk_above]

/-! ## 2. The pure exponential scale, both sides -/

/-- `2^n = e^{n log 2}`. -/
lemma two_pow_eq (n : ℕ) : (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
  rw [Real.exp_nat_mul, Real.exp_log two_pos]

lemma two_pow_ceil_ge (x : ℝ) : Real.exp (x * Real.log 2) ≤ (2 : ℝ) ^ ⌈x⌉₊ := by
  rw [two_pow_eq]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.le_ceil x) (Real.log_nonneg one_le_two))

lemma two_pow_ceil_le {x : ℝ} (hx : 0 ≤ x) : (2 : ℝ) ^ ⌈x⌉₊ ≤ 2 * Real.exp (x * Real.log 2) := by
  rw [two_pow_eq]
  have h := Nat.ceil_lt_add_one (R := ℝ) hx
  have hl := Real.log_pos one_lt_two
  calc Real.exp ((⌈x⌉₊ : ℝ) * Real.log 2) ≤ Real.exp ((x + 1) * Real.log 2) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h.le hl.le)
    _ = 2 * Real.exp (x * Real.log 2) := by
        rw [add_mul, one_mul, Real.exp_add, Real.exp_log two_pos]
        ring

lemma mu_pos {qb : ℝ} (hq0 : 0 < qb) (hq1 : qb < 1) : 0 < min (-Real.log qb) 1 :=
  lt_min (neg_pos.mpr (Real.log_neg hq0 hq1)) one_pos

lemma mixScale_pos {c d qb : ℝ} (hq0 : 0 < qb) (hq1 : qb < 1) (b : ℝ) :
    0 < HierarchicalDoor.mixScale c d qb b :=
  div_pos (HierarchicalDoor.scale_pos _ _ _) (mu_pos hq0 hq1)

/-- `mixScale` is at least the exponential `(e^{d log 2}/μ) e^{(c log 2) b}`. -/
theorem mixScale_ge {c d qb : ℝ} (hq0 : 0 < qb) (hq1 : qb < 1) (b : ℝ) :
    expLength (Real.exp (d * Real.log 2) / min (-Real.log qb) 1) (c * Real.log 2) b
      ≤ HierarchicalDoor.mixScale c d qb b := by
  have hμ := mu_pos hq0 hq1
  unfold expLength HierarchicalDoor.mixScale HierarchicalDoor.scale Flow.steps
  rw [div_mul_eq_mul_div, ← Real.exp_add, div_le_div_iff_of_pos_right hμ]
  have := two_pow_ceil_ge (c * b + d)
  calc Real.exp (d * Real.log 2 + c * Real.log 2 * b) = Real.exp ((c * b + d) * Real.log 2) := by ring_nf
    _ ≤ _ := this

/-- For `b ≥ 0` and `c ≥ 0`, `mixScale` is at most `(2e^{|d| log 2}/μ) e^{(c log 2) b}`. -/
theorem mixScale_le {c d qb : ℝ} (hq0 : 0 < qb) (hq1 : qb < 1) (hc : 0 ≤ c) {b : ℝ} (hb : 0 ≤ b) :
    HierarchicalDoor.mixScale c d qb b
      ≤ expLength (2 * Real.exp (|d| * Real.log 2) / min (-Real.log qb) 1) (c * Real.log 2) b := by
  have hμ := mu_pos hq0 hq1
  unfold expLength HierarchicalDoor.mixScale HierarchicalDoor.scale Flow.steps
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hμ]
  have hx : 0 ≤ c * b + |d| := by have := abs_nonneg d; positivity
  have h1 : (2 : ℝ) ^ ⌈c * b + d⌉₊ ≤ (2 : ℝ) ^ ⌈c * b + |d|⌉₊ :=
    pow_le_pow_right₀ one_le_two (Nat.ceil_mono (by linarith [le_abs_self d]))
  have h2 := two_pow_ceil_le hx
  calc (2 : ℝ) ^ ⌈c * b + d⌉₊ ≤ 2 * Real.exp ((c * b + |d|) * Real.log 2) := h1.trans h2
    _ = 2 * Real.exp (|d| * Real.log 2) * Real.exp (c * Real.log 2 * b) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf

/-- **Above the exponent the input is false** (any simple group): if `2(c log 2) slope > 1`, then
`MixingLengthAt g (mixScale c d q_b)` fails on the family their construction returns. -/
theorem not_mixingLengthAt_mixScale (g : GaugeGroup) (hg : g.IsSimple) {c d qb : ℝ} (hq0 : 0 < qb)
    (hq1 : qb < 1) (h : 1 < 2 * (c * Real.log 2) * g.core.slopeConstant) :
    ¬ MixingLengthAt g (HierarchicalDoor.mixScale c d qb) := by
  intro hL
  obtain ⟨C, -, hm, -, hord⟩ := YangMills.constructed.{0, 0} g hg 1 one_pos
  obtain ⟨q, S, F, -⟩ := hord YM.Extraction.Order.full
  obtain ⟨L, -, hev⟩ := hL C hm _ S F
  have hs := YM.Gauge.slopeConstant_pos (GaugeGroup.coreSimple hg)
  have hκ : 0 ≤ c * Real.log 2 := by
    by_contra hneg
    push Not at hneg
    have : 2 * (c * Real.log 2) * g.core.slopeConstant < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hs
    linarith
  have hμ := mu_pos hq0 hq1
  exact not_bounded_above_exponent hm _ (div_pos (Real.exp_pos _) hμ) hκ h L
    (hev.mono fun x hx => (mul_le_mul_of_nonneg_left (mixScale_ge hq0 hq1 _) (C.S.a_pos _).le).trans hx.2)

/-- **Below the exponent the input is a theorem** (any group): if `c ≥ 0` and `2(c log 2) slope < 1`. -/
theorem mixingLengthAt_mixScale (g : GaugeGroup) {c d qb : ℝ} (hq0 : 0 < qb) (hq1 : qb < 1) (hc : 0 ≤ c)
    (h : 2 * (c * Real.log 2) * g.core.slopeConstant < 1) :
    MixingLengthAt g (HierarchicalDoor.mixScale c d qb) := by
  intro C hm o S F
  have hμ := mu_pos hq0 hq1
  have hC₀ : 0 < 2 * Real.exp (|d| * Real.log 2) / min (-Real.log qb) 1 := by positivity
  have hκ : 0 ≤ c * Real.log 2 := mul_nonneg hc (Real.log_nonneg one_le_two)
  obtain ⟨L, hL0, hev⟩ := mixingLengthAt_exp g hC₀ hκ h C hm o S F
  refine ⟨L, hL0, ?_⟩
  filter_upwards [hev] with x hx
  have hβ := TimeDefectRoute.beta_nonneg hm x.1 x.2
  refine ⟨mixScale_pos hq0 hq1 _, ?_⟩
  exact (mul_le_mul_of_nonneg_left (mixScale_le hq0 hq1 hc (by linarith)) (C.S.a_pos _).le).trans hx.2

/-- **The threshold at `SO(3) × ℤ/2`**: `c* = 12π²/(77 log 2) ≈ 2.219`. -/
def cStar : ℝ := 12 * Real.pi ^ 2 / (77 * Real.log 2)

theorem two_cStar : 2 * (cStar * Real.log 2) * gauge₂.core.slopeConstant = 1 := by
  rw [slope₂, cStar]
  have hl := Real.log_pos one_lt_two
  have hp := Real.pi_pos
  field_simp
  ring

lemma slope₂_pos : 0 < gauge₂.core.slopeConstant := by
  rw [slope₂]
  have := Real.pi_pos
  positivity

theorem mixingLengthAt₂_of_lt {c d qb : ℝ} (hq0 : 0 < qb) (hq1 : qb < 1) (hc0 : 0 ≤ c) (hc : c < cStar) :
    MixingLengthAt gauge₂ (HierarchicalDoor.mixScale c d qb) := by
  apply mixingLengthAt_mixScale gauge₂ hq0 hq1 hc0
  have hl := Real.log_pos one_lt_two
  have := two_cStar
  have h1 : c * Real.log 2 < cStar * Real.log 2 := mul_lt_mul_of_pos_right hc hl
  nlinarith [slope₂_pos]

theorem not_mixingLengthAt₂_of_gt {c d qb : ℝ} (hq0 : 0 < qb) (hq1 : qb < 1) (hc : cStar < c) :
    ¬ MixingLengthAt gauge₂ (HierarchicalDoor.mixScale c d qb) := by
  apply not_mixingLengthAt_mixScale gauge₂ isSimple₂ hq0 hq1
  have hl := Real.log_pos one_lt_two
  have := two_cStar
  have h1 : cStar * Real.log 2 < c * Real.log 2 := mul_lt_mul_of_pos_right hc hl
  nlinarith [slope₂_pos]

/-! ## 3. The count the door allows forces the slope -/

/-- **The count forces the slope**: if `K/c₀(b) ≤ cb + d` for every `b ≥ 0` and `c₀(b) ≤ A/b` once `b ≥ b₁`, then
`K/A ≤ c`. -/
theorem slope_ge_of_count {K A c d b₁ : ℝ} {c₀ : ℝ → ℝ} (hK : 0 ≤ K) (hA : 0 < A)
    (hpos : ∀ b, 0 ≤ b → 0 < c₀ b) (hcd : ∀ b, 0 ≤ b → K / c₀ b ≤ c * b + d)
    (hup : ∀ b, b₁ ≤ b → c₀ b ≤ A / b) : K / A ≤ c := by
  by_contra hlt
  push Not at hlt
  set δ := K / A - c with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set b := max (max b₁ 1) (|d| / δ + 1) with hb
  have hb1 : 1 ≤ b := le_trans (le_max_right _ _) (le_max_left _ _)
  have hb0 : 0 < b := by linarith
  have hbb₁ : b₁ ≤ b := le_trans (le_max_left _ _) (le_max_left _ _)
  have hbd : |d| / δ + 1 ≤ b := le_max_right _ _
  have h1 := hcd b hb0.le
  have h2 := hup b hbb₁
  have hc0 := hpos b hb0.le
  have h3 : K / A * b ≤ K / c₀ b := by
    have hcb : c₀ b * b ≤ A := by rwa [le_div_iff₀ hb0] at h2
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hA hc0]
    nlinarith
  have h4 : δ * b ≤ d := by
    have : δ * b = K / A * b - c * b := by rw [hδ]; ring
    linarith
  have h5 : |d| < δ * b := by
    have h6 : |d| / δ < b := by linarith
    rw [div_lt_iff₀ hδ0] at h6
    linarith
  linarith [le_abs_self d]

/-- **The matched start**: the model starts, at large `b = 2β`, with heat parameter at most `(7/2 + ε)/b`, their
weight's own `7/(4β)` (their price `(4/7) sin²θ`, `SO3Lift.price_ad`). -/
def MatchedStart (w : ℝ → Weights) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ b₁ : ℝ, ∀ b, b₁ ≤ b → cOf (w b) ≤ (7 / 2 + ε) / b

/-- **A heat start**: the heat weight of parameter `A/(|b| + 1)`. -/
def heatStart {A : ℝ} (hA : 0 < A) (b : ℝ) : Weights := heat (A / (|b| + 1)) (by positivity)

lemma cOf_heatStart {A : ℝ} (hA : 0 < A) (b : ℝ) : cOf (heatStart hA b) = A / (|b| + 1) := cOf_heat _ _

lemma heatStart_shaped {A : ℝ} (hA : 0 < A) (b : ℝ) : HeatShaped (heatStart hA b) := heat_shaped _ _

lemma heatStart_pos {A : ℝ} (hA : 0 < A) (b : ℝ) : 0 < cOf (heatStart hA b) := by
  rw [cOf_heatStart]; positivity

/-- The heat start at `A = 7/2` is matched. -/
theorem matchedStart_heat : MatchedStart (heatStart (by norm_num : (0 : ℝ) < 7 / 2)) := by
  intro ε hε
  refine ⟨1, fun b hb => ?_⟩
  rw [cOf_heatStart, abs_of_nonneg (by linarith)]
  have hb0 : 0 < b := by linarith
  calc 7 / 2 / (b + 1) ≤ 7 / 2 / b := div_le_div_of_nonneg_left (by norm_num) hb0 (by linarith)
    _ ≤ (7 / 2 + ε) / b := div_le_div_of_nonneg_right (by linarith) hb0.le

/-- **At the matched start the pure exponential input is false for every count the gain allows.** With a gain
`κ ≤ 1/8` (`c_s ≥ 0`), every `(c, d)` with `(1 + κc_s)/(κ c₀(β)) ≤ cβ + d` has `c ≥ 16/7 > cStar`, so
`MixingLengthAt gauge₂ (mixScale c d q_b)` is false. -/
theorem not_mixingLengthAt_matched {κ cs c d qb : ℝ} (hκ : 0 < κ) (hκ8 : κ ≤ 1 / 8) (hcs : 0 ≤ cs)
    {w : ℝ → Weights} (hw : ∀ β, 0 ≤ β → 0 < cOf (w β))
    (hcd : ∀ β, 0 ≤ β → (1 + κ * cs) / (κ * cOf (w β)) ≤ c * β + d) (hM : MatchedStart w)
    (hq0 : 0 < qb) (hq1 : qb < 1) : ¬ MixingLengthAt gauge₂ (HierarchicalDoor.mixScale c d qb) := by
  have hgap := seven_halves_lt
  set s := gauge₂.core.slopeConstant with hs
  have hs0 : 0 < s := slope₂_pos
  set ε := (16 * Real.log 2 * s - 7 / 2) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨b₁, hb₁⟩ := hM ε hε0
  set A := 7 / 2 + ε with hAdef
  have hA : 0 < A := by rw [hAdef]; linarith
  have hA16 : A < 16 * Real.log 2 * s := by rw [hAdef, hε]; linarith
  set K := (1 + κ * cs) / κ with hKdef
  have hK8 : 8 ≤ K := by
    rw [hKdef, le_div_iff₀ hκ]
    nlinarith [mul_nonneg hκ.le hcs]
  have hcd' : ∀ b, 0 ≤ b → K / cOf (w b) ≤ c * b + d := fun b hb => by
    have := hcd b hb
    rwa [← div_div] at this
  have hc := slope_ge_of_count (by linarith) hA hw hcd' hb₁
  apply not_mixingLengthAt_mixScale gauge₂ isSimple₂ hq0 hq1
  have hl := Real.log_pos one_lt_two
  have h8A : 8 / A ≤ c := le_trans (div_le_div_of_nonneg_right hK8 hA.le) hc
  have h1 : 1 < 2 * (8 / A * Real.log 2) * s := by
    rw [show 2 * (8 / A * Real.log 2) * s = 16 * Real.log 2 * s / A by ring, lt_div_iff₀ hA]
    linarith
  have h2 : 2 * (8 / A * Real.log 2) * s ≤ 2 * (c * Real.log 2) * s := by gcongr
  linarith

/-- `HeatSlope.kappa c_s λ ≤ 1/8` for `λ ≤ 1`. -/
lemma kappa_le {cs lam : ℝ} (hcs : 0 ≤ cs) (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1) : HeatSlope.kappa cs lam ≤ 1 / 8 := by
  unfold HeatSlope.kappa
  have hZ := HeatSlope.Zb_ge_one hcs hlam
  have h1 : lam / HeatSlope.Zb cs lam ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h0 : 0 ≤ lam / HeatSlope.Zb cs lam := div_nonneg hlam (by linarith)
  have h2 : Real.exp (-(5 * cs / 16)) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  calc lam / HeatSlope.Zb cs lam / 8 * Real.exp (-(5 * cs / 16)) ≤ 1 / 8 * 1 := by
        gcongr
    _ = 1 / 8 := by ring

/-- **The door of `HeatSlope` cannot be entered at the matched start** with `λ ≤ 1`: its count hypothesis makes its
mixing hypothesis false. -/
theorem not_mixingLengthAt_tiltSlope {cs lam c d : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hcs : 0 < cs)
    {w : ℝ → Weights} (hw : ∀ β, 0 ≤ β → 0 < cOf (w β) ∧ HeatShaped (w β))
    (hcd : ∀ β, 0 ≤ β →
      (1 + HeatSlope.kappa cs lam * cs) / (HeatSlope.kappa cs lam * cOf (w β)) ≤ c * β + d)
    (hM : MatchedStart w) :
    ¬ MixingLengthAt gauge₂ (HierarchicalDoor.mixScale c d (Real.exp (-(cs / 4 * 3)))) := by
  have hq1 : Real.exp (-(cs / 4 * 3)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  exact not_mixingLengthAt_matched (HeatSlope.kappa_pos hcs.le hlam) (kappa_le hcs.le hlam.le hlam1) hcs.le
    (fun β hβ => (hw β hβ).1) hcd hM (Real.exp_pos _) hq1

/-! ## 4. The actual heat-kernel door -/

/-- `HeatGainEx.kappaEx c_s λ ≤ 1/8` for `λ ≤ 1`. -/
lemma kappaEx_le {cs lam : ℝ} (hcs : 0 ≤ cs) (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    HeatGainEx.kappaEx cs lam ≤ 1 / 8 := by
  unfold HeatGainEx.kappaEx
  have hZ := HeatSlope.Zb_ge_one hcs hlam
  have h1 : lam / HeatSlope.Zb cs lam ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h0 : 0 ≤ lam / HeatSlope.Zb cs lam := div_nonneg hlam (by linarith)
  have h2 : Real.exp (-(5 * cs / 16)) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have h3 : lam / HeatSlope.Zb cs lam / 16 * Real.exp (-(5 * cs / 16)) ≤ 1 / 16 * 1 :=
    mul_le_mul (by linarith) h2 (Real.exp_pos _).le (by norm_num)
  linarith

/-- **The actual heat-kernel door cannot be entered at the matched start**: the count its proved gain allows makes its
mixing hypothesis false. -/
theorem not_mixingLengthAt_heatKernel {c d : ℝ} {w : ℝ → Weights}
    (hw : ∀ β, 0 ≤ β → 0 < cOf (w β) ∧ HeatShaped (w β))
    (hcd : ∀ β, 0 ≤ β → (1 + HeatGainEx.kappaEx (1 / 1000) (1 / 5) * (1 / 1000))
      / (HeatGainEx.kappaEx (1 / 1000) (1 / 5) * cOf (w β)) ≤ c * β + d)
    (hM : MatchedStart w) :
    ¬ MixingLengthAt gauge₂ (HierarchicalDoor.mixScale c d (Real.exp (-((1 / 1000 : ℝ) / 4 * 3)))) := by
  have hq1 : Real.exp (-((1 / 1000 : ℝ) / 4 * 3)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  exact not_mixingLengthAt_matched (HeatGainEx.kappaEx_pos (by norm_num) (by norm_num))
    (kappaEx_le (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (fun β hβ => (hw β hβ).1) hcd hM
    (Real.exp_pos _) hq1

end YangMills.MixCount
