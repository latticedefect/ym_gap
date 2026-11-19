import YMGap.VortexBlock

/-!
# The chain's defects telescope: the start is the flux sectors below the vacuum (2026-11-18)

Tom, 2026-11-18: "Yes, start there"; "Yes, write them". The lab `scratch_start_lab/` measured the start of the
induction on exact tori (`ℤ₂`, `Q8`, `2T`, `ℤ₃`, `Δ(27)`) and found that the chain's defects telescope (its
`RESULTS.md`, "Two identities the numbers obey"). This file proves it, and puts the start that remains on the route.

## The identity

Along a chain of tori `x₀, x₁, …`, each step raising the vortex deficit to a power `E_k` at the price of a defect
(`TorusTwist.xvortexDeficit_double_a`, `_double_i`; `VortexBlock.xvortexDeficit_mul_a`, `_mul_i`),

`Φ(x_{k+1}) ≤ Φ(x_k)^{E_k} · Z(x_k)^{E_k} / Z(x_{k+1})`,

the step is a statement about the **flux weight** `Z_e = Φ · Z` alone (the trace over the states with electric flux):
`Z_e(x_{k+1}) ≤ Z_e(x_k)^{E_k}`. So the defects cancel in pairs along the chain:

* **`prod_telescope`**: `∏_{k<K} (Z_k^b / Z_{k+1})^{b^{K−1−k}} = Z_0^{b^K} / Z_K`; **`xvortexDeficit_chain_eq`**: the
  bound of `TorusTwist.xvortexDeficit_chain` is exactly `(Φ(x₀) Z(x₀))^{4^K} / Z(x_K)`.
* **`defect_sum_eq`**, **`margin_eq`**: in logarithms, `−log Φ₀ − Σ_{k<K} (E_k log Z_k − log Z_{k+1}) / W_{k+1}
  = −log Z_e(x₀) + log Z_K / W_K`, `W_K = ∏_{k<K} E_k`: the margin of the chain is the start's flux weight against the
  free energy of the last torus per copy of the first. The lab's `m(L₀, K)`.
* **`weight_le`**, **`deficit_le`**: `Z_e(x_K) ≤ Z_e(x₀)^{W_K}`, so `Φ(x_K) ≤ Z_e(x₀)^{W_K} / Z(x_K)`.

## The start

`rate K = Z(x_K)^{1/W_K}`, the free energy of the torus `x_K` per copy of `x₀`; it falls along the chain
(**`rate_antitone`**, from `Z(x_{k+1}) ≤ Z(x_k)^{E_k}`), and `vac = inf_K rate K` is the vacuum of the chain: for the
time chain at a fixed slice, `vac = λ^{L₀}` with `λ` the top eigenvalue of the transfer operator (not formalised; the
lab checks it to `10⁻¹⁵`); for the area chain, the bulk free energy of the start torus.

* `FluxBelowVacuum`: `Z_e(x₀) ≤ θ · vac` for some `θ < 1`, the flux sectors of the start torus below the vacuum.
* **`deficit_le_of_below`**: then `Φ(x_K) ≤ θ^{W_K}` at every `K`: the letter of the start, once per copy.
* `ChainLetter`: the chain's own bound eventually at most `θ^{W_K}`, `θ < 1`. **`below_iff_letter`**: it holds exactly
  when the flux sectors of the start are below the vacuum. So "the defects controlled along the chain" is not a
  separate input: once telescoped, the chain asks one thing of the start torus.
* **`sectors_le`**, **`sectors_le_card`**: the same with the flux weight split into sectors, each with its own chain:
  `Φ(x_K) ≤ Σ_e (Z_e(x₀)/rate K)^{W_K} ≤ |S| θ^{W_K}` once every sector is below `θ · rate K`. A sum of `|S|` terms
  becomes a maximum: `JointFlux` uses it for the sectors of `(ZMod q)³`.

## On the torus and the door

* **`timeChain`**: winding the period along `a` by their blocks `b_k`, the vortex deficit and the torus's partition
  function form a chain with `E_k = b_k`. **`areaChain`**: winding `i` and then `a` by `b_k`, with `E_k = b_k²`.
* `crossTorus a i m c c'`: the torus with period `c'` along `a`, `c` along `i`, `m` along the sheet's two directions.
* **`FamilyAreaStart`** (open): along the family, on the family's torus and on its double (side `m`), a chain of
  cross-sections `c_{k+1} = b_k c_k` up to `c_K = m`, the sheet held at `m`, whose start torus `crossTorus m c₀ c₀` has
  its flux weight below `e^{−ρ (a c₀)²}` times the rate of the cube `m`: the start's letter, once per plaquette of its
  cross-section, at a tension `ρ` uniform along the family.
* **`vortexArea_of_areaStart`**: it gives `VortexDecay.VortexArea` (for scalar centre data in the time axis), and
  **`familyWilsonArea_of_areaStart`** the area law of every Wilson rectangle
  (`WilsonAreaLaw.familyWilsonArea_of_vortexArea`). Against `VortexBlock.FamilyVortexBlocks` it asks for no defect of
  the sheet and no loss along the blocks: the sheet is held at its final size, and the chain's defects are gone into
  the rate.
* `FamilyAreaStartHalves` (open): `FamilyAreaStart` and `VortexDecay.NoFluxDecay` with one choice of scalar centre
  data in the time axis. **`jointExistenceWithGap_of_areaStart`**: it gives the terminal, through
  `VortexDecay.jointExistenceWithGap_of_halves`.

## What it means

The lab's finding is a theorem: the induction's start is the one inequality `Z_e(x₀) < vac`, the flux sectors of the
start torus below the vacuum of the chain. Where it fails on the exact tori, the flux sector is nearly degenerate with
the vacuum, and the weight is carried by the flux along the other two directions (`RESULTS.md`, Table A, and the `ℤ₂`
closed form `m = −L₀ log tanh β − 2 log(1 + tanh^{L₀} β)`); `JointFlux` splits it.

## What is not here

* **The start.** `FamilyAreaStart` is open. Its start torus has the sheet at the final size `m`: in the dilute
  picture `Φ(x₀) ≈ m² ℓ^{c₀²}` (`VortexBlock`, §3), so the start cross-section must grow like `√(log m)`
  lattice units, which goes to zero in physical units along the family. That this holds at the family's coupling is
  the open input; nothing here proves it.
* **The vacuum as an eigenvalue.** `vac` is defined as an infimum; that it is `λ^{L₀}` (time chain) needs the
  spectral theory of the transfer operator, not used.
* **The sectors along the area chain.** `sectors_le` needs each sector to have its own chain. Along `a` the sectors of
  `JointFlux` do; along `i` the exchange `xvortexDeficit_swap` moves the cut, and the sectors of the new cut are not
  those of the old. So the door uses the whole flux weight.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.FluxTelescope

open Filter

/-! ## 1. The telescope -/

section Telescope

/-- The product of exponents is positive when each is. -/
lemma W_pos' {E : ℕ → ℕ} (hE : ∀ k, 1 ≤ E k) (K : ℕ) : 0 < BlockRoute.W E K :=
  Finset.prod_pos fun j _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (hE j)

/-- **The defects telescope** (in logarithms): `Σ_{k<K} (E_k f_k − f_{k+1}) / W_{k+1} = f_0 − f_K / W_K`. -/
theorem defect_sum_eq (E : ℕ → ℕ) (hE : ∀ k, 1 ≤ E k) (f : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, ((E k : ℝ) * f k - f (k + 1)) / (BlockRoute.W E (k + 1) : ℝ)
      = f 0 - f K / (BlockRoute.W E K : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, BlockRoute.W_succ]
    have hW : (0 : ℝ) < (BlockRoute.W E K : ℝ) := by exact_mod_cast W_pos' hE K
    have hEK : (0 : ℝ) < (E K : ℝ) := by exact_mod_cast hE K
    push_cast
    field_simp
    ring

/-- **The margin of the chain is the start's flux weight against the last torus**:
`−log Φ₀ − Σ_{k<K} (E_k log Z_k − log Z_{k+1}) / W_{k+1} = −log(Φ₀ Z₀) + log Z_K / W_K`. -/
theorem margin_eq (E : ℕ → ℕ) (hE : ∀ k, 1 ≤ E k) (Φ Z : ℕ → ℝ) (hΦ : 0 < Φ 0) (hZ : ∀ k, 0 < Z k) (K : ℕ) :
    -Real.log (Φ 0)
        - ∑ k ∈ Finset.range K, ((E k : ℝ) * Real.log (Z k) - Real.log (Z (k + 1))) / (BlockRoute.W E (k + 1) : ℝ)
      = -Real.log (Φ 0 * Z 0) + Real.log (Z K) / (BlockRoute.W E K : ℝ) := by
  rw [defect_sum_eq E hE (fun k => Real.log (Z k)) K, Real.log_mul hΦ.ne' (hZ 0).ne']
  ring

/-- **The defects telescope** (product form, constant exponent):
`∏_{k<K} (Z_k^b / Z_{k+1})^{b^{K−1−k}} = Z_0^{b^K} / Z_K`. -/
theorem prod_telescope (b : ℕ) (Z : ℕ → ℝ) (hZ : ∀ k, 0 < Z k) :
    ∀ K, ∏ k ∈ Finset.range K, (Z k ^ b / Z (k + 1)) ^ (b ^ (K - 1 - k)) = Z 0 ^ (b ^ K) / Z K
  | 0 => by simp [div_self (hZ 0).ne']
  | K + 1 => by
    have ih := prod_telescope b Z hZ K
    rw [Finset.prod_range_succ, show K + 1 - 1 - K = 0 by omega, pow_zero, pow_one]
    have hc : ∏ k ∈ Finset.range K, (Z k ^ b / Z (k + 1)) ^ (b ^ (K + 1 - 1 - k))
        = (∏ k ∈ Finset.range K, (Z k ^ b / Z (k + 1)) ^ (b ^ (K - 1 - k))) ^ b := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [← pow_mul, ← pow_succ, show K - 1 - k + 1 = K + 1 - 1 - k by omega]
    rw [hc, ih, div_pow, ← pow_mul, ← pow_succ]
    have h1 := (hZ K).ne'
    have h2 := (hZ (K + 1)).ne'
    field_simp

end Telescope

/-! ## 2. Chains, the rate and the vacuum -/

section Chain

variable (E : ℕ → ℕ) (Φ Z : ℕ → ℝ)

/-- **A chain of tori**: positive exponents `E_k`, positive partition functions `Z_k`, nonnegative deficits `Φ_k`;
each step raises the flux weight `Φ Z` to the power `E_k`, and the partition function at most so. -/
structure Chain : Prop where
  exp_pos : ∀ k, 1 ≤ E k
  pos : ∀ k, 0 < Z k
  nonneg : ∀ k, 0 ≤ Φ k
  step : ∀ k, Φ (k + 1) * Z (k + 1) ≤ (Φ k * Z k) ^ E k
  sub : ∀ k, Z (k + 1) ≤ Z k ^ E k

/-- **The rate of the torus `K`**: its partition function per copy of the start, `Z_K^{1/W_K}`. -/
def rate (K : ℕ) : ℝ := Z K ^ ((BlockRoute.W E K : ℝ)⁻¹)

/-- **The vacuum of the chain**: the infimum of the rates. -/
def vac : ℝ := ⨅ K, rate E Z K

/-- **The flux sectors of the start below the vacuum (open in general)**: `Φ₀ Z₀ ≤ θ · vac`, `θ < 1`. -/
def FluxBelowVacuum : Prop := ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ Φ 0 * Z 0 ≤ θ * vac E Z

/-- **The chain gives a letter**: its bound `(Φ₀ Z₀)^{W_K} / Z_K` is eventually at most `θ^{W_K}`, `θ < 1`. -/
def ChainLetter : Prop :=
  ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ᶠ K in atTop, (Φ 0 * Z 0) ^ BlockRoute.W E K / Z K ≤ θ ^ BlockRoute.W E K

variable {E Φ Z}

/-- Iterating `u_{k+1} ≤ u_k^{E_k}`: `u_K ≤ u_0^{W_K}`. -/
lemma iterate_le {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) (h : ∀ k, u (k + 1) ≤ u k ^ E k) (K : ℕ) :
    u K ≤ u 0 ^ BlockRoute.W E K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [BlockRoute.W_succ, pow_mul]
    exact (h K).trans (pow_le_pow_left₀ (hu K) ih _)

/-- The defect form of a step gives the flux-weight form. -/
lemma step_of_le {Φ₀ Φ₁ Z₀ Z₁ : ℝ} {b : ℕ} (hZ₁ : 0 < Z₁) (h : Φ₁ ≤ Φ₀ ^ b * (Z₀ ^ b / Z₁)) :
    Φ₁ * Z₁ ≤ (Φ₀ * Z₀) ^ b := by
  calc Φ₁ * Z₁ ≤ Φ₀ ^ b * (Z₀ ^ b / Z₁) * Z₁ := mul_le_mul_of_nonneg_right h hZ₁.le
    _ = (Φ₀ * Z₀) ^ b := by
      rw [mul_pow]
      field_simp

/-- **The flux weight along the chain**: `Φ_K Z_K ≤ (Φ₀ Z₀)^{W_K}`. -/
theorem weight_le (h : Chain E Φ Z) (K : ℕ) : Φ K * Z K ≤ (Φ 0 * Z 0) ^ BlockRoute.W E K :=
  iterate_le (u := fun k => Φ k * Z k) (fun k => mul_nonneg (h.nonneg k) (h.pos k).le) h.step K

/-- **The chain's bound, telescoped**: `Φ_K ≤ (Φ₀ Z₀)^{W_K} / Z_K`. -/
theorem deficit_le (h : Chain E Φ Z) (K : ℕ) : Φ K ≤ (Φ 0 * Z 0) ^ BlockRoute.W E K / Z K := by
  rw [le_div_iff₀ (h.pos K)]
  exact weight_le h K

lemma rate_pos {K : ℕ} (hZ : 0 < Z K) : 0 < rate E Z K := Real.rpow_pos_of_pos hZ _

lemma rate_pow (hE : ∀ k, 1 ≤ E k) {K : ℕ} (hZ : 0 < Z K) : rate E Z K ^ BlockRoute.W E K = Z K :=
  Real.rpow_inv_natCast_pow hZ.le (W_pos' hE K).ne'

/-- **The rate falls along the chain**, since `Z_{k+1} ≤ Z_k^{E_k}`. -/
theorem rate_antitone (h : Chain E Φ Z) : Antitone (rate E Z) := by
  refine antitone_nat_of_succ_le fun K => ?_
  have hW := W_pos' h.exp_pos (K + 1)
  rw [← pow_le_pow_iff_left₀ (rate_pos (h.pos (K + 1))).le (rate_pos (h.pos K)).le hW.ne',
    rate_pow h.exp_pos (h.pos (K + 1)), BlockRoute.W_succ, pow_mul, rate_pow h.exp_pos (h.pos K)]
  exact h.sub K

lemma bddBelow_rate (h : Chain E Φ Z) : BddBelow (Set.range (rate E Z)) :=
  ⟨0, by rintro _ ⟨K, rfl⟩; exact (rate_pos (h.pos K)).le⟩

lemma vac_le_rate (h : Chain E Φ Z) (K : ℕ) : vac E Z ≤ rate E Z K := ciInf_le (bddBelow_rate h) K

lemma vac_nonneg (h : Chain E Φ Z) : 0 ≤ vac E Z := le_ciInf fun K => (rate_pos (h.pos K)).le

/-- **The start against one torus of the chain**: `Φ₀ Z₀ ≤ θ · rate K` gives `Φ_K ≤ θ^{W_K}`. -/
theorem deficit_le_of_rate (h : Chain E Φ Z) {θ : ℝ} {K : ℕ} (h0 : Φ 0 * Z 0 ≤ θ * rate E Z K) :
    Φ K ≤ θ ^ BlockRoute.W E K := by
  have hw0 : 0 ≤ Φ 0 * Z 0 := mul_nonneg (h.nonneg 0) (h.pos 0).le
  calc Φ K ≤ (Φ 0 * Z 0) ^ BlockRoute.W E K / Z K := deficit_le h K
    _ ≤ (θ * rate E Z K) ^ BlockRoute.W E K / Z K :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hw0 h0 _) (h.pos K).le
    _ = θ ^ BlockRoute.W E K := by
        rw [mul_pow, rate_pow h.exp_pos (h.pos K), mul_div_assoc, div_self (h.pos K).ne', mul_one]

/-- **The flux sectors below the vacuum give the letter**: `Φ_K ≤ θ^{W_K}` at every `K`. -/
theorem deficit_le_of_below (h : Chain E Φ Z) {θ : ℝ} (hθ : 0 ≤ θ) (h0 : Φ 0 * Z 0 ≤ θ * vac E Z) (K : ℕ) :
    Φ K ≤ θ ^ BlockRoute.W E K :=
  deficit_le_of_rate h (h0.trans (mul_le_mul_of_nonneg_left (vac_le_rate h K) hθ))

theorem letter_of_below (h : Chain E Φ Z) (hb : FluxBelowVacuum E Φ Z) : ChainLetter E Φ Z := by
  obtain ⟨θ, hθ0, hθ1, h0⟩ := hb
  refine ⟨θ, hθ0, hθ1, Eventually.of_forall fun K => ?_⟩
  have hw0 : 0 ≤ Φ 0 * Z 0 := mul_nonneg (h.nonneg 0) (h.pos 0).le
  have h1 : Φ 0 * Z 0 ≤ θ * rate E Z K := h0.trans (mul_le_mul_of_nonneg_left (vac_le_rate h K) hθ0)
  calc (Φ 0 * Z 0) ^ BlockRoute.W E K / Z K ≤ (θ * rate E Z K) ^ BlockRoute.W E K / Z K :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hw0 h1 _) (h.pos K).le
    _ = θ ^ BlockRoute.W E K := by
        rw [mul_pow, rate_pow h.exp_pos (h.pos K), mul_div_assoc, div_self (h.pos K).ne', mul_one]

theorem below_of_letter (h : Chain E Φ Z) (hl : ChainLetter E Φ Z) : FluxBelowVacuum E Φ Z := by
  obtain ⟨θ, hθ0, hθ1, hev⟩ := hl
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev
  set θ' := max θ (1 / 2) with hθ'
  have hθ'0 : 0 < θ' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hθ'1 : θ' < 1 := max_lt hθ1 (by norm_num)
  have hw0 : 0 ≤ Φ 0 * Z 0 := mul_nonneg (h.nonneg 0) (h.pos 0).le
  have key : ∀ K, Φ 0 * Z 0 / θ' ≤ rate E Z K := by
    intro K
    have hb := hK₀ (max K K₀) (le_max_right _ _)
    have hZ := h.pos (max K K₀)
    have hWn := (W_pos' h.exp_pos (max K K₀)).ne'
    rw [div_le_iff₀ hZ] at hb
    have h2 : (Φ 0 * Z 0) ^ BlockRoute.W E (max K K₀) ≤ (θ' * rate E Z (max K K₀)) ^ BlockRoute.W E (max K K₀) :=
      calc (Φ 0 * Z 0) ^ BlockRoute.W E (max K K₀) ≤ θ ^ BlockRoute.W E (max K K₀) * Z (max K K₀) := hb
        _ ≤ θ' ^ BlockRoute.W E (max K K₀) * Z (max K K₀) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hθ0 (le_max_left _ _) _) hZ.le
        _ = (θ' * rate E Z (max K K₀)) ^ BlockRoute.W E (max K K₀) := by rw [mul_pow, rate_pow h.exp_pos hZ]
    have h3 := (pow_le_pow_iff_left₀ hw0 (mul_nonneg hθ'0.le (rate_pos hZ).le) hWn).mp h2
    rw [div_le_iff₀ hθ'0]
    calc Φ 0 * Z 0 ≤ θ' * rate E Z (max K K₀) := h3
      _ ≤ θ' * rate E Z K := mul_le_mul_of_nonneg_left (rate_antitone h (le_max_left _ _)) hθ'0.le
      _ = rate E Z K * θ' := mul_comm _ _
  refine ⟨θ', hθ'0.le, hθ'1, ?_⟩
  have hv : Φ 0 * Z 0 / θ' ≤ vac E Z := le_ciInf key
  rw [div_le_iff₀ hθ'0] at hv
  calc Φ 0 * Z 0 ≤ vac E Z * θ' := hv
    _ = θ' * vac E Z := mul_comm _ _

/-- **The chain gives a letter exactly when the start's flux sectors are below the vacuum.** -/
theorem below_iff_letter (h : Chain E Φ Z) : FluxBelowVacuum E Φ Z ↔ ChainLetter E Φ Z :=
  ⟨letter_of_below h, below_of_letter h⟩

/-- **Sectors, each with its own chain**: `(Σ_{e∈S} w_e(K)) / Z_K ≤ Σ_{e∈S} (w_e(0) / rate K)^{W_K}`. -/
theorem sectors_le {ι : Type*} (S : Finset ι) (w : ι → ℕ → ℝ) (hw0 : ∀ e k, 0 ≤ w e k)
    (hw : ∀ e k, w e (k + 1) ≤ w e k ^ E k) (hE : ∀ k, 1 ≤ E k) {K : ℕ} (hZ : 0 < Z K) :
    (∑ e ∈ S, w e K) / Z K ≤ ∑ e ∈ S, (w e 0 / rate E Z K) ^ BlockRoute.W E K := by
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [div_pow, rate_pow hE hZ]
  exact div_le_div_of_nonneg_right (iterate_le (u := w e) (hw0 e) (hw e) K) hZ.le

/-- **A sum of sectors becomes a maximum**: if every sector of the start is below `θ · rate K`, then
`(Σ_{e∈S} w_e(K)) / Z_K ≤ |S| θ^{W_K}`. -/
theorem sectors_le_card {ι : Type*} (S : Finset ι) (w : ι → ℕ → ℝ) (hw0 : ∀ e k, 0 ≤ w e k)
    (hw : ∀ e k, w e (k + 1) ≤ w e k ^ E k) (hE : ∀ k, 1 ≤ E k) {K : ℕ} (hZ : 0 < Z K) {θ : ℝ}
    (h0 : ∀ e ∈ S, w e 0 ≤ θ * rate E Z K) :
    (∑ e ∈ S, w e K) / Z K ≤ S.card * θ ^ BlockRoute.W E K := by
  refine (sectors_le S w hw0 hw hE hZ).trans ?_
  have hr := rate_pos (E := E) hZ
  calc ∑ e ∈ S, (w e 0 / rate E Z K) ^ BlockRoute.W E K ≤ ∑ _e ∈ S, θ ^ BlockRoute.W E K :=
        Finset.sum_le_sum fun e he => pow_le_pow_left₀ (div_nonneg (hw0 e 0) hr.le)
          ((div_le_iff₀ hr).mpr (by linarith [h0 e he, mul_comm θ (rate E Z K)])) _
    _ = S.card * θ ^ BlockRoute.W E K := by rw [Finset.sum_const, nsmul_eq_mul]

end Chain

/-! ## 3. On the torus with four periods -/

section Torus

open YM YM.Lattice YM.Slice YangMills.TorusLattice YangMills.TorusTwist YangMills.VortexBlock

variable {G : Gauge} {a : Axis} {q : ℕ} [NeZero q] {z : G.El}

/-- **The time chain on their blocks**: winding the period along `a` by `b_k` at each step, the vortex deficit and
the partition function of the torus form a chain with `E_k = b_k`. -/
theorem timeChain {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i : Flat a)
    (x : ℕ → Axis → Side) (B : ℕ → ℕ) (hB : ∀ k, 1 ≤ B k) (hrest : ∀ k, rest a (x (k + 1)) = rest a (x k))
    (hper : ∀ k, (((x (k + 1)) a : ℕ+) : ℕ) = B k * (((x k) a : ℕ+) : ℕ)) :
    Chain B (fun k => xvortexDeficit (q := q) (G := G) (x := x k) a β z i (-1)) (fun k => boxZ G (x k) β) where
  exp_pos := hB
  pos k := boxZ_pos a hβ (x k)
  nonneg k := xvortexDeficit_nonneg hβ hz hzq i (-1) (period_succ (x k) a)
  step k := step_of_le (boxZ_pos a hβ (x (k + 1)))
    (xvortexDeficit_mul_a hβ hz hzq i (x k) (x (k + 1)) (hrest k) (hB k) (period_succ (x k) a)
      (by rw [hper k, period_succ (x k) a]))
  sub k := boxZ_mul_le a hβ (x k) (x (k + 1)) (hrest k) (hB k) (hper k)

lemma W_sq (B : ℕ → ℕ) (K : ℕ) : BlockRoute.W (fun k => B k ^ 2) K = BlockRoute.W B K ^ 2 := by
  simp only [BlockRoute.W, Finset.prod_pow]

/-- **The area chain on their blocks**: winding `i` by `b_k` (to `y_k`) and then `a` by `b_k` (to `x_{k+1}`), the
vortex deficit and the partition function form a chain with `E_k = b_k²`. -/
theorem areaChain {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i : Flat a)
    (x y : ℕ → Axis → Side) (B : ℕ → ℕ) (hB : ∀ k, 1 ≤ B k)
    (h1 : ∀ k, rest i.val (y k) = rest i.val (x k))
    (h1p : ∀ k, (((y k) i.val : ℕ+) : ℕ) = B k * (((x k) i.val : ℕ+) : ℕ))
    (h2 : ∀ k, rest a (x (k + 1)) = rest a (y k))
    (h2p : ∀ k, (((x (k + 1)) a : ℕ+) : ℕ) = B k * (((y k) a : ℕ+) : ℕ)) :
    Chain (fun k => B k ^ 2) (fun k => xvortexDeficit (q := q) (G := G) (x := x k) a β z i (-1))
      (fun k => boxZ G (x k) β) where
  exp_pos k := Nat.one_le_pow _ _ (hB k)
  pos k := boxZ_pos a hβ (x k)
  nonneg k := xvortexDeficit_nonneg hβ hz hzq i (-1) (period_succ (x k) a)
  step k := by
    have hi := step_of_le (boxZ_pos a hβ (y k))
      (xvortexDeficit_mul_i hβ hz hzq i (x k) (y k) (h1 k) (hB k) (period_succ (x k) i.val)
        (by rw [h1p k, period_succ (x k) i.val]))
    have ha := step_of_le (boxZ_pos a hβ (x (k + 1)))
      (xvortexDeficit_mul_a hβ hz hzq i (y k) (x (k + 1)) (h2 k) (hB k) (period_succ (y k) a)
        (by rw [h2p k, period_succ (y k) a]))
    have hy0 : 0 ≤ xvortexDeficit (q := q) (G := G) (x := y k) a β z i (-1) * boxZ G (y k) β :=
      mul_nonneg (xvortexDeficit_nonneg hβ hz hzq i (-1) (period_succ (y k) a)) (boxZ_pos a hβ (y k)).le
    calc _ ≤ _ := ha
      _ ≤ _ := pow_le_pow_left₀ hy0 hi _
      _ = _ := by rw [← pow_mul, sq]
  sub k := by
    have hi := boxZ_mul_le (G := G) i.val hβ (x k) (y k) (h1 k) (hB k) (h1p k)
    have ha := boxZ_mul_le (G := G) a hβ (y k) (x (k + 1)) (h2 k) (hB k) (h2p k)
    calc boxZ G (x (k + 1)) β ≤ boxZ G (y k) β ^ B k := ha
      _ ≤ (boxZ G (x k) β ^ B k) ^ B k := pow_le_pow_left₀ (boxZ_pos a hβ (y k)).le hi _
      _ = boxZ G (x k) β ^ (B k ^ 2) := by rw [← pow_mul, sq]

/-- One step of `TorusTwist.xvortexDeficit_chain`: the intermediate torus cancels,
`(Z_x² / Z_y)² · (Z_y² / Z_{x'}) = Z_x⁴ / Z_{x'}`. -/
lemma area_factor_eq {Zx Zy Zx' : ℝ} (hy : 0 < Zy) (hx' : 0 < Zx') :
    (Zx ^ 2 / Zy) ^ 2 * (Zy ^ 2 / Zx') = Zx ^ 4 / Zx' := by
  field_simp

/-- **The bound of `TorusTwist.xvortexDeficit_chain` telescopes** to the flux weight of the start torus:
`Φ₀^{4^K} ∏_k R_k^{4^{K−1−k}} = (Φ₀ Z(x₀))^{4^K} / Z(x_K)`. -/
theorem xvortexDeficit_chain_eq {β : ℝ} (hβ : 0 ≤ β) (x y : ℕ → Axis → Side) (Φ₀ : ℝ) (K : ℕ) :
    Φ₀ ^ (4 ^ K) * ∏ k ∈ Finset.range K, ((boxZ G (x k) β ^ 2 / boxZ G (y k) β) ^ 2
        * (boxZ G (y k) β ^ 2 / boxZ G (x (k + 1)) β)) ^ (4 ^ (K - 1 - k))
      = (Φ₀ * boxZ G (x 0) β) ^ (4 ^ K) / boxZ G (x K) β := by
  have hp : ∀ w : Axis → Side, 0 < boxZ G w β := fun w => boxZ_pos YM.timeAxis hβ w
  rw [Finset.prod_congr rfl fun k _ => by rw [area_factor_eq (hp (y k)) (hp (x (k + 1)))],
    prod_telescope 4 (fun k => boxZ G (x k) β) (fun k => hp (x k)) K, mul_pow, mul_div_assoc]

/-- **The area chain of `TorusTwist`, telescoped**: `Φ(x_K) ≤ (Φ(x₀) Z(x₀))^{4^K} / Z(x_K)`. -/
theorem xvortexDeficit_chain_telescoped {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i : Flat a) (x y : ℕ → Axis → Side)
    (h1 : ∀ k, rest i.val (y k) = rest i.val (x k)) (h2 : ∀ k, rest a (x (k + 1)) = rest a (y k))
    (N M : ℕ → ℕ) (hN : ∀ k, (((x k) i.val : ℕ+) : ℕ) = N k + 1)
    (hN' : ∀ k, (((y k) i.val : ℕ+) : ℕ) = 2 * (N k + 1))
    (hM : ∀ k, (((y k) a : ℕ+) : ℕ) = M k + 1) (hM' : ∀ k, (((x (k + 1)) a : ℕ+) : ℕ) = 2 * (M k + 1))
    (hx0 : ∀ k, ∃ P, (((x k) a : ℕ+) : ℕ) = P + 1) (K : ℕ) :
    xvortexDeficit (q := q) (G := G) (x := x K) a β z i (-1)
      ≤ (xvortexDeficit (q := q) (G := G) (x := x 0) a β z i (-1) * boxZ G (x 0) β) ^ (4 ^ K)
        / boxZ G (x K) β :=
  (xvortexDeficit_chain hβ hz hzq i x y h1 h2 N M hN hN' hM hM' hx0 K).trans_eq
    (xvortexDeficit_chain_eq hβ x y _ K)

end Torus

/-! ## 4. The door: the area start along the family gives the vortex area law -/

section Door

open YM YM.Lattice YM.Wilson YM.Slice YangMills.TorusLattice YangMills.TorusTwist YangMills.VortexBlock
open YangMills.VortexDecay

/-- **The torus of the area chain**: period `ca` along `a`, `ci` along `i`, `m` along the two other directions. -/
def crossTorus (a i : Axis) (m ci ca : Side) : Axis → Side := fun d => if d = a then ca else if d = i then ci else m

lemma crossTorus_a (a i : Axis) (m ci ca : Side) : crossTorus a i m ci ca a = ca := by simp [crossTorus]

lemma crossTorus_i {a i : Axis} (h : i ≠ a) (m ci ca : Side) : crossTorus a i m ci ca i = ci := by
  simp [crossTorus, h]

lemma rest_crossTorus_i (a i : Axis) (m ci ci' ca : Side) :
    rest i (crossTorus a i m ci' ca) = rest i (crossTorus a i m ci ca) := by
  funext e
  have he : e.val ≠ i := e.property
  simp [rest, crossTorus, he]

lemma rest_crossTorus_a (a i : Axis) (m ci ca ca' : Side) :
    rest a (crossTorus a i m ci ca') = rest a (crossTorus a i m ci ca) := by
  funext e
  have he : e.val ≠ a := e.property
  simp [rest, crossTorus, he]

lemma crossTorus_cube (a i : Axis) (m : Side) : crossTorus a i m m m = fun _ => m := by
  funext d
  unfold crossTorus
  split_ifs <;> rfl

variable {g : GaugeGroup}

/-- **The area start along the family (open).** A tension `ρ > 0` and, at all large lattices of the order, on the
family's torus and on its double (side `m`), a chain of cross-sections `c_{k+1} = b_k c_k` up to `c_K = m` whose start
torus `crossTorus m c₀ c₀` (the sheet held at `m`) has its flux weight `Φ Z` below `e^{−ρ (a c₀)²}` times the rate of
the cube `m`, `Z(m)^{1/W_K²}`: the start's letter once per plaquette of its cross-section. -/
def FamilyAreaStart (C : YM.Family g.core) (o : YM.Extraction.Order) (D : CentreData g) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ x in o.fuse, ∀ m : Side, (m = C.side x.1 x.2 ∨ m = 2 * C.side x.1 x.2) →
    ∃ (K : ℕ) (c B : ℕ → Side), (∀ k, c (k + 1) = B k * c k) ∧ c K = m ∧
      xvortexDeficit (q := D.q + 1) (G := g.core) (x := crossTorus D.a D.i.val m (c 0) (c 0)) D.a
          (C.beta x.1 x.2) D.z D.i (-1)
        * boxZ g.core (crossTorus D.a D.i.val m (c 0) (c 0)) (C.beta x.1 x.2)
        ≤ Real.exp (-(ρ * (C.S.a x.1 * ((c 0 : ℕ+) : ℕ)) ^ 2))
          * boxZ g.core (fun _ => m) (C.beta x.1 x.2)
            ^ ((BlockRoute.W (fun k => ((B k : ℕ+) : ℕ) ^ 2) K : ℝ)⁻¹)

/-- **The door: the area start gives the vortex area law.** For scalar centre data in the time axis,
`FamilyAreaStart` gives `VortexDecay.VortexArea`: at every sheet, on the family's torus and on its double,
`Φ ≤ e^{−ρ L²}`. -/
theorem vortexArea_of_areaStart (C : YM.Family g.core) (hm : C.Makes) (o : YM.Extraction.Order) (D : CentreData g)
    (hDa : D.a = timeAxis) {ω : ℂ} (hz : IsScalar D.z ω) (hωq : ω ^ (D.q + 1) = 1)
    (h : FamilyAreaStart C o D) : VortexArea C o D := by
  cases D with
  | mk a i q z hc hord =>
  dsimp only at hDa hz hωq h ⊢
  subst hDa
  obtain ⟨ρ, hρ, hev⟩ := h
  refine ⟨ρ, 1, hρ, one_pos, ?_⟩
  filter_upwards [hev] with x hx
  have hβ : 0 ≤ C.beta x.1 x.2 := TimeDefectRoute.beta_nonneg hm x.1 x.2
  set β := C.beta x.1 x.2 with hβdef
  have hia : i.val ≠ timeAxis := i.property
  have ha0 : 0 < C.S.a x.1 := C.S.a_pos x.1
  -- the chain to each of the two cubes
  have hcube : ∀ m : Side, (m = C.side x.1 x.2 ∨ m = 2 * C.side x.1 x.2) →
      xvortexDeficit (q := q + 1) (G := g.core) (x := fun _ => m) timeAxis β z i (-1)
        ≤ Real.exp (-(ρ * physSide C x ^ 2)) := by
    intro m hmm
    obtain ⟨K, c, B, hcs, hcK, h0⟩ := hx m hmm
    set xs : ℕ → Axis → Side := fun k => crossTorus timeAxis i.val m (c k) (c k) with hxs
    set ys : ℕ → Axis → Side := fun k => crossTorus timeAxis i.val m (c (k + 1)) (c k) with hys
    have hcoe : ∀ k, ((c (k + 1) : ℕ+) : ℕ) = ((B k : ℕ+) : ℕ) * ((c k : ℕ+) : ℕ) := fun k => by
      rw [hcs k, PNat.mul_coe]
    have hch := areaChain (q := q + 1) (G := g.core) hβ hc hord i xs ys (fun k => ((B k : ℕ+) : ℕ))
      (fun k => (B k).pos)
      (fun k => rest_crossTorus_i _ _ _ _ _ _)
      (fun k => by simp only [hxs, hys, crossTorus_i hia]; exact hcoe k)
      (fun k => rest_crossTorus_a _ _ _ _ _ _)
      (fun k => by simp only [hxs, hys, crossTorus_a]; exact hcoe k)
    have hxK : xs K = fun _ => m := by simp only [hxs, hcK, crossTorus_cube]
    have hrate : rate (fun k => ((B k : ℕ+) : ℕ) ^ 2) (fun k => boxZ g.core (xs k) β) K
        = boxZ g.core (fun _ => m) β ^ ((BlockRoute.W (fun k => ((B k : ℕ+) : ℕ) ^ 2) K : ℝ)⁻¹) := by
      show boxZ g.core (xs K) β ^ _ = _
      rw [hxK]
    have hK := deficit_le_of_rate hch (K := K) (by rw [hrate]; exact h0)
    have key : ∀ (w : Axis → Side) (t : ℝ), w = (fun _ => m) →
        xvortexDeficit (q := q + 1) (G := g.core) (x := w) timeAxis β z i (-1) ≤ t →
        xvortexDeficit (q := q + 1) (G := g.core) (x := fun _ => m) timeAxis β z i (-1) ≤ t := by
      intro w t hw ht
      subst hw
      exact ht
    refine (key (xs K) _ hxK hK).trans ?_
    -- `e^{−ρ (a c₀)²} ^ {W²} = e^{−ρ (a m)²} ≤ e^{−ρ (a n)²}`
    rw [W_sq, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hm : ((m : ℕ+) : ℕ) = BlockRoute.W (fun k => ((B k : ℕ+) : ℕ)) K * ((c 0 : ℕ+) : ℕ) := by
      rw [← hcK]
      exact cube_side_eq c B hcs K
    have hside : ((C.side x.1 x.2 : ℕ+) : ℝ) ≤ ((m : ℕ+) : ℝ) := by
      rcases hmm with rfl | rfl
      · exact le_rfl
      · rw [PNat.mul_coe]
        push_cast
        have := (C.side x.1 x.2).pos
        have h1 : (1 : ℝ) ≤ ((C.side x.1 x.2 : ℕ+) : ℝ) := by exact_mod_cast this
        linarith
    have hmR : ((m : ℕ+) : ℝ) = (BlockRoute.W (fun k => ((B k : ℕ+) : ℕ)) K : ℝ) * ((c 0 : ℕ+) : ℝ) := by
      exact_mod_cast hm
    have hphys : physSide C x ^ 2 ≤ (C.S.a x.1 * ((m : ℕ+) : ℝ)) ^ 2 := by
      unfold physSide
      have hs0 : (0 : ℝ) ≤ ((C.side x.1 x.2 : ℕ+) : ℝ) := Nat.cast_nonneg _
      exact pow_le_pow_left₀ (mul_nonneg ha0.le hs0) (mul_le_mul_of_nonneg_left hside ha0.le) 2
    rw [hmR] at hphys
    push_cast
    nlinarith [hphys, hρ]
  -- their vortex deficit at every sheet is the cube's at `−1`
  have hthem : ∀ (n : Side), (n = C.side x.1 x.2 ∨ n = 2 * C.side x.1 x.2) → ∀ s : Per n,
      phiAt (⟨timeAxis, i, q, z, hc, hord⟩ : CentreData g) n β s ≤ 1 * Real.exp (-(ρ * physSide C x ^ 2)) := by
    intro n hn s
    unfold phiAt
    dsimp only
    rw [deficit_eq_vortexDeficit, one_mul,
      vortexDeficit_sheet_indep (l := n) β hz hωq (i := i.val) i.property s (-1),
      ← xvortexDeficit_cube hβ hc hord n i]
    exact hcube n hn
  intro s₁ s₂
  exact ⟨hthem _ (Or.inl rfl) s₁, hthem _ (Or.inr rfl) s₂⟩

/-- **The area start along the family gives the area law of every Wilson rectangle**
(`WilsonAreaLaw.familyWilsonArea_of_vortexArea`). -/
theorem familyWilsonArea_of_areaStart (C : YM.Family g.core) (hm : C.Makes) (o : YM.Extraction.Order)
    (D : CentreData g) (hDa : D.a = timeAxis) {ω : ℂ} (hz : IsScalar D.z ω)
    (hωχ : ω = FluxSectors.chi (D.q + 1) 1) (hq : 1 ≤ D.q) (h : FamilyAreaStart C o D) :
    WilsonAreaLaw.FamilyWilsonArea C o D.i.val :=
  WilsonAreaLaw.familyWilsonArea_of_vortexArea C o D hDa hz hωχ hq
    (vortexArea_of_areaStart C hm o D hDa hz (KanazawaTheorem2.pow_q_of_chi hωχ) h)

/-- **The area start and the no-flux half along every family (open)**, with scalar centre data in the time axis. -/
def FamilyAreaStartHalves : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∃ (D : CentreData g) (ω : ℂ), D.a = timeAxis ∧ IsScalar D.z ω ∧ ω ^ (D.q + 1) = 1 ∧
        FamilyAreaStart C o D ∧ NoFluxDecay C o D

/-- **The door: the area start and the no-flux half give the terminal** (`vortexArea_of_areaStart`,
`VortexDecay.jointExistenceWithGap_of_halves`). -/
theorem jointExistenceWithGap_of_areaStart (h : FamilyAreaStartHalves) : JointExistenceWithGap :=
  jointExistenceWithGap_of_halves fun g hg C hm o S F => by
    obtain ⟨D, ω, hDa, hz, hωq, hA, hN⟩ := h g hg C hm o S F
    exact ⟨D, vortexArea_of_areaStart C hm o D hDa hz hωq hA, hN⟩

end Door

end YangMills.FluxTelescope
