import YMGap.BoxWinding

/-!
# The change of factor (2026-11-18)

Tom, 2026-11-18, to "Work on the change of factor between blocks next?": "Yes, work on it".

`BoxWinding.lean` is the box recursion for one factor `b`. Their lattices grow by blocks that change with the level,
so the recursion has to pass from one factor to the next at a box. `BoxWinding.exchange` is the identity for it,
and iterating it leaves a remainder that vanishes when the free-energy density does not depend on the sequence of
boxes. This file proves that, and the change of factor.

## What is needed, and where it comes from

`L x` is the logarithm of the partition function of the torus with periods `x`. Two more properties than the
positivity, both true of a trace `Z(N) = Σ λᵢᴺ` with `0 ≤ λᵢ` and `Z ≤ 1`:

* `L ≤ 0`;
* **subadditive in each direction**: `L (x with period N + M) ≤ L (x with period N) + L (x with period M)`
  (`Z(N + M) ≤ Z(N) Z(M)`).

And a bound below, `L x ≥ −c · vol x`.

## What is here

* `tile_one`, **`tile`**: a box `x` is tiled by copies of a box `y`: `L x ≤ (∏ᵢ ⌊xᵢ/yᵢ⌋) · L y`. The remainders
  cost nothing, because `L ≤ 0`.
* **`dens_le`**: so the density `L/vol` at `x` is at most the density at `y` plus `c Σᵢ yᵢ/xᵢ`: along any sequence
  of boxes whose periods all grow, the density tends to its infimum. This is the existence of the free-energy
  density, independent of the sequence.
* `dens_pow_le`: along the powers of a factor, `bᴷ y⁰`.
* **`change_of_factor`**, **`nd_change_of_factor`**: for `b ≥ 2` with the positivity of `BoxWinding`, a positive
  box `y` whose box defect per copy is below the threshold of `b` (`nd b L y ≤ θ(b)`, `BoxWinding.theta`), and
  every factor `c ≥ 1`:

  `Δc y ≤ 2 (c/b)^d Δb y`, that is `nd c L y ≤ 2 nd b L y`.

  The box defect of any factor is controlled by the box defect of one. Per copy both are, up to the factor two,
  the distance `L y − vol y · f` of the box from the free-energy density `f`.

## What it does not give by itself

The recursion along changing blocks is in `TorusFactor.lean`, with the inputs on their lattice.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.FactorChange

open Finset YangMills.BoxWinding

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The volume of a box. -/
def vol (x : ι → ℕ) : ℝ := ∏ i, (x i : ℝ)

/-- A box with every period positive. -/
def Pos (x : ι → ℕ) : Prop := ∀ i, 0 < x i

/-- The density `L / vol`. -/
def dens (L : (ι → ℕ) → ℝ) (x : ι → ℕ) : ℝ := L x / vol x

/-- The box with every period multiplied by `m`. -/
def scal (m : ℕ) (x : ι → ℕ) : ι → ℕ := fun j => m * x j

lemma vol_pos {x : ι → ℕ} (hx : Pos x) : 0 < vol x :=
  Finset.prod_pos fun i _ => by exact_mod_cast hx i

lemma vol_scal (m : ℕ) (x : ι → ℕ) : vol (scal m x) = (m : ℝ) ^ Fintype.card ι * vol x := by
  unfold vol scal
  push_cast
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

lemma pos_scal {m : ℕ} (hm : 0 < m) {x : ι → ℕ} (hx : Pos x) : Pos (scal m x) :=
  fun i => Nat.mul_pos hm (hx i)

lemma scal_scal (m k : ℕ) (x : ι → ℕ) : scal m (scal k x) = scal (m * k) x := by
  funext j; unfold scal; ring

lemma scal_one (x : ι → ℕ) : scal 1 x = x := by
  funext j; unfold scal; ring

/-- **The two properties of a trace.** `L ≤ 0`, and `L` is subadditive in the period of each direction. -/
structure Subadd (L : (ι → ℕ) → ℝ) : Prop where
  nonpos : ∀ x, L x ≤ 0
  sub : ∀ i x N M, L (Function.update x i (N + M)) ≤ L (Function.update x i N) + L (Function.update x i M)

variable {L : (ι → ℕ) → ℝ}

/-- `q` copies along one direction. -/
lemma sub_mul (h : Subadd L) (i : ι) (x : ι → ℕ) (m q : ℕ) :
    L (Function.update x i (q * m)) ≤ q * L (Function.update x i m) := by
  induction q with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    exact h.nonpos _
  | succ q ih =>
    have e : (q + 1) * m = q * m + m := by ring
    rw [e]
    have := h.sub i x (q * m) m
    push_cast
    linarith

/-- **Tiling one direction**: `L x ≤ ⌊xᵢ/m⌋ · L (x with period m)`. -/
lemma tile_one (h : Subadd L) (i : ι) (x : ι → ℕ) (m : ℕ) :
    L x ≤ ((x i / m : ℕ) : ℝ) * L (Function.update x i m) := by
  have e : x i = (x i / m) * m + x i % m := by
    rw [mul_comm]; exact (Nat.div_add_mod (x i) m).symm
  have h1 : L x = L (Function.update x i ((x i / m) * m + x i % m)) := by
    rw [← e, Function.update_eq_self]
  rw [h1]
  have h2 := h.sub i x ((x i / m) * m) (x i % m)
  have h3 := sub_mul h i x m (x i / m)
  have h4 := h.nonpos (Function.update x i (x i % m))
  linarith

/-- The box `x` with the periods of the directions in `S` replaced by those of `y`. -/
def repl (S : Finset ι) (x y : ι → ℕ) : ι → ℕ := fun j => if j ∈ S then y j else x j

lemma tile_set (h : Subadd L) (y : ι → ℕ) (S : Finset ι) :
    ∀ x, L x ≤ (∏ i ∈ S, ((x i / y i : ℕ) : ℝ)) * L (repl S x y) := by
  induction S using Finset.induction_on with
  | empty =>
    intro x
    have e : repl ∅ x y = x := by funext j; simp [repl]
    rw [e]; simp
  | insert i R hi ih =>
    intro x
    have h1 := tile_one h i x (y i)
    have h2 := ih (Function.update x i (y i))
    have e1 : repl R (Function.update x i (y i)) y = repl (insert i R) x y := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [repl, hi]
      · simp [repl, hj]
    have e2 : ∏ j ∈ R, ((Function.update x i (y i) j / y j : ℕ) : ℝ) = ∏ j ∈ R, ((x j / y j : ℕ) : ℝ) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := fun e => hi (e ▸ hj)
      rw [Function.update_of_ne hne]
    rw [e1, e2] at h2
    rw [Finset.prod_insert hi]
    have hq : (0 : ℝ) ≤ ((x i / y i : ℕ) : ℝ) := Nat.cast_nonneg _
    have h3 := mul_le_mul_of_nonneg_left h2 hq
    calc L x ≤ ((x i / y i : ℕ) : ℝ) * L (Function.update x i (y i)) := h1
      _ ≤ ((x i / y i : ℕ) : ℝ) * ((∏ j ∈ R, ((x j / y j : ℕ) : ℝ)) * L (repl (insert i R) x y)) := h3
      _ = ((x i / y i : ℕ) : ℝ) * (∏ j ∈ R, ((x j / y j : ℕ) : ℝ)) * L (repl (insert i R) x y) := by ring

/-- **A box is tiled by copies of another**: `L x ≤ (∏ᵢ ⌊xᵢ/yᵢ⌋) · L y`. -/
theorem tile (h : Subadd L) (x y : ι → ℕ) : L x ≤ (∏ i, ((x i / y i : ℕ) : ℝ)) * L y := by
  have := tile_set h y univ x
  have e : repl univ x y = y := by funext j; simp [repl]
  rwa [e] at this

/-- `1 − ∏ rᵢ ≤ Σ (1 − rᵢ)` for `rᵢ ∈ [0, 1]`. -/
lemma one_sub_prod_le (S : Finset ι) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) :
    1 - ∏ i ∈ S, r i ≤ ∑ i ∈ S, (1 - r i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i R hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hP0 : 0 ≤ ∏ j ∈ R, r j := Finset.prod_nonneg fun j _ => (hr j).1
    have hP1 : ∏ j ∈ R, r j ≤ 1 := Finset.prod_le_one (fun j _ => (hr j).1) fun j _ => (hr j).2
    have := (hr i).1
    have := (hr i).2
    nlinarith

/-- **The density at a box is at most the density at any other, up to the remainders.** For positive `x`, `y`
and `L ≥ −c vol`: `dens x ≤ dens y + c Σᵢ yᵢ/xᵢ`. -/
theorem dens_le (h : Subadd L) {c : ℝ} (hc : 0 ≤ c) (hlow : ∀ x, -c * vol x ≤ L x)
    {x y : ι → ℕ} (hx : Pos x) (hy : Pos y) :
    dens L x ≤ dens L y + c * ∑ i, (y i : ℝ) / (x i : ℝ) := by
  have hvx := vol_pos hx
  have hvy := vol_pos hy
  set r : ι → ℝ := fun i => ((x i / y i : ℕ) : ℝ) * (y i : ℝ) / (x i : ℝ) with hr
  have hxi : ∀ i, (0 : ℝ) < (x i : ℝ) := fun i => by exact_mod_cast hx i
  have hyi : ∀ i, (0 : ℝ) < (y i : ℝ) := fun i => by exact_mod_cast hy i
  have hr01 : ∀ i, 0 ≤ r i ∧ r i ≤ 1 := by
    intro i
    constructor
    · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hyi i).le) (hxi i).le
    · rw [hr]
      simp only
      rw [div_le_one (hxi i)]
      have : (x i / y i) * y i ≤ x i := Nat.div_mul_le_self _ _
      exact_mod_cast this
  have hr1 : ∀ i, 1 - r i ≤ (y i : ℝ) / (x i : ℝ) := by
    intro i
    rw [hr]
    simp only
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (hxi i), one_mul]
    have h1 : x i < (x i / y i) * y i + y i := by
      have := Nat.lt_div_mul_add (a := x i) (hy i)
      linarith [this]
    have h2 : ((x i : ℕ) : ℝ) ≤ (((x i / y i) * y i + y i : ℕ) : ℝ) := by exact_mod_cast h1.le
    push_cast at h2
    linarith
  -- `ρ = ∏ rᵢ = Q vol y / vol x`
  have hρ : ∏ i, r i = (∏ i, ((x i / y i : ℕ) : ℝ)) * vol y / vol x := by
    unfold vol
    rw [hr, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  have hρ0 : 0 ≤ ∏ i, r i := Finset.prod_nonneg fun i _ => (hr01 i).1
  have hρ1 : ∏ i, r i ≤ 1 := Finset.prod_le_one (fun i _ => (hr01 i).1) fun i _ => (hr01 i).2
  have h1ρ : 1 - ∏ i, r i ≤ ∑ i, (y i : ℝ) / (x i : ℝ) :=
    (one_sub_prod_le univ r hr01).trans (Finset.sum_le_sum fun i _ => hr1 i)
  -- `dens x ≤ ρ dens y`
  have ht := tile h x y
  have hd : dens L x ≤ (∏ i, r i) * dens L y := by
    unfold dens
    rw [hρ, div_le_iff₀ hvx]
    have e : (∏ i, ((x i / y i : ℕ) : ℝ)) * vol y / vol x * (L y / vol y) * vol x
        = (∏ i, ((x i / y i : ℕ) : ℝ)) * L y := by
      field_simp
    rw [e]
    exact ht
  -- `dens y ∈ [−c, 0]`
  have hy0 : dens L y ≤ 0 := div_nonpos_of_nonpos_of_nonneg (h.nonpos y) hvy.le
  have hyc : -c ≤ dens L y := by
    unfold dens
    rw [le_div_iff₀ hvy]
    exact hlow y
  have hsum0 : 0 ≤ ∑ i, (y i : ℝ) / (x i : ℝ) :=
    Finset.sum_nonneg fun i _ => div_nonneg (hyi i).le (hxi i).le
  nlinarith

/-- **Along the powers of a factor the density comes down to the density of any box.** -/
theorem dens_pow_le (h : Subadd L) {c : ℝ} (hc : 0 ≤ c) (hlow : ∀ x, -c * vol x ≤ L x)
    {b : ℕ} (hb : 2 ≤ b) {y0 y : ι → ℕ} (hy0 : Pos y0) (hy : Pos y) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ K, K₀ ≤ K → dens L (scal (b ^ K) y0) ≤ dens L y + ε := by
  set T : ℝ := c * ∑ i, (y i : ℝ) with hT
  have hT0 : 0 ≤ T := mul_nonneg hc (Finset.sum_nonneg fun i _ => Nat.cast_nonneg _)
  obtain ⟨K₀, hK₀⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / (T + 1) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨K₀, fun K hK => ?_⟩
  have hbK : 0 < b ^ K := Nat.pos_of_ne_zero (by positivity)
  have hd := dens_le h hc hlow (pos_scal hbK hy0) hy
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  -- each remainder is at most `yᵢ (1/2)^K`
  have hterm : ∀ i, (y i : ℝ) / ((scal (b ^ K) y0 i : ℕ) : ℝ) ≤ (y i : ℝ) * (1 / 2 : ℝ) ^ K := by
    intro i
    have h1 : (1 : ℝ) ≤ (y0 i : ℝ) := by exact_mod_cast hy0 i
    have h2 : (2 : ℝ) ^ K ≤ (b : ℝ) ^ K := pow_le_pow_left₀ (by norm_num) hbR K
    have h3 : (2 : ℝ) ^ K ≤ ((scal (b ^ K) y0 i : ℕ) : ℝ) := by
      unfold scal
      push_cast
      have h5 : (0 : ℝ) < (b : ℝ) ^ K := by positivity
      nlinarith
    have h4 : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    rw [div_le_iff₀ (lt_of_lt_of_le h4 h3)]
    have e : (1 / 2 : ℝ) ^ K = 1 / (2 : ℝ) ^ K := by rw [one_div, inv_pow, one_div]
    rw [e]
    have hy0' : (0 : ℝ) ≤ (y i : ℝ) := Nat.cast_nonneg _
    have : (y i : ℝ) * (1 / (2 : ℝ) ^ K) * (2 : ℝ) ^ K = (y i : ℝ) := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg hy0' (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ K))]
  have hsum : ∑ i, (y i : ℝ) / ((scal (b ^ K) y0 i : ℕ) : ℝ) ≤ (∑ i, (y i : ℝ)) * (1 / 2 : ℝ) ^ K := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hterm i
  have hpow : (1 / 2 : ℝ) ^ K ≤ (1 / 2 : ℝ) ^ K₀ :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hK
  have hfin : c * ∑ i, (y i : ℝ) / ((scal (b ^ K) y0 i : ℕ) : ℝ) ≤ ε := by
    have h1 : c * ∑ i, (y i : ℝ) / ((scal (b ^ K) y0 i : ℕ) : ℝ) ≤ T * (1 / 2 : ℝ) ^ K := by
      have := mul_le_mul_of_nonneg_left hsum hc
      rw [hT]
      linarith
    have h2 : T * (1 / 2 : ℝ) ^ K ≤ T * (1 / 2 : ℝ) ^ K₀ := mul_le_mul_of_nonneg_left hpow hT0
    have h3 : (T + 1) * (1 / 2 : ℝ) ^ K₀ < ε := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < T + 1)).mp hK₀
      linarith
    have h4 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K₀ := by positivity
    nlinarith
  linarith

/-! ### The change of factor -/

lemma deltab_scal (c : ℕ) (L : (ι → ℕ) → ℝ) (z : ι → ℕ) :
    Δb c L z = (c : ℝ) ^ Fintype.card ι * L z - L (scal c z) := deltab_eq c L z

/-- The box defect as a difference of densities. -/
lemma deltab_dens {c : ℕ} (hc : 0 < c) {z : ι → ℕ} (hz : Pos z) :
    Δb c L z = (c : ℝ) ^ Fintype.card ι * vol z * (dens L z - dens L (scal c z)) := by
  have hvz := vol_pos hz
  have hvc := vol_pos (pos_scal hc hz)
  rw [deltab_scal]
  unfold dens
  rw [vol_scal] at hvc ⊢
  field_simp

/-- **The change of factor.** For `b ≥ 2` with the positivity, a positive box `y` whose box defect per copy is
below the threshold of `b`, `nd b L y ≤ θ(b)`, and every factor `c ≥ 1`: `Δc y ≤ 2 (c/b)^d Δb y`. -/
theorem change_of_factor [Nonempty ι] (h : Subadd L) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hlow : ∀ x, -c₀ * vol x ≤ L x) {b : ℕ} (hb : 2 ≤ b) (hW : WindPositivity b L) {c : ℕ} (hc : 1 ≤ c)
    {y : ι → ℕ} (hy : Pos y) (hΔ : nd b L y ≤ theta (Fintype.card ι) b) :
    Δb c L y ≤ 2 * ((c : ℝ) / (b : ℝ)) ^ Fintype.card ι * Δb b L y := by
  set d := Fintype.card ι with hd
  have hd1 : 1 ≤ d := Fintype.card_pos
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb0 : 0 < b := by omega
  have hcR : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  set Bd : ℝ := (b : ℝ) ^ d with hBd
  have hBd2 : (2 : ℝ) ≤ Bd := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ (b : ℝ) ^ 1 := by simpa using hbR
      _ ≤ (b : ℝ) ^ d := pow_le_pow_right₀ (by linarith) hd1
  have hBd0 : 0 < Bd := by linarith
  set Cd : ℝ := (c : ℝ) ^ d with hCd
  have hCd0 : 0 < Cd := by positivity
  set a : ℕ → ℝ := fun k => Δb b L (scal (b ^ k) y) with ha
  have ha0 : ∀ k, 0 ≤ a k := fun k => deltab_nonneg hW _
  have ea : ∀ k, a k = Bd * nd b L (scal (b ^ k) y) := fun k => deltab_eq_nd hb0 _
  -- (a) the defects along the powers of `b` decrease and stay below the threshold
  have hmono : ∀ k, a k ≤ a 0 ∧ nd b L (scal (b ^ k) y) ≤ theta d b := by
    intro k
    induction k with
    | zero =>
      refine ⟨le_rfl, ?_⟩
      simp only [pow_zero, scal_one]
      exact hΔ
    | succ k ih =>
      obtain ⟨h1, h2⟩ := nd_wind_mono hb hW (scal (b ^ k) y) ih.2
      have e : (fun j => b * scal (b ^ k) y j) = scal (b ^ (k + 1)) y := by
        funext j; unfold scal; ring
      rw [e] at h1 h2
      refine ⟨?_, h2⟩
      have h3 := mul_le_mul_of_nonneg_left h1 hBd0.le
      rw [← ea (k + 1), ← ea k] at h3
      exact h3.trans ih.1
  -- (b) the exchange, iterated
  have hstepx : ∀ z : ι → ℕ, Δb c L z ≤ (Cd / Bd) * Δb b L z + Δb c L (scal b z) / Bd := by
    intro z
    have e := exchange b c L z
    rw [← hd] at e
    have h1 : 0 ≤ Δb b L (fun j => c * z j) := deltab_nonneg hW _
    have h2 : Δb c L (fun j => b * z j) = Δb c L (scal b z) := rfl
    rw [h2] at e
    have h3 : Bd * Δb c L z ≤ Cd * Δb b L z + Δb c L (scal b z) := by
      rw [hBd, hCd]
      linarith
    have h4 : Δb c L z ≤ (Cd * Δb b L z + Δb c L (scal b z)) / Bd := by
      rw [le_div_iff₀ hBd0]
      linarith
    have h5 : (Cd * Δb b L z + Δb c L (scal b z)) / Bd = (Cd / Bd) * Δb b L z + Δb c L (scal b z) / Bd := by
      field_simp
    linarith
  have htel : ∀ K : ℕ, Δb c L y ≤ (Cd / Bd) * ∑ k ∈ range K, a k / Bd ^ k
      + Δb c L (scal (b ^ K) y) / Bd ^ K := by
    intro K
    induction K with
    | zero => simp [scal_one]
    | succ K ih =>
      have h1 := hstepx (scal (b ^ K) y)
      have e : scal b (scal (b ^ K) y) = scal (b ^ (K + 1)) y := by
        rw [scal_scal]; congr 1; ring
      rw [e] at h1
      have hBK : 0 < Bd ^ K := by positivity
      have h2 : Δb c L (scal (b ^ K) y) / Bd ^ K
          ≤ ((Cd / Bd) * a K + Δb c L (scal (b ^ (K + 1)) y) / Bd) / Bd ^ K :=
        div_le_div_of_nonneg_right h1 hBK.le
      have h3 : ((Cd / Bd) * a K + Δb c L (scal (b ^ (K + 1)) y) / Bd) / Bd ^ K
          = (Cd / Bd) * (a K / Bd ^ K) + Δb c L (scal (b ^ (K + 1)) y) / Bd ^ (K + 1) := by
        have hpk : Bd ^ (K + 1) = Bd ^ K * Bd := pow_succ Bd K
        rw [hpk]
        field_simp
      rw [Finset.sum_range_succ, mul_add]
      linarith
  -- (d) the sum is at most `2 a 0`
  have hsum : ∀ K : ℕ, ∑ k ∈ range K, a k / Bd ^ k ≤ 2 * a 0 := by
    intro K
    have h1 : ∑ k ∈ range K, a k / Bd ^ k ≤ ∑ k ∈ range K, a 0 * (1 / 2 : ℝ) ^ k := by
      refine Finset.sum_le_sum fun k _ => ?_
      have h2 : (2 : ℝ) ^ k ≤ Bd ^ k := pow_le_pow_left₀ (by norm_num) hBd2 k
      have h3 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      rw [div_le_iff₀ (lt_of_lt_of_le h3 h2)]
      have e : (1 / 2 : ℝ) ^ k = 1 / (2 : ℝ) ^ k := by rw [one_div, inv_pow, one_div]
      rw [e]
      have h4 : a 0 * (1 / (2 : ℝ) ^ k) * (2 : ℝ) ^ k = a 0 := by field_simp
      have h5 : 0 ≤ a 0 * (1 / (2 : ℝ) ^ k) := mul_nonneg (ha0 0) (by positivity)
      nlinarith [(hmono k).1, mul_le_mul_of_nonneg_left h2 h5]
    have h6 : ∑ k ∈ range K, a 0 * (1 / 2 : ℝ) ^ k = a 0 * ∑ k ∈ range K, (1 / 2 : ℝ) ^ k := by
      rw [Finset.mul_sum]
    have h7 : ∑ k ∈ range K, (1 / 2 : ℝ) ^ k ≤ 2 := by
      have := geom_sum_eq (show (1 / 2 : ℝ) ≠ 1 by norm_num) K
      rw [this]
      have h8 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
      rw [div_le_iff_of_neg (by norm_num)]
      linarith
    have := mul_le_mul_of_nonneg_left h7 (ha0 0)
    linarith
  -- (c) the remainder tends to zero
  have hCB0 : 0 ≤ Cd / Bd := by positivity
  have hvy := vol_pos hy
  have hrem : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, Δb c L (scal (b ^ K) y) / Bd ^ K ≤ ε := by
    intro ε hε
    -- the infimum of the densities
    set D : Set ℝ := {t | ∃ w : ι → ℕ, Pos w ∧ t = dens L w} with hD
    have hDne : D.Nonempty := ⟨dens L y, y, hy, rfl⟩
    have hDbdd : BddBelow D := by
      refine ⟨-c₀, ?_⟩
      rintro t ⟨w, hw, rfl⟩
      unfold dens
      rw [le_div_iff₀ (vol_pos hw)]
      exact hlow w
    set ε' : ℝ := ε / (2 * (Cd * vol y)) with hε'
    have hε'0 : 0 < ε' := by positivity
    obtain ⟨t, ⟨w, hw, rfl⟩, htw⟩ := exists_lt_of_csInf_lt hDne (show sInf D < sInf D + ε' by linarith)
    obtain ⟨K₀, hK₀⟩ := dens_pow_le h hc₀ hlow hb hy hw hε'0
    refine ⟨K₀, ?_⟩
    have hbK : 0 < b ^ K₀ := Nat.pos_of_ne_zero (by positivity)
    have hz := pos_scal hbK hy
    have hupper := hK₀ K₀ le_rfl
    have hlower : sInf D ≤ dens L (scal c (scal (b ^ K₀) y)) :=
      csInf_le hDbdd ⟨_, pos_scal (by omega) hz, rfl⟩
    have hdiff : dens L (scal (b ^ K₀) y) - dens L (scal c (scal (b ^ K₀) y)) ≤ 2 * ε' := by linarith
    rw [deltab_dens (by omega : 0 < c) hz, vol_scal, ← hd, ← hCd]
    have e1 : ((b ^ K₀ : ℕ) : ℝ) ^ d = Bd ^ K₀ := by
      push_cast
      rw [hBd, ← pow_mul, ← pow_mul, mul_comm]
    rw [e1]
    have hBK : 0 < Bd ^ K₀ := by positivity
    rw [div_le_iff₀ hBK]
    have h9 : Cd * (Bd ^ K₀ * vol y) * (dens L (scal (b ^ K₀) y) - dens L (scal c (scal (b ^ K₀) y)))
        ≤ Cd * (Bd ^ K₀ * vol y) * (2 * ε') :=
      mul_le_mul_of_nonneg_left hdiff (by positivity)
    have h10 : Cd * (Bd ^ K₀ * vol y) * (2 * ε') = ε * Bd ^ K₀ := by
      rw [hε']
      field_simp
    linarith
  -- (e) assemble
  have hfinal : ∀ ε : ℝ, 0 < ε → Δb c L y ≤ 2 * (Cd / Bd) * a 0 + ε := by
    intro ε hε
    obtain ⟨K, hK⟩ := hrem ε hε
    have h1 := htel K
    have h2 := mul_le_mul_of_nonneg_left (hsum K) hCB0
    linarith
  have hres := le_of_forall_pos_le_add hfinal
  have e2 : ((c : ℝ) / (b : ℝ)) ^ d = Cd / Bd := by rw [div_pow]
  have e3 : a 0 = Δb b L y := by
    rw [ha]
    simp only [pow_zero, scal_one]
  rw [e2, ← e3]
  linarith

/-- **The change of factor, per copy.** Under the threshold of `b` at a positive box `y`, the box defect per copy
of every factor `c ≥ 1` is at most twice that of `b`: `nd c L y ≤ 2 nd b L y`. Both are, up to that factor, the
distance `L y − vol y · f` of the box from the free-energy density `f`. -/
theorem nd_change_of_factor [Nonempty ι] (h : Subadd L) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hlow : ∀ x, -c₀ * vol x ≤ L x) {b : ℕ} (hb : 2 ≤ b) (hW : WindPositivity b L) {c : ℕ} (hc : 1 ≤ c)
    {y : ι → ℕ} (hy : Pos y) (hΔ : nd b L y ≤ theta (Fintype.card ι) b) :
    nd c L y ≤ 2 * nd b L y := by
  have hcf := change_of_factor h hc₀ hlow hb hW hc hy hΔ
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hBd : (0 : ℝ) < (b : ℝ) ^ Fintype.card ι := pow_pos hbR _
  have hCd : (0 : ℝ) < (c : ℝ) ^ Fintype.card ι := pow_pos hcR _
  rw [deltab_eq_nd (by omega : 0 < c), deltab_eq_nd (by omega : 0 < b), div_pow] at hcf
  have e : 2 * ((c : ℝ) ^ Fintype.card ι / (b : ℝ) ^ Fintype.card ι) * ((b : ℝ) ^ Fintype.card ι * nd b L y)
      = (c : ℝ) ^ Fintype.card ι * (2 * nd b L y) := by
    field_simp
  rw [e] at hcf
  exact le_of_mul_le_mul_left hcf hCd

end YangMills.FactorChange
