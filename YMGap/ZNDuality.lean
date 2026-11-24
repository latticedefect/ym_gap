import YMGap.HoloCoupling
import YMGap.HurwitzOrder
import YMGap.Z2Torus
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# `ℤ_N` lattice gauge theory: Fourier duality, duality defects, Villain's `τ ↔ 1/τ`, and the Galois conjugation of `E₈` (2026-11-24)

Tom, 2026-11-24: "look at the newest paper I put into the the repo", S. Yamaguchi, *Non-invertible duality defects in
four-dimensional `ℤ_N` lattice gauge theories*, arXiv:2611.30489 (`2611.30489v1.pdf` at the root of this folder, not
committed); "prove"; and, while it was being built, "The τ ↔ 1/τ is the phi ideneity.. if you haven't noticed".
Equation numbers are the paper's.

## What is here

1. **The finite Fourier transform** (§2.1). `χ k a b = exp(2πi k a b / N)` (2.2), bilinear and symmetric
   (`χ_add_left`, `χ_add_right`, `χ_comm`); **`sum_χ`**, orthogonality (2.4); `F k w` (2.5); **`F_F`**: `F_k² = C`
   (2.7); `F_neg_F`: `F_{−k} F_k = 1`; **`F_four`**: `F_k⁴ = 1` (2.9); **`F_even`**, Lemma 1; `F_neg_of_even`.
2. **Theorem 2 (duality)**, in algebraic form. For finite links `L`, plaquettes `P` and cubes `D`, a coboundary
   `d` and a flatness matrix `M` with `∂ ∘ d = 0`, and a background `B` orthogonal to every `da`:
   `flat_eq`, the flatness constraint by characters (2.28); `sum_shift`, the shift `b ↦ b − da`; `sum_flat_core`, the
   Fourier step; **`duality`**: `Ẑ_w(B) = N^{|P|/2} / N^{|D|} · ∑_g ∏_p (F_k w)((Mᵀg)_p − B_p)`, the theory of `F_k w`
   on the dual cells (on the four-torus `|P| = 6V`, `|D| = 4V`, the factor is `N^{−V}`, (2.29)).
   **`duality_two_torus`**: the instance `N = 2` on their torus, with `Z2Torus.d1`, `Z2Torus.d2` and `∂ ∘ d = 0` from
   `Z2Torus.d2_d1`; `duality_two_torus_cycle`: the background a coordinate two-torus (`Z2Torus.torus_mem_kerT`).
   `Z2Poisson.poisson` is the `ℤ₂`, real-weight form of `flat_eq` with `sum_flat_core`.
3. **Self-dual weights** (§2.5–2.6). **`F_wP`**: `w_P = 1 + √N δ₀` is exactly self-dual for every `N` and every unit
   `k` (2.36)–(2.37). The Wilson weight `wilson N K a = exp(K cos(2πa/N))` (2.38): **`wilson_two_selfDual`** at
   `K = ½ log(1 + √2)` (2.40), where it is `e^{−K} w_P` (`wilson_two_eq`); **`wilson_three_selfDual`** at
   `K = (2/3) log(1 + √3)` (2.43), where it is `e^{−K/2} w_P` (`wilson_three_eq`).
4. **The duality interface** (§3.3–3.4) **and the centre defects** (§4). `sum_shift_chi` (3.6),
   `sum_shift_chi_dual` (3.7); `H k I a ã`, the weight of a patch `I` of the sixteen facets (3.9);
   **`H_mul_H_compl`**: `H_I H_J = χ_k(X, Y)` (3.10). `sum_fiber`: a function of a sum of `r ≥ 1` free variables is
   counted `N^{r−1}` times. **`row_move`** (3.13): with `r > 0` complete rows of `I` internal, the sum is
   `N^{r−1/2} w̃(Y) H_J^{−1}`; **`row_move_balanced`** (3.15)–(3.16): with `s = l = N^{−1/2}`, `s^{r−1} l^r` cancels it
   and the move leaves the weight unchanged; **`col_move`** (3.14), the same with `c > 0` empty columns.
   **`sphere`** (3.18)–(3.19): an empty spherical interface is removed at the cost `⟨I(S³)⟩ = N^{−1/2}`;
   **`connected_sum`** (3.21)–(3.23): the tube between two components costs `√N`. **`junction_move`** (4.5),
   **`disk_removal`** (4.8), **`braiding`** (4.9): `J_r(c) J̃_t(b, c) = χ_k(r, t) J̃_t(b, c) J_r(b)`.
5. **The Villain weights: `τ ↔ 1/τ`** (2.49)–(2.50). `villain N τ a = ∑_m exp(−πτ(a + Nm)²/N)`;
   `sum_tsum_residues` (a sum over `ℤ` by residues); **`villain_dual`**: `(F_k v_τ)(b) = τ^{−1/2} v_{1/τ}(kb)`, by
   Poisson summation (`Complex.tsum_exp_neg_quadratic`); `villain_selfDual`: `v₁` is exactly self-dual.
6. **On `E₈` the duality `τ ↔ 1/τ` is the Galois conjugation** (Tom's remark). `φψ = −1`, so the conjugate of `φ`
   is `ψ = −1/φ`. `gal`: `a + bφ ↦ a + bψ = (a + b) − bφ` on the icosian coordinates of `E8Block.Ico`; `gal_gal`.
   **`par_gal`, `perp_gal`**: it exchanges the two four-dimensional spaces. **`holoE_gal`**: the holographic coupling
   of a node (`HoloCoupling.holoE`, `perp/par`) goes to its inverse, `holoE (gal v) = (holoE v)⁻¹`.
   **`holoE_gal_up`**: the rung `τ ↦ φ⁻⁴τ` becomes `τ ↦ φ⁴τ` (`gal_up`: `gal (φx) = −φ⁻¹ gal x`). **`dual_ladder`**:
   the ladder `φ^{−4j} τ` goes to `φ^{4j}/τ`, reflected at the self-dual coupling. **`holoE_eq_one_iff`**: the
   self-dual nodes, `τ = 1`, are those with `B v = 0`, the two squared lengths equal. **`villain_node`**:
   `F_k v_{τ(v)} = τ(v)^{−1/2} v_{τ(gal v)}`, Villain's duality at a node's coupling is the conjugate node's.
   `inv_phi`: `φ⁻¹ = φ − 1`; **`fixed_shift_dual`**: `φ` is the positive fixed point of `τ ↦ 1 + 1/τ`.
7. **The 16-cell and the Hurwitz order** (§3.1). **`lam_union_iff`**, `lam_union_double`: the sites of the
   original and the dual lattice, `Λ ∪ Λ* = (2ℤ)⁴ ∪ (2ℤ + 1)⁴` (3.2), are the doubled Hurwitz order
   (`HurwitzOrder.Hur.double`). `plaq`, `plaqDual`, `cell` (3.3); **`cell_center`**, **`cell_regular`**: the eight
   vertices form a regular 16-cell of edge `2` about `(1, 1, 0, 0)` (each vertex at squared distance `4` from six,
   `8` from its antipode); `cell_hurwitz`.

## What it does not

* Theorem 2 is proved for any complex with `∂ ∘ d = 0`; on their torus only at `N = 2`, where the record's
  coboundaries need no orientation signs. The signed complex for `N > 2` is not built.
* The topology is not formalized: Lemma 3 (the Hopf link, so every allowed move has `r > 0` or `c > 0`), the
  counting (3.15) of the sites and links that disappear, and the global identities (3.20), (3.24), (3.26). The local
  identities they rest on are here.
* Not here: the parameter count `d_{N,k}` (2.35) and its Gauss sums, the `N = 4` family (2.44)–(2.48), the `ℤ₂`
  Kramers–Wannier map away from the self-dual point (2.39), the solid-torus relation of §4.3, §5.
* **On no route, and why.** The theorems relate a `ℤ_N` theory to its dual; none bounds the defect `P(β, n)` of
  their `SU(N)` theory. The link to the record is the node coupling: on `HoloCoupling.holoE` the Villain duality acts
  as the Galois conjugation of `E₈`, a statement about the nodes, not an input of a door.

Standard axioms (checked 2026-11-24).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace YangMills.ZNDuality

open ZMod Finset

variable {N : ℕ} [NeZero N]

/-- The bicharacter `χ_k(a, b) = exp(2πi k a b / N)`. -/
noncomputable def χ (k a b : ZMod N) : ℂ := stdAddChar (k * a * b)

theorem χ_comm (k a b : ZMod N) : χ k a b = χ k b a := by
  unfold χ; ring_nf

theorem χ_add_right (k a b c : ZMod N) : χ k a (b + c) = χ k a b * χ k a c := by
  unfold χ; rw [mul_add, AddChar.map_add_eq_mul]

theorem χ_add_left (k a b c : ZMod N) : χ k (a + b) c = χ k a c * χ k b c := by
  unfold χ; rw [mul_add, add_mul, AddChar.map_add_eq_mul]

theorem χ_neg_left (k a b : ZMod N) : χ k (-a) b = (χ k a b)⁻¹ := by
  unfold χ; rw [show k * -a * b = -(k * a * b) by ring, AddChar.map_neg_eq_inv]

theorem χ_zero_left (k b : ZMod N) : χ k 0 b = 1 := by simp [χ]

/-- **Orthogonality** (2.4): for `k` a unit, `∑_a χ_k(a, b) = N δ_{b,0}`. -/
theorem sum_χ {k : ZMod N} (hk : IsUnit k) (b : ZMod N) :
    ∑ a, χ k a b = if b = 0 then (N : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (k * b) (isPrimitive_stdAddChar N)
  simp only [ZMod.card] at h
  have e : ∀ a : ZMod N, χ k a b = stdAddChar (a * (k * b)) := fun a => by unfold χ; ring_nf
  simp only [e, h]
  by_cases hb : b = 0 <;> simp [hb, hk.mul_right_eq_zero]

/-- **The finite Fourier transform** (2.5): `(F_k w)(a) = N^{-1/2} ∑_b χ_k(a, b) w(b)`. -/
noncomputable def F (k : ZMod N) (w : ZMod N → ℂ) (a : ZMod N) : ℂ :=
  ((Real.sqrt N : ℂ))⁻¹ * ∑ b, χ k a b * w b

/-- Charge conjugation (2.8). -/
def C (w : ZMod N → ℂ) (a : ZMod N) : ℂ := w (-a)

theorem sqrtN_ne : ((Real.sqrt N : ℝ) : ℂ) ≠ 0 := by
  have : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  exact_mod_cast this.ne'

theorem sqrtN_sq : ((Real.sqrt N : ℝ) : ℂ) * (Real.sqrt N : ℂ) = N := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; simp

/-- `F_k F_{k'}` for units: `(F_k F_{k'} w)(a) = N^{-1} ∑_c w(c) ∑_b χ(b, k a + k' c)`. -/
theorem F_F_apply {k k' : ZMod N} (w : ZMod N → ℂ) (a : ZMod N) :
    F k (F k' w) a = ∑ c, w c * (if k * a + k' * c = 0 then 1 else 0) := by
  unfold F
  have key : ∀ b c, χ k a b * χ k' b c = χ 1 b (k * a + k' * c) := fun b c => by
    unfold χ; rw [← AddChar.map_add_eq_mul]; ring_nf
  rw [mul_sum]
  have h1 : ∀ b, ((Real.sqrt N : ℂ))⁻¹ * (χ k a b * (((Real.sqrt N : ℂ))⁻¹ * ∑ c, χ k' b c * w c)) =
      ∑ c, (((Real.sqrt N : ℂ))⁻¹ * ((Real.sqrt N : ℂ))⁻¹ * w c) * χ 1 b (k * a + k' * c) := by
    intro b; rw [mul_sum, mul_sum, mul_sum]; apply sum_congr rfl; intro c _; rw [← key]; ring
  rw [sum_congr rfl (fun b _ => h1 b), sum_comm]
  apply sum_congr rfl; intro c _
  rw [← mul_sum, sum_χ isUnit_one]
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  split_ifs
  · rw [← mul_inv, sqrtN_sq]; field_simp
  · simp

/-- **`F_k² = C`** (2.7). -/
theorem F_F {k : ZMod N} (hk : IsUnit k) (w : ZMod N → ℂ) : F k (F k w) = C w := by
  funext a
  rw [F_F_apply, C]
  have h : ∀ c, (k * a + k * c = 0) ↔ -a = c := fun c => by
    rw [← mul_add, hk.mul_right_eq_zero]; constructor <;> intro h <;> linear_combination -h
  simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- **`F_{-k} F_k = 1`**: the inverse. -/
theorem F_neg_F {k : ZMod N} (hk : IsUnit k) (w : ZMod N → ℂ) : F (-k) (F k w) = w := by
  funext a
  rw [F_F_apply]
  have h : ∀ c, (-k * a + k * c = 0) ↔ a = c := fun c => by
    rw [show -k * a + k * c = k * (c - a) by ring, hk.mul_right_eq_zero, sub_eq_zero, eq_comm]
  simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem C_C (w : ZMod N → ℂ) : C (C w) = w := by funext a; simp [C]

/-- **`F_k⁴ = 1`** (2.9). -/
theorem F_four {k : ZMod N} (hk : IsUnit k) (w : ZMod N → ℂ) : F k (F k (F k (F k w))) = w := by
  rw [F_F hk, F_F hk, C_C]

/-- **Lemma 1**: the Fourier transform of an even weight is even. -/
theorem F_even (k : ZMod N) {w : ZMod N → ℂ} (hw : ∀ a, w (-a) = w a) (a : ZMod N) :
    F k w (-a) = F k w a := by
  unfold F
  congr 1
  exact Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ (fun b => by
    simp only [Equiv.neg_apply, hw]; unfold χ; ring_nf)

/-- For an even weight `F_{-k} w = F_k w`. -/
theorem F_neg_of_even (k : ZMod N) {w : ZMod N → ℂ} (hw : ∀ a, w (-a) = w a) : F (-k) w = F k w := by
  funext a
  rw [← F_even k hw a]
  unfold F χ; congr 1; apply sum_congr rfl; intro b _; ring_nf

/-- `F` is linear. -/
theorem F_add (k : ZMod N) (v w : ZMod N → ℂ) : F k (v + w) = F k v + F k w := by
  funext a; simp only [F, Pi.add_apply, mul_add, sum_add_distrib]

theorem F_smul (k : ZMod N) (c : ℂ) (w : ZMod N → ℂ) : F k (c • w) = c • F k w := by
  funext a; simp only [F, Pi.smul_apply, smul_eq_mul, mul_sum]; apply sum_congr rfl; intro b _; ring

/-- `∑_b w(b) χ_k(y, b) = √N (F_k w)(y)`. -/
theorem sum_w_χ (k : ZMod N) (w : ZMod N → ℂ) (y : ZMod N) :
    ∑ b, w b * χ k y b = (Real.sqrt N : ℂ) * F k w y := by
  unfold F
  rw [← mul_assoc, mul_inv_cancel₀ sqrtN_ne, one_mul]
  apply sum_congr rfl; intro b _; ring

/-! ## 2. Theorem 2 -/

theorem char_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod N) :
    stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, (stdAddChar (f i) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]

section duality

variable {L P D : Type*} [Fintype L] [Fintype P] [Fintype D] [DecidableEq L] [DecidableEq P] [DecidableEq D]

/-- The flatness indicator `δ_{∂b = 0} = ∏_c δ_{(∂b)_c, 0}`, `(∂b)_c = ∑_p M c p b_p`. -/
noncomputable def flat (M : D → P → ZMod N) (b : P → ZMod N) : ℂ :=
  ∏ c, if ∑ p, M c p * b p = 0 then 1 else 0

/-- The transpose `(Mᵀ g)_p = ∑_c g_c M c p`. -/
def tr (M : D → P → ZMod N) (g : D → ZMod N) (p : P) : ZMod N := ∑ c, g c * M c p

/-- The theory with its centre gauged, `Ẑ_w(B)` (2.22). -/
noncomputable def Zhat (k : ZMod N) (d : (L → ZMod N) → P → ZMod N) (M : D → P → ZMod N)
    (w : ZMod N → ℂ) (B : P → ZMod N) : ℂ :=
  ((N : ℂ) ^ Fintype.card L)⁻¹ * ∑ a, ∑ b, flat M b * ∏ p, w (d a p - b p) * χ k (B p) (b p)

/-- The theory on the dual cells, `∑_g ∏_p w'((Mᵀg)_p − B_p)`. -/
noncomputable def Zdual (M : D → P → ZMod N) (w' : ZMod N → ℂ) (B : P → ZMod N) : ℂ :=
  ∑ g, ∏ p, w' (tr M g p - B p)

/-- **The flatness constraint by characters** (2.28). -/
theorem flat_eq {k : ZMod N} (hk : IsUnit k) (M : D → P → ZMod N) (b : P → ZMod N) :
    flat M b = ((N : ℂ) ^ Fintype.card D)⁻¹ * ∑ g, ∏ p, χ k (tr M g p) (b p) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h1 : ∀ c, (if ∑ p, M c p * b p = 0 then (1 : ℂ) else 0) =
      (N : ℂ)⁻¹ * ∑ x, χ k x (∑ p, M c p * b p) := by
    intro c; rw [sum_χ hk]; split_ifs <;> simp [hN]
  unfold flat
  rw [prod_congr rfl (fun c _ => h1 c), prod_mul_distrib, prod_const, card_univ, inv_pow,
    Fintype.prod_sum]
  congr 1; apply sum_congr rfl; intro g _
  unfold χ tr
  rw [← char_sum, ← char_sum]
  congr 1
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro p _; apply sum_congr rfl; intro c _; ring

/-- The gauge shift `b ↦ b − da` (the first step of the proof of Theorem 2). -/
theorem sum_shift (k : ZMod N) (d : (L → ZMod N) → P → ZMod N) (M : D → P → ZMod N)
    (h1 : ∀ a c, ∑ p, M c p * d a p = 0) {w : ZMod N → ℂ} (hw : ∀ x, w (-x) = w x) (B : P → ZMod N)
    (h2 : ∀ a, ∑ p, B p * d a p = 0) (a : L → ZMod N) :
    ∑ b, flat M b * ∏ p, w (d a p - b p) * χ k (B p) (b p) =
      ∑ b, flat M b * ∏ p, w (b p) * χ k (B p) (b p) := by
  refine Fintype.sum_equiv (Equiv.subRight (d a)) _ _ (fun b => ?_)
  simp only [Equiv.subRight_apply, Pi.sub_apply]
  have hflat : flat M (b - d a) = flat M b := by
    unfold flat; congr 1; funext c
    simp only [Pi.sub_apply, mul_sub, sum_sub_distrib, h1, sub_zero]
  have hχ : ∏ p, χ k (B p) (b p - d a p) = ∏ p, χ k (B p) (b p) := by
    have e : ∀ p, χ k (B p) (b p - d a p) = χ k (B p) (b p) * χ k (B p) (-(d a p)) := by
      intro p; rw [sub_eq_add_neg, χ_add_right]
    rw [prod_congr rfl (fun p _ => e p), prod_mul_distrib]
    have : ∏ p, χ k (B p) (-(d a p)) = 1 := by
      unfold χ; rw [← char_sum]
      rw [show ∑ p, k * B p * -(d a p) = -(k * ∑ p, B p * d a p) by
        rw [mul_sum, ← sum_neg_distrib]; apply sum_congr rfl; intro p _; ring]
      rw [h2]; simp
    rw [this, mul_one]
  rw [hflat, prod_mul_distrib, prod_mul_distrib, hχ]
  congr 2
  apply prod_congr rfl; intro p _
  rw [← hw, neg_sub]

/-- The Fourier step of Theorem 2: summing each plaquette variable against its character. -/
theorem sum_flat_core (k : ZMod N) (M : D → P → ZMod N) {w : ZMod N → ℂ} (hw : ∀ x, w (-x) = w x)
    (B : P → ZMod N) :
    ∑ b : P → ZMod N, (∑ g, ∏ p, χ k (tr M g p) (b p)) * ∏ p, w (b p) * χ k (B p) (b p) =
      (Real.sqrt N : ℂ) ^ Fintype.card P * Zdual M (F k w) B := by
  have e1 : ∀ b : P → ZMod N, (∑ g, ∏ p, χ k (tr M g p) (b p)) * ∏ p, w (b p) * χ k (B p) (b p) =
      ∑ g, ∏ p, w (b p) * χ k (B p + tr M g p) (b p) := by
    intro b; rw [sum_mul]; apply sum_congr rfl; intro g _
    rw [← prod_mul_distrib]; apply prod_congr rfl; intro p _; rw [χ_add_left]; ring
  simp_rw [e1]
  rw [sum_comm]
  have e2 : ∀ g : D → ZMod N, ∑ b : P → ZMod N, ∏ p, w (b p) * χ k (B p + tr M g p) (b p) =
      ∏ p, ∑ x, w x * χ k (B p + tr M g p) x :=
    fun g => (Fintype.prod_sum (fun p x => w x * χ k (B p + tr M g p) x)).symm
  simp_rw [e2, sum_w_χ, prod_mul_distrib, prod_const, card_univ]
  unfold Zdual
  rw [← mul_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg _) _ _ (fun g => ?_)
  apply prod_congr rfl; intro p _
  have : tr M (-g) p = -tr M g p := by
    unfold tr; rw [← sum_neg_distrib]; apply sum_congr rfl; intro c _; simp [neg_mul]
  simp only [Equiv.neg_apply, this]
  rw [← F_even k hw]; congr 1; ring

/-- **Theorem 2 (duality)**, in algebraic form: if `∂ ∘ d = 0` and `B` is closed, the theory with its
centre gauged equals the theory of the Fourier weight `F_k w` on the dual cells, with the normalisation
`N^{|P|/2} / N^{|D|}` (on the four-torus `|P| = 6V`, `|D| = 4V`: `N^{−V}`, the dual gauge volume). -/
theorem duality {k : ZMod N} (hk : IsUnit k) (d : (L → ZMod N) → P → ZMod N) (M : D → P → ZMod N)
    (h1 : ∀ a c, ∑ p, M c p * d a p = 0) {w : ZMod N → ℂ} (hw : ∀ x, w (-x) = w x) (B : P → ZMod N)
    (h2 : ∀ a, ∑ p, B p * d a p = 0) :
    Zhat k d M w B =
      (Real.sqrt N : ℂ) ^ Fintype.card P / (N : ℂ) ^ Fintype.card D * Zdual M (F k w) B := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold Zhat
  simp_rw [sum_shift k d M h1 hw B h2]
  rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul, ← mul_assoc]
  push_cast
  rw [inv_mul_cancel₀ (pow_ne_zero _ hN), one_mul]
  simp_rw [flat_eq hk, mul_assoc, ← mul_sum]
  rw [sum_flat_core k M hw B]
  ring

end duality

open Matrix in
/-- **Theorem 2 on their four-torus, `N = 2`**: the coboundaries `Z2Torus.d1` (links to plaquettes) and
`Z2Torus.d2` (plaquettes to cubes), `∂ ∘ d = 0` by `Z2Torus.d2_d1`, and any closed background (`d1ᵀ B = 0`). -/
theorem duality_two_torus (n : YM.Lattice.Side) {w : ZMod 2 → ℂ} (hw : ∀ x, w (-x) = w x)
    (B : YM.Lattice.Face (YM.Lattice.Per n) → ZMod 2) (hB : (Z2Torus.d1 n)ᵀ *ᵥ B = 0) :
    Zhat 1 (fun a => Z2Torus.d1 n *ᵥ a) (Z2Torus.d2 n) w B =
      (Real.sqrt ((2 : ℕ) : ℝ) : ℂ) ^ Fintype.card (YM.Lattice.Face (YM.Lattice.Per n)) /
        ((2 : ℕ) : ℂ) ^ Fintype.card (Z2Torus.Cube n) * Zdual (Z2Torus.d2 n) (F 1 w) B := by
  have h1 : ∀ (a : YM.Lattice.Edge (YM.Lattice.Site n) → ZMod 2) c,
      ∑ p, Z2Torus.d2 n c p * (Z2Torus.d1 n *ᵥ a) p = 0 := fun a c => by
    have := congrFun (Z2Torus.d2_d1 n a) c
    simpa [Matrix.mulVec, dotProduct] using this
  have h2 : ∀ (a : YM.Lattice.Edge (YM.Lattice.Site n) → ZMod 2), ∑ p, B p * (Z2Torus.d1 n *ᵥ a) p = 0 :=
    fun a => by
      have : B ⬝ᵥ (Z2Torus.d1 n *ᵥ a) = 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB, zero_dotProduct]
      simpa [dotProduct] using this
  exact duality isUnit_one _ _ h1 hw B h2

open Matrix in
/-- With the background a coordinate two-torus (a 2-cycle, `Z2Torus.torus_mem_kerT`). -/
theorem duality_two_torus_cycle (n : YM.Lattice.Side) {w : ZMod 2 → ℂ} (hw : ∀ x, w (-x) = w x)
    (q : YM.Lattice.PlaqAxes) (t : YM.Lattice.Site n) :
    Zhat 1 (fun a => Z2Torus.d1 n *ᵥ a) (Z2Torus.d2 n) w (Z2Torus.torus n q t) =
      (Real.sqrt ((2 : ℕ) : ℝ) : ℂ) ^ Fintype.card (YM.Lattice.Face (YM.Lattice.Per n)) /
        ((2 : ℕ) : ℂ) ^ Fintype.card (Z2Torus.Cube n) * Zdual (Z2Torus.d2 n) (F 1 w) (Z2Torus.torus n q t) :=
  duality_two_torus n hw _ (Z2Torus.torus_mem_kerT n q t)


/-! ## 3. Self-dual weights -/

theorem χ_zero_right (k a : ZMod N) : χ k a 0 = 1 := by simp [χ]

/-- The weight `w_P` (2.36): `1 + √N` at `0`, `1` elsewhere. -/
noncomputable def wP (N : ℕ) (a : ZMod N) : ℂ := if a = 0 then 1 + (Real.sqrt N : ℂ) else 1

/-- **`w_P` is exactly self-dual** for every `N` and every unit `k`. -/
theorem F_wP {k : ZMod N} (hk : IsUnit k) : F k (wP N) = wP N := by
  funext a
  have h : ∀ b, χ k a b * wP N b = χ k b a + (if b = 0 then (Real.sqrt N : ℂ) else 0) := by
    intro b; unfold wP; rw [χ_comm]
    split_ifs with hb
    · rw [hb, χ_zero_left]; ring
    · ring
  unfold F
  simp_rw [h]
  rw [sum_add_distrib, sum_χ hk, sum_ite_eq' univ (0 : ZMod N), if_pos (mem_univ _)]
  have hs := sqrtN_ne (N := N)
  unfold wP
  split_ifs with ha
  · rw [← sqrtN_sq]; field_simp; ring
  · rw [zero_add, inv_mul_cancel₀ hs]

/-- The Wilson weight (2.38): `w_K(a) = exp(K cos(2πa/N))`. -/
noncomputable def wilson (N : ℕ) (K : ℝ) (a : ZMod N) : ℂ :=
  (Real.exp (K * Real.cos (2 * Real.pi * a.val / N)) : ℂ)

/-- At `K = ½ log(1 + √2)` the `ℤ₂` Wilson weight is `e^{−K} w_P`. -/
theorem wilson_two_eq {K : ℝ} (hK : K = Real.log (1 + Real.sqrt 2) / 2) :
    wilson 2 K = ((Real.exp (-K) : ℝ) : ℂ) • wP 2 := by
  have h2 : Real.exp (2 * K) = 1 + Real.sqrt 2 := by
    rw [hK, show 2 * (Real.log (1 + Real.sqrt 2) / 2) = Real.log (1 + Real.sqrt 2) by ring,
      Real.exp_log (by positivity)]
  funext a
  simp only [wilson, wP, Pi.smul_apply, smul_eq_mul]
  by_cases ha : a = 0
  · rw [if_pos ha, ha, show (1 + ((Real.sqrt ((2 : ℕ) : ℝ) : ℝ) : ℂ)) = ((1 + Real.sqrt 2 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_mul]
    congr 1
    simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one]
    rw [← h2, ← Real.exp_add]; congr 1; ring
  · rw [if_neg ha, mul_one]
    have h1 : a = 1 := by revert a; decide
    congr 1
    rw [h1, ZMod.val_one]
    rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = Real.pi by push_cast; ring, Real.cos_pi]
    ring_nf

/-- **The `ℤ₂` self-dual point** (2.40): `K = ½ log(1 + √2)`. -/
theorem wilson_two_selfDual {k : ZMod 2} (hk : IsUnit k) {K : ℝ} (hK : K = Real.log (1 + Real.sqrt 2) / 2) :
    F k (wilson 2 K) = wilson 2 K := by
  rw [wilson_two_eq hK, F_smul, F_wP hk]

/-- At `K = (2/3) log(1 + √3)` the `ℤ₃` Wilson weight is `e^{−K/2} w_P`. -/
theorem wilson_three_eq {K : ℝ} (hK : K = 2 / 3 * Real.log (1 + Real.sqrt 3)) :
    wilson 3 K = ((Real.exp (-K / 2) : ℝ) : ℂ) • wP 3 := by
  have h3 : Real.exp (3 * K / 2) = 1 + Real.sqrt 3 := by
    rw [hK, show 3 * (2 / 3 * Real.log (1 + Real.sqrt 3)) / 2 = Real.log (1 + Real.sqrt 3) by ring,
      Real.exp_log (by positivity)]
  have c1 : Real.cos (2 * Real.pi * 1 / 3) = -1 / 2 := by
    rw [show 2 * Real.pi * 1 / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have c2 : Real.cos (2 * Real.pi * 2 / 3) = -1 / 2 := by
    rw [show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]
    ring
  funext a
  simp only [wilson, wP, Pi.smul_apply, smul_eq_mul]
  by_cases ha : a = 0
  · rw [if_pos ha, ha, show (1 + ((Real.sqrt ((3 : ℕ) : ℝ) : ℝ) : ℂ)) = ((1 + Real.sqrt 3 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_mul]
    congr 1
    simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one]
    rw [← h3, ← Real.exp_add]; congr 1; ring
  · rw [if_neg ha, mul_one]
    have h12 : a = 1 ∨ a = 2 := by revert a; decide
    congr 1
    rcases h12 with h | h
    · rw [h, ZMod.val_one, show ((3 : ℕ) : ℝ) = 3 by norm_num, show ((1 : ℕ) : ℝ) = 1 by norm_num, c1]
      ring_nf
    · rw [h, show (2 : ZMod 3).val = 2 from rfl, show ((3 : ℕ) : ℝ) = 3 by norm_num,
        show ((2 : ℕ) : ℝ) = 2 by norm_num, c2]
      ring_nf

/-- **The `ℤ₃` self-dual point** (2.43): `K = (2/3) log(1 + √3)`. -/
theorem wilson_three_selfDual {k : ZMod 3} (hk : IsUnit k) {K : ℝ}
    (hK : K = 2 / 3 * Real.log (1 + Real.sqrt 3)) : F k (wilson 3 K) = wilson 3 K := by
  rw [wilson_three_eq hK, F_smul, F_wP hk]

/-! ## 4. The duality interface -/

/-- **(3.6)** -/
theorem sum_shift_chi (k : ZMod N) (w : ZMod N → ℂ) (X Y : ZMod N) :
    ∑ u, w (u + X) * χ k u Y = (Real.sqrt N : ℂ) * F k w Y * χ k (-X) Y := by
  rw [← sum_w_χ, sum_mul]
  refine Fintype.sum_equiv (Equiv.addRight X) _ _ (fun u => ?_)
  simp only [Equiv.coe_addRight]
  rw [χ_comm k Y (u + X), mul_assoc, ← χ_add_left, show u + X + -X = u by ring]

/-- **(3.7)** -/
theorem sum_shift_chi_dual {k : ZMod N} (hk : IsUnit k) (w : ZMod N → ℂ) (X Y : ZMod N) :
    ∑ v, F k w (v + Y) * χ k (-X) v = (Real.sqrt N : ℂ) * w X * χ k X Y := by
  have h := sum_shift_chi k (F k w) Y (-X)
  rw [F_F hk] at h
  simp only [C, neg_neg] at h
  rw [show χ k (-Y) (-X) = χ k X Y by unfold χ; ring_nf] at h
  rw [← h]; apply sum_congr rfl; intro v _; rw [χ_comm]

theorem χ_ne_zero (k a b : ZMod N) : χ k a b ≠ 0 := by
  unfold χ; rw [stdAddChar_apply]; exact Circle.coe_ne_zero _

/-- The interface weight of a patch `I` of the sixteen facets (3.9). -/
noncomputable def H (k : ZMod N) (I : Finset (Fin 4 × Fin 4)) (a a' : Fin 4 → ZMod N) : ℂ :=
  ∏ ij ∈ I, χ k (a ij.1) (a' ij.2)

theorem H_ne_zero (k : ZMod N) (I : Finset (Fin 4 × Fin 4)) (a a' : Fin 4 → ZMod N) : H k I a a' ≠ 0 :=
  prod_ne_zero_iff.2 (fun _ _ => χ_ne_zero _ _ _)

/-- **(3.10)**: `H_I H_J = χ_k(X, Y)`. -/
theorem H_mul_H_compl (k : ZMod N) (I : Finset (Fin 4 × Fin 4)) (a a' : Fin 4 → ZMod N) :
    H k I a a' * H k Iᶜ a a' = χ k (∑ i, a i) (∑ j, a' j) := by
  unfold H
  rw [prod_mul_prod_compl]
  unfold χ
  rw [← char_sum]
  congr 1
  rw [Fintype.sum_prod_type, mul_assoc, sum_mul_sum, mul_sum]
  apply sum_congr rfl; intro i _; rw [mul_sum]; apply sum_congr rfl; intro j _; ring

/-- **The fibre count**: summing `f` of a sum of `n ≥ 1` variables counts each value `N^{n−1}` times. -/
theorem sum_fiber {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) (f : ZMod N → ℂ) (c : ZMod N) :
    ∑ b : ι → ZMod N, f (c + ∑ i, b i) = (N : ℂ) ^ (Fintype.card ι - 1) * ∑ x, f x := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  set S : ZMod N → ℂ := fun c => ∑ b : ι → ZMod N, f (c + ∑ i, b i) with hS
  have hshift : ∀ c t, S (c + t) = S c := by
    intro c t
    refine Fintype.sum_equiv (Equiv.addRight (Pi.single i₀ t)) _ _ (fun b => ?_)
    simp only [Equiv.coe_addRight, Pi.add_apply, sum_add_distrib, Finset.sum_pi_single', mem_univ,
      if_true]
    ring_nf
  have hconst : ∀ t, S t = S c := fun t => by rw [← hshift c (t - c), add_sub_cancel]
  have htot : ∑ t, S t = (N : ℂ) ^ Fintype.card ι * ∑ x, f x := by
    simp only [hS]
    rw [sum_comm]
    have : ∀ b : ι → ZMod N, ∑ t, f (t + ∑ i, b i) = ∑ x, f x := fun b =>
      Fintype.sum_equiv (Equiv.addRight (∑ i, b i)) _ _ (fun t => rfl)
    simp_rw [this]
    rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul]; push_cast; ring
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨i₀⟩
  simp_rw [hconst, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at htot
  rw [show Fintype.card ι = Fintype.card ι - 1 + 1 by omega, pow_succ] at htot
  change S c = _
  apply mul_left_cancel₀ hN
  rw [htot]; ring

/-- A configuration with the variables on `R` replaced by `b`. -/
def mg (R : Finset (Fin 4)) (a : Fin 4 → ZMod N) (b : R → ZMod N) (i : Fin 4) : ZMod N :=
  if h : i ∈ R then b ⟨i, h⟩ else a i

omit [NeZero N] in
theorem sum_mg (R : Finset (Fin 4)) (a : Fin 4 → ZMod N) (b : R → ZMod N) :
    ∑ i, mg R a b i = ∑ i ∈ Rᶜ, a i + ∑ i, b i := by
  rw [← sum_add_sum_compl R, add_comm]
  congr 1
  · apply sum_congr rfl; intro i hi
    rw [mem_compl] at hi; simp [mg, hi]
  · rw [← sum_attach, univ_eq_attach]
    apply sum_congr rfl; intro x _; simp [mg, x.2]

omit [NeZero N] in
theorem mg_of_not_mem (R : Finset (Fin 4)) (a : Fin 4 → ZMod N) (b : R → ZMod N) {i : Fin 4} (hi : i ∉ R) :
    mg R a b i = a i := by simp [mg, hi]

/-- **(3.13)**, an allowed move with `r = |R| > 0` complete rows: summing the internal links of the patch `I`
gives `N^{r − 1/2} w̃(Y) H_J^{-1}`. -/
theorem row_move (k : ZMod N) (w : ZMod N → ℂ) (I : Finset (Fin 4 × Fin 4)) (R : Finset (Fin 4))
    (i₀ : Fin 4) (hi₀ : i₀ ∈ R) (hrow : ∀ i ∈ R, ∀ j, (i, j) ∈ I) (a a' : Fin 4 → ZMod N) :
    ∑ b : R → ZMod N, w (∑ i, mg R a b i) * H k I (mg R a b) a' =
      (N : ℂ) ^ (R.card - 1) * ((Real.sqrt N : ℂ) * F k w (∑ j, a' j)) * (H k Iᶜ a a')⁻¹ := by
  have hJ : ∀ b : R → ZMod N, H k Iᶜ (mg R a b) a' = H k Iᶜ a a' := by
    intro b; unfold H; apply prod_congr rfl; intro ij hij
    have : ij.1 ∉ R := fun h => (mem_compl.1 hij) (hrow ij.1 h ij.2)
    rw [mg_of_not_mem R a b this]
  have hI : ∀ b : R → ZMod N, H k I (mg R a b) a' =
      χ k (∑ i, mg R a b i) (∑ j, a' j) * (H k Iᶜ a a')⁻¹ := by
    intro b
    rw [← H_mul_H_compl k I (mg R a b) a', hJ, mul_assoc, mul_inv_cancel₀ (H_ne_zero _ _ _ _), mul_one]
  simp_rw [hI, ← mul_assoc, ← sum_mul, sum_mg]
  congr 1
  have := sum_fiber (ι := R) ⟨i₀, hi₀⟩ (fun x => w x * χ k x (∑ j, a' j)) (∑ i ∈ Rᶜ, a i)
  simp only [Fintype.card_coe] at this
  rw [this, mul_assoc, ← sum_w_χ]
  congr 1; apply sum_congr rfl; intro x _; rw [χ_comm]

/-- **(3.16) for rows**: with the site and link weights `s = l = N^{-1/2}`, `N_I / N_J = s^{r−1} l^r` cancels
the factor `N^{r−1/2}`, and the move leaves the partition function unchanged. -/
theorem row_move_balanced (k : ZMod N) (w : ZMod N → ℂ) (I : Finset (Fin 4 × Fin 4)) (R : Finset (Fin 4))
    (i₀ : Fin 4) (hi₀ : i₀ ∈ R) (hrow : ∀ i ∈ R, ∀ j, (i, j) ∈ I) (a a' : Fin 4 → ZMod N) :
    ((Real.sqrt N : ℂ)⁻¹) ^ (R.card - 1) * ((Real.sqrt N : ℂ)⁻¹) ^ R.card *
        ∑ b : R → ZMod N, w (∑ i, mg R a b i) * H k I (mg R a b) a' =
      F k w (∑ j, a' j) * (H k Iᶜ a a')⁻¹ := by
  obtain ⟨n, hn⟩ : ∃ n, R.card = n + 1 := ⟨R.card - 1, by have := card_pos.2 ⟨i₀, hi₀⟩; omega⟩
  rw [row_move k w I R i₀ hi₀ hrow a a', hn, Nat.add_sub_cancel, ← sqrtN_sq]
  have hs := sqrtN_ne (N := N)
  set s := ((Real.sqrt N : ℝ) : ℂ)
  have key : (s⁻¹) ^ n * (s⁻¹) ^ (n + 1) * ((s * s) ^ n * s) = 1 := by
    calc (s⁻¹) ^ n * (s⁻¹) ^ (n + 1) * ((s * s) ^ n * s) = (s⁻¹ * s) ^ n * (s⁻¹ * s) ^ n * (s⁻¹ * s) := by
          rw [mul_pow, mul_pow, pow_succ]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hs]; simp
  calc _ = ((s⁻¹) ^ n * (s⁻¹) ^ (n + 1) * ((s * s) ^ n * s)) * (F k w (∑ j, a' j) * (H k Iᶜ a a')⁻¹) := by
        ring
    _ = _ := by rw [key, one_mul]

/-- A dual configuration with the dual variables on the columns `C` replaced by `b`. -/
theorem H_mg_right (k : ZMod N) (I : Finset (Fin 4 × Fin 4)) (Q : Finset (Fin 4))
    (hcol : ∀ j ∈ Q, ∀ i, (i, j) ∉ I) (a a' : Fin 4 → ZMod N) (b : Q → ZMod N) :
    H k I a (mg Q a' b) = H k I a a' := by
  unfold H; apply prod_congr rfl; intro ij hij
  have : ij.2 ∉ Q := fun h => hcol ij.2 h ij.1 hij
  rw [mg_of_not_mem Q a' b this]

/-- **(3.14)**, an allowed move with `c = |C| > 0` empty columns: summing the internal dual links gives
`N^{c − 1/2} w(X) H_I`. -/
theorem col_move {k : ZMod N} (hk : IsUnit k) (w : ZMod N → ℂ) (I : Finset (Fin 4 × Fin 4)) (Q : Finset (Fin 4))
    (j₀ : Fin 4) (hj₀ : j₀ ∈ Q) (hcol : ∀ j ∈ Q, ∀ i, (i, j) ∉ I) (a a' : Fin 4 → ZMod N) :
    ∑ b : Q → ZMod N, F k w (∑ j, mg Q a' b j) * (H k Iᶜ a (mg Q a' b))⁻¹ =
      (N : ℂ) ^ (Q.card - 1) * ((Real.sqrt N : ℂ) * w (∑ i, a i)) * H k I a a' := by
  have hJ : ∀ b : Q → ZMod N, (H k Iᶜ a (mg Q a' b))⁻¹ =
      χ k (-(∑ i, a i)) (∑ j, mg Q a' b j) * H k I a a' := by
    intro b
    have h := H_mul_H_compl k I a (mg Q a' b)
    rw [H_mg_right k I Q hcol] at h
    rw [χ_neg_left, ← h, mul_inv, mul_comm (H k I a a')⁻¹, mul_assoc,
      inv_mul_cancel₀ (H_ne_zero _ _ _ _), mul_one]
  simp_rw [hJ, ← mul_assoc, ← sum_mul, sum_mg]
  congr 1
  have := sum_fiber (ι := Q) ⟨j₀, hj₀⟩ (fun y => F k w y * χ k (-(∑ i, a i)) y) (∑ j ∈ Qᶜ, a' j)
  simp only [Fintype.card_coe] at this
  have h2 := sum_w_χ k (F k w) (-(∑ i, a i))
  rw [F_F hk] at h2; simp only [YangMills.ZNDuality.C, neg_neg] at h2
  rw [this, mul_assoc, ← h2]

/-- **The empty sphere (3.18)–(3.19)**: the interface on all sixteen facets of a 16-cell, its four links
summed, `N^{−8} ∑ w(X) H_U = N^{−1/2} N^{−4} w̃(Y)`: removing it costs `⟨I(S³)⟩ = N^{−1/2}`. -/
theorem sphere (k : ZMod N) (w : ZMod N → ℂ) (a' : Fin 4 → ZMod N) :
    ((N : ℂ) ^ 8)⁻¹ * ∑ a : Fin 4 → ZMod N, w (∑ i, a i) * H k univ a a' =
      (Real.sqrt N : ℂ)⁻¹ * (((N : ℂ) ^ 4)⁻¹ * F k w (∑ j, a' j)) := by
  have hU : ∀ a : Fin 4 → ZMod N, H k univ a a' = χ k (∑ i, a i) (∑ j, a' j) := by
    intro a; rw [← H_mul_H_compl k univ a a', compl_univ]; simp [H]
  simp_rw [hU]
  have := sum_fiber (ι := Fin 4) 0 (fun x => w x * χ k x (∑ j, a' j)) 0
  simp only [zero_add, Fintype.card_fin] at this
  rw [this, show ∑ x, w x * χ k x (∑ j, a' j) = (Real.sqrt N : ℂ) * F k w (∑ j, a' j) by
    rw [← sum_w_χ]; apply sum_congr rfl; intro x _; rw [χ_comm]]
  have hs := sqrtN_ne (N := N)
  rw [show ((N : ℂ) ^ 8) = (Real.sqrt N : ℂ) ^ 16 by rw [← sqrtN_sq]; ring,
    show ((N : ℂ) ^ 4) = (Real.sqrt N : ℂ) ^ 8 by rw [← sqrtN_sq]; ring,
    show ((N : ℂ) ^ (4 - 1)) = (Real.sqrt N : ℂ) ^ 6 by rw [← sqrtN_sq]; ring]
  field_simp

/-- **The connected sum (3.21)–(3.23)**: the patch `I = {(1,1), (3,3)}`, two disjoint tetrahedra, with the two
dual links `ã₂, ã₄` internal: `N_J ∑ w̃(Y) H_J^{-1} = √N N_I w(X) H_I`, `N_I = N^{−7}`, `N_J = N^{−8}`. -/
theorem connected_sum {k : ZMod N} (hk : IsUnit k) (w : ZMod N → ℂ) (a a' : Fin 4 → ZMod N) :
    ((N : ℂ) ^ 8)⁻¹ * ∑ b : ({1, 3} : Finset (Fin 4)) → ZMod N,
        F k w (∑ j, mg {1, 3} a' b j) * (H k ({(0, 0), (2, 2)} : Finset (Fin 4 × Fin 4))ᶜ a (mg {1, 3} a' b))⁻¹ =
      (Real.sqrt N : ℂ) * (((N : ℂ) ^ 7)⁻¹ * (w (∑ i, a i) * H k {(0, 0), (2, 2)} a a')) := by
  rw [col_move hk w _ {1, 3} 1 (by decide) (by decide) a a']
  have hs := sqrtN_ne (N := N)
  rw [show ({1, 3} : Finset (Fin 4)).card = 2 from rfl]
  rw [show ((N : ℂ) ^ 8) = (Real.sqrt N : ℂ) ^ 16 by rw [← sqrtN_sq]; ring,
    show ((N : ℂ) ^ 7) = (Real.sqrt N : ℂ) ^ 14 by rw [← sqrtN_sq]; ring,
    show ((N : ℂ) ^ (2 - 1)) = (Real.sqrt N : ℂ) ^ 2 by rw [← sqrtN_sq]; ring]
  field_simp

/-! ### Centre symmetry defects -/

/-- **(4.5)**: the junction moves across an interface prism, `∑_b δ_{b,a+r} D(b, ã) = D(a, ã) J_r(ã)`. -/
theorem junction_move (k a r a' : ZMod N) :
    ∑ b, (if b = a + r then (1 : ℂ) else 0) * χ k b a' = χ k a a' * χ k r a' := by
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true, χ_add_left]

/-- **(4.8)**: a centre defect on a disk ending on the interface is removed with coefficient one. -/
theorem disk_removal (k : ZMod N) (w : ZMod N → ℂ) (X r Y : ZMod N) :
    ∑ u, w (X + u + r) * χ k u Y * χ k r Y = ∑ v, w (X + v) * χ k v Y := by
  refine Fintype.sum_equiv (Equiv.addRight r) _ _ (fun u => ?_)
  simp only [Equiv.coe_addRight]
  rw [mul_assoc, ← χ_add_left, add_assoc]

/-- **The braiding (4.9)**: `J_r(c) J̃_t(b, c) = χ_k(r, t) J̃_t(b, c) J_r(b)`. -/
theorem braiding (k r t b c : ZMod N) :
    χ k r c * (if c = b + t then (1 : ℂ) else 0) = χ k r t * (if c = b + t then 1 else 0) * χ k r b := by
  split_ifs with h
  · rw [h, χ_add_right]; ring
  · ring

/-! ## 5. Villain weights: `τ ↔ 1/τ` -/

/-- A sum over `ℤ` is the sum over residues of the sums over classes. -/
theorem sum_tsum_residues {h : ℤ → ℂ} (hh : Summable h) :
    ∑ a : ZMod N, ∑' m : ℤ, h (a.val + N * m) = ∑' j, h j := by
  set e : ℤ ≃ Fin N × ℤ := (Int.divModEquiv N).trans (Equiv.prodComm _ _)
  have he : ∀ p : Fin N × ℤ, e.symm p = p.2 * N + p.1 := fun p => rfl
  have hs : Summable (fun p : Fin N × ℤ => h (e.symm p)) := (e.symm.summable_iff).2 hh
  rw [← e.symm.tsum_eq, hs.tsum_prod, tsum_fintype]
  have hbij : Function.Bijective (fun a : ZMod N => (⟨a.val, ZMod.val_lt a⟩ : Fin N)) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b hab => ?_, by simp⟩
    exact ZMod.val_injective N (Fin.mk.inj_iff.1 hab)
  refine Fintype.sum_bijective _ hbij _ _ (fun a => ?_)
  congr 1; funext m; simp only [he]; congr 1; ring

/-- The Villain weight (2.49): `v_τ(a) = ∑_m exp(−πτ(a + Nm)²/N)`. -/
noncomputable def villain (N : ℕ) (τ : ℝ) (a : ZMod N) : ℂ :=
  ∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) * τ * ((a.val : ℂ) + N * m) ^ 2 / N)

/-- **The Villain duality (2.50)**: `(F_k v_τ)(b) = τ^{−1/2} v_{1/τ}(kb)`, by Poisson summation. -/
theorem villain_dual {τ : ℝ} (hτ : 0 < τ) (k b : ZMod N) :
    F k (villain N τ) b = ((Real.sqrt τ : ℝ) : ℂ)⁻¹ * villain N τ⁻¹ (k * b) := by
  set c : ℕ := (k * b).val with hc
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set h : ℤ → ℂ := fun j => jacobiTheta₂_term j (c / N) (Complex.I * τ / N) with hh
  have hsum : Summable h := by
    refine (summable_jacobiTheta₂_term_iff _ _).2 ?_
    rw [show Complex.I * (τ : ℂ) / N = ((τ / N : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.im_ofReal_mul, Complex.I_im, mul_one]
    positivity
  have hterm : ∀ (a : ZMod N) (m : ℤ),
      χ k b a * Complex.exp (-(Real.pi : ℂ) * τ * ((a.val : ℂ) + N * m) ^ 2 / N) =
        h (a.val + N * m) := by
    intro a m
    have e : χ k b a = stdAddChar (((c * (a.val + N * m) : ℤ)) : ZMod N) := by
      unfold χ; congr 1
      push_cast
      rw [hc, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_self]; ring
    rw [e, stdAddChar_coe, hh]
    simp only [jacobiTheta₂_term]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hquad : ∀ n : ℤ, h n = Complex.exp (-(Real.pi : ℂ) * ((τ / N : ℝ) : ℂ) * n ^ 2
      + 2 * Real.pi * (Complex.I * c / N) * n) := by
    intro n; simp only [hh, jacobiTheta₂_term]; congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hre : 0 < (((τ / N : ℝ)) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  unfold F villain
  have e1 : ∀ a : ZMod N, χ k b a * ∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) * τ * ((a.val : ℂ) + N * m) ^ 2 / N)
      = ∑' m : ℤ, h (a.val + N * m) := fun a => by
    rw [← tsum_mul_left]; congr 1; funext m; exact hterm a m
  simp_rw [e1]
  rw [sum_tsum_residues hsum]
  simp_rw [hquad]
  rw [Complex.tsum_exp_neg_quadratic hre]
  rw [← (Equiv.neg ℤ).tsum_eq]
  have e2 : ∀ m : ℤ, Complex.exp (-(Real.pi : ℂ) / ((τ / N : ℝ) : ℂ) * (((Equiv.neg ℤ) m : ℤ) + Complex.I *
      (Complex.I * c / N)) ^ 2) =
      Complex.exp (-(Real.pi : ℂ) * ((τ⁻¹ : ℝ) : ℂ) * (((k * b).val : ℂ) + N * m) ^ 2 / N) := by
    intro m; congr 1; rw [← hc]; simp only [Equiv.neg_apply, Int.cast_neg]; push_cast
    have hI4 : Complex.I ^ 4 = 1 := by
      rw [show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]; norm_num
    field_simp
    ring_nf
    simp only [Complex.I_sq, hI4]
    ring
  simp_rw [e2]
  rw [← mul_assoc]
  congr 1
  rw [show ((τ / N : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt τ / Real.sqrt N : ℝ) : ℂ) by
    rw [← Real.sqrt_div hτ.le, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]; push_cast; rfl]
  have hs := sqrtN_ne (N := N)
  have ht : ((Real.sqrt τ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hτ).ne'
  push_cast
  field_simp

/-- **`v₁` is exactly self-dual.** -/
theorem villain_selfDual (b : ZMod N) : F 1 (villain N 1) b = villain N 1 b := by
  rw [villain_dual one_pos]; simp


section golden

open scoped goldenRatio
open YangMills.E8Block

/-! ## 6. `τ ↔ 1/τ` on `E₈` is the Galois conjugation -/

/-- **The Galois conjugation** `φ ↦ ψ = −1/φ` on icosian coordinates: `a + bφ ↦ a + bψ = (a + b) − bφ`. -/
def gal (x : Ico) : Ico :=
  ⟨x.a0 + x.b0, x.a1 + x.b1, x.a2 + x.b2, x.a3 + x.b3, -x.b0, -x.b1, -x.b2, -x.b3⟩

theorem gal_gal (x : Ico) : gal (gal x) = x := by
  ext <;> simp only [gal] <;> ring

theorem A_gal (x : Ico) : Ico.A (gal x) = Ico.A x + Ico.B x := by simp only [Ico.A, Ico.B, gal]; ring

theorem B_gal (x : Ico) : Ico.B (gal x) = -Ico.B x := by simp only [Ico.B, gal]; ring

/-- **The conjugation exchanges the two spaces**: the squared length in the first is the second's. -/
theorem par_gal (x : Ico) : Ico.par (gal x) = Ico.perp x := by
  simp only [Ico.par, Ico.perp, A_gal, B_gal]
  push_cast
  rw [← Real.one_sub_goldenConj]; ring

theorem perp_gal (x : Ico) : Ico.perp (gal x) = Ico.par x := by
  simp only [Ico.par, Ico.perp, A_gal, B_gal]
  push_cast
  rw [← Real.one_sub_goldenRatio]; ring

/-- **The conjugation is `τ ↦ 1/τ` on the coupling**: `HoloCoupling.holoE (gal v) = (HoloCoupling.holoE v)⁻¹`. -/
theorem holoE_gal {v : Ico} (hp : 0 < Ico.par v) (hq : 0 < Ico.perp v) : HoloCoupling.holoE (gal v) = (HoloCoupling.holoE v)⁻¹ := by
  have hp' : 0 < Ico.par (gal v) := by rw [par_gal]; exact hq
  have hq' : 0 < Ico.perp (gal v) := by rw [perp_gal]; exact hp
  rw [HoloCoupling.holoE_eq hp' hq', HoloCoupling.holoE_eq hp hq, par_gal, perp_gal, inv_div]

/-- **The conjugate of a rung up is a rung down**: `gal (φ x) = −φ⁻¹ gal x`. -/
theorem gal_up (x : Ico) : gal (Ico.up x) =
    let y := Ico.down (gal x); ⟨-y.a0, -y.a1, -y.a2, -y.a3, -y.b0, -y.b1, -y.b2, -y.b3⟩ := by
  ext <;> simp only [gal, Ico.up, Ico.down] <;> ring

/-- On the coupling: the duality turns the rung `τ ↦ φ⁻⁴τ` into `τ ↦ φ⁴τ`. -/
theorem holoE_gal_up {v : Ico} (hp : 0 < Ico.par v) (hq : 0 < Ico.perp v) :
    HoloCoupling.holoE (gal (Ico.up v)) = φ ^ 4 * HoloCoupling.holoE (gal v) := by
  have hp' : 0 < Ico.par (Ico.up v) := by rw [Ico.par_up]; positivity
  have hq' : 0 < Ico.perp (Ico.up v) := by rw [Ico.perp_up]; exact mul_pos YangMills.CubeSkeleton.psi_sq_pos hq
  rw [holoE_gal hp' hq', holoE_gal hp hq, HoloCoupling.holoE_up hp hq, mul_inv, inv_pow, inv_inv]

/-- **The self-dual nodes**: `holoE v = 1` exactly when the two squared lengths agree, `B v = 0`. -/
theorem holoE_eq_one_iff {v : Ico} (hp : 0 < Ico.par v) (hq : 0 < Ico.perp v) :
    HoloCoupling.holoE v = 1 ↔ Ico.B v = 0 := by
  rw [HoloCoupling.holoE_eq hp hq, div_eq_one_iff_eq hp.ne']
  simp only [Ico.par, Ico.perp]
  have h5 : (φ : ℝ) - ψ ≠ 0 := by rw [Real.goldenRatio_sub_goldenConj]; positivity
  constructor
  · intro h
    have : (Ico.B v : ℝ) * (φ - ψ) = 0 := by linarith
    exact_mod_cast (mul_eq_zero.1 this).resolve_right h5
  · intro h; rw [h]; simp

/-- **The golden identity**: the dual of `φ` is `φ − 1`. -/
theorem inv_phi : (φ : ℝ)⁻¹ = φ - 1 := by
  rw [Real.inv_goldenRatio, ← Real.one_sub_goldenConj]; ring

/-- **`φ` is the positive fixed point of the duality followed by the unit shift**, `τ ↦ 1 + 1/τ`. -/
theorem fixed_shift_dual {τ : ℝ} (hτ : 0 < τ) : τ = 1 + τ⁻¹ ↔ τ = φ := by
  constructor
  · intro h
    have h2 : τ ^ 2 - τ - 1 = 0 := by field_simp at h; nlinarith [h]
    have hf : (τ - φ) * (τ - ψ) = 0 := by
      have e : (τ - φ) * (τ - ψ) = τ ^ 2 - (φ + ψ) * τ + φ * ψ := by ring
      rw [e, Real.goldenRatio_add_goldenConj, Real.goldenRatio_mul_goldenConj]; linarith
    rcases mul_eq_zero.1 hf with h' | h'
    · linarith
    · have := Real.goldenConj_neg; linarith
  · intro h; rw [h, inv_phi]; ring

/-- **The duality reflects the ladder at the node**: `k` rungs down, `φ^{−4k}τ`, go to `φ^{4k}/τ`. -/
theorem dual_ladder {v : Ico} (hp : 0 < Ico.par v) (hq : 0 < Ico.perp v) (j : ℕ) :
    (HoloCoupling.holoE (Ico.up^[j] v))⁻¹ = φ ^ (4 * j) * HoloCoupling.holoE (gal v) := by
  rw [HoloCoupling.holoE_up_iterate hp hq j, mul_inv, inv_pow, inv_inv, holoE_gal hp hq]

/-- **The Villain duality at a node's coupling is the Galois conjugation**: `F_k v_{τ(v)} = τ(v)^{−1/2} v_{τ(gal v)}`. -/
theorem villain_node {v : Ico} (hp : 0 < Ico.par v) (hq : 0 < Ico.perp v) (k b : ZMod N) :
    F k (villain N (HoloCoupling.holoE v)) b =
      ((Real.sqrt (HoloCoupling.holoE v) : ℝ) : ℂ)⁻¹ * villain N (HoloCoupling.holoE (gal v)) (k * b) := by
  have h0 : 0 < HoloCoupling.holoE v := by rw [HoloCoupling.holoE_eq hp hq]; positivity
  rw [villain_dual h0, holoE_gal hp hq]

end golden

section cell

/-! ## 7. The 16-cell and the Hurwitz order -/

open YangMills.HalfBlock (Q4)
open YangMills.QuaternionLadder (IsHurwitz)

/-- The original lattice `Λ = (2ℤ)⁴` (3.2). -/
@[reducible] def InLam (x : Q4) : Prop := x.1 % 2 = 0 ∧ x.2.1 % 2 = 0 ∧ x.2.2.1 % 2 = 0 ∧ x.2.2.2 % 2 = 0

/-- The dual lattice `Λ* = (2ℤ + 1)⁴` (3.2). -/
@[reducible] def InLamDual (x : Q4) : Prop := x.1 % 2 = 1 ∧ x.2.1 % 2 = 1 ∧ x.2.2.1 % 2 = 1 ∧ x.2.2.2 % 2 = 1

/-- **`Λ ∪ Λ*` is the doubled Hurwitz order**: a point is a site of one of the two lattices exactly when its
four coordinates have one parity. -/
theorem lam_union_iff (x : Q4) : InLam x ∨ InLamDual x ↔ IsHurwitz x := by
  obtain ⟨p, q, r, s⟩ := x
  show _ ↔ p % 2 = q % 2 ∧ q % 2 = r % 2 ∧ r % 2 = s % 2
  simp only [InLam, InLamDual]
  omega

theorem lam_union_double (x : Q4) : InLam x ∨ InLamDual x ↔ ∃ h : YangMills.HurwitzOrder.Hur,
    YangMills.HurwitzOrder.Hur.double h = x := by
  rw [lam_union_iff]
  exact ⟨YangMills.HurwitzOrder.Hur.exists_double, fun ⟨h, hh⟩ => hh ▸ YangMills.HurwitzOrder.Hur.isHurwitz_double h⟩

/-- The plaquette `p` and its dual `p*` (3.3). -/
def plaq : List Q4 := [(0, 0, 0, 0), (2, 0, 0, 0), (2, 2, 0, 0), (0, 2, 0, 0)]
def plaqDual : List Q4 := [(1, 1, -1, -1), (1, 1, 1, -1), (1, 1, 1, 1), (1, 1, -1, 1)]

/-- The eight vertices of the 16-cell. -/
def cell : List Q4 := plaq ++ plaqDual

/-- The squared distance. -/
def d2 (x y : Q4) : ℤ := (x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2.1 - y.2.2.1) ^ 2 + (x.2.2.2 - y.2.2.2) ^ 2

theorem plaq_lam : ∀ v ∈ plaq, InLam v := by decide
theorem plaqDual_lam : ∀ v ∈ plaqDual, InLamDual v := by decide

/-- **Every vertex is at squared distance `2` from the centre `(1, 1, 0, 0)`.** -/
theorem cell_center : ∀ v ∈ cell, d2 v (1, 1, 0, 0) = 2 := by decide

/-- **A regular 16-cell**: each vertex is at squared distance `4` from six others and `8` from one, its
antipode — the cross-polytope with edge `2`. -/
theorem cell_regular : ∀ v ∈ cell, (cell.filter fun w => d2 v w = 4).length = 6 ∧
    (cell.filter fun w => d2 v w = 8).length = 1 ∧ (cell.filter fun w => d2 v w = 0).length = 1 := by
  decide

/-- **Its vertices are Hurwitz quaternions, doubled.** -/
theorem cell_hurwitz : ∀ v ∈ cell, IsHurwitz v := by
  intro v hv; rw [← lam_union_iff]
  rcases List.mem_append.1 hv with h | h
  · exact Or.inl (plaq_lam v h)
  · exact Or.inr (plaqDual_lam v h)

end cell

end YangMills.ZNDuality
