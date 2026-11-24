import YMGap.SectorProductQ
import YMGap.H4Fold

/-!
# The `ℤ_q` sectors through Theorem 2, the conjugate letters, and Villain's `τ ↔ 1/τ` on `E₈` (2026-11-24)

## Where this comes from

Tom, 2026-11-24: "it should connect more with that villian phi identity"; "and the galois conjugation releats to the
chessboard letters, words". Yamaguchi's interface is a chessboard of letters: the sixteen facets of a 16-cell are a
`4 × 4` array `(i, j)`, a patch `I` carries the letters `χ_k(aᵢ, ãⱼ)`, and its complement `J` carries them inverted
(3.10), (3.13). The sites are a chessboard too: `Λ = (2ℤ)⁴` and `Λ* = (2ℤ + 1)⁴`, the doubled Hurwitz order
(`ZNDuality.lam_union_iff`), and Theorem 2 moves the theory from one colour to the other with `w ↦ F_k w` (for Villain's
weights `τ ↦ 1/τ`, `ZNDuality.villain_dual`).

## What is here

1. **Theorem 2 before the Fourier step.** **`zhat_eq_flatSum`**: the gauged theory is the flat-field sum;
   `flat_eq_ite`.
2. **The `ℤ_q` cycle sums are Theorem 2's dual theory** (on the route). `wC`, `wC_even`; **`xGq_eq_zhat`**: a 2-cycle's
   closed-field sum `G(τ)` (`SectorCyclesQ.xGq`) is the gauged theory with the cycle as background;
   **`xGq_dual`**: `G(τ) = q^{|F|/2 − |C|} Z*_{F₁w}(−τ)`, the `ℤ_q` theory of the Fourier weight on the dual cells (the
   cubes, coboundary `d₂ᵀ`), twisted by the cycle (`ZNDuality.duality`, with `SectorCyclesQ.xd2q_xd1q` for `∂ ∘ d = 0`).
3. **The sectors in the dual form.** `dualSumQ`, `dualConst` (`dualConst_pos`, `card_cube_double`,
   `dualConst_double`); **`cycleSumQ_eq_dual`**: a sector's cycle sum is `q^{|F|/2 − |C|}` times the dual sector sum;
   **`dual_defect`**: its time defect is the dual sector sum's, the constants cancelling.
4. **The door through the duality** (on the route). `DualHalvesQ` (the two halves at `G₀ × ℤ_q`, the `ℤ_q` half in the
   dual form); `blockHalvesQ_of_dual`; `DualZqInput`, `blockZqInput_of_dual`; **`jointExistenceWithGap_of_dualZq`**:
   the terminal from the connected terminal, `SectorProductQ.SOInput₂`, `DualZqInput` and
   `SectorProductQ.ComponentsOffBlock`.
5. **The conjugate letters.** **`χ_neg_k`**, **`χ_inv_eq_star`**, **`H_neg_k`**: the letters of the complementary
   patch are those of `χ_{−k}`, the complex-conjugate letters; **`row_move_conj`**: the move (3.13) with `I` read by
   `χ_k` and its complement by `χ_{−k}`. **`χ_galois`**, **`F_galois`**: the Galois automorphism `σ_u` of the
   letters' field `ℚ(ζ_q)` acts by `k ↦ uk`, `F_{uk} w(a) = F_k w(ua)`; complex conjugation is `u = −1`.
   **At `ℤ₅`** (`cos_two_pi_div_five`, `cos_four_pi_div_five`, `letter_eq`): **`letter_one`**:
   `χ(1) + χ(4) = φ⁻¹`; **`letter_two`**: `χ(2) + χ(3) = ψ⁻¹`, so `σ₂ : a ↦ 2a` is the golden conjugation `φ ↦ ψ` on
   the real letters; **`sigma_two_sq`**, `conj_letter`: `σ₂² = σ₋₁`, complex conjugation. **`gauss_one`**,
   **`gauss_two`**: the Gauss sums are `√5 = φ − ψ` and `−√5 = ψ − φ`; **`trace_F_one`**, **`trace_F_two`**:
   `tr F₁ = 1`, `tr F₂ = −1`, the two Fourier dualities of `ℤ₅` are Galois conjugate.
6. **On `E₈`.** `ϕ_eq`, `par_foldIco_neg`; **`perp_quarter`**; **`holoE_quarter`**: the quarter turn of `E₈`
   (`H4Fold.quarter`, a lattice symmetry) acts on the node couplings as `τ ↦ φ⁴/τ`; **`gal_quarter_rung`**: the
   Galois conjugation after it is one rung, `Ico.up`: the rung of the ladder is Villain's `τ ↔ 1/τ` composed with a
   symmetry of `E₈`; **`shell_couplings`**: the 240 roots have the couplings `1` (the big shell: self-dual) and `φ⁴`
   (the small shell, whose Galois conjugate `φ⁻⁴` is one rung below `1`).

## What it does not

* The dual form does not bound anything: `DualZqInput` is open, and asks the dual sector sums' time defects, the form
  in which steps (C)–(E) would be strong-coupling expansions (as `DualStart` for `ℤ/2`). Their `ℤ_q` block carries the
  Wilson weight, whose Fourier weight is the Kramers–Wannier dual, not a Villain weight at `1/τ`.
* §5 and §6 are on no route: they are identities about the letters and the nodes, not inputs of a door. That the
  chessboard's conjugation of letters in `CubeGap` (reflection with complex conjugation) is `σ₋₁` is the content of
  `χ_inv_eq_star`; nothing here joins the cube's chessboard to the 16-cell's.

Standard axioms (checked 2026-11-24).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.DualCyclesQ

open Finset Matrix
open YM YM.Lattice YM.Slice
open YangMills.TorusLattice YangMills.SectorTorus YangMills.SectorCycles YangMills.SectorCyclesQ
  YangMills.FluxSectors

/-! ## 1. Theorem 2 before the Fourier step -/

section flatForm

variable {N : ℕ} [NeZero N] {L P D : Type*} [Fintype L] [Fintype P] [Fintype D] [DecidableEq L]
  [DecidableEq P] [DecidableEq D]

/-- **The gauged theory is the flat-field sum**: under `∂ ∘ d = 0`, a closed background and an even weight, the sum
over the links cancels its normalisation, `Ẑ_w(B) = Σ_{b flat} Π_p w(b_p) χ_k(B_p, b_p)`. -/
theorem zhat_eq_flatSum (k : ZMod N) (d : (L → ZMod N) → P → ZMod N) (M : D → P → ZMod N)
    (h1 : ∀ a c, ∑ p, M c p * d a p = 0) {w : ZMod N → ℂ} (hw : ∀ x, w (-x) = w x) (B : P → ZMod N)
    (h2 : ∀ a, ∑ p, B p * d a p = 0) :
    ZNDuality.Zhat k d M w B = ∑ b, ZNDuality.flat M b * ∏ p, w (b p) * ZNDuality.χ k (B p) (b p) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold ZNDuality.Zhat
  simp_rw [ZNDuality.sum_shift k d M h1 hw B h2]
  rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul, ← mul_assoc]
  push_cast
  rw [inv_mul_cancel₀ (pow_ne_zero _ hN), one_mul]

/-- The flatness indicator is the indicator of `M b = 0`. -/
lemma flat_eq_ite (M : Matrix D P (ZMod N)) (b : P → ZMod N) :
    ZNDuality.flat (fun c p => M c p) b = if M *ᵥ b = 0 then 1 else 0 := by
  unfold ZNDuality.flat
  by_cases h : M *ᵥ b = 0
  · rw [if_pos h]
    refine prod_eq_one fun c _ => ?_
    have := congrFun h c
    simp only [mulVec, dotProduct, Pi.zero_apply] at this
    rw [if_pos this]
  · rw [if_neg h]
    obtain ⟨c, hc⟩ : ∃ c, (M *ᵥ b) c ≠ 0 := by
      by_contra hh; push Not at hh; exact h (funext hh)
    refine prod_eq_zero (mem_univ c) ?_
    simp only [mulVec, dotProduct] at hc
    rw [if_neg hc]

end flatForm

/-! ## 2. The `ℤ_q` cycle sums are Theorem 2's dual theory -/

section cycles

variable {q : ℕ} [NeZero q] {x : Axis → Side}

/-- The `ℤ_q` plaquette weight as a complex function. -/
def wC (q : ℕ) [NeZero q] (β : ℝ) (a : ZMod q) : ℂ := (wq q β a : ℂ)

lemma wC_even (β : ℝ) (a : ZMod q) : wC q β (-a) = wC q β a := by
  unfold wC wq
  congr 3
  rw [← chi_star]
  simp

/-- **A cycle's closed-field sum is the gauged theory with the cycle as background.** -/
theorem xGq_eq_zhat (β : ℝ) {τ : XFace x → ZMod q} (hτ : τ ∈ cyclesQ q x) :
    xGq q x β τ = ZNDuality.Zhat 1 (fun a => xd1q q x *ᵥ a) (fun c p => xd2q q x c p) (wC q β) (-τ) := by
  have hτ' : (xd1q q x)ᵀ *ᵥ τ = 0 := (mem_filter.1 hτ).2
  have h1 : ∀ (a : XEdge x → ZMod q) c, ∑ p, xd2q q x c p * (xd1q q x *ᵥ a) p = 0 := fun a c => by
    have := congrFun (xd2q_xd1q q x a) c
    simpa [mulVec, dotProduct] using this
  have h2 : ∀ a : XEdge x → ZMod q, ∑ p, (-τ) p * (xd1q q x *ᵥ a) p = 0 := fun a => by
    have : τ ⬝ᵥ (xd1q q x *ᵥ a) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hτ', zero_dotProduct]
    simp only [Pi.neg_apply, neg_mul, sum_neg_distrib, neg_eq_zero]
    simpa [dotProduct] using this
  rw [zhat_eq_flatSum 1 _ _ h1 (wC_even β) (-τ) h2]
  unfold xGq hatq closedWq
  refine sum_congr rfl fun b _ => ?_
  rw [flat_eq_ite (xd2q q x) b, prod_mul_distrib]
  have hχ : ∏ p, ZNDuality.χ (1 : ZMod q) ((-τ) p) (b p) = chi q (-(τ ⬝ᵥ b)) := by
    unfold ZNDuality.χ
    rw [← ZNDuality.char_sum]
    congr 1
    simp only [dotProduct, Pi.neg_apply, one_mul, neg_mul, sum_neg_distrib]
  rw [hχ]
  split_ifs
  · simp [wC, Complex.ofReal_prod]
  · simp

/-- **Theorem 2 on the torus with four periods**: a cycle's closed-field sum is, up to `q^{|F|/2 − |C|}`, the
`ℤ_q` theory of the Fourier weight `F₁ w` on the dual cells (dual links the cubes, `d₂ᵀ` their coboundary), twisted
by the cycle. -/
theorem xGq_dual (β : ℝ) {τ : XFace x → ZMod q} (hτ : τ ∈ cyclesQ q x) :
    xGq q x β τ = (Real.sqrt q : ℂ) ^ Fintype.card (XFace x) / (q : ℂ) ^ Fintype.card (XCube x)
      * ZNDuality.Zdual (fun c p => xd2q q x c p) (ZNDuality.F 1 (wC q β)) (-τ) := by
  have hτ' : (xd1q q x)ᵀ *ᵥ τ = 0 := (mem_filter.1 hτ).2
  have h1 : ∀ (a : XEdge x → ZMod q) c, ∑ p, xd2q q x c p * (xd1q q x *ᵥ a) p = 0 := fun a c => by
    have := congrFun (xd2q_xd1q q x a) c
    simpa [mulVec, dotProduct] using this
  have h2 : ∀ a : XEdge x → ZMod q, ∑ p, (-τ) p * (xd1q q x *ᵥ a) p = 0 := fun a => by
    have : τ ⬝ᵥ (xd1q q x *ᵥ a) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hτ', zero_dotProduct]
    simp only [Pi.neg_apply, neg_mul, sum_neg_distrib, neg_eq_zero]
    simpa [dotProduct] using this
  rw [xGq_eq_zhat β hτ, ZNDuality.duality isUnit_one _ _ h1 (wC_even β) (-τ) h2]

end cycles

/-! ## 3. The sectors in the dual form -/

section sectors

variable {q : ℕ} [NeZero q] {n : Side}

/-- **The dual sector sum**: `S*_e(M) = Re Σ_{τ ∈ sector} Z*_{F₁w}(−τ)` on the torus `(M; n, n, n)`, the dual
`ℤ_q` theory with the Fourier weight, summed over the twists of the sector. -/
def dualSumQ (q : ℕ) [NeZero q] (n : Side) (β : ℝ) (i j l : Flat YM.timeAxis) (s : Per n)
    (e : ZMod q × ZMod q × ZMod q) (M : Side) : ℝ :=
  (∑ τ ∈ sectorCyclesQ (xsheetQ q YM.timeAxis i (perCast YM.timeAxis (rest_slabX n M) i s))
      (xsheetQ q YM.timeAxis j (perCast YM.timeAxis (rest_slabX n M) j s))
      (xsheetQ q YM.timeAxis l (perCast YM.timeAxis (rest_slabX n M) l s)) e,
    ZNDuality.Zdual (fun c p => xd2q q (slabX n M) c p) (ZNDuality.F 1 (wC q β)) (-τ)).re

/-- The constant `q^{|F|/2 − |C|}` of Theorem 2 on `(M; n, n, n)`. -/
def dualConst (q : ℕ) (n M : Side) : ℝ :=
  Real.sqrt q ^ Fintype.card (XFace (slabX n M)) / (q : ℝ) ^ Fintype.card (XCube (slabX n M))

lemma dualConst_pos (M : Side) : 0 < dualConst q n M := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  unfold dualConst
  have := Real.sqrt_pos.2 hq
  positivity

/-- The number of cubes doubles with the time period. -/
lemma card_cube_double (M : Side) :
    Fintype.card (XCube (slabX n (2 * M))) = 2 * Fintype.card (XCube (slabX n M)) := by
  simp only [XCube, Fintype.card_prod, card_xsite, Fin.prod_univ_four, slabX]
  simp [YM.timeAxis, Fin.ext_iff, PNat.mul_coe]
  ring

lemma dualConst_double (M : Side) : dualConst q n (2 * M) = dualConst q n M ^ 2 := by
  unfold dualConst
  rw [card_slab_double, card_cube_double, div_pow, ← pow_mul, ← pow_mul, mul_comm 2, mul_comm 2]

/-- **The cycle sum of a sector is the dual sector sum**, up to the constant of Theorem 2. -/
theorem cycleSumQ_eq_dual (β : ℝ) (i j l : Flat YM.timeAxis) (s : Per n) (e : ZMod q × ZMod q × ZMod q)
    (M : Side) : cycleSumQ q n β i j l s e M = dualConst q n M * dualSumQ q n β i j l s e M := by
  unfold cycleSumQ dualSumQ
  rw [sum_congr rfl (fun τ hτ => xGq_dual β (by unfold sectorCyclesQ at hτ; exact (mem_filter.1 hτ).1)),
    ← mul_sum, show (Real.sqrt q : ℂ) ^ Fintype.card (XFace (slabX n M)) / (q : ℂ) ^ Fintype.card (XCube (slabX n M))
      = ((dualConst q n M : ℝ) : ℂ) by unfold dualConst; push_cast; rfl, Complex.re_ofReal_mul]

/-- **The sector's time defect is that of the dual sector sum**: the constants cancel. -/
theorem dual_defect (β : ℝ) (i j l : Flat YM.timeAxis) (s : Per n) (e : ZMod q × ZMod q × ZMod q) (M : Side)
    (h1 : dualSumQ q n β i j l s e M ≠ 0) (h2 : dualSumQ q n β i j l s e (2 * M) ≠ 0) :
    2 * Real.log (cycleSumQ q n β i j l s e M) - Real.log (cycleSumQ q n β i j l s e (2 * M))
      = 2 * Real.log (dualSumQ q n β i j l s e M) - Real.log (dualSumQ q n β i j l s e (2 * M)) := by
  have hc := (dualConst_pos (q := q) (n := n) M).ne'
  rw [cycleSumQ_eq_dual, cycleSumQ_eq_dual, dualConst_double, Real.log_mul hc h1,
    Real.log_mul (pow_ne_zero 2 hc) h2, Real.log_pow]
  push_cast
  ring

end sectors

/-! ## 4. The door from the dual form -/

open SectorProductQ (BlockHalvesQ BlockZqInput SOInput₂ ComponentsOffBlock gaugeProd)
open SectorProduct (ax0 ax1 ax2)
open BlockProduct

/-- **The two halves at `G₀ × ℤ_q` in the dual form** (open): the time defect of `G₀` at `w₁β`, and the dual sector
sums at `w₂β` (the `ℤ_q` theory of the Fourier weight on the dual cells) positive at the periods `n` and `2n` with
`2 log S*_e(n) − log S*_e(2n) ≤ e^{−ΔP}`. -/
def DualHalvesQ (G₀ : Gauge) (q : ℕ) [NeZero q] : Prop :=
  ∀ C : YM.Family (prodGauge G₀ (ZqG q)), C.Makes → C.path.levels.clock.kernel.penalty = 1 →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      (∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse, SliceDoubling.defect (G := G₀) (n := C.side x.1 x.2) YM.timeAxis
        (w₁ G₀ (ZqG q) * C.beta x.1 x.2) (C.side x.1 x.2).val ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ)))) ∧
      (∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse, ∀ (s : Per (C.side x.1 x.2)) (e : ZMod q × ZMod q × ZMod q),
        0 < dualSumQ q (C.side x.1 x.2) (w₂ G₀ (ZqG q) * C.beta x.1 x.2) ax0 ax1 ax2 s e (C.side x.1 x.2) ∧
        0 < dualSumQ q (C.side x.1 x.2) (w₂ G₀ (ZqG q) * C.beta x.1 x.2) ax0 ax1 ax2 s e (2 * C.side x.1 x.2) ∧
        2 * Real.log (dualSumQ q (C.side x.1 x.2) (w₂ G₀ (ZqG q) * C.beta x.1 x.2) ax0 ax1 ax2 s e
            (C.side x.1 x.2))
          - Real.log (dualSumQ q (C.side x.1 x.2) (w₂ G₀ (ZqG q) * C.beta x.1 x.2) ax0 ax1 ax2 s e
            (2 * C.side x.1 x.2))
          ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ))))

/-- **The dual form gives the halves.** -/
theorem blockHalvesQ_of_dual {G₀ : Gauge} {q : ℕ} [NeZero q] (h : DualHalvesQ G₀ q) : BlockHalvesQ G₀ q := by
  unfold BlockHalvesQ
  unfold DualHalvesQ at h
  intro C hm hp o S F
  refine ⟨(h C hm hp o S F).1, ?_⟩
  obtain ⟨Δ, hΔ, hev⟩ := (h C hm hp o S F).2
  refine ⟨Δ, hΔ, hev.mono fun x hx s e => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hx s e
  refine ⟨?_, ?_, ?_⟩
  · rw [cycleSumQ_eq_dual]; exact mul_pos (dualConst_pos _) h1
  · rw [cycleSumQ_eq_dual]; exact mul_pos (dualConst_pos _) h2
  · rw [dual_defect _ _ _ _ _ _ _ h1.ne' h2.ne']; exact h3

/-- **The input at the block products in the dual form** (open). -/
def DualZqInput : Prop := ∀ (G₀ : Gauge) (q : ℕ) [NeZero q], (gaugeProd G₀ (ZqG q)).IsSimple → DualHalvesQ G₀ q

theorem blockZqInput_of_dual (h : DualZqInput) : BlockZqInput := fun G₀ q _ hg => blockHalvesQ_of_dual (h G₀ q hg)

/-- **The door through the duality**: the terminal from the connected terminal, the input at `SO(3) × ℤ/2`, the
`ℤ_q` input in the dual form, and P4 off these groups. -/
theorem jointExistenceWithGap_of_dualZq (hc : ConnectedStart.JointExistenceWithGapConnected) (hs : SOInput₂)
    (hb : DualZqInput) (ho : ComponentsOffBlock) : JointExistenceWithGap :=
  SectorProductQ.jointExistenceWithGap_of_blockZq hc hs (blockZqInput_of_dual hb) ho

/-! ## 5. The letters of the complementary patch are conjugate: the Galois action on the letters -/

section letters

variable {N : ℕ} [NeZero N]

/-- **The letters of `χ_{−k}` are the inverse letters**, `χ_{−k}(a, b) = χ_k(a, b)⁻¹`. -/
theorem χ_neg_k (k a b : ZMod N) : ZNDuality.χ (-k) a b = (ZNDuality.χ k a b)⁻¹ := by
  unfold ZNDuality.χ
  rw [show -k * a * b = -(k * a * b) by ring, AddChar.map_neg_eq_inv]

/-- **and the complex-conjugate letters**: `χ_k(a, b)⁻¹ = χ_k(a, b)*`. -/
theorem χ_inv_eq_star (k a b : ZMod N) : (ZNDuality.χ k a b)⁻¹ = star (ZNDuality.χ k a b) := by
  unfold ZNDuality.χ
  rw [← AddChar.map_neg_eq_inv]
  exact (chi_star (q := N) _).symm

/-- **The complementary patch read with `χ_{−k}`**: `H_{−k, J} = H_{k, J}⁻¹`. -/
theorem H_neg_k (k : ZMod N) (I : Finset (Fin 4 × Fin 4)) (a a' : Fin 4 → ZMod N) :
    ZNDuality.H (-k) I a a' = (ZNDuality.H k I a a')⁻¹ := by
  unfold ZNDuality.H
  rw [← prod_inv_distrib]
  exact prod_congr rfl fun _ _ => χ_neg_k _ _ _

/-- **The move (3.13) with the conjugate letters**: the patch `I` carries `χ_k`, its complement `χ_{−k}`. -/
theorem row_move_conj (k : ZMod N) (w : ZMod N → ℂ) (I : Finset (Fin 4 × Fin 4)) (R : Finset (Fin 4))
    (i₀ : Fin 4) (hi₀ : i₀ ∈ R) (hrow : ∀ i ∈ R, ∀ j, (i, j) ∈ I) (a a' : Fin 4 → ZMod N) :
    ∑ b : R → ZMod N, w (∑ i, ZNDuality.mg R a b i) * ZNDuality.H k I (ZNDuality.mg R a b) a' =
      (N : ℂ) ^ (R.card - 1) * ((Real.sqrt N : ℂ) * ZNDuality.F k w (∑ j, a' j)) * ZNDuality.H (-k) Iᶜ a a' := by
  rw [ZNDuality.row_move k w I R i₀ hi₀ hrow a a', H_neg_k]

/-- **The Galois action on the letters**: `σ_u` sends `χ_k(a, b)` to `χ_{uk}(a, b) = χ_k(ua, b)`; complex
conjugation is `u = −1`. -/
theorem χ_galois (u k a b : ZMod N) : ZNDuality.χ (u * k) a b = ZNDuality.χ k (u * a) b := by
  unfold ZNDuality.χ; ring_nf

theorem F_galois (u k : ZMod N) (w : ZMod N → ℂ) (a : ZMod N) :
    ZNDuality.F (u * k) w a = ZNDuality.F k w (u * a) := by
  unfold ZNDuality.F; simp_rw [χ_galois]

end letters

/-! ### At `ℤ₅` the letters are golden, and `σ₂` is the golden conjugation -/

section five

open scoped goldenRatio
open Real

lemma cos_two_pi_div_five : Real.cos (2 * π / 5) = (Real.sqrt 5 - 1) / 4 := by
  rw [show 2 * π / 5 = 2 * (π / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 8 : ℝ) * h5

lemma cos_four_pi_div_five : Real.cos (2 * π * 2 / 5) = -(1 + Real.sqrt 5) / 4 := by
  rw [show 2 * π * 2 / 5 = π - π / 5 by ring, Real.cos_pi_sub, Real.cos_pi_div_five]
  ring

/-- The real letter `χ(a) + χ(−a) = 2 cos(2πa/5)`. -/
lemma letter_eq (a : ℤ) :
    ZMod.stdAddChar ((a : ZMod 5)) + ZMod.stdAddChar (((-a : ℤ)) : ZMod 5)
      = 2 * ((Real.cos (2 * π * a / 5) : ℝ) : ℂ) := by
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, Complex.ofReal_cos, Complex.two_cos]
  push_cast
  congr 1 <;> congr 1 <;> ring

/-- **The letter of `1` is `φ⁻¹`.** -/
theorem letter_one : ZMod.stdAddChar (1 : ZMod 5) + ZMod.stdAddChar (4 : ZMod 5) = ((φ⁻¹ : ℝ) : ℂ) := by
  have h := letter_eq 1
  simp only [Int.cast_one, Int.cast_neg, mul_one] at h
  rw [show (-1 : ZMod 5) = 4 by decide, cos_two_pi_div_five] at h
  rw [h, Real.inv_goldenRatio, Real.goldenConj]
  push_cast; ring

/-- **The letter of `2` is `ψ⁻¹`**: `σ₂ : a ↦ 2a` sends the letter `φ⁻¹` to `ψ⁻¹`, the golden conjugation. -/
theorem letter_two : ZMod.stdAddChar (2 : ZMod 5) + ZMod.stdAddChar (3 : ZMod 5) = ((ψ⁻¹ : ℝ) : ℂ) := by
  have h := letter_eq 2
  simp only [Int.cast_ofNat, Int.cast_neg] at h
  rw [show (-2 : ZMod 5) = 3 by decide, cos_four_pi_div_five] at h
  rw [h, Real.inv_goldenConj, Real.goldenRatio]
  push_cast; ring

/-- **`σ₂` twice is complex conjugation**: `2 · 2 = −1` in `ℤ₅`, and `χ(−a) = χ(a)*`. -/
theorem sigma_two_sq : (2 : ZMod 5) * 2 = -1 := by decide

theorem conj_letter (a : ZMod 5) : ZMod.stdAddChar (-a) = star (ZMod.stdAddChar a) := (chi_star a).symm

lemma sum_five (f : ZMod 5 → ℂ) : ∑ r, f r = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [show (univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} from by decide, sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

/-- **The Gauss sum of `ℤ₅` is `√5 = φ − ψ`.** -/
theorem gauss_one : ∑ r : ZMod 5, ZMod.stdAddChar (r * r) = (Real.sqrt 5 : ℂ) := by
  rw [sum_five]
  rw [show (0 : ZMod 5) * 0 = 0 by decide, show (1 : ZMod 5) * 1 = 1 by decide, show (2 : ZMod 5) * 2 = 4 by decide,
    show (3 : ZMod 5) * 3 = 4 by decide, show (4 : ZMod 5) * 4 = 1 by decide, AddChar.map_zero_eq_one]
  have h := letter_one
  have hφ : (φ⁻¹ : ℝ) = (Real.sqrt 5 - 1) / 2 := by rw [Real.inv_goldenRatio, Real.goldenConj]; ring
  rw [hφ] at h
  push_cast at h
  linear_combination 2 * h

/-- **Its `σ₂` conjugate is `−√5 = ψ − φ`.** -/
theorem gauss_two : ∑ r : ZMod 5, ZMod.stdAddChar (2 * (r * r)) = -(Real.sqrt 5 : ℂ) := by
  rw [sum_five]
  rw [show (2 : ZMod 5) * (0 * 0) = 0 by decide, show (2 : ZMod 5) * (1 * 1) = 2 by decide,
    show (2 : ZMod 5) * (2 * 2) = 3 by decide, show (2 : ZMod 5) * (3 * 3) = 3 by decide,
    show (2 : ZMod 5) * (4 * 4) = 2 by decide, AddChar.map_zero_eq_one]
  have h := letter_two
  have hψ : (ψ⁻¹ : ℝ) = -(1 + Real.sqrt 5) / 2 := by rw [Real.inv_goldenConj, Real.goldenRatio]; ring
  rw [hψ] at h
  push_cast at h
  linear_combination 2 * h

/-- **The two Kramers–Wannier dualities of `ℤ₅` are Galois conjugate**: `tr F₁ = 1`, `tr F₂ = −1`. -/
theorem trace_F_one : (Real.sqrt (5 : ℕ) : ℂ)⁻¹ * ∑ a : ZMod 5, ZNDuality.χ 1 a a = 1 := by
  unfold ZNDuality.χ
  simp_rw [one_mul]
  rw [gauss_one]
  have : (Real.sqrt 5 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 5)).ne'
  push_cast
  field_simp

theorem trace_F_two : (Real.sqrt (5 : ℕ) : ℂ)⁻¹ * ∑ a : ZMod 5, ZNDuality.χ 2 a a = -1 := by
  unfold ZNDuality.χ
  simp_rw [mul_assoc]
  rw [gauss_two]
  have : (Real.sqrt 5 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 5)).ne'
  push_cast
  field_simp

end five

/-! ## 6. On `E₈`: the quarter turn is `τ ↦ φ⁴/τ`, and with the Galois conjugation it is the rung -/

section e8

open scoped goldenRatio
open YangMills.H4Fold YangMills.E8Block

lemma ϕ_eq : ϕ = φ⁻¹ := by
  unfold ϕ; rw [Real.inv_goldenRatio, ← Real.one_sub_goldenConj]; ring

lemma foldIco_neg_A (v : Fin 8 → ℤ) : Ico.A (foldIco (-v)) = Ico.A (foldIco v) := by
  simp only [Ico.A, foldIco, Pi.neg_apply]; ring

lemma foldIco_neg_B (v : Fin 8 → ℤ) : Ico.B (foldIco (-v)) = Ico.B (foldIco v) := by
  simp only [Ico.B, foldIco, Pi.neg_apply]; ring

lemma par_foldIco_neg (v : Fin 8 → ℤ) : Ico.par (foldIco (-v)) = Ico.par (foldIco v) := by
  rw [Ico.par, Ico.par, foldIco_neg_A, foldIco_neg_B]

/-- **The quarter turn carries the first square length onto the conjugate one**, up to `φ²`. -/
theorem perp_quarter (v : Fin 8 → ℤ) : Ico.perp (foldIco (quarter v)) = φ ^ 2 * Ico.par (foldIco v) := by
  have h := quarter_par (quarter v)
  rw [quarter_quarter, par_foldIco_neg, ϕ_eq] at h
  rw [h]
  have : (φ : ℝ) ≠ 0 := Real.goldenRatio_ne_zero
  field_simp

/-- **On the node couplings the quarter turn of `E₈` is `τ ↦ φ⁴/τ`.** -/
theorem holoE_quarter (v : Fin 8 → ℤ) (hp : 0 < Ico.par (foldIco v)) (hq : 0 < Ico.perp (foldIco v)) :
    HoloCoupling.holoE (foldIco (quarter v)) = φ ^ 4 * (HoloCoupling.holoE (foldIco v))⁻¹ := by
  have hp' : 0 < Ico.par (foldIco (quarter v)) := by
    rw [quarter_par, ϕ_eq]; have := Real.goldenRatio_pos; positivity
  have hq' : 0 < Ico.perp (foldIco (quarter v)) := by
    rw [perp_quarter]; have := Real.goldenRatio_pos; positivity
  rw [HoloCoupling.holoE_eq hp' hq', HoloCoupling.holoE_eq hp hq, perp_quarter, quarter_par, ϕ_eq, inv_div]
  have : (φ : ℝ) ≠ 0 := Real.goldenRatio_ne_zero
  field_simp

/-- **The Galois conjugation after the quarter turn is one rung**: `gal ∘ quarter` acts on the node couplings as
`Ico.up`, `τ ↦ φ⁻⁴τ`. The rung of the ladder is Villain's `τ ↔ 1/τ` composed with a symmetry of `E₈`. -/
theorem gal_quarter_rung (v : Fin 8 → ℤ) (hp : 0 < Ico.par (foldIco v)) (hq : 0 < Ico.perp (foldIco v)) :
    HoloCoupling.holoE (ZNDuality.gal (foldIco (quarter v))) = HoloCoupling.holoE (Ico.up (foldIco v)) := by
  have hp' : 0 < Ico.par (foldIco (quarter v)) := by
    rw [quarter_par, ϕ_eq]; have := Real.goldenRatio_pos; positivity
  have hq' : 0 < Ico.perp (foldIco (quarter v)) := by
    rw [perp_quarter]; have := Real.goldenRatio_pos; positivity
  rw [ZNDuality.holoE_gal hp' hq', holoE_quarter v hp hq, HoloCoupling.holoE_up hp hq, mul_inv, inv_inv, inv_pow]

/-- **The couplings of the 240 roots**: the big shell is self-dual, `τ = 1`; the small shell is at `τ = φ⁴`, its
Galois conjugate at `φ⁻⁴`, one rung below `1`. -/
theorem shell_couplings : ∀ r ∈ rootRows, HoloCoupling.holoE (image r) = 1 ∨ HoloCoupling.holoE (image r) = φ ^ 4 := by
  intro r hr
  have h2 := Real.goldenRatio_lt_two
  have h1 := Real.goldenRatio_pos
  rcases shells r hr with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · left
    have hp : 0 < Ico.par (image r) := by rw [Ico.par, hA, hB]; norm_num
    have hq : 0 < Ico.perp (image r) := by rw [Ico.perp, hA, hB]; norm_num
    rw [HoloCoupling.holoE_eq hp hq, Ico.par, Ico.perp, hA, hB]
    norm_num
  · right
    have hp : 0 < Ico.par (image r) := by rw [Ico.par, hA, hB]; push_cast; nlinarith
    have hq : 0 < Ico.perp (image r) := by
      have hψ' : ψ = 1 - φ := (Real.one_sub_goldenConj).symm
      rw [Ico.perp, hA, hB, hψ']; push_cast; nlinarith
    rw [HoloCoupling.holoE_eq hp hq, Ico.par, Ico.perp, hA, hB, div_eq_iff (by rw [Ico.par, hA, hB] at hp; exact hp.ne')]
    have hψ : ψ = 1 - φ := (Real.one_sub_goldenConj).symm
    have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
    rw [hψ]
    push_cast
    have h4 : φ ^ 4 = 3 * φ + 2 := by nlinarith [hsq]
    rw [h4]
    nlinarith [hsq]

end e8

end YangMills.DualCyclesQ
