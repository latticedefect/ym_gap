import YMGap.SectorTorus

/-!
# The `ℤ/2` electric-flux sectors as sums over 2-cycles of the torus with four periods (2026-11-19)

## Where this comes from

Tom, 2026-11-19: "Yes, start (B)" (step (B) of `scratch_z2sectors/PLAN.md`: the twisted `ℤ/2` tori at low
temperature, on general periods). `SectorTorus.brickSectorZ_xtwist` writes a joint sector of their kernel as a
character sum of twisted partition functions of the torus with periods `(M; n, n, n)`. For `ℤ/2` this file makes
each of them an explicit sum, and the character sum a sum over 2-cycles.

## The form, and why not the plan's

The plan wrote the twisted torus as a sum over closed plaquette fields with fixed fluxes. That needs `H²` of the
four-torus: a closed `ℤ/2` field with no flux through the six coordinate 2-tori is a coboundary. Poisson summation
over the 2-cycles (`Z2Poisson.poisson`) needs nothing of the kind: with the weight restricted to closed fields,
`Σ_s y^{|c + d1 s|} = 2^{|E| − |F|} Σ_{τ 2-cycle} (−1)^{τ·c} G(τ)`, `G(τ) = Σ_{ω closed} y^{|ω|} (−1)^{τ·ω}`, the same
low-temperature weight `y^{|ω|}` on closed fields (`sum_twisted`). The three sheet twists are `c = r₀A + r₁B + r₂C`
for the `ℤ/2` sheets `A`, `B`, `C`, so `(−1)^{τ·c} = Π_k (−1)^{r_k (τ·sheet_k)}`, and the average over `r` with the
characters of `e` keeps the cycles whose intersection numbers with the three sheets are `e` (`avg_sum`).

## What is here

* `xd1`, `xd2` on `XSite x` (links `XEdge`, faces `XFace`, cubes `XCube` by the axis they miss), **`xd2_xd1`**:
  `d2 d1 = 0` on every torus with four periods.
* `xsheetZ a i s`, the faces of the plane `(i, a)` at `x_a = −1`, `x_i = s`; **`xsheetZ_closed`**.
* **`xtwistZ_sig`**: their twisted torus of `Z2G` with the twist `sig ∘ c` is `2^{−|E|} Σ_s e^{−2β |c + d1 s|}`
  (general periods; `TwistProduct.twistZ_eq` is the cube).
* **`xtripleTwist_sig`**: the three sheet twists by `negEl^{r_k}` are `sig ∘ (r₀A + r₁B + r₂C)`.
* `xG x y τ`, **`sum_twisted`** (Poisson over the 2-cycles, closed fields only), **`xtwistZ_cycles`**.
* `chi_two`, `avg_two`, **`avg_sum`**: the average over `r ∈ ℤ/2` with `χ(−re)` selects `τ·sheet = e`.
* **`brickSectorZ_cycles`**: for `ℤ/2`, the sector partition function at the period `M` is
  `Z_e(M) = 2^{−|F|} Σ_{τ 2-cycle, τ·sheet_k = e_k} G(τ)` on the torus `(M; n, n, n)`, `|F| = 6 n³ M`.
* `cycleSum` (`S_e(M)`, the sum over the cycles of the sector), `card_slab_double` (`|F|` doubles with `M`),
  **`brickSectorDefect_cycles`**: the factor `2^{−|F|}` cancels exactly, `δ_e(M) = 2 log S_e(M) − log S_e(2M)`.
* **`jointExistenceWithGapAt₂_cycles`**: the terminal at `SO(3) × ℤ/2` from the time defect of `SO(3) ⊕ 1₄` and, for
  the `ℤ/2` part, the cycle sums at `4β/7`: positive at `n` and `2n`, with `2 log S_e(n) − log S_e(2n) ≤ e^{−ΔP}`.

## What it gives

The `ℤ/2` input of `SectorProduct.jointExistenceWithGapAt₂` is now a statement about explicit finite sums: each
sector is a sum of the closed-field sums `G(τ)` over the 2-cycles in a coset. Each `G(τ)` differs from `G(0)` only
through clusters of closed fields that meet a cycle oddly, which must wrap round the torus; what is left of the time
defect is the time-doubling defect of `G(0)` and the count of the cycles in the coset.

## Not here

(C)–(E): `G(τ)` as a gas of connected closed polymers with signed activities on general periods, the bound on the
clusters that wrap, the time covering of fibre two, and the count of the 2-cycles (`|ker d1ᵀ| = 2^{3V+3}`, which needs
`|ker d1| = 2^{V+3}` on general periods).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.SectorCycles

open MeasureTheory Function Finset Matrix
open YM YM.Lattice YM.Wilson YM.Slice
open YangMills.TorusLattice YangMills.TorusTwist YangMills.SectorTorus YangMills.Z2Poisson YangMills.Z2Torus
open YangMills.Z2Gauge YangMills.FluxSectors

/-! ## Cochains on the torus with four periods -/

section Cochains

variable (x : Axis → Side)

/-- The links of the torus with periods `x`. -/
abbrev XEdge := XSite x × Axis

/-- The faces of the torus with periods `x`. -/
abbrev XFace := XSite x × AxPair

/-- The cubes: a site and the axis the cube misses. -/
abbrev XCube := XSite x × Axis

/-- **The plaquette coboundary** on the torus with periods `x`: the four links of the face. -/
def xd1 : Matrix (XFace x) (XEdge x) (ZMod 2) := fun p l =>
  (if l = (p.1, p.2.val.1) then 1 else 0) + (if l = (p.1 + xstep x p.2.val.1, p.2.val.2) then 1 else 0)
    + (if l = (p.1 + xstep x p.2.val.2, p.2.val.1) then 1 else 0) + (if l = (p.1, p.2.val.2) then 1 else 0)

lemma xd1_mulVec (s : XEdge x → ZMod 2) (p : XFace x) :
    (xd1 x *ᵥ s) p = s (p.1, p.2.val.1) + s (p.1 + xstep x p.2.val.1, p.2.val.2)
      + s (p.1 + xstep x p.2.val.2, p.2.val.1) + s (p.1, p.2.val.2) := by
  simp [mulVec, dotProduct, xd1, add_mul, sum_add_distrib]

/-- **The cube coboundary** on the torus with periods `x`: the six faces of the cube missing the axis `m`. -/
def xd2 : Matrix (XCube x) (XFace x) (ZMod 2) := fun c p =>
  if InQ c.2 p.2 then 0 else
    (if p.1 = c.1 then 1 else 0) + (if p.1 = c.1 + xstep x (thirdAx c.2 p.2) then 1 else 0)

lemma xd2_mulVec (ω : XFace x → ZMod 2) (c : XCube x) :
    (xd2 x *ᵥ ω) c
      = ∑ q : AxPair, if InQ c.2 q then 0 else ω (c.1, q) + ω (c.1 + xstep x (thirdAx c.2 q), q) := by
  simp only [mulVec, dotProduct, xd2]
  rw [Fintype.sum_prod_type_right]
  refine sum_congr rfl fun q _ => ?_
  split_ifs with h
  · simp
  · simp [add_mul, sum_add_distrib]

/-- **Exact is closed on every torus with four periods**: `d2 (d1 s) = 0`. -/
theorem xd2_xd1 (s : XEdge x → ZMod 2) : xd2 x *ᵥ (xd1 x *ᵥ s) = 0 := by
  funext c
  obtain ⟨p, m⟩ := c
  rw [xd2_mulVec, sum_plaqAxes]
  simp only [xd1_mulVec, Pi.zero_apply]
  fin_cases m <;>
    simp [InQ, thirdAx, q01, q02, q03, q12, q13, q23] <;>
    ring_nf <;>
    simp [two_eq_zero', add_comm, add_left_comm]

variable {x}

lemma inQ_xord (a : Axis) (i : Flat a) : InQ a (xord a i) ∧ InQ i.val (xord a i) := by
  unfold xord InQ
  by_cases h : i.val < a
  · rw [dif_pos h]; exact ⟨Or.inr rfl, Or.inl rfl⟩
  · rw [dif_neg h]; exact ⟨Or.inl rfl, Or.inr rfl⟩

lemma eq_xord_iff (a : Axis) (i : Flat a) (q : AxPair) :
    q = xord a i ↔ (q.val = (i.val, a) ∨ q.val = (a, i.val)) := by
  constructor
  · rintro rfl
    unfold xord
    by_cases h : i.val < a
    · rw [dif_pos h]; exact Or.inl rfl
    · rw [dif_neg h]; exact Or.inr rfl
  · rintro (h | h)
    · have hl : i.val < a := by have := q.property; rw [h] at this; exact this
      unfold xord
      rw [dif_pos hl]
      exact Subtype.ext h
    · have hl : ¬ i.val < a := by
        have := q.property; rw [h] at this; exact not_lt.mpr this.le
      unfold xord
      rw [dif_neg hl]
      exact Subtype.ext h

/-- **The `ℤ/2` sheet**: the faces of the plane `(i, a)` at `x_a = −1`, `x_i = s`. -/
def xsheetZ (a : Axis) (i : Flat a) (s : Per (x i.val)) : XFace x → ZMod 2 := fun p =>
  if p.1 a = -1 ∧ p.1 i.val = s ∧ p.2 = xord a i then 1 else 0

lemma xstep_ne (b c : Axis) (h : c ≠ b) (p : XSite x) : (p + xstep x b) c = p c := by
  show p c + xstep x b c = p c
  rw [xstep, Pi.single_eq_of_ne h, add_zero]

/-- **The sheet is closed**: `d2 (sheet) = 0`. -/
theorem xsheetZ_closed (a : Axis) (i : Flat a) (s : Per (x i.val)) : xd2 x *ᵥ xsheetZ a i s = 0 := by
  funext c
  obtain ⟨p, m⟩ := c
  rw [xd2_mulVec, Pi.zero_apply]
  refine sum_eq_zero fun r _ => ?_
  split_ifs with hm
  · rfl
  · simp only [xsheetZ]
    by_cases hr : r = xord a i
    · subst hr
      have h3 := (thirdAx_spec m (xord a i) hm).2
      have ha : thirdAx m (xord a i) ≠ a := fun h => h3 (by rw [h]; exact (inQ_xord a i).1)
      have hi : thirdAx m (xord a i) ≠ i.val := fun h => h3 (by rw [h]; exact (inQ_xord a i).2)
      simp only [xstep_ne _ _ (Ne.symm ha), xstep_ne _ _ (Ne.symm hi)]
      split_ifs <;> rfl
    · simp [hr]

end Cochains

/-! ## The twisted `ℤ/2` torus with four periods -/

section Twisted

variable {x : Axis → Side}

lemma negEl_central (h : Z2G.El) : negEl * h = h * negEl := by
  rcases el_cases h with rfl | rfl <;> simp

lemma xface_sig (s : XEdge x → ZMod 2) (p : XFace x) :
    xface (G := Z2G) (sig ∘ s) p = sig ((xd1 x *ᵥ s) p) := by
  rw [xd1_mulVec]
  simp only [xface, Function.comp, sig_inv, sig_add]

lemma xtwEnergy_sig (c : XFace x → ZMod 2) (s : XEdge x → ZMod 2) :
    xtwEnergy (G := Z2G) (sig ∘ c) (sig ∘ s) = 2 * wt (c + xd1 x *ᵥ s) := by
  simp only [xtwEnergy, Function.comp, xface_sig, ← sig_add, price_sig]
  rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_comm]
  rfl

/-- **Their twisted torus of `ℤ/2` with four periods is the explicit twisted sum.** -/
theorem xtwistZ_sig (β : ℝ) (c : XFace x → ZMod 2) :
    xtwistZ Z2G x (sig ∘ c) β
      = (1 / 2) ^ Fintype.card (XEdge x) * ∑ s : XEdge x → ZMod 2, Real.exp (-2 * β) ^ wt (c + xd1 x *ᵥ s) := by
  unfold xtwistZ
  rw [integral_fintype (Integrable.of_finite)]
  have hpt : ∀ U : XConfig Z2G x, (xprior Z2G x).real {U} = (1 / 2) ^ Fintype.card (XEdge x) := by
    intro U
    rw [Measure.real, xprior, ← Set.univ_pi_singleton, Measure.pi_pi]
    simp only [probHaar_single, prod_const, card_univ]
    rw [ENNReal.toReal_pow]
    norm_num
  simp only [hpt, smul_eq_mul, ← mul_sum]
  congr 1
  have hb : Function.Bijective fun s : XEdge x → ZMod 2 => sig ∘ s :=
    ⟨fun s t h => funext fun l => sig_bijective.1 (congrFun h l),
      fun U => ⟨fun l => Classical.choose (sig_bijective.2 (U l)),
        funext fun l => Classical.choose_spec (sig_bijective.2 (U l))⟩⟩
  refine (Fintype.sum_equiv (Equiv.ofBijective _ hb) _ _ fun s => ?_).symm
  simp only [Equiv.ofBijective_apply]
  rw [xtwEnergy_sig, ← Real.exp_nat_mul]
  congr 1
  ring

lemma negEl_pow (r : ZMod 2) : negEl ^ r.val = sig r := by
  rcases zmod2_cases r with rfl | rfl
  · simp [sig]
  · rw [show (1 : ZMod 2).val = 1 from rfl, pow_one]
    simp [sig]

/-- **The 't Hooft twist of a sheet by `sig r` is `sig` of `r` times the `ℤ/2` sheet.** -/
lemma xsheetTwist_sig (r : ZMod 2) (a : Axis) (i : Flat a) (s : Per (rest a x i)) (f : XFace x) :
    xsheetTwist a (sig r) i s f = sig (r * xsheetZ a i s f) := by
  unfold xsheetTwist xsheetZ
  by_cases h1 : f.1 a = -1 ∧ f.1 i.val = s
  · rw [if_pos h1]
    by_cases h2 : f.2.val = (i.val, a)
    · have hq : f.2 = xord a i := (eq_xord_iff a i f.2).mpr (Or.inl h2)
      rw [if_pos h2, if_pos ⟨h1.1, h1.2, hq⟩, sig_inv, mul_one]
    · by_cases h3 : f.2.val = (a, i.val)
      · have hq : f.2 = xord a i := (eq_xord_iff a i f.2).mpr (Or.inr h3)
        rw [if_neg h2, if_pos h3, if_pos ⟨h1.1, h1.2, hq⟩, mul_one]
      · have hq : f.2 ≠ xord a i := fun h => ((eq_xord_iff a i f.2).mp h).elim h2 h3
        rw [if_neg h2, if_neg h3, if_neg (fun h => hq h.2.2), mul_zero]
        simp [sig]
  · rw [if_neg h1, if_neg (fun h => h1 ⟨h.1, h.2.1⟩), mul_zero]
    simp [sig]

/-- **The three sheet twists by `negEl^{r_k}` are `sig ∘ (r₀A + r₁B + r₂C)`** for the `ℤ/2` sheets. -/
lemma xtripleTwist_sig (a : Axis) (r₀ r₁ r₂ : ZMod 2) (i j l : Flat a) (s₀ : Per (rest a x i))
    (s₁ : Per (rest a x j)) (s₂ : Per (rest a x l)) :
    xtripleTwist a (negEl ^ r₀.val) (negEl ^ r₁.val) (negEl ^ r₂.val) i j l s₀ s₁ s₂
      = sig ∘ (r₀ • xsheetZ a i s₀ + r₁ • xsheetZ a j s₁ + r₂ • xsheetZ a l s₂) := by
  funext f
  simp only [xtripleTwist, negEl_pow, xsheetTwist_sig, Function.comp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← sig_add, ← sig_add]
  congr 1
  ring

end Twisted

/-! ## Poisson over the 2-cycles -/

section Poisson

variable (x : Axis → Side)

/-- The weight `y^{|ω|}` on the closed plaquette fields, `0` elsewhere. -/
def closedWeight (y : ℝ) (w : XFace x → ZMod 2) : ℝ := if xd2 x *ᵥ w = 0 then y ^ wt w else 0

/-- **The closed-field sum with the character of a 2-cycle**: `G(τ) = Σ_{ω closed} y^{|ω|} (−1)^{τ·ω}`. -/
def xG (y : ℝ) (τ : XFace x → ZMod 2) : ℝ := hat (closedWeight x y) τ

lemma xG_eq (y : ℝ) (τ : XFace x → ZMod 2) :
    xG x y τ = ∑ w ∈ univ.filter (fun w : XFace x → ZMod 2 => xd2 x *ᵥ w = 0), y ^ wt w * sgn (τ ⬝ᵥ w) := by
  unfold xG hat closedWeight
  rw [sum_filter]
  refine sum_congr rfl fun w _ => ?_
  split_ifs <;> simp

variable {x}

/-- **Poisson over the 2-cycles, closed fields only**: for a closed `c`,
`Σ_s y^{|c + d1 s|} = 2^{|E| − |F|} Σ_{τ : d1ᵀτ = 0} G(τ) (−1)^{τ·c}`. -/
theorem sum_twisted (y : ℝ) {c : XFace x → ZMod 2} (hc : xd2 x *ᵥ c = 0) :
    ∑ s : XEdge x → ZMod 2, y ^ wt (c + xd1 x *ᵥ s)
      = (2 : ℝ) ^ Fintype.card (XEdge x) / 2 ^ Fintype.card (XFace x)
        * ∑ τ ∈ kerT (xd1 x), xG x y τ * sgn (τ ⬝ᵥ c) := by
  have hp := poisson (xd1 x) (closedWeight x y) c
  have hf : ∀ s : XEdge x → ZMod 2, closedWeight x y (c + xd1 x *ᵥ s) = y ^ wt (c + xd1 x *ᵥ s) := by
    intro s
    unfold closedWeight
    rw [if_pos (by rw [mulVec_add, hc, xd2_xd1, add_zero])]
  simp only [hf] at hp
  have hk := card_ker_mul (xd1 x)
  have hT : (0 : ℝ) < (kerT (xd1 x)).card := by
    exact_mod_cast card_pos.mpr ⟨0, by simp [kerT]⟩
  have hk' : ((kerM (xd1 x)).card : ℝ)
      = (kerT (xd1 x)).card * 2 ^ Fintype.card (XEdge x) / 2 ^ Fintype.card (XFace x) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast hk
  rw [hk'] at hp
  unfold xG
  have h2 : (0 : ℝ) < 2 ^ Fintype.card (XFace x) := by positivity
  field_simp at hp ⊢
  nlinarith [hp, hT]

/-- **The twisted `ℤ/2` torus with four periods as a sum over 2-cycles**: for closed `A`, `B`, `C`,
`Z(sig ∘ (r₀A + r₁B + r₂C)) = 2^{−|F|} Σ_τ (−1)^{r₀ τ·A} (−1)^{r₁ τ·B} (−1)^{r₂ τ·C} G(τ)`. -/
theorem xtwistZ_cycles (β : ℝ) {A B C : XFace x → ZMod 2} (hA : xd2 x *ᵥ A = 0) (hB : xd2 x *ᵥ B = 0)
    (hC : xd2 x *ᵥ C = 0) (r₀ r₁ r₂ : ZMod 2) :
    xtwistZ Z2G x (sig ∘ (r₀ • A + r₁ • B + r₂ • C)) β
      = ∑ τ ∈ kerT (xd1 x), sgn (r₀ * (τ ⬝ᵥ A)) * (sgn (r₁ * (τ ⬝ᵥ B)) * (sgn (r₂ * (τ ⬝ᵥ C))
          * ((1 / 2) ^ Fintype.card (XFace x) * xG x (Real.exp (-2 * β)) τ))) := by
  have hc : xd2 x *ᵥ (r₀ • A + r₁ • B + r₂ • C) = 0 := by
    rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul, hA, hB, hC]
    simp
  rw [xtwistZ_sig, sum_twisted _ hc, ← mul_assoc, mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, sgn_add, sgn_add]
  have hE : (1 / 2 : ℝ) ^ Fintype.card (XEdge x) * (2 ^ Fintype.card (XEdge x) / 2 ^ Fintype.card (XFace x))
      = (1 / 2) ^ Fintype.card (XFace x) := by
    rw [_root_.one_div_pow, _root_.one_div_pow]
    field_simp
  rw [hE]
  ring

end Poisson

/-! ## The average over the twists selects the cycles -/

section Average

lemma chi_two_one : chi 2 (1 : ZMod 2) = -1 := by
  have hsq : chi 2 (1 : ZMod 2) * chi 2 1 = 1 := by
    rw [← AddChar.map_add_eq_mul, show (1 : ZMod 2) + 1 = 0 from rfl, AddChar.map_zero_eq_one]
  have hne : chi 2 (1 : ZMod 2) ≠ 1 := by
    intro h
    have h0 : chi 2 (1 : ZMod 2) = chi 2 0 := by rw [h, AddChar.map_zero_eq_one]
    exact one_ne_zero (ZMod.injective_stdAddChar h0)
  have hm : (chi 2 (1 : ZMod 2) - 1) * (chi 2 1 + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hm with h | h
  · exact absurd (sub_eq_zero.mp h) hne
  · exact eq_neg_of_add_eq_zero_left h

/-- **The character of `ZMod 2` is the sign.** -/
lemma chi_two (a : ZMod 2) : chi 2 a = ((sgn a : ℝ) : ℂ) := by
  rcases zmod2_cases a with rfl | rfl
  · simp
  · rw [chi_two_one, sgn_one]
    push_cast
    ring

lemma chi_two_neg (a : ZMod 2) : chi 2 (-a) = ((sgn a : ℝ) : ℂ) := by
  rw [chi_two, ZMod.neg_eq_self_mod_two]

lemma univ_zmod2 : (univ : Finset (ZMod 2)) = {0, 1} := by decide

/-- The average over `r ∈ ℤ/2` of `χ(−re) (−1)^{ra}` is `[a = e]`. -/
lemma avg_two (a e : ZMod 2) (F : ℂ) :
    ((2 : ℕ) : ℂ)⁻¹ * ∑ r : ZMod 2, chi 2 (-(r * e)) * (((sgn (r * a) : ℝ) : ℂ) * F) = if a = e then F else 0 := by
  rw [univ_zmod2, sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  simp only [chi_two_neg, zero_mul, one_mul, sgn_zero]
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases e with rfl | rfl <;>
    simp <;> ring

/-- **The average over the twists selects the cycles**: for a sum over `η ∈ S` of terms with the sign
`(−1)^{r a(η)}`, the average over `r` with `χ(−re)` keeps the `η` with `a(η) = e`. -/
lemma avg_sum {α : Type*} (S : Finset α) (a : α → ZMod 2) (e : ZMod 2) (F : α → ℂ) :
    ((2 : ℕ) : ℂ)⁻¹ * ∑ r : ZMod 2, chi 2 (-(r * e)) * ∑ η ∈ S, ((sgn (r * a η) : ℝ) : ℂ) * F η
      = ∑ η ∈ S.filter (fun η => a η = e), F η := by
  rw [sum_filter, ← sum_congr rfl (fun η _ => avg_two (a η) e (F η))]
  simp only [mul_sum]
  exact sum_comm

end Average

/-! ## The `ℤ/2` sectors of their kernel -/

section Sector

variable {x : Axis → Side}

/-- **The 2-cycles of a sector**: those whose intersection numbers with the three sheets are `e`. -/
def sectorCycles (A B C : XFace x → ZMod 2) (e : ZMod 2 × ZMod 2 × ZMod 2) : Finset (XFace x → ZMod 2) :=
  (kerT (xd1 x)).filter fun τ => τ ⬝ᵥ A = e.1 ∧ τ ⬝ᵥ B = e.2.1 ∧ τ ⬝ᵥ C = e.2.2

variable {n : Side}

/-- **The `ℤ/2` sector of their kernel as a sum over 2-cycles**: at the period `M`,
`Z_e(M) = 2^{−|F|} Σ_{τ 2-cycle, τ·sheet_k = e_k} G(τ)` on the torus with periods `(M; n, n, n)`, `|F| = 6 n³ M`,
`G(τ) = Σ_{ω closed} e^{−2β|ω|} (−1)^{τ·ω}`. -/
theorem brickSectorZ_cycles {β : ℝ} (hβ : 0 ≤ β) (i j l : Flat YM.timeAxis) (s : Per n)
    (e : ZMod 2 × ZMod 2 × ZMod 2) (M : Side) :
    SectorRatio.brickSectorZ (G := Z2G) (n := n) β SectorProduct.negEl_sq i j l s e M
      = (1 / 2) ^ Fintype.card (XFace (slabX n M))
        * ∑ τ ∈ sectorCycles (xsheetZ YM.timeAxis i (perCast YM.timeAxis (rest_slabX n M) i s))
            (xsheetZ YM.timeAxis j (perCast YM.timeAxis (rest_slabX n M) j s))
            (xsheetZ YM.timeAxis l (perCast YM.timeAxis (rest_slabX n M) l s)) e,
          xG (slabX n M) (Real.exp (-2 * β)) τ := by
  rw [brickSectorZ_xtwist hβ negEl_central SectorProduct.negEl_sq i j l s e M]
  simp only [xtripleTwist_sig, xtwistZ_cycles β (xsheetZ_closed _ _ _) (xsheetZ_closed _ _ _)
    (xsheetZ_closed _ _ _), Complex.ofReal_sum, Complex.ofReal_mul]
  simp only [avg_sum]
  rw [← mul_sum, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  congr 1
  unfold sectorCycles
  simp only [filter_filter, and_assoc]

/-- **The cycle sum of a sector**: `S_e(M) = Σ_{τ 2-cycle, τ·sheet_k = e_k} G(τ)` on the torus `(M; n, n, n)`. -/
def cycleSum (n : Side) (β : ℝ) (i j l : Flat YM.timeAxis) (s : Per n) (e : ZMod 2 × ZMod 2 × ZMod 2) (M : Side) : ℝ :=
  ∑ τ ∈ sectorCycles (xsheetZ YM.timeAxis i (perCast YM.timeAxis (rest_slabX n M) i s))
      (xsheetZ YM.timeAxis j (perCast YM.timeAxis (rest_slabX n M) j s))
      (xsheetZ YM.timeAxis l (perCast YM.timeAxis (rest_slabX n M) l s)) e,
    xG (slabX n M) (Real.exp (-2 * β)) τ

lemma brickSectorZ_cycleSum {β : ℝ} (hβ : 0 ≤ β) (i j l : Flat YM.timeAxis) (s : Per n)
    (e : ZMod 2 × ZMod 2 × ZMod 2) (M : Side) :
    SectorRatio.brickSectorZ (G := Z2G) (n := n) β SectorProduct.negEl_sq i j l s e M
      = (1 / 2) ^ Fintype.card (XFace (slabX n M)) * cycleSum n β i j l s e M :=
  brickSectorZ_cycles hβ i j l s e M

lemma brickSectorZ_cycleSum_two {β : ℝ} (hβ : 0 ≤ β) (i j l : Flat YM.timeAxis) (s : Per n)
    (e : ZMod 2 × ZMod 2 × ZMod 2) (M : Side) :
    SectorRatio.brickSectorZ (G := Z2G) (n := n) β SectorProduct.negEl_sq i j l s e (2 * (M : ℕ))
      = (1 / 2) ^ Fintype.card (XFace (slabX n (2 * M))) * cycleSum n β i j l s e (2 * M) := by
  rw [← brickSectorZ_cycleSum hβ i j l s e (2 * M), PNat.mul_coe]
  rfl

lemma card_xsite (x : Axis → Side) : Fintype.card (XSite x) = ∏ c, ((x c : ℕ+) : ℕ) := by
  rw [Fintype.card_pi]
  simp [ZMod.card]

/-- The number of faces doubles with the time period. -/
lemma card_slab_double (M : Side) :
    Fintype.card (XFace (slabX n (2 * M))) = 2 * Fintype.card (XFace (slabX n M)) := by
  simp only [XFace, Fintype.card_prod, card_xsite, Fin.prod_univ_four, slabX]
  simp [YM.timeAxis, Fin.ext_iff, PNat.mul_coe]
  ring

/-- **The `ℤ/2` sector's time defect is that of its cycle sum**: the factor `2^{−|F|}` cancels exactly, so
`2 log Z_e(M) − log Z_e(2M) = 2 log S_e(M) − log S_e(2M)`. -/
theorem brickSectorDefect_cycles {β : ℝ} (hβ : 0 ≤ β) (i j l : Flat YM.timeAxis) (s : Per n)
    (e : ZMod 2 × ZMod 2 × ZMod 2) (M : Side) (h1 : cycleSum n β i j l s e M ≠ 0)
    (h2 : cycleSum n β i j l s e (2 * M) ≠ 0) :
    SectorRatio.brickSectorDefect (G := Z2G) (n := n) β SectorProduct.negEl_sq i j l s e M
      = 2 * Real.log (cycleSum n β i j l s e M) - Real.log (cycleSum n β i j l s e (2 * M)) := by
  have hd : SectorRatio.brickSectorDefect (G := Z2G) (n := n) β SectorProduct.negEl_sq i j l s e M
      = 2 * Real.log (SectorRatio.brickSectorZ (G := Z2G) (n := n) β SectorProduct.negEl_sq i j l s e M)
        - Real.log (SectorRatio.brickSectorZ (G := Z2G) (n := n) β SectorProduct.negEl_sq i j l s e (2 * (M : ℕ))) :=
    rfl
  rw [hd, brickSectorZ_cycleSum hβ, brickSectorZ_cycleSum_two hβ, card_slab_double, pow_mul',
    Real.log_mul (by positivity) h1, Real.log_mul (by positivity) h2]
  simp only [Real.log_pow]
  push_cast
  ring

end Sector

/-! ## The door at `SO(3) × ℤ/2` with the cycle sums -/

open YangMills.TwoComponent YangMills.SectorProduct in
/-- **The terminal at `SO(3) × ℤ/2` from the time defect of `SO(3) ⊕ 1₄` and the cycle sums of the `ℤ/2`
sectors**: along every family their construction returns for `SO(3) × ℤ/2`, the time defect of `SO(3) ⊕ 1₄` falling
like `e^{−ΔP}`, and for every sheet coordinate and every sector `e` the cycle sums at `4β/7` positive at the periods
`n` and `2n` with `2 log S_e(n) − log S_e(2n) ≤ e^{−ΔP}`. -/
theorem jointExistenceWithGapAt₂_cycles
    (h : ∀ C : YM.Family G₂, C.Makes → C.path.levels.clock.kernel.penalty = 1 →
      ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
        (∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse, SliceDoubling.defect (G := SO) (n := C.side x.1 x.2) YM.timeAxis
          (C.beta x.1 x.2) (C.side x.1 x.2).val ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ)))) ∧
        (∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse, ∀ (s : Per (C.side x.1 x.2)) (e : ZMod 2 × ZMod 2 × ZMod 2),
          0 < cycleSum (C.side x.1 x.2) (4 / 7 * C.beta x.1 x.2) ax0 ax1 ax2 s e (C.side x.1 x.2) ∧
          0 < cycleSum (C.side x.1 x.2) (4 / 7 * C.beta x.1 x.2) ax0 ax1 ax2 s e (2 * C.side x.1 x.2) ∧
          2 * Real.log (cycleSum (C.side x.1 x.2) (4 / 7 * C.beta x.1 x.2) ax0 ax1 ax2 s e (C.side x.1 x.2))
            - Real.log (cycleSum (C.side x.1 x.2) (4 / 7 * C.beta x.1 x.2) ax0 ax1 ax2 s e (2 * C.side x.1 x.2))
            ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ))))) :
    ConnectedStart.JointExistenceWithGapAt gauge₂ := by
  refine jointExistenceWithGapAt₂ fun C hm hp o S F => ⟨(h C hm hp o S F).1, ?_⟩
  obtain ⟨Δ, hΔ, hev⟩ := (h C hm hp o S F).2
  refine ⟨Δ, hΔ, hev.mono fun x hx s e => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hx s e
  have hβ : 0 ≤ 4 / 7 * C.beta x.1 x.2 := by
    have := TimeDefectRoute.beta_nonneg hm x.1 x.2
    positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [brickSectorZ_cycleSum hβ]
    positivity
  · rw [brickSectorZ_cycleSum_two hβ]
    positivity
  · rw [brickSectorDefect_cycles hβ _ _ _ _ _ _ h1.ne' h2.ne']
    exact h3

end YangMills.SectorCycles
