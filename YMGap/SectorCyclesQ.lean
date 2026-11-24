import YMGap.SectorCycles
import YMGap.ZNDuality

/-!
# The `ℤ_q` electric-flux sectors as sums over `ℤ_q` 2-cycles: step (B) for every `q` (2026-11-24)

## Where this comes from

Tom, 2026-11-24: "see what else this wires to for the proof please"; to "Build step (B) for ℤ_q here: coset
Poisson plus the signed torus complex?", "Yes, build (B)". P4a (`ProofPath.componentsSectorDefects`) asks the sectors'
time defects at a group whose components are the powers of a central element of order `q`. For `SO(3) × ℤ/2` the
record does it in five steps: (A) a joint sector is a character sum of twisted tori (`SectorFourier`, `SectorTorus`,
every `q`); (B) for `ℤ/2` each twisted torus is a sum over 2-cycles (`SectorCycles`, by `Z2Poisson`); (C)–(E) the
cluster bounds and the family (`SignedTail`, `TimeCover`, `CycleCount`, `CycleDefect`, `CycleDoor`). This file is
(B) for every `q`, with the Fourier calculus of `ZNDuality`.

## What is here

1. **The gauge structure `ℤ_q ⊂ U(1)`.** `ezU`, `ezHom`, `zqsub` (the `q`-th roots of unity), **`ZqG q`**; `ez k`
   `= e^{2πik/q}` in it: `ez_add`, `ez_neg`, `ez_bijective`, `card_el`, `ez_central`, `ez_pow_val`
   (`z^{r.val} = ez r`, `z = ez 1`), `ez_pow_q`; **`price_ez`**: the price is `1 − cos(2πk/q)`;
   **`probHaar_single`**: their Haar measure gives each element `1/q`.
2. **The signed cochains on the torus with four periods.** `xd1q`, in the orientation of their `xface`:
   `(d₁s)(p, μν) = s(p, μ) + s(p + μ̂, ν) − s(p + ν̂, μ) − s(p, ν)`; `cubeSign`, `xd2q` (each face of the cube missing
   `m` with the sign `(−1)^k` of its outside axis); **`xd2q_xd1q`**: `d₂ d₁ = 0` with signs. The record's `xd1`,
   `xd2` are the unsigned `ℤ/2` matrices.
3. **Their twisted torus.** `wq q β a = e^{−β(1 − cos 2πa/q)}`; `xface_ez`, `xtwEnergy_ez`; **`xtwistZ_ez`**:
   their twisted `ℤ_q` torus with four periods is `q^{−|E|} Σ_s Π_p w_β((c + d₁s)_p)`.
4. **Poisson summation over a coset, on `ℤ_q`.** `hatq`; **`sum_chi_dot`** (orthogonality on `ℤ_q^P`);
   **`fourier_inv`**; **`poisson_coset`**: for any matrix `A`,
   `Σ_s F(c + As) = q^{|L|}/q^{|P|} Σ_{τ : Aᵀτ = 0} F̂(τ) χ(τ·c)`, from orthogonality alone (no double annihilator,
   so `q` need not be prime).
5. **The signed sheets.** `xsheetQ` (`+1` on `(a, i)`, `−1` on `(i, a)`, as their `xsheetTwist`); `xsheetTwist_ez`;
   **`xtripleTwist_ez`**: the three sheet twists by `z^{r_k}` are `e^{2πi(r₀A + r₁B + r₂C)/q}`; **`xsheetQ_closed`**.
6. **The sectors as sums over 2-cycles.** `closedWq`, `xGq` (`G(τ) = Σ_{ω closed} Π_p w_β(ω_p) χ(−τ·ω)`),
   `cyclesQ` (`d₁ᵀτ = 0`); **`sum_twisted_q`**; **`xtwistZ_cycles_q`**; `avg_q`, **`avg_sum_q`** (the average over
   the twists with `χ(−re)` keeps the cycles with `τ·sheet = e`); `sectorCyclesQ`; **`brickSectorZ_cycles_q`**: the
   joint sector of their kernel for `ZqG q` at the period `M` is `Re(q^{−|F|} Σ_{τ ∈ sector} G(τ))` on the torus
   `(M; n, n, n)`; `cycleSumQ`; **`brickSectorDefect_cycles_q`**: its time defect is `2 log S_e(M) − log S_e(2M)`,
   the factor `q^{−|F|}` cancelling. These are the `ℤ_q` forms of `SectorCycles.brickSectorZ_cycles` and
   `brickSectorDefect_cycles`.

## What it does not

* **On no route yet, and why.** `ZqG q` alone is not simple, so `ComponentsTerminal` does not ask it. The group P4a
  asks is the block product `G₀ × ℤ_q` (`BlockProduct.prodGauge`). From here it still needs the sector product (the
  `ℤ_q` counterpart of `SectorProduct.jointExistenceWithGapAt₂`: the centre twist acts on the `ℤ_q` block only, so its
  sectors are this file's sectors times the connected factor's untwisted torus) and steps (C)–(E) for `ℤ_q`
  (the bounds on `G(τ)/G(0)`, the time-doubling defect of `G(0)`, the count of the cycles in a sector).
* `G(τ)` is not shown real here; the sector is its real part.

Standard axioms (checked 2026-11-24).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.SectorCyclesQ

open MeasureTheory Function Finset Matrix
open YM YM.Lattice YM.Wilson YM.Slice
open YangMills.TorusLattice YangMills.TorusTwist YangMills.SectorTorus YangMills.Z2Torus YangMills.FluxSectors
open YangMills.SectorCycles

variable (q : ℕ) [NeZero q]

/-! ## 1. The gauge structure `ℤ_q ⊂ U(1)` -/

lemma chi_mul_star (k : ZMod q) : chi q k * star (chi q k) = 1 := by
  rw [chi_star, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

/-- `k ↦ e^{2πik/q}`, a scalar of `U(1)`. -/
def ezU (k : ZMod q) : GaugeU 0 :=
  ⟨(chi q k) • (1 : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℂ), by
    rw [Matrix.mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, mul_one, chi_mul_star, one_smul]⟩

lemma ezU_add (a b : ZMod q) : ezU q (a + b) = ezU q a * ezU q b := by
  apply Subtype.ext
  show (chi q (a + b)) • (1 : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℂ) = (chi q a • 1) * (chi q b • 1)
  rw [AddChar.map_add_eq_mul, smul_mul_smul_comm, mul_one]

lemma ezU_zero : ezU q 0 = 1 := by
  apply Subtype.ext
  show (chi q 0) • (1 : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℂ) = 1
  rw [AddChar.map_zero_eq_one, one_smul]

/-- The homomorphism `ℤ_q → U(1)`. -/
def ezHom : Multiplicative (ZMod q) →* GaugeU 0 where
  toFun k := ezU q (Multiplicative.toAdd k)
  map_one' := ezU_zero q
  map_mul' a b := ezU_add q _ _

/-- The `q`-th roots of unity in `U(1)`. -/
def zqsub : Subgroup (GaugeU 0) := (ezHom q).range

lemma isClosed_zq : IsClosed (zqsub q : Set (GaugeU 0)) := by
  rw [zqsub, MonoidHom.coe_range]
  exact (Set.finite_range _).isClosed

/-- **The gauge structure `ℤ_q ⊂ U(1)`.** -/
def ZqG : Gauge := ⟨0, zqsub q, isClosed_zq q⟩

/-- `k ↦ e^{2πik/q}` in `ZqG`. -/
def ez (k : ZMod q) : (ZqG q).El := ⟨ezU q k, ⟨Multiplicative.ofAdd k, rfl⟩⟩

lemma ez_add (a b : ZMod q) : ez q (a + b) = ez q a * ez q b := Subtype.ext (ezU_add q a b)

lemma ez_zero : ez q 0 = 1 := Subtype.ext (ezU_zero q)

lemma ez_neg (a : ZMod q) : ez q (-a) = (ez q a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← ez_add, neg_add_cancel, ez_zero]

lemma ez_injective : Function.Injective (ez q) := by
  intro a b h
  have h1 := congrArg (fun u : (ZqG q).El => (ZqG q).mat u 0 0) h
  change (chi q a • (1 : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℂ)) 0 0
    = (chi q b • (1 : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℂ)) 0 0 at h1
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
  exact ZMod.injective_stdAddChar h1

lemma ez_surjective : Function.Surjective (ez q) := by
  rintro ⟨u, ⟨k, rfl⟩⟩
  exact ⟨Multiplicative.toAdd k, rfl⟩

lemma ez_bijective : Function.Bijective (ez q) := ⟨ez_injective q, ez_surjective q⟩

instance : Fintype (ZqG q).El := Fintype.ofBijective (ez q) (ez_bijective q)

lemma card_el : Fintype.card (ZqG q).El = q := by
  rw [← Fintype.card_of_bijective (ez_bijective q), ZMod.card]

lemma ez_central (h : (ZqG q).El) : ez q 1 * h = h * ez q 1 := by
  obtain ⟨k, rfl⟩ := ez_surjective q h
  rw [← ez_add, ← ez_add, add_comm]

lemma ez_pow (n : ℕ) : ez q 1 ^ n = ez q n := by
  induction n with
  | zero => simp [ez_zero]
  | succ n ih => rw [pow_succ, ih, ← ez_add]; push_cast; rfl

lemma ez_pow_val (r : ZMod q) : ez q 1 ^ r.val = ez q r := by rw [ez_pow, ZMod.natCast_zmod_val]

lemma ez_pow_q : ez q 1 ^ q = 1 := by rw [ez_pow, ZMod.natCast_self, ez_zero]

/-- **The price of `e^{2πik/q}` is `1 − cos(2πk/q)`.** -/
lemma price_ez (k : ZMod q) : (ZqG q).price (ez q k) = 1 - (chi q k).re := by
  show 1 - ((chi q k) • (1 : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℂ)).trace.re / ((0 + 1 : ℕ) : ℝ) = _
  rw [Matrix.trace_smul, Matrix.trace_one]
  simp

/-- **Their Haar measure is uniform**: each element has measure `1/q`. -/
theorem probHaar_single (u : (ZqG q).El) : (ZqG q).probHaar {u} = 1 / q := by
  have hinv : ∀ v : (ZqG q).El, (ZqG q).probHaar {v} = (ZqG q).probHaar {1} := by
    intro v
    have := measure_preimage_mul (ZqG q).probHaar v {v}
    have hpre : (fun h => v * h) ⁻¹' {v} = {(1 : (ZqG q).El)} := by
      ext h; simp
    rw [hpre] at this; exact this.symm
  have htot : ∑ v : (ZqG q).El, (ZqG q).probHaar {v} = 1 := by
    rw [sum_measure_singleton, coe_univ, measure_univ]
  simp only [hinv, sum_const, card_univ, card_el, nsmul_eq_mul] at htot
  rw [hinv u, ENNReal.eq_div_iff (by exact_mod_cast NeZero.ne q) (by simp)]
  exact htot

/-! ## 2. The signed cochains on the torus with four periods -/

section Cochains

open YangMills.SectorCycles

variable (x : Axis → Side)

/-- **The signed plaquette coboundary**, in the orientation of their `xface`:
`(d₁s)(p, μν) = s(p, μ) + s(p + μ̂, ν) − s(p + ν̂, μ) − s(p, ν)`. -/
def xd1q : Matrix (XFace x) (XEdge x) (ZMod q) := fun p l =>
  (if l = (p.1, p.2.val.1) then 1 else 0) + (if l = (p.1 + xstep x p.2.val.1, p.2.val.2) then 1 else 0)
    - (if l = (p.1 + xstep x p.2.val.2, p.2.val.1) then 1 else 0) - (if l = (p.1, p.2.val.2) then 1 else 0)

lemma xd1q_mulVec (s : XEdge x → ZMod q) (p : XFace x) :
    (xd1q q x *ᵥ s) p = s (p.1, p.2.val.1) + s (p.1 + xstep x p.2.val.1, p.2.val.2)
      - s (p.1 + xstep x p.2.val.2, p.2.val.1) - s (p.1, p.2.val.2) := by
  simp [mulVec, dotProduct, xd1q, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]

/-- The sign of a face in the cube that misses `m`: `(−1)^k`, `k` the place of the cube's axis outside the face
among the cube's three axes. -/
def cubeSign (m : Axis) (pq : AxPair) : ZMod q :=
  if ((thirdAx m pq).val - (if m.val < (thirdAx m pq).val then 1 else 0)) % 2 = 0 then 1 else -1

/-- **The signed cube coboundary**: `(d₂ω)(p, m) = Σ_k (−1)^k (ω(p + t̂_k, t_k-face) − ω(p, t_k-face))`. -/
def xd2q : Matrix (XCube x) (XFace x) (ZMod q) := fun c p =>
  if InQ c.2 p.2 then 0 else
    cubeSign q c.2 p.2 * ((if p.1 = c.1 + xstep x (thirdAx c.2 p.2) then 1 else 0) - (if p.1 = c.1 then 1 else 0))

lemma xd2q_mulVec (ω : XFace x → ZMod q) (c : XCube x) :
    (xd2q q x *ᵥ ω) c
      = ∑ pq : AxPair, if InQ c.2 pq then 0 else
          cubeSign q c.2 pq * (ω (c.1 + xstep x (thirdAx c.2 pq), pq) - ω (c.1, pq)) := by
  simp only [mulVec, dotProduct, xd2q]
  rw [Fintype.sum_prod_type_right]
  refine sum_congr rfl fun pq _ => ?_
  split_ifs with h
  · simp
  · simp [mul_sub, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]

/-- **Exact is closed, with signs**: `d₂ d₁ = 0` on every torus with four periods. -/
theorem xd2q_xd1q (s : XEdge x → ZMod q) : xd2q q x *ᵥ (xd1q q x *ᵥ s) = 0 := by
  funext c
  obtain ⟨p, m⟩ := c
  rw [xd2q_mulVec, sum_plaqAxes]
  simp only [xd1q_mulVec, Pi.zero_apply]
  fin_cases m <;>
    simp [InQ, thirdAx, cubeSign, q01, q02, q03, q12, q13, q23] <;>
    ring_nf

end Cochains

/-! ## 3. Their twisted `ℤ_q` torus with four periods -/

section Twisted

open YangMills.SectorCycles

variable {q} {x : Axis → Side}

/-- The `ℤ_q` plaquette weight at coupling `β`: `e^{−β(1 − cos 2πa/q)}`. -/
def wq (q : ℕ) [NeZero q] (β : ℝ) (a : ZMod q) : ℝ := Real.exp (-β * (1 - (chi q a).re))

lemma xface_ez (s : XEdge x → ZMod q) (p : XFace x) :
    xface (G := ZqG q) (ez q ∘ s) p = ez q ((xd1q q x *ᵥ s) p) := by
  rw [xd1q_mulVec]
  simp only [xface, Function.comp, ← ez_neg, ← ez_add]
  congr 1; ring

lemma xtwEnergy_ez (c : XFace x → ZMod q) (s : XEdge x → ZMod q) :
    xtwEnergy (G := ZqG q) (ez q ∘ c) (ez q ∘ s) = ∑ p, (1 - (chi q ((c + xd1q q x *ᵥ s) p)).re) := by
  simp only [xtwEnergy, Function.comp, xface_ez, ← ez_add, price_ez, Pi.add_apply]

/-- **Their twisted torus of `ℤ_q` with four periods is the explicit twisted sum**:
`Z(e^{2πic/q}) = q^{−|E|} Σ_s Π_p w_β((c + d₁s)_p)`. -/
theorem xtwistZ_ez (β : ℝ) (c : XFace x → ZMod q) :
    xtwistZ (ZqG q) x (ez q ∘ c) β
      = (1 / q) ^ Fintype.card (XEdge x) * ∑ s : XEdge x → ZMod q, ∏ p, wq q β ((c + xd1q q x *ᵥ s) p) := by
  unfold xtwistZ
  rw [integral_fintype (Integrable.of_finite)]
  have hpt : ∀ U : XConfig (ZqG q) x, (xprior (ZqG q) x).real {U} = (1 / q) ^ Fintype.card (XEdge x) := by
    intro U
    rw [Measure.real, xprior, ← Set.univ_pi_singleton, Measure.pi_pi]
    simp only [probHaar_single, prod_const, card_univ]
    rw [ENNReal.toReal_pow]
    simp
  simp only [hpt, smul_eq_mul, ← mul_sum]
  congr 1
  have hb : Function.Bijective fun s : XEdge x → ZMod q => ez q ∘ s :=
    ⟨fun s t h => funext fun l => ez_injective q (congrFun h l),
      fun U => ⟨fun l => Classical.choose (ez_surjective q (U l)),
        funext fun l => Classical.choose_spec (ez_surjective q (U l))⟩⟩
  refine (Fintype.sum_equiv (Equiv.ofBijective _ hb) _ _ fun s => ?_).symm
  simp only [Equiv.ofBijective_apply]
  rw [xtwEnergy_ez, mul_sum, Real.exp_sum]
  rfl

end Twisted

/-! ## 4. Poisson summation over a coset, on `ℤ_q` -/

section Poisson

variable {q} {L P : Type*} [Fintype L] [Fintype P] [DecidableEq L] [DecidableEq P]

/-- The Fourier transform on `ℤ_q^P`: `F̂(τ) = Σ_ω F(ω) χ(−τ·ω)`. -/
def hatq (F : (P → ZMod q) → ℂ) (τ : P → ZMod q) : ℂ := ∑ ω, F ω * chi q (-(τ ⬝ᵥ ω))

/-- **Orthogonality on `ℤ_q^P`**: `Σ_τ χ(τ·u) = q^{|P|} [u = 0]`. -/
theorem sum_chi_dot (u : P → ZMod q) :
    ∑ τ : P → ZMod q, chi q (τ ⬝ᵥ u) = if u = 0 then (q : ℂ) ^ Fintype.card P else 0 := by
  have e : ∀ τ : P → ZMod q, chi q (τ ⬝ᵥ u) = ∏ p, chi q (τ p * u p) := fun τ => by
    rw [dotProduct]; exact YangMills.ZNDuality.char_sum univ _
  simp_rw [e]
  rw [← Fintype.prod_sum (fun p t => chi q (t * u p))]
  have h1 : ∀ p, ∑ t : ZMod q, chi q (t * u p) = if u p = 0 then (q : ℂ) else 0 := fun p => by
    have := AddChar.sum_mulShift (u p) (ZMod.isPrimitive_stdAddChar q)
    simp only [ZMod.card] at this
    rw [this]; split_ifs <;> simp
  simp_rw [h1]
  by_cases hu : u = 0
  · simp [hu]
  · rw [if_neg hu]
    obtain ⟨p, hp⟩ : ∃ p, u p ≠ 0 := by
      by_contra h; push Not at h; exact hu (funext h)
    exact prod_eq_zero (mem_univ p) (by simp [hp])

/-- **Fourier inversion on `ℤ_q^P`.** -/
theorem fourier_inv (F : (P → ZMod q) → ℂ) (y : P → ZMod q) :
    F y = ((q : ℂ) ^ Fintype.card P)⁻¹ * ∑ τ, hatq F τ * chi q (τ ⬝ᵥ y) := by
  have hq : ((q : ℂ) ^ Fintype.card P) ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne q)
  unfold hatq
  simp only [sum_mul]
  rw [sum_comm]
  have : ∀ ω, ∑ τ : P → ZMod q, F ω * chi q (-(τ ⬝ᵥ ω)) * chi q (τ ⬝ᵥ y) =
      F ω * (if y - ω = 0 then (q : ℂ) ^ Fintype.card P else 0) := fun ω => by
    rw [← sum_chi_dot, mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    rw [mul_assoc, ← AddChar.map_add_eq_mul, dotProduct_sub]; ring_nf
  simp_rw [this, sub_eq_zero, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
  field_simp

/-- **Poisson summation over a coset of the image**: for any matrix `A`,
`Σ_s F(c + A s) = q^{|L|}/q^{|P|} Σ_{τ : Aᵀτ = 0} F̂(τ) χ(τ·c)`. Only orthogonality is used. -/
theorem poisson_coset (A : Matrix P L (ZMod q)) (F : (P → ZMod q) → ℂ) (c : P → ZMod q) :
    ∑ s : L → ZMod q, F (c + A *ᵥ s)
      = (q : ℂ) ^ Fintype.card L / (q : ℂ) ^ Fintype.card P
        * ∑ τ ∈ univ.filter (fun τ : P → ZMod q => Aᵀ *ᵥ τ = 0), hatq F τ * chi q (τ ⬝ᵥ c) := by
  have hq : ((q : ℂ) ^ Fintype.card P) ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne q)
  simp_rw [fourier_inv F (c + A *ᵥ _)]
  rw [← mul_sum, sum_comm]
  have : ∀ τ : P → ZMod q, ∑ s : L → ZMod q, hatq F τ * chi q (τ ⬝ᵥ (c + A *ᵥ s)) =
      hatq F τ * chi q (τ ⬝ᵥ c) * (if Aᵀ *ᵥ τ = 0 then (q : ℂ) ^ Fintype.card L else 0) := fun τ => by
    rw [← sum_chi_dot, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [dotProduct_add, AddChar.map_add_eq_mul, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm s]
    ring
  simp_rw [this, mul_ite, mul_zero]
  rw [← sum_filter, mul_sum, mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  ring

end Poisson

/-! ## 5. The signed sheets -/

section Sheets

open YangMills.SectorCycles

variable {q} {x : Axis → Side}

/-- **The signed `ℤ_q` sheet**: on the faces of the plane `(i, a)` at `x_a = −1`, `x_i = s`, `+1` on the
orientation `(a, i)` and `−1` on `(i, a)`, as their 't Hooft twist (`TorusTwist.xsheetTwist`). -/
def xsheetQ (q : ℕ) [NeZero q] (a : Axis) (i : Flat a) (s : Per (x i.val)) : XFace x → ZMod q := fun f =>
  if f.1 a = -1 ∧ f.1 i.val = s then
    (if f.2.val = (i.val, a) then -1 else if f.2.val = (a, i.val) then 1 else 0)
  else 0

lemma xsheetTwist_ez (r : ZMod q) (a : Axis) (i : Flat a) (s : Per (rest a x i)) (f : XFace x) :
    xsheetTwist a (ez q r) i s f = ez q (r * xsheetQ q a i s f) := by
  unfold xsheetTwist xsheetQ
  split_ifs <;> simp [ez_neg, ez_zero]

/-- **The three sheet twists by `z^{r_k}`, `z = e^{2πi/q}`, are `e^{2πi(r₀A + r₁B + r₂C)/q}`.** -/
lemma xtripleTwist_ez (a : Axis) (r₀ r₁ r₂ : ZMod q) (i j l : Flat a) (s₀ : Per (rest a x i))
    (s₁ : Per (rest a x j)) (s₂ : Per (rest a x l)) :
    xtripleTwist a (ez q 1 ^ r₀.val) (ez q 1 ^ r₁.val) (ez q 1 ^ r₂.val) i j l s₀ s₁ s₂
      = ez q ∘ (r₀ • xsheetQ q a i s₀ + r₁ • xsheetQ q a j s₁ + r₂ • xsheetQ q a l s₂) := by
  funext f
  simp only [xtripleTwist, ez_pow_val, xsheetTwist_ez, Function.comp, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [← ez_add, ← ez_add]
  congr 1; ring

/-- **The signed sheet is closed**: `d₂ (sheet) = 0`. -/
theorem xsheetQ_closed (a : Axis) (i : Flat a) (s : Per (x i.val)) : xd2q q x *ᵥ xsheetQ q a i s = 0 := by
  funext c
  obtain ⟨p, m⟩ := c
  rw [xd2q_mulVec, Pi.zero_apply]
  refine sum_eq_zero fun r _ => ?_
  split_ifs with hm
  · rfl
  · simp only [xsheetQ]
    by_cases hr : r = xord a i
    · subst hr
      have h3 := (thirdAx_spec m (xord a i) hm).2
      have ha : thirdAx m (xord a i) ≠ a := fun h => h3 (by rw [h]; exact (inQ_xord a i).1)
      have hi : thirdAx m (xord a i) ≠ i.val := fun h => h3 (by rw [h]; exact (inQ_xord a i).2)
      simp only [xstep_ne _ _ (Ne.symm ha), xstep_ne _ _ (Ne.symm hi), sub_self, mul_zero]
    · have h1 : r.val ≠ (i.val, a) := fun h => hr ((eq_xord_iff a i r).mpr (Or.inl h))
      have h2 : r.val ≠ (a, i.val) := fun h => hr ((eq_xord_iff a i r).mpr (Or.inr h))
      simp [h1, h2]

end Sheets

/-! ## 6. The `ℤ_q` sectors as sums over `ℤ_q` 2-cycles -/

section Cycles

variable {q} {x : Axis → Side}

/-- The weight `Π_p w_β(ω_p)` on the closed plaquette fields, `0` elsewhere. -/
def closedWq (q : ℕ) [NeZero q] (x : Axis → Side) (β : ℝ) (ω : XFace x → ZMod q) : ℂ :=
  if xd2q q x *ᵥ ω = 0 then ((∏ p, wq q β (ω p) : ℝ) : ℂ) else 0

/-- **The closed-field sum with the character of a 2-cycle**: `G(τ) = Σ_{ω closed} Π_p w_β(ω_p) χ(−τ·ω)`. -/
def xGq (q : ℕ) [NeZero q] (x : Axis → Side) (β : ℝ) (τ : XFace x → ZMod q) : ℂ := hatq (closedWq q x β) τ

/-- The `ℤ_q` 2-cycles, `d₁ᵀτ = 0`. -/
def cyclesQ (q : ℕ) [NeZero q] (x : Axis → Side) : Finset (XFace x → ZMod q) :=
  univ.filter fun τ => (xd1q q x)ᵀ *ᵥ τ = 0

/-- **Poisson over the `ℤ_q` 2-cycles, closed fields only**: for a closed `c`,
`Σ_s Π_p w_β((c + d₁s)_p) = q^{|E| − |F|} Σ_{τ 2-cycle} G(τ) χ(τ·c)`. -/
theorem sum_twisted_q (β : ℝ) {c : XFace x → ZMod q} (hc : xd2q q x *ᵥ c = 0) :
    ∑ s : XEdge x → ZMod q, ((∏ p, wq q β ((c + xd1q q x *ᵥ s) p) : ℝ) : ℂ)
      = (q : ℂ) ^ Fintype.card (XEdge x) / (q : ℂ) ^ Fintype.card (XFace x)
        * ∑ τ ∈ cyclesQ q x, xGq q x β τ * chi q (τ ⬝ᵥ c) := by
  have hf : ∀ s : XEdge x → ZMod q, closedWq q x β (c + xd1q q x *ᵥ s)
      = ((∏ p, wq q β ((c + xd1q q x *ᵥ s) p) : ℝ) : ℂ) := by
    intro s; unfold closedWq; rw [if_pos (by rw [mulVec_add, hc, xd2q_xd1q, add_zero])]
  simp_rw [← hf]
  exact poisson_coset (xd1q q x) (closedWq q x β) c

/-- **Their twisted `ℤ_q` torus with four periods as a sum over 2-cycles**: for closed `A`, `B`, `C`,
`Z(e^{2πi(r₀A + r₁B + r₂C)/q}) = q^{−|F|} Σ_τ χ(r₀τ·A) χ(r₁τ·B) χ(r₂τ·C) G(τ)`. -/
theorem xtwistZ_cycles_q (β : ℝ) {A B C : XFace x → ZMod q} (hA : xd2q q x *ᵥ A = 0)
    (hB : xd2q q x *ᵥ B = 0) (hC : xd2q q x *ᵥ C = 0) (r₀ r₁ r₂ : ZMod q) :
    (xtwistZ (ZqG q) x (ez q ∘ (r₀ • A + r₁ • B + r₂ • C)) β : ℂ)
      = ∑ τ ∈ cyclesQ q x, chi q (r₀ * (τ ⬝ᵥ A)) * (chi q (r₁ * (τ ⬝ᵥ B)) * (chi q (r₂ * (τ ⬝ᵥ C))
          * ((1 / (q : ℂ)) ^ Fintype.card (XFace x) * xGq q x β τ))) := by
  have hc : xd2q q x *ᵥ (r₀ • A + r₁ • B + r₂ • C) = 0 := by
    rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul, hA, hB, hC]
    simp
  rw [xtwistZ_ez, Complex.ofReal_mul, Complex.ofReal_sum, sum_twisted_q β hc, ← mul_assoc, mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hE : (((1 / q : ℝ) ^ Fintype.card (XEdge x) : ℝ) : ℂ)
      * ((q : ℂ) ^ Fintype.card (XEdge x) / (q : ℂ) ^ Fintype.card (XFace x))
      = (1 / (q : ℂ)) ^ Fintype.card (XFace x) := by
    push_cast
    rw [one_div, inv_pow, inv_pow]
    have h1 : (q : ℂ) ^ Fintype.card (XEdge x) ≠ 0 := pow_ne_zero _ hq
    have h2 : (q : ℂ) ^ Fintype.card (XFace x) ≠ 0 := pow_ne_zero _ hq
    field_simp
  rw [hE]
  ring

/-- The average over `r ∈ ℤ_q` of `χ(−re) χ(ra)` is `[a = e]`. -/
lemma avg_q (a e : ZMod q) (F : ℂ) :
    (q : ℂ)⁻¹ * ∑ r : ZMod q, chi q (-(r * e)) * (chi q (r * a) * F) = if a = e then F else 0 := by
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have e1 : ∀ r : ZMod q, chi q (-(r * e)) * (chi q (r * a) * F) = chi q (r * (a - e)) * F := fun r => by
    rw [← mul_assoc, ← AddChar.map_add_eq_mul]; ring_nf
  simp_rw [e1, ← sum_mul]
  have h := AddChar.sum_mulShift (a - e) (ZMod.isPrimitive_stdAddChar q)
  simp only [ZMod.card] at h
  rw [show ∑ r : ZMod q, chi q (r * (a - e)) = ∑ r : ZMod q, ZMod.stdAddChar (r * (a - e)) from rfl, h]
  by_cases hae : a = e
  · rw [if_pos (sub_eq_zero.2 hae), if_pos hae]; field_simp
  · rw [if_neg (fun h => hae (sub_eq_zero.1 h)), if_neg hae]; simp

/-- **The average over the twists selects the cycles**: the average over `r` with `χ(−re)` of a sum of terms
with `χ(r a(η))` keeps the `η` with `a(η) = e`. -/
lemma avg_sum_q {α : Type*} (S : Finset α) (a : α → ZMod q) (e : ZMod q) (F : α → ℂ) :
    (q : ℂ)⁻¹ * ∑ r : ZMod q, chi q (-(r * e)) * ∑ η ∈ S, chi q (r * a η) * F η
      = ∑ η ∈ S.filter (fun η => a η = e), F η := by
  rw [sum_filter, ← sum_congr rfl (fun η _ => avg_q (a η) e (F η))]
  simp only [mul_sum]
  exact sum_comm

/-- **The 2-cycles of a sector**: those whose intersection numbers with the three sheets are `e`. -/
def sectorCyclesQ (A B C : XFace x → ZMod q) (e : ZMod q × ZMod q × ZMod q) : Finset (XFace x → ZMod q) :=
  (cyclesQ q x).filter fun τ => τ ⬝ᵥ A = e.1 ∧ τ ⬝ᵥ B = e.2.1 ∧ τ ⬝ᵥ C = e.2.2

variable {n : Side}

/-- **The `ℤ_q` sector of their kernel as a sum over `ℤ_q` 2-cycles**: at the period `M`,
`Z_e(M) = Re(q^{−|F|} Σ_{τ 2-cycle, τ·sheet_k = e_k} G(τ))` on the torus with periods `(M; n, n, n)`. -/
theorem brickSectorZ_cycles_q {β : ℝ} (hβ : 0 ≤ β) (i j l : Flat YM.timeAxis) (s : Per n)
    (e : ZMod q × ZMod q × ZMod q) (M : Side) :
    SectorRatio.brickSectorZ (G := ZqG q) (n := n) β (ez_pow_q q) i j l s e M
      = ((1 / (q : ℂ)) ^ Fintype.card (XFace (slabX n M))
        * ∑ τ ∈ sectorCyclesQ (xsheetQ q YM.timeAxis i (perCast YM.timeAxis (rest_slabX n M) i s))
            (xsheetQ q YM.timeAxis j (perCast YM.timeAxis (rest_slabX n M) j s))
            (xsheetQ q YM.timeAxis l (perCast YM.timeAxis (rest_slabX n M) l s)) e,
          xGq q (slabX n M) β τ).re := by
  rw [brickSectorZ_xtwist hβ (ez_central q) (ez_pow_q q) i j l s e M]
  simp only [xtripleTwist_ez, xtwistZ_cycles_q β (xsheetQ_closed _ _ _) (xsheetQ_closed _ _ _)
    (xsheetQ_closed _ _ _)]
  simp only [avg_sum_q]
  rw [← mul_sum]
  unfold sectorCyclesQ
  simp only [filter_filter, and_assoc]

/-- **The cycle sum of a `ℤ_q` sector**: `S_e(M) = Re Σ_{τ 2-cycle, τ·sheet_k = e_k} G(τ)` on `(M; n, n, n)`. -/
def cycleSumQ (q : ℕ) [NeZero q] (n : Side) (β : ℝ) (i j l : Flat YM.timeAxis) (s : Per n)
    (e : ZMod q × ZMod q × ZMod q) (M : Side) : ℝ :=
  (∑ τ ∈ sectorCyclesQ (xsheetQ q YM.timeAxis i (perCast YM.timeAxis (rest_slabX n M) i s))
      (xsheetQ q YM.timeAxis j (perCast YM.timeAxis (rest_slabX n M) j s))
      (xsheetQ q YM.timeAxis l (perCast YM.timeAxis (rest_slabX n M) l s)) e,
    xGq q (slabX n M) β τ).re

lemma brickSectorZ_cycleSumQ {β : ℝ} (hβ : 0 ≤ β) (i j l : Flat YM.timeAxis) (s : Per n)
    (e : ZMod q × ZMod q × ZMod q) (M : Side) :
    SectorRatio.brickSectorZ (G := ZqG q) (n := n) β (ez_pow_q q) i j l s e M
      = (1 / (q : ℝ)) ^ Fintype.card (XFace (slabX n M)) * cycleSumQ q n β i j l s e M := by
  rw [brickSectorZ_cycles_q hβ, show (1 / (q : ℂ)) ^ Fintype.card (XFace (slabX n M))
    = (((1 / (q : ℝ)) ^ Fintype.card (XFace (slabX n M)) : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  rfl

lemma brickSectorZ_cycleSumQ_two {β : ℝ} (hβ : 0 ≤ β) (i j l : Flat YM.timeAxis) (s : Per n)
    (e : ZMod q × ZMod q × ZMod q) (M : Side) :
    SectorRatio.brickSectorZ (G := ZqG q) (n := n) β (ez_pow_q q) i j l s e (2 * (M : ℕ))
      = (1 / (q : ℝ)) ^ Fintype.card (XFace (slabX n (2 * M))) * cycleSumQ q n β i j l s e (2 * M) := by
  rw [← brickSectorZ_cycleSumQ hβ i j l s e (2 * M), PNat.mul_coe]
  rfl

/-- **The `ℤ_q` sector's time defect is that of its cycle sum**: the factor `q^{−|F|}` cancels exactly, so
`2 log Z_e(M) − log Z_e(2M) = 2 log S_e(M) − log S_e(2M)`. -/
theorem brickSectorDefect_cycles_q {β : ℝ} (hβ : 0 ≤ β) (i j l : Flat YM.timeAxis) (s : Per n)
    (e : ZMod q × ZMod q × ZMod q) (M : Side) (h1 : cycleSumQ q n β i j l s e M ≠ 0)
    (h2 : cycleSumQ q n β i j l s e (2 * M) ≠ 0) :
    SectorRatio.brickSectorDefect (G := ZqG q) (n := n) β (ez_pow_q q) i j l s e M
      = 2 * Real.log (cycleSumQ q n β i j l s e M) - Real.log (cycleSumQ q n β i j l s e (2 * M)) := by
  have hd : SectorRatio.brickSectorDefect (G := ZqG q) (n := n) β (ez_pow_q q) i j l s e M
      = 2 * Real.log (SectorRatio.brickSectorZ (G := ZqG q) (n := n) β (ez_pow_q q) i j l s e M)
        - Real.log (SectorRatio.brickSectorZ (G := ZqG q) (n := n) β (ez_pow_q q) i j l s e (2 * (M : ℕ))) :=
    rfl
  have hq : (0 : ℝ) < 1 / (q : ℝ) := by
    have : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    positivity
  rw [hd, brickSectorZ_cycleSumQ hβ, brickSectorZ_cycleSumQ_two hβ, card_slab_double, pow_mul',
    Real.log_mul (pow_pos hq _).ne' h1, Real.log_mul (pow_pos (pow_pos hq _) _).ne' h2]
  simp only [Real.log_pow]
  push_cast
  ring

end Cycles

end YangMills.SectorCyclesQ
