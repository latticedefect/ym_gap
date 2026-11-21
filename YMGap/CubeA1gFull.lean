import YMGap.CubeA1g

/-!
# The A₁g rung from the full partition functions: the cube route asks no more than line A's period rate (2026-11-20)

## Where this comes from

The open step S6 of `CubeSkeleton` is `A1gRungAt C o`: at all large lattices, at one period `N`,
`(ZA(N)² − ZA(2N)) ZA(N)² < 2 ρᴺ ZA(2N)²`, `ρ = φ^{−n a}`. The A₁g block is a sub-block of the full spectrum with the
same top (the vacuum is cube-fixed, `CubeVacuum.vacuum_fixed`), so its traces are controlled by the full ones.

## What is here

* `heatQuad`: the symmetrised quadrature of `heat` alone (insertion `0`) as a `CubeQuad` with the cube projection, with
  the limits of its fixed-block traces (`ZA`) and its vacuum in the fixed block.
* At one quadrature level (any `CubeQuad` with the top in the fixed block), `s_M = Σ_a λ(true, a)^M`, `Z_M = Σ_x λ_x^M`:
  `s_N² − s_{2N} ≤ Z_N² − Z_{2N}`, `s_N ≤ Z_N`, `Z_{2N}⁴ ≤ s_{2N}² Z_N⁴` (`level_cross`, `level_dom`).
* **`ZA_facts`** (G1): `0 ≤ re ZA(N)`, `re ZA(N) ≤ re Z(N)`, `re ZA(2N) ≤ (re ZA(N))²`,
  `(re Z(2N) / re Z(N))² ≤ re ZA(2N)`, `0 < re ZA(N)`, with `Z(N)` their periodic partition function.
* **`rung_of_full`**: at one lattice, `(Z_N² − Z_{2N}) Z_N⁶ < 2 ρᴺ Z_{2N}⁴` gives the A₁g rung inequality at `N`.
* **`rung_of_defect`**: the same from the full time defect `D(N) = 2 log Z_N − log Z_{2N}`: `(e^D − 1) e^{3D} < 2 ρᴺ`.
* **`a1gRungAt_of_periodRate`** (G4 a): line A's period rate at one family, `periodDefect ≤ e^{−Δ·period}`, gives
  `A1gRungAt C o` with `n = Δ / (2 log φ)`.

## What it is

A proved sufficient condition from a stronger hypothesis: the period rate controls every sector, the A₁g rung only the
cube-fixed one. It shows the two open steps of the cube route (S5, the vanishing of the period defect, and S6) both
follow from line A's period rate at the family: the cube route asks no more than line A. It does not weaken S6.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.CubeSkeleton

open Filter Matrix MeasureTheory Function YangMills.CubeTransfer YangMills.TransferTrace YangMills.TraceConcentration
open YM YM.Lattice YM.Slice YM.TimeKernel YM.Analysis YangMills.SliceGaussLaw YangMills.TimeDefectRoute
open scoped Topology Matrix.Norms.Frobenius

/-! ## One quadrature level -/

section level

variable {G : YM.Gauge} {β : ℝ} {n : YM.Lattice.Side} {k : ℕ} {P0 P1 P2 : ℝ}

lemma sum_bool_split (Q : CubeQuad G β n k P0 P1 P2) (j M : ℕ) :
    ∑ x, Q.lamB j x ^ M = ∑ a, Q.lamB j (true, a) ^ M + ∑ a, Q.lamB j (false, a) ^ M := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]

/-- At one level, the fixed-block cross terms are at most the full ones, and the fixed traces at most the full. -/
lemma level_cross (Q : CubeQuad G β n k P0 P1 P2) (j N : ℕ) :
    (∑ a, Q.lamB j (true, a) ^ N) ^ 2 - ∑ a, Q.lamB j (true, a) ^ (2 * N)
        ≤ (∑ x, Q.lamB j x ^ N) ^ 2 - ∑ x, Q.lamB j x ^ (2 * N) ∧
      ∑ a, Q.lamB j (true, a) ^ N ≤ ∑ x, Q.lamB j x ^ N ∧
      ∑ a, Q.lamB j (true, a) ^ (2 * N) ≤ (∑ a, Q.lamB j (true, a) ^ N) ^ 2 := by
  have h2 : ∀ x, Q.lamB j x ^ (2 * N) = (Q.lamB j x ^ N) ^ 2 := fun x => by rw [← pow_mul, mul_comm]
  simp_rw [h2]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  have hs := sum_sq_le_sq_sum Finset.univ (fun a => Q.lamB j (true, a) ^ N)
    (fun a _ => pow_nonneg (Q.lamB_nonneg j _) N)
  have hr := sum_sq_le_sq_sum Finset.univ (fun a => Q.lamB j (false, a) ^ N)
    (fun a _ => pow_nonneg (Q.lamB_nonneg j _) N)
  have hs0 : 0 ≤ ∑ a, Q.lamB j (true, a) ^ N := Finset.sum_nonneg fun a _ => pow_nonneg (Q.lamB_nonneg j _) N
  have hr0 : 0 ≤ ∑ a, Q.lamB j (false, a) ^ N := Finset.sum_nonneg fun a _ => pow_nonneg (Q.lamB_nonneg j _) N
  refine ⟨?_, by linarith, hs⟩
  nlinarith [mul_nonneg hs0 hr0]

/-- At one level, with the top in the fixed block: `Z_{2N}⁴ ≤ s_{2N}² Z_N⁴`. -/
lemma level_dom (Q : CubeQuad G β n k P0 P1 P2) (j N : ℕ) (htop : (Q.topB j).1 = true) :
    (∑ x, Q.lamB j x ^ (2 * N)) ^ 4 ≤ (∑ a, Q.lamB j (true, a) ^ (2 * N)) ^ 2 * (∑ x, Q.lamB j x ^ N) ^ 4 := by
  set t := Q.lamB j (Q.topB j)
  have ht0 : 0 ≤ t := (Q.topB_pos j).le
  have hT : Q.topB j = (true, (Q.topB j).2) := by
    rcases h : Q.topB j with ⟨b, c⟩
    rw [h] at htop; simp only at htop; subst htop; rfl
  -- `Z_{2N} ≤ t^N Z_N`
  have hZ : ∑ x, Q.lamB j x ^ (2 * N) ≤ t ^ N * ∑ x, Q.lamB j x ^ N := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [show 2 * N = N + N by ring, pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Q.lamB_nonneg j _) (Q.le_topB j x) N)
      (pow_nonneg (Q.lamB_nonneg j _) N)
  -- `t^{2N} ≤ s_{2N}`
  have hs : t ^ (2 * N) ≤ ∑ a, Q.lamB j (true, a) ^ (2 * N) := by
    have := Finset.single_le_sum (f := fun a => Q.lamB j (true, a) ^ (2 * N))
      (fun a _ => pow_nonneg (Q.lamB_nonneg j _) _) (Finset.mem_univ (Q.topB j).2)
    rw [← hT] at this
    exact this
  have hZ0 : 0 ≤ ∑ x, Q.lamB j x ^ (2 * N) := Finset.sum_nonneg fun x _ => pow_nonneg (Q.lamB_nonneg j _) _
  have hZN0 : 0 ≤ ∑ x, Q.lamB j x ^ N := Finset.sum_nonneg fun x _ => pow_nonneg (Q.lamB_nonneg j _) _
  calc (∑ x, Q.lamB j x ^ (2 * N)) ^ 4 ≤ (t ^ N * ∑ x, Q.lamB j x ^ N) ^ 4 := pow_le_pow_left₀ hZ0 hZ 4
    _ = (t ^ (2 * N)) ^ 2 * (∑ x, Q.lamB j x ^ N) ^ 4 := by ring
    _ ≤ (∑ a, Q.lamB j (true, a) ^ (2 * N)) ^ 2 * (∑ x, Q.lamB j x ^ N) ^ 4 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg ht0 _) hs 2) (pow_nonneg hZN0 _)

/-- **The limits of the level inequalities.** For a `CubeQuad` with the top in the fixed block whose fixed traces
converge to `A_N`, `A_{2N}` (and full traces to `Z_N`, `Z_{2N}`, its own `traces`): `A_N² − A_{2N} ≤ Z_N² − Z_{2N}`,
`A_N ≤ Z_N`, `A_{2N} ≤ A_N²`, `Z_{2N}⁴ ≤ A_{2N}² Z_N⁴`, and `0 ≤ A_N`. -/
theorem limit_facts (Q : CubeQuad G β n k P0 P1 P2) (htop : ∀ j, (Q.topB j).1 = true) {N : ℕ} (hN : 0 < N)
    {A1 A2 : ℝ} (h1 : Tendsto (fun j => ∑ a, Q.lamB j (true, a) ^ N) atTop (𝓝 A1))
    (h2 : Tendsto (fun j => ∑ a, Q.lamB j (true, a) ^ (2 * N)) atTop (𝓝 A2)) :
    A1 ^ 2 - A2 ≤ (periodZ (G := G) (n := n) timeAxis β N).re ^ 2 - (periodZ (G := G) (n := n) timeAxis β (2 * N)).re
      ∧ A1 ≤ (periodZ (G := G) (n := n) timeAxis β N).re ∧ A2 ≤ A1 ^ 2
      ∧ (periodZ (G := G) (n := n) timeAxis β (2 * N)).re ^ 4 ≤ A2 ^ 2 * (periodZ (G := G) (n := n) timeAxis β N).re ^ 4
      ∧ 0 ≤ A1 := by
  have hZ1 : Tendsto (fun j => ∑ x, Q.lamB j x ^ N) atTop (𝓝 (periodZ (G := G) (n := n) timeAxis β N).re) :=
    (Q.traces N hN).congr fun j => (Q.sum_lamB_pow j N hN).symm
  have hZ2 : Tendsto (fun j => ∑ x, Q.lamB j x ^ (2 * N)) atTop
      (𝓝 (periodZ (G := G) (n := n) timeAxis β (2 * N)).re) :=
    (Q.traces (2 * N) (by omega)).congr fun j => (Q.sum_lamB_pow j (2 * N) (by omega)).symm
  refine ⟨le_of_tendsto_of_tendsto' ((h1.pow 2).sub h2) ((hZ1.pow 2).sub hZ2) fun j => (level_cross Q j N).1,
    le_of_tendsto_of_tendsto' h1 hZ1 fun j => (level_cross Q j N).2.1,
    le_of_tendsto_of_tendsto' h2 (h1.pow 2) fun j => (level_cross Q j N).2.2,
    le_of_tendsto_of_tendsto' (hZ2.pow 4) ((h2.pow 2).mul (hZ1.pow 4)) fun j => level_dom Q j N (htop j),
    ge_of_tendsto' h1 fun j => Finset.sum_nonneg fun a _ => pow_nonneg (Q.lamB_nonneg j _) N⟩

end level

/-! ## The symmetrised quadrature of `heat` alone -/

section heat

variable {G : YM.Gauge} {n : YM.Lattice.Side}

/-- **The symmetrised quadrature of `heat` as a `CubeQuad`** (insertion `0`, pairs `0`), with the cube projection, and
the limits of its fixed-block traces. -/
def heatQuad (β : ℝ) (hβ : 0 ≤ β) :
    {Q : CubeQuad G β n 1 0 0 0 //
      (∀ j, ∃ act : MulAction CubeG (Fin (Q.d j)),
        (Q.proj j).P = @avgMat (Q.d j) CubeG _ act _ ∧
        (∀ (g : CubeG) i i', Q.H j (act.smul g i) (act.smul g i') = Q.H j i i') ∧
        (∀ i i', 0 ≤ (Q.H j i i').re ∧ (Q.H j i i').im = 0)) ∧
      ∀ N, 0 < N → Tendsto (fun j => (trace (Q.H j ^ N * (Q.proj j).P)).re) atTop
        (𝓝 (ZA (G := G) (n := n) β N).re)} := by
  letI : @BorelSpace (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
  letI : @SecondCountableTopology (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace := instSecondCountableTopologyLeaf _
  letI : @CompactSpace (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (Leaf G YM.timeAxis n))
  letI : MulAction CubeG (Leaf G timeAxis n) := cubeAct
  have hcont := fun f : CubeG => cubeSmul_continuous (G := G) (n := n) f
  have hmp := fun f : CubeG => cubeSmul_measurePreserving (G := G) (n := n) f
  have hpos := YM.Slice.step_positive YM.timeAxis (G := G) (n := n) hβ
  have hT : Continuous (uncurry (heat (G := G) (n := n) YM.timeAxis β)) := heat_cont YM.timeAxis β
  have hTi := fun (f : CubeG) (x y : Leaf G timeAxis n) => heat_cubeAct (G := G) (n := n) β f x y
  have hZ1 : 0 < (closed (trans n G YM.timeAxis) [heat (G := G) (n := n) YM.timeAxis β]).re :=
    SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ one_pos
  have hev := eventually_atTop.mp
    (symMat_trace_pos (trans n G YM.timeAxis) CubeG hcont hmp _ hT hZ1)
  refine ⟨
    { d := fun j => Fintype.card (CubeG × Fin (Quad.shrink (Leaf G YM.timeAxis n) (j + hev.choose)).size)
      H := fun j => symMat (trans n G YM.timeAxis) CubeG (Quad.shrink (Leaf G YM.timeAxis n) (j + hev.choose))
        (heat (G := G) (n := n) YM.timeAxis β)
      psd := fun j => symMat_psd _ _ _ _ hpos
      trpos := fun j => hev.choose_spec _ (Nat.le_add_left _ _)
      traces := fun N hN =>
        (tendsto_add_atTop_iff_nat hev.choose).mpr
          ((Complex.continuous_re.tendsto _).comp
            (symMat_pow_tendsto (trans n G YM.timeAxis) CubeG hcont hmp _ hT hN))
      A := fun _ => 0
      z := fun _ => 1
      z_pos := fun _ => one_pos
      R := 0
      tend0 := tendsto_const_nhds.congr fun j => by simp
      tend1 := tendsto_const_nhds.congr fun j => by simp
      tend2 := tendsto_const_nhds.congr fun j => by simp
      proj := fun j =>
        letI := finAct CubeG (Quad.shrink (Leaf G YM.timeAxis n) (j + hev.choose))
        avgProj CubeG (symMat_invariant (trans n G YM.timeAxis) CubeG _ hTi) (fun _ _ _ => rfl) }, ?_, ?_⟩
  · intro j
    exact ⟨finAct CubeG (Quad.shrink (Leaf G YM.timeAxis n) (j + hev.choose)), rfl,
      fun g i i' => symMat_invariant (trans n G YM.timeAxis) CubeG _ hTi g i i',
      fun i i' => symMat_entry_real (trans n G YM.timeAxis) β _ i i'⟩
  · exact fun N hN => symHeat_avg_tendsto β hev.choose hN

/-- **The facts on `ZA`** (G1), from `heatQuad`: `0 < re ZA(N)`, `re ZA(N) ≤ re Z(N)`, `re ZA(2N) ≤ (re ZA(N))²`,
`re Z(2N)⁴ ≤ (re ZA(2N))² re Z(N)⁴`, and `(re ZA(N))² − re ZA(2N) ≤ (re Z(N))² − re Z(2N)`; `Z` their periodic
partition function. -/
theorem ZA_facts (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) :
    (ZA (G := G) (n := n) β N).re ^ 2 - (ZA (G := G) (n := n) β (2 * N)).re
        ≤ (periodZ (G := G) (n := n) timeAxis β N).re ^ 2 - (periodZ (G := G) (n := n) timeAxis β (2 * N)).re
      ∧ (ZA (G := G) (n := n) β N).re ≤ (periodZ (G := G) (n := n) timeAxis β N).re
      ∧ (ZA (G := G) (n := n) β (2 * N)).re ≤ (ZA (G := G) (n := n) β N).re ^ 2
      ∧ (periodZ (G := G) (n := n) timeAxis β (2 * N)).re ^ 4
          ≤ (ZA (G := G) (n := n) β (2 * N)).re ^ 2 * (periodZ (G := G) (n := n) timeAxis β N).re ^ 4
      ∧ 0 < (ZA (G := G) (n := n) β N).re := by
  obtain ⟨Q, hfix, hlim⟩ := heatQuad (G := G) (n := n) β hβ
  have htop : ∀ j, (Q.topB j).1 = true := by
    intro j
    obtain ⟨act, hP, hH, hpos⟩ := hfix j
    exact Q.top_true j (vacuum_fixed Q j CubeG (act := act) hP hH hpos)
  have h1 := (hlim N hN).congr fun j => (blockTrace_eq Q j hN).symm
  have h2 := (hlim (2 * N) (by omega)).congr fun j => (blockTrace_eq Q j (by omega)).symm
  obtain ⟨a, b, c, d, e⟩ := limit_facts Q htop hN h1 h2
  refine ⟨a, b, c, d, ?_⟩
  -- positivity: `0 < Z(2N)⁴ ≤ ZA(2N)² Z(N)⁴` and `ZA(2N) ≤ ZA(N)²`
  have hZ2 := SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ (show 0 < 2 * N by omega)
  have hA2 : 0 < (ZA (G := G) (n := n) β (2 * N)).re ^ 2 := by
    by_contra hle
    have h0 : (ZA (G := G) (n := n) β (2 * N)).re ^ 2 = 0 := le_antisymm (not_lt.mp hle) (sq_nonneg _)
    rw [h0, zero_mul] at d
    have := pow_pos hZ2 4
    linarith
  rcases e.lt_or_eq with h | h
  · exact h
  · exfalso
    rw [← h] at c
    have : (ZA (G := G) (n := n) β (2 * N)).re ≤ 0 := by simpa using c
    have hne : (ZA (G := G) (n := n) β (2 * N)).re ≠ 0 := by
      intro h0; rw [h0] at hA2; simp at hA2
    have hpos2 : 0 ≤ (ZA (G := G) (n := n) β (2 * N)).re := by
      obtain ⟨Q', hfix', hlim'⟩ := heatQuad (G := G) (n := n) β hβ
      have htop' : ∀ j, (Q'.topB j).1 = true := by
        intro j
        obtain ⟨act, hP, hH, hpos⟩ := hfix' j
        exact Q'.top_true j (vacuum_fixed Q' j CubeG (act := act) hP hH hpos)
      have h1' := (hlim' (2 * N) (by omega)).congr fun j => (blockTrace_eq Q' j (by omega)).symm
      have h2' := (hlim' (2 * (2 * N)) (by omega)).congr fun j => (blockTrace_eq Q' j (by omega)).symm
      exact (limit_facts Q' htop' (by omega) h1' h2').2.2.2.2
    exact hne (le_antisymm this hpos2)

/-- **At one lattice: the A₁g rung from the full partition functions.** `(Z_N² − Z_{2N}) Z_N⁶ < 2 ρᴺ Z_{2N}⁴` gives
`(ZA_N² − ZA_{2N}) ZA_N² < 2 ρᴺ ZA_{2N}²`. -/
theorem rung_of_full (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ((periodZ (G := G) (n := n) timeAxis β N).re ^ 2 - (periodZ (G := G) (n := n) timeAxis β (2 * N)).re)
        * (periodZ (G := G) (n := n) timeAxis β N).re ^ 6
      < 2 * ρ ^ N * (periodZ (G := G) (n := n) timeAxis β (2 * N)).re ^ 4) :
    ((ZA (G := G) (n := n) β N).re ^ 2 - (ZA (G := G) (n := n) β (2 * N)).re) * (ZA (G := G) (n := n) β N).re ^ 2
      < 2 * ρ ^ N * (ZA (G := G) (n := n) β (2 * N)).re ^ 2 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ZA_facts (G := G) (n := n) β hβ hN
  set A1 := (ZA (G := G) (n := n) β N).re
  set A2 := (ZA (G := G) (n := n) β (2 * N)).re
  set Z1 := (periodZ (G := G) (n := n) timeAxis β N).re
  set Z2 := (periodZ (G := G) (n := n) timeAxis β (2 * N)).re
  have hZ1 : 0 < Z1 := SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ hN
  have hc0 : 0 ≤ A1 ^ 2 - A2 := by linarith
  have hk : (A1 ^ 2 - A2) * A1 ^ 2 ≤ (Z1 ^ 2 - Z2) * Z1 ^ 2 :=
    mul_le_mul h1 (pow_le_pow_left₀ h5.le h2 2) (sq_nonneg _) (hc0.trans h1)
  have hZ4 : 0 < Z1 ^ 4 := pow_pos hZ1 4
  have hmain : (Z1 ^ 2 - Z2) * Z1 ^ 2 * Z1 ^ 4 < 2 * ρ ^ N * A2 ^ 2 * Z1 ^ 4 := by
    have e : (Z1 ^ 2 - Z2) * Z1 ^ 2 * Z1 ^ 4 = (Z1 ^ 2 - Z2) * Z1 ^ 6 := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 * ρ ^ N)
    nlinarith
  have := lt_of_mul_lt_mul_right hmain hZ4.le
  linarith

/-- **At one lattice: the A₁g rung from the full time defect.** With `D = 2 log Z_N − log Z_{2N}` (their
`SliceDoubling.defect`), `(e^D − 1) e^{3D} < 2 ρᴺ` gives the A₁g rung inequality at `N`. -/
theorem rung_of_defect (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : (Real.exp (SliceDoubling.defect (G := G) (n := n) timeAxis β N) - 1)
        * Real.exp (3 * SliceDoubling.defect (G := G) (n := n) timeAxis β N) < 2 * ρ ^ N) :
    ((ZA (G := G) (n := n) β N).re ^ 2 - (ZA (G := G) (n := n) β (2 * N)).re) * (ZA (G := G) (n := n) β N).re ^ 2
      < 2 * ρ ^ N * (ZA (G := G) (n := n) β (2 * N)).re ^ 2 := by
  refine rung_of_full β hβ hN hρ ?_
  set Z1 := (periodZ (G := G) (n := n) timeAxis β N).re
  set Z2 := (periodZ (G := G) (n := n) timeAxis β (2 * N)).re
  have hZ1 : 0 < Z1 := SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ hN
  have hZ2 : 0 < Z2 := SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ (show 0 < 2 * N by omega)
  have he : Real.exp (SliceDoubling.defect (G := G) (n := n) timeAxis β N) = Z1 ^ 2 / Z2 := by
    unfold SliceDoubling.defect
    rw [Real.exp_sub, ← Real.log_rpow hZ1, Real.exp_log (by positivity), Real.exp_log hZ2]
    norm_num
  have he3 : Real.exp (3 * SliceDoubling.defect (G := G) (n := n) timeAxis β N) = (Z1 ^ 2 / Z2) ^ 3 := by
    rw [show 3 * SliceDoubling.defect (G := G) (n := n) timeAxis β N
      = ((3 : ℕ) : ℝ) * SliceDoubling.defect (G := G) (n := n) timeAxis β N by push_cast; ring, Real.exp_nat_mul, he]
  rw [he, he3] at h
  have hZ24 : 0 < Z2 ^ 4 := pow_pos hZ2 4
  have e : (Z1 ^ 2 - Z2) * Z1 ^ 6 = (Z1 ^ 2 / Z2 - 1) * (Z1 ^ 2 / Z2) ^ 3 * Z2 ^ 4 := by
    field_simp
  rw [e]
  exact (mul_lt_mul_of_pos_right h hZ24).trans_le (le_of_eq rfl)

end heat

/-! ## G4 (a): line A's period rate gives the A₁g rung -/

open YangMills.GoldenCubeGap YangMills.H4Fold YangMills.ChessRoute YangMills.BraidTime YangMills.BraidLadder
open scoped goldenRatio

/-- **Line A's period rate at one family gives the A₁g rung**, with `n = Δ / (2 log φ)`: the rung at the torus's own
period `N = side`, where `ρᴺ = e^{−Δ·period/2}`. A sufficient condition from a stronger hypothesis (all sectors). -/
theorem a1gRungAt_of_periodRate {g : GaugeGroup} (C : YM.Family g.core) (hm : C.Makes) (o : YM.Extraction.Order)
    (h : ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse, periodDefect C x ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ)))) :
    A1gRungAt C o := by
  obtain ⟨Δ, hΔ, hev⟩ := h
  have hlogφ := log_φ_pos
  refine ⟨Δ / (2 * Real.log φ), by positivity, ?_⟩
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt (2 * Real.log 12 / Δ)
  filter_upwards [hev, eventually_period_ge C o P₀] with x hx hp
  set side := ((C.side x.1 x.2 : ℕ+) : ℕ)
  set per := (((C.S.period x.2 : ℕ+) : ℕ) : ℝ)
  have hside : 0 < side := (C.side x.1 x.2).pos
  refine ⟨side, hside, ?_⟩
  have hβ := beta_nonneg hm x.1 x.2
  refine rung_of_defect (C.beta x.1 x.2) hβ hside (rungFactor_pos _).le ?_
  set D := SliceDoubling.defect (G := g.core) (n := C.side x.1 x.2) timeAxis (C.beta x.1 x.2) side
  have hD : D ≤ Real.exp (-(Δ * per)) := hx
  have hD0 : 0 ≤ D := SliceDoubling.defect_nonneg YM.timeAxis _ hβ hside
  have hper : C.S.a x.1 * (side : ℝ) = per := C.S.span_side x.1 x.2
  have hP : (P₀ : ℝ) ≤ per := Nat.cast_le.mpr hp
  have hPlarge : 2 * Real.log 12 < Δ * per := by
    have := (div_lt_iff₀ hΔ).mp hP₀
    nlinarith
  -- `ρ^side = e^{−Δ per / 2}`
  have hρ : rungFactor (Δ / (2 * Real.log φ) * C.S.a x.1) ^ side = Real.exp (-(Δ * per / 2)) := by
    unfold rungFactor
    rw [← Real.exp_nat_mul]
    congr 1
    rw [← hper]
    field_simp
  rw [hρ]
  -- `D ≤ e^{−Δ per} ≤ 1/12`, so `(e^D − 1) e^{3D} ≤ 2D · 2 = 4D`
  have hsmall : Real.exp (-(Δ * per)) ≤ Real.exp (-(2 * Real.log 12)) := Real.exp_le_exp.mpr (by linarith)
  have h12 : Real.exp (-(2 * Real.log 12)) = 1 / 144 := by
    have h : Real.exp (2 * Real.log 12) = 144 := by
      rw [show 2 * Real.log 12 = Real.log (12 ^ 2) by rw [Real.log_pow]; norm_num, Real.exp_log (by norm_num)]
      norm_num
    rw [Real.exp_neg, h]; norm_num
  have hD1 : D ≤ 1 / 144 := by linarith
  have hexpD : Real.exp D ≤ 1 + 2 * D := by
    have h1 := TraceConcentration.exp_sub_one_le D
    have h2 : Real.exp D ≤ 2 :=
      (Real.exp_le_exp.mpr (show D ≤ 1 / 2 by linarith)).trans TraceConcentration.exp_half_le_two
    nlinarith
  have hexp3 : Real.exp (3 * D) ≤ 2 := by
    have : Real.exp (3 * D) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith)
    linarith [TraceConcentration.exp_half_le_two]
  have hlhs : (Real.exp D - 1) * Real.exp (3 * D) ≤ 4 * D := by
    have h1 : Real.exp D - 1 ≤ 2 * D := by linarith
    have h2 : 0 ≤ Real.exp D - 1 := by linarith [Real.add_one_le_exp D]
    nlinarith [Real.exp_pos (3 * D)]
  -- `4 e^{−Δ per} < 2 e^{−Δ per/2}` since `e^{Δ per/2} > 12`
  have hgap : 4 * Real.exp (-(Δ * per)) < 2 * Real.exp (-(Δ * per / 2)) := by
    have e1 : Real.exp (-(Δ * per)) = Real.exp (-(Δ * per / 2)) * Real.exp (-(Δ * per / 2)) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-(Δ * per / 2)) < 1 / 12 := by
      have : Real.exp (-(Δ * per / 2)) < Real.exp (-(Real.log 12)) := Real.exp_lt_exp.mpr (by linarith)
      have h : Real.exp (-(Real.log 12)) = 1 / 12 := by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
      linarith
    rw [e1]
    have hp := Real.exp_pos (-(Δ * per / 2))
    nlinarith
  linarith

/-- **Both open steps of the cube route from line A's period rate at one family**: the vanishing of the period defect
(S5) and the A₁g rung (S6). -/
theorem steps_of_periodRate {g : GaugeGroup} (C : YM.Family g.core) (hm : C.Makes) (o : YM.Extraction.Order)
    (h : ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse, periodDefect C x ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ)))) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ x in o.fuse, periodDefect C x < ε) ∧ A1gRungAt C o :=
  ⟨PenaltyOne.periodDefectAt_of_periodRateAt C o h, a1gRungAt_of_periodRate C hm o h⟩

end YangMills.CubeSkeleton
