import YMGap.ThermalStart

/-!
# Their four-period torus is symmetric under relabelling the axes (2026-11-22)

Tom, 2026-11-22: "okay keep solving and reducing proof". `TorusExtension` says of its extension: "No symmetry under
permutations of the periods is used: each direction has its own kernel." So the spatial doubling defects that
`ThermalWiring` and `ThermalStart` read as time defects along the spatial axes stayed on their own spatial kernels.
This file proves that symmetry for their lattice, and with it puts both readings on the time axis alone.

**What is proved.**
* **`boxZ_perm`**: for every permutation `σ` of the axes, `boxZ G (x ∘ σ) β = boxZ G x β`.
  * Relabelling the axes is a bijection of the links that preserves the Haar product (`relabel`, `relabel_mp`,
    from Mathlib's `measurePreserving_piCongrLeft`).
  * It sends each plaquette to a plaquette, or to its inverse when the two axes of its plane change order
    (`face2_relabel`, `face2_swap`), and `price` does not see the inverse (`Gauge.price_inv`).
  * So the Wilson energy is unchanged (`xenergy_eq`, the energy as half the sum over ordered pairs of axes;
    `xenergy_relabel`).
* **`torusL_perm`**: the same for the extension: `torusL G β (x ∘ τ) = torusL G β x` for every permutation `τ` of the
  four directions.
* **`D_swap`**: the doubling defect of any direction is a time defect, `D i x = D 0 (x ∘ swap 0 i)`.
* `D_cube`: on a cube every direction has the same defect, the time defect at the torus's own period.

**The readings on the time axis alone.** `timeDefect G β y` is the time defect at period `y 0` over the spatial box
`(y 1, y 2, y 3)`.
* **`doublingDefect_split_time`**: line A's start is
  `log Z(n) − log Z(2n)/16 = D_n(n)/2 + (4 D_{(2n,n,n)}(n) + 2 D_{(2n,2n,n)}(n) + D_{2n}(n))/16`.
  These are time defects at temperature `1/n`, over the spatial boxes `n³`, `2n·n²`, `(2n)²·n` and `(2n)³`. The last
  is their own torus of side `2n` at half its own period.
* **`wilsonVac_split_time`**: `ThermalWiring`'s vacuum term at depth `k` (with `M = 2^k · 2N`) is made of time defects
  at period `m`, over the spatial boxes `(M, m, m)`, `(2m, M, m)` and `(2m, 2m, M)`. These are long in one spatial
  direction.

**What it says.** Every open input of the thermal route is now one kind of number: the time defect of their transfer
at some period, over some spatial box, at the family's coupling. Which boxes are needed is what changes between the
routes. Line A needs the four boxes between `n³` and `(2n)³` at period `n`. `PeriodRateConnected` needs only `n³`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.TorusSymmetry

open MeasureTheory Finset
open YM YM.Lattice YM.Wilson YM.Slice YangMills.SliceGaussLaw YangMills.TorusLeaf YangMills.TorusLattice
open YangMills.TorusExtension YangMills.TraceDoublingFour

variable {G : Gauge}

/-! ## 1. The plaquette in any plane, and the energy as a sum over ordered pairs -/

/-- The holonomy round the plaquette at `s` in the plane of `μ` then `ν`, for any two axes. -/
def face2 {x : Axis → Side} (U : XConfig G x) (s : XSite x) (μ ν : Axis) : G.El :=
  U (s, μ) * U (s + xstep x μ, ν) * (U (s + xstep x ν, μ))⁻¹ * (U (s, ν))⁻¹

lemma face2_swap {x : Axis → Side} (U : XConfig G x) (s : XSite x) (μ ν : Axis) :
    face2 U s ν μ = (face2 U s μ ν)⁻¹ := by
  simp only [face2, mul_inv_rev, inv_inv, mul_assoc]

lemma price_face2_swap {x : Axis → Side} (U : XConfig G x) (s : XSite x) (μ ν : Axis) :
    G.price (face2 U s ν μ) = G.price (face2 U s μ ν) := by
  rw [face2_swap]; simp

/-- A symmetric function summed over the planes is half its sum over the ordered pairs of distinct axes. -/
lemma sum_pairs (g : Axis → Axis → ℝ) (hg : ∀ μ ν, g ν μ = g μ ν) :
    ∑ p : AxPair, g p.val.1 p.val.2 = (∑ μ : Axis, ∑ ν : Axis, if μ ≠ ν then g μ ν else 0) / 2 := by
  have h1 : ∑ p : AxPair, g p.val.1 p.val.2 = ∑ μ : Axis, ∑ ν : Axis, if μ < ν then g μ ν else 0 := by
    have := Finset.sum_subtype (F := (inferInstance : Fintype AxPair))
      (Finset.univ.filter fun p : Axis × Axis => p.1 < p.2)
      (p := fun p : Axis × Axis => p.1 < p.2) (by simp) (fun p : Axis × Axis => g p.1 p.2)
    rw [← this, Finset.sum_filter, Fintype.sum_prod_type]
  have h2 : (∑ μ : Axis, ∑ ν : Axis, if ν < μ then g μ ν else 0)
      = ∑ μ : Axis, ∑ ν : Axis, if μ < ν then g μ ν else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [hg]
  have h3 : (∑ μ : Axis, ∑ ν : Axis, if μ ≠ ν then g μ ν else 0)
      = (∑ μ : Axis, ∑ ν : Axis, if μ < ν then g μ ν else 0)
        + ∑ μ : Axis, ∑ ν : Axis, if ν < μ then g μ ν else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rcases lt_trichotomy μ ν with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le]
  rw [h1, h3, h2]; ring

/-- **The Wilson energy as half the sum over ordered pairs of distinct axes.** -/
lemma xenergy_eq {x : Axis → Side} (U : XConfig G x) :
    xenergy U = ∑ s : XSite x, (∑ μ : Axis, ∑ ν : Axis, if μ ≠ ν then G.price (face2 U s μ ν) else 0) / 2 := by
  unfold xenergy
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact sum_pairs (fun μ ν => G.price (face2 U s μ ν)) (fun μ ν => price_face2_swap U s μ ν)

/-! ## 2. Relabelling the axes -/

variable (σ : Equiv.Perm Axis)

/-- The sites of the torus with periods `x ∘ σ` are those of the torus with periods `x`, the axes relabelled. -/
def siteEquiv (x : Axis → Side) : XSite (x ∘ σ) ≃ XSite x := Equiv.piCongrLeft (fun j => Per (x j)) σ

lemma siteEquiv_apply (x : Axis → Side) (s : XSite (x ∘ σ)) (a : Axis) : siteEquiv σ x s (σ a) = s a :=
  Equiv.piCongrLeft_apply_apply (fun j => Per (x j)) σ s a

lemma siteEquiv_add (x : Axis → Side) (s t : XSite (x ∘ σ)) :
    siteEquiv σ x (s + t) = siteEquiv σ x s + siteEquiv σ x t := by
  funext b
  obtain ⟨a, rfl⟩ := σ.surjective b
  rw [Pi.add_apply, siteEquiv_apply, siteEquiv_apply, siteEquiv_apply, Pi.add_apply]
  rfl

lemma siteEquiv_step (x : Axis → Side) (μ : Axis) : siteEquiv σ x (xstep (x ∘ σ) μ) = xstep x (σ μ) := by
  funext b
  obtain ⟨a, rfl⟩ := σ.surjective b
  rw [siteEquiv_apply]
  unfold xstep
  by_cases h : a = μ
  · subst h; simp only [Pi.single_eq_same]; rfl
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (σ.injective.ne h)]; rfl

/-- The links, relabelled. -/
def linkEquiv (x : Axis → Side) : XSite (x ∘ σ) × Axis ≃ XSite x × Axis := (siteEquiv σ x).prodCongr σ

/-- **The relabelling of a gauge field.** -/
def relabel (x : Axis → Side) : XConfig G (x ∘ σ) ≃ᵐ XConfig G x :=
  MeasurableEquiv.piCongrLeft (fun _ : XSite x × Axis => G.El) (linkEquiv σ x)

lemma relabel_apply (x : Axis → Side) (V : XConfig G (x ∘ σ)) (s : XSite (x ∘ σ)) (μ : Axis) :
    relabel σ x V (siteEquiv σ x s, σ μ) = V (s, μ) := by
  show MeasurableEquiv.piCongrLeft (fun _ : XSite x × Axis => G.El) (linkEquiv σ x) V (linkEquiv σ x (s, μ))
    = V (s, μ)
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : XSite x × Axis => G.El) (linkEquiv σ x) V (s, μ)

/-- **Relabelling preserves the Haar product.** -/
lemma relabel_mp (x : Axis → Side) : MeasurePreserving (relabel (G := G) σ x) (xprior G (x ∘ σ)) (xprior G x) :=
  measurePreserving_piCongrLeft (fun _ : XSite x × Axis => G.probHaar) (linkEquiv σ x)

lemma face2_relabel (x : Axis → Side) (V : XConfig G (x ∘ σ)) (s : XSite (x ∘ σ)) (μ ν : Axis) :
    face2 (relabel σ x V) (siteEquiv σ x s) (σ μ) (σ ν) = face2 V s μ ν := by
  unfold face2
  rw [← siteEquiv_step σ x μ, ← siteEquiv_step σ x ν, ← siteEquiv_add σ x s (xstep (x ∘ σ) μ),
    ← siteEquiv_add σ x s (xstep (x ∘ σ) ν)]
  simp only [relabel_apply]

/-- **Relabelling preserves the Wilson energy.** -/
theorem xenergy_relabel (x : Axis → Side) (V : XConfig G (x ∘ σ)) : xenergy (relabel σ x V) = xenergy V := by
  rw [xenergy_eq, xenergy_eq]
  have key : ∀ s : XSite (x ∘ σ),
      (∑ μ : Axis, ∑ ν : Axis, if μ ≠ ν then G.price (face2 (relabel σ x V) (siteEquiv σ x s) μ ν) else 0)
        = ∑ μ : Axis, ∑ ν : Axis, if μ ≠ ν then G.price (face2 V s μ ν) else 0 := by
    intro s
    refine (Fintype.sum_equiv σ (fun μ => ∑ ν : Axis, if μ ≠ ν then G.price (face2 V s μ ν) else 0)
      (fun μ => ∑ ν : Axis, if μ ≠ ν then G.price (face2 (relabel σ x V) (siteEquiv σ x s) μ ν) else 0)
      (fun μ => ?_)).symm
    refine Fintype.sum_equiv σ (fun ν => if μ ≠ ν then G.price (face2 V s μ ν) else 0)
      (fun ν => if σ μ ≠ ν then G.price (face2 (relabel σ x V) (siteEquiv σ x s) (σ μ) ν) else 0)
      (fun ν => ?_)
    show (if μ ≠ ν then G.price (face2 V s μ ν) else 0)
      = if σ μ ≠ σ ν then G.price (face2 (relabel σ x V) (siteEquiv σ x s) (σ μ) (σ ν)) else 0
    rw [face2_relabel]
    simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq]
  refine (Fintype.sum_equiv (siteEquiv σ x)
    (fun s => (∑ μ : Axis, ∑ ν : Axis, if μ ≠ ν then G.price (face2 V s μ ν) else 0) / 2)
    (fun s => (∑ μ : Axis, ∑ ν : Axis, if μ ≠ ν then G.price (face2 (relabel σ x V) s μ ν) else 0) / 2)
    (fun s => ?_)).symm
  show _ = (∑ μ : Axis, ∑ ν : Axis,
    if μ ≠ ν then G.price (face2 (relabel σ x V) (siteEquiv σ x s) μ ν) else 0) / 2
  rw [key s]

/-- **Their four-period torus is symmetric under relabelling the axes.** -/
theorem boxZ_perm (x : Axis → Side) (β : ℝ) : boxZ G (x ∘ σ) β = boxZ G x β := by
  unfold boxZ
  rw [← (relabel_mp (G := G) σ x).integral_comp']
  congr 1
  funext V
  unfold xbare
  rw [xenergy_relabel]

/-! ## 3. The extension -/

/-- **The extension is symmetric under permuting the four periods.** -/
theorem torusL_perm (G : Gauge) (β : ℝ) (τ : Equiv.Perm (Fin 4)) (x : Fin 4 → ℕ) :
    torusL G β (x ∘ τ) = torusL G β x := by
  by_cases hx : ∀ i, 0 < x i
  · have hxτ : ∀ i, 0 < (x ∘ τ) i := fun i => hx (τ i)
    unfold torusL
    rw [dif_pos hxτ, dif_pos hx]
    congr 1
    have hp : periodsOf (x ∘ τ) hxτ = periodsOf x hx ∘ ((axisOf.symm.trans τ).trans axisOf) := by
      funext j
      apply PNat.eq
      simp [periodsOf]
    rw [hp, boxZ_perm]
  · have hxτ : ¬ ∀ i, 0 < (x ∘ τ) i := fun h => hx fun i => by simpa using h (τ.symm i)
    rw [torusL_of_not_pos G β hx, torusL_of_not_pos G β hxτ]

/-- **The doubling defect of any direction is a time defect**: `D i x = D 0 (x ∘ swap 0 i)`. -/
theorem D_swap (G : Gauge) (β : ℝ) (i : Fin 4) (x : Fin 4 → ℕ) :
    D (torusL G β) i x = D (torusL G β) 0 (x ∘ Equiv.swap 0 i) := by
  unfold D
  have h1 := torusL_perm G β (Equiv.swap 0 i) x
  have h2 := torusL_perm G β (Equiv.swap 0 i) (Function.update x i (2 * x i))
  rw [Function.update_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_right] at h2
  have h3 : (x ∘ Equiv.swap 0 i) 0 = x i := by simp
  rw [h3, h1, h2]

/-- On a cube every direction has the same defect: the time defect at the torus's own period. -/
theorem D_cube (G : Gauge) (β : ℝ) (i : Fin 4) (n : ℕ) :
    D (torusL G β) i (fun _ => n) = D (torusL G β) 0 (fun _ => n) := by
  rw [D_swap]; rfl

/-! ## 4. The readings on the time axis alone -/

/-- **The time defect at period `y 0` over the spatial box `(y 1, y 2, y 3)`.** -/
abbrev timeDefect (G : Gauge) (β : ℝ) (y : Fin 4 → ℕ) : ℝ := D (torusL G β) 0 y

lemma timeDefect_cube (G : Gauge) (β : ℝ) (m : Side) {N : ℕ} (hN : 0 < N) :
    timeDefect G β ![N, m, m, m] = SliceDoubling.defect (G := G) (n := m) YM.timeAxis β N := by
  rw [← ThermalWiring.P_torus G m hN, ThermalWiring.P_eq_D]
  congr 1
  funext j
  fin_cases j <;> simp [CubicRoute.box]

/-- **Line A's spatial defects are time defects** at period `n`, over the spatial boxes `2n·n²`, `(2n)²·n`, `(2n)³`. -/
theorem spaceDefects_time (G : Gauge) (β : ℝ) (n : ℕ) :
    ThermalStart.spaceDefects G β n
      = 4 * timeDefect G β ![n, 2 * n, n, n] + 2 * timeDefect G β ![n, 2 * n, 2 * n, n]
        + timeDefect G β ![n, 2 * n, 2 * n, 2 * n] := by
  unfold ThermalStart.spaceDefects
  rw [← ThermalWiring.D_torus G (CubicRoute.box (2 * n) n) 1, ← ThermalWiring.D_torus G (ThermalWiring.b₁ (2 * n) n) 2,
    ← ThermalWiring.D_torus G (ThermalWiring.b₂ (2 * n) n) 3,
    D_swap G β 1 (CubicRoute.box (2 * n) n), D_swap G β 2 (ThermalWiring.b₁ (2 * n) n),
    D_swap G β 3 (ThermalWiring.b₂ (2 * n) n)]
  have e1 : CubicRoute.box (2 * n) n ∘ Equiv.swap 0 1 = ![n, 2 * n, n, n] := by
    funext j; fin_cases j <;> simp [CubicRoute.box, Equiv.swap_apply_def]
  have e2 : ThermalWiring.b₁ (2 * n) n ∘ Equiv.swap 0 2 = ![n, 2 * n, 2 * n, n] := by
    funext j; fin_cases j <;> simp [ThermalWiring.b₁, CubicRoute.box, Equiv.swap_apply_def]
  have e3 : ThermalWiring.b₂ (2 * n) n ∘ Equiv.swap 0 3 = ![n, 2 * n, 2 * n, 2 * n] := by
    funext j
    fin_cases j <;> simp [ThermalWiring.b₂, ThermalWiring.b₁, CubicRoute.box, Equiv.swap_apply_def]
  rw [e1, e2, e3]

/-- **Line A's start on the time axis alone**: the time defects at temperature `1/n` over the spatial boxes `n³`,
`2n·n²`, `(2n)²·n` and `(2n)³`, the last being their own torus of side `2n` at half its own period. -/
theorem doublingDefect_split_time (g : GaugeGroup) (n : Side) (β : ℝ) :
    StiffnessDoor.doublingDefect g n β
      = SliceDoubling.defect (G := g.core) (n := n) YM.timeAxis β n / 2
        + (4 * timeDefect g.core β ![n, 2 * n, n, n] + 2 * timeDefect g.core β ![n, 2 * n, 2 * n, n]
          + SliceDoubling.defect (G := g.core) (n := 2 * n) YM.timeAxis β n) / 16 := by
  rw [ThermalStart.doublingDefect_split, spaceDefects_time, ← timeDefect_cube g.core β (2 * n) n.pos,
    ThermalWiring.coe_two_mul]

/-- **`ThermalWiring`'s vacuum term on the time axis alone**: with `M = 2^k · 2N`, the time defects at period `m`
over the spatial boxes `(M, m, m)`, `(2m, M, m)` and `(2m, 2m, M)`. -/
theorem wilsonVac_split_time (G : Gauge) {β : ℝ} (m : Side) {N : ℕ} (hN : 0 < N) (k : ℕ) :
    ThermalWiring.wilsonVac G β m N k
      = 2 * (4 * timeDefect G β ![m, 2 ^ k * (2 * N), m, m]
          + 2 * timeDefect G β ![m, 2 * m, 2 ^ k * (2 * N), m]
          + timeDefect G β ![m, 2 * m, 2 * m, 2 ^ k * (2 * N)]) / 2 ^ k := by
  rw [ThermalWiring.wilsonVac_split G m hN k]
  set M := 2 ^ k * (2 * N)
  rw [← ThermalWiring.D_torus G (CubicRoute.box M m) 1, ← ThermalWiring.D_torus G (ThermalWiring.b₁ M m) 2,
    ← ThermalWiring.D_torus G (ThermalWiring.b₂ M m) 3,
    D_swap G β 1 (CubicRoute.box M m), D_swap G β 2 (ThermalWiring.b₁ M m), D_swap G β 3 (ThermalWiring.b₂ M m)]
  have e1 : CubicRoute.box M m ∘ Equiv.swap 0 1 = ![(m : ℕ), M, m, m] := by
    funext j; fin_cases j <;> simp [CubicRoute.box, Equiv.swap_apply_def]
  have e2 : ThermalWiring.b₁ M m ∘ Equiv.swap 0 2 = ![(m : ℕ), 2 * m, M, m] := by
    funext j; fin_cases j <;> simp [ThermalWiring.b₁, CubicRoute.box, Equiv.swap_apply_def]
  have e3 : ThermalWiring.b₂ M m ∘ Equiv.swap 0 3 = ![(m : ℕ), 2 * m, 2 * m, M] := by
    funext j
    fin_cases j <;> simp [ThermalWiring.b₂, ThermalWiring.b₁, CubicRoute.box, Equiv.swap_apply_def]
  rw [e1, e2, e3]

end YangMills.TorusSymmetry
