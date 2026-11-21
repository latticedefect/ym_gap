import YMGap.CubeChessSym
import YMGap.CubeVacuum

/-!
# The ratio on the cube-fixed block from the A₁g partition functions (2026-11-20)

## Where this comes from

The step S6 of `CubeSkeleton` asked (as `a1gRatio_connected`, the open step until this file), on every cube-adapted form,
the eigenvalues of the cube-fixed block other than the top below `φ^{−n a}` times the top, eventually along the
quadratures. Since this file the open step is `CubeSkeleton.a1gRung_connected : A1gRungAt C o` and
`a1gRatio_connected` is a theorem from it. A cube-adapted form
now carries the limits of its cube-fixed traces (the last conjunct of `CubeChessSym.CubeAdapted`, supplied for the
symmetrised forms by `symHeat_avg_tendsto`, from the twisted learns `symMat_avg_tendsto`). Their limits are the A₁g
partition functions `ZA β N = |Γ|⁻¹ Σ_g twistZ β g N` (`CubeTwistTrace`), with no quadrature in them.

## What is here

* **`blockTrace_eq`**: `Σ_a λ(true, a)^N = re tr(H^N P)` (`proj_pow`, their `trace_pow`).
* **`blockTrace_tendsto`** (T2): on a cube-adapted form, `Σ_a λ_j(true, a)^N → re ZA β N` for every `N > 0`.
* **`ratio_of_traces`** (one level, any spectrum): with the top in the fixed block and `s_N = Σ_a λ(true, a)^N`,
  `(s_N² − s_{2N}) s_N² < 2 ρ^N s_{2N}²` gives `λ(true, a)/λ(top) ≤ ρ` for every other state of the block.
  (From `s_N² − s_{2N} ≥ 2 λ_top^N λ_a^N`, the cross terms of nonnegative numbers, and `s_{2N} ≤ λ_top^N s_N`.)
* `A1gRungAt C o`: a rate `n > 0` such that at all large lattices, at one time period `N > 0` of that lattice,
  `(ZA(N)² − ZA(2N)) ZA(N)² < 2 φ^{−n a N} ZA(2N)²`, `ZA` at the family's coupling and side.
* **`a1gRatio_of_rung`** (T3): `A1gRungAt C o` gives the body of `CubeSkeleton.a1gRatio_connected`.

## What it is

`A1gRungAt` is a statement about the A₁g partition functions alone (no quadrature level, no eigenvalue, no test), at one
period per lattice. It is sufficient for the ratio. The converse (the ratio gives `A1gRungAt` with a slightly smaller
`n`) needs the limit of the block spectra to be the spectrum of a trace-class operator and is not proved here. Not
proved either: `twistZ` real and nonnegative, constant on the conjugacy classes of the cube, and equal to a Wilson
partition function on the lattice glued through the move; the statement uses real parts.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.CubeSkeleton

open Filter Matrix YangMills.CubeTransfer YangMills.TransferTrace YangMills.TraceConcentration
open YM YM.Lattice YM.Slice
open scoped Topology

section block

variable {G : YM.Gauge} {β : ℝ} {n : YM.Lattice.Side} {k : ℕ} {P0 P1 P2 : ℝ}

/-- **The traces of the cube-fixed block**: `Σ_a λ(true, a)^N = re tr(H^N P)`, `N > 0`. -/
lemma blockTrace_eq (Q : CubeQuad G β n k P0 P1 P2) (j : ℕ) {N : ℕ} (hN : 0 < N) :
    ∑ a, Q.lamB j (true, a) ^ N = (trace (Q.H j ^ N * (Q.proj j).P)).re := by
  have h := trace_pow (Q.Hb j true) (Q.psdb j true).1 N
  rw [show ∑ a, Q.lamB j (true, a) ^ N = (trace (Q.Hb j true ^ N)).re from h.symm]
  unfold CubeQuad.Hb Proj.blk
  rw [if_pos rfl, proj_pow (Q.proj j).comm_H (Q.proj j).idem N hN]

/-- **One level: the ratio on the fixed block from two of its traces.** With the top in the fixed block, `ρ ≥ 0`,
`N > 0`, and `s_M = Σ_a λ(true, a)^M`: if `(s_N² − s_{2N}) s_N² < 2 ρ^N s_{2N}²` then every other state of the fixed
block has `λ(true, a)/λ(top) ≤ ρ`. -/
theorem ratio_of_traces (Q : CubeQuad G β n k P0 P1 P2) (j : ℕ) (htop : (Q.topB j).1 = true) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {N : ℕ} (hN : 0 < N)
    (hF : ((∑ a, Q.lamB j (true, a) ^ N) ^ 2 - ∑ a, Q.lamB j (true, a) ^ (2 * N)) * (∑ a, Q.lamB j (true, a) ^ N) ^ 2
      < 2 * ρ ^ N * (∑ a, Q.lamB j (true, a) ^ (2 * N)) ^ 2)
    (a : Fin (Q.d j)) (ha : (true, a) ≠ Q.topB j) :
    Q.lamB j (true, a) / Q.lamB j (Q.topB j) ≤ ρ := by
  set a0 := (Q.topB j).2 with ha0
  have hT : Q.topB j = (true, a0) := by
    rcases h : Q.topB j with ⟨b, c⟩
    rw [h] at htop; simp only at htop; subst htop
    rw [ha0, h]
  have hne : a ≠ a0 := by intro h; apply ha; rw [hT, h]
  set x : Fin (Q.d j) → ℝ := fun b => Q.lamB j (true, b) ^ N with hx
  have hx0 : ∀ b, 0 ≤ x b := fun b => pow_nonneg (Q.lamB_nonneg j _) N
  set t := Q.lamB j (Q.topB j) with ht
  have htpos : 0 < t := Q.topB_pos j
  have hxa0 : x a0 = t ^ N := by simp only [hx, ht, hT]
  have hxle : ∀ b, x b ≤ t ^ N := fun b =>
    pow_le_pow_left₀ (Q.lamB_nonneg j _) (Q.le_topB j (true, b)) N
  have h2N : ∀ b, Q.lamB j (true, b) ^ (2 * N) = x b ^ 2 := fun b => by
    simp only [hx]; rw [← pow_mul, mul_comm]
  simp_rw [h2N] at hF
  set sN := ∑ b, x b with hsN
  set s2 := ∑ b, x b ^ 2 with hs2
  -- `s_N² − s_{2N} ≥ 2 x_{a0} x_a`
  have hcross : 2 * x a0 * x a ≤ sN ^ 2 - s2 := by
    set R := (Finset.univ.erase a0).erase a
    have hsplit : ∀ f : Fin (Q.d j) → ℝ, ∑ b, f b = f a0 + f a + ∑ b ∈ R, f b := by
      intro f
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a⟩)]
      ring
    have hR := sum_sq_le_sq_sum R x (fun b _ => hx0 b)
    have hR0 : 0 ≤ ∑ b ∈ R, x b := Finset.sum_nonneg fun b _ => hx0 b
    rw [hsN, hs2, hsplit x, hsplit (fun b => x b ^ 2)]
    nlinarith [hx0 a0, hx0 a, mul_nonneg (add_nonneg (hx0 a0) (hx0 a)) hR0]
  -- `s_{2N} ≤ x_{a0} s_N`
  have hdom : s2 ≤ t ^ N * sN := by
    rw [hs2, hsN, Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hxle b) (hx0 b)
  have hsNpos : 0 < sN := by
    have : x a0 ≤ sN := Finset.single_le_sum (fun b _ => hx0 b) (Finset.mem_univ a0)
    rw [hxa0] at this
    exact lt_of_lt_of_le (pow_pos htpos N) this
  have hs20 : 0 ≤ s2 := Finset.sum_nonneg fun b _ => sq_nonneg _
  -- the ratio to the power `N`
  have hu : x a ≤ ρ ^ N * t ^ N := by
    by_contra hlt
    push Not at hlt
    have h1 : 2 * ρ ^ N * (t ^ N) ^ 2 < sN ^ 2 - s2 := by
      have := mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < 2 * t ^ N)
      rw [hxa0] at hcross
      nlinarith
    have h2 : 2 * ρ ^ N * (t ^ N) ^ 2 * sN ^ 2 < (sN ^ 2 - s2) * sN ^ 2 :=
      mul_lt_mul_of_pos_right h1 (by positivity)
    have h3 : s2 ^ 2 ≤ (t ^ N * sN) ^ 2 := pow_le_pow_left₀ hs20 hdom 2
    have h4 : 2 * ρ ^ N * s2 ^ 2 ≤ 2 * ρ ^ N * (t ^ N) ^ 2 * sN ^ 2 := by
      have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * ρ ^ N)
      nlinarith
    linarith
  have hq : (Q.lamB j (true, a) / t) ^ N ≤ ρ ^ N := by
    rw [div_pow, div_le_iff₀ (pow_pos htpos N)]
    exact hu
  exact (pow_le_pow_iff_left₀ (div_nonneg (Q.lamB_nonneg j _) htpos.le) hρ hN.ne').mp hq

end block

section adapted

variable {G : YM.Gauge} {β : ℝ} {n : YM.Lattice.Side} {k : ℕ} {P0 P1 P2 Ch : ℝ}

/-- **T2: the traces of the cube-fixed block of a cube-adapted form tend to the A₁g partition function.** -/
theorem blockTrace_tendsto (Q : CubeChess G β n k P0 P1 P2 Ch) (hQ : CubeAdapted Q) {N : ℕ} (hN : 0 < N) :
    Tendsto (fun j => ∑ a, Q.toCubeQuad.lamB j (true, a) ^ N) atTop (𝓝 (ZA (G := G) (n := n) β N).re) := by
  obtain ⟨-, -, -, -, -, hlim⟩ := hQ 0
  exact (hlim N hN).congr fun j => (blockTrace_eq Q.toCubeQuad j hN).symm

/-- On a cube-adapted form the top is in the fixed block. -/
lemma top_fixed (Q : CubeChess G β n k P0 P1 P2 Ch) (hQ : CubeAdapted Q) (j : ℕ) :
    (Q.toCubeQuad.topB j).1 = true := by
  obtain ⟨act, hP, hH, hpos, -⟩ := hQ j
  exact Q.toCubeQuad.top_true j (vacuum_fixed Q.toCubeQuad j CubeG (act := act) hP hH hpos)

end adapted

open YangMills.GoldenCubeGap YangMills.H4Fold

/-- **The A₁g rung along a family**: a rate `n > 0` such that at all large lattices there is a time period `N > 0` with
`(ZA(N)² − ZA(2N)) ZA(N)² < 2 φ^{−n a N} ZA(2N)²`, `ZA` the A₁g partition functions at the family's coupling and side
(real parts). -/
def A1gRungAt {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order) : Prop :=
  ∃ n : ℝ, 0 < n ∧ ∀ᶠ x in o.fuse, ∃ N : ℕ, 0 < N ∧
    ((ZA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) N).re ^ 2
        - (ZA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) (2 * N)).re)
      * (ZA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) N).re ^ 2
      < 2 * rungFactor (n * C.S.a x.1) ^ N
        * (ZA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) (2 * N)).re ^ 2

/-- **T3: the A₁g rung gives the ratio on the cube-fixed block of every cube-adapted form** (the body of
`CubeSkeleton.a1gRatio_connected`, the same `n`). -/
theorem a1gRatio_of_rung {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order) (h : A1gRungAt C o) :
    ∃ n : ℝ, 0 < n ∧ ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ),
      ∀ᶠ x in o.fuse, ∀ Q : LatticeCubeChess C x W c, CubeAdapted Q →
        ∀ᶠ j in atTop, ∀ a : Fin (Q.d j), (true, a) ≠ Q.toCubeQuad.topB j →
          Q.toCubeQuad.lamB j (true, a) / Q.toCubeQuad.lamB j (Q.toCubeQuad.topB j)
            ≤ rungFactor (n * C.S.a x.1) := by
  obtain ⟨n, hn, hev⟩ := h
  refine ⟨n, hn, fun m W c => ?_⟩
  filter_upwards [hev] with x hx
  obtain ⟨N, hN, hF⟩ := hx
  intro Q hQ
  set ρ := rungFactor (n * C.S.a x.1)
  have hρ : 0 ≤ ρ := (rungFactor_pos _).le
  have h1 := blockTrace_tendsto Q hQ hN
  have h2 := blockTrace_tendsto Q hQ (show 0 < 2 * N by omega)
  have hφ := ((h1.pow 2).sub h2).mul (h1.pow 2) |>.sub ((h2.pow 2).const_mul (2 * ρ ^ N))
  have hneg : ((ZA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) N).re ^ 2
        - (ZA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) (2 * N)).re)
      * (ZA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) N).re ^ 2
      - 2 * ρ ^ N * (ZA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) (2 * N)).re ^ 2 < 0 := by
    linarith
  filter_upwards [hφ.eventually (Iio_mem_nhds hneg)] with j hj a ha
  have hjF : ((∑ b, Q.toCubeQuad.lamB j (true, b) ^ N) ^ 2 - ∑ b, Q.toCubeQuad.lamB j (true, b) ^ (2 * N))
      * (∑ b, Q.toCubeQuad.lamB j (true, b) ^ N) ^ 2
      < 2 * ρ ^ N * (∑ b, Q.toCubeQuad.lamB j (true, b) ^ (2 * N)) ^ 2 := by
    exact sub_neg.mp hj
  exact ratio_of_traces Q.toCubeQuad j (top_fixed Q hQ j) hρ hN hjF a ha

end YangMills.CubeSkeleton
