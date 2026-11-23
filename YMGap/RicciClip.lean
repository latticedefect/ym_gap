import YMGap.IcosianTower
import YMGap.ZeroPair

/-!
# The Ricci flow clips off the photon and the ghost: at every level and every layer of the tower (2026-11-23)

Tom, 2026-11-23: "if we apply ricci flow we clip off the photon and the the ghost"; "it should be for all lelves and
the isowash now".

rh-lean has the clip at one level (`intake/raw/plans_2026-11-01/ricci_brandt/`, read-only): `RicciClip.lean` (the
discrete flow `x ↦ x − dt·Hx` converges to its kernel at the rate of any lower bound on the other eigenvalues,
`flowIter_rate_gap`, by the spectral theorem) and `Ricci167.lean` (at level 167, `H = (3 − B)D`, the kernel is the
photon line and the rate `3 − 2√2` comes from the sealed bound of Ramanujan). Here the same statement is proved for
every family of lattice classes with the bound, so at every level at once, and mode by mode at every prime of every
layer of the icosian Iwasawa tower. No spectral theorem is used: the flow is a lazy walk, and the triangle inequality
with the walk's contraction (`HalfStepFamily.contracts`) gives the rate.

## The photon and the ghost

The Ricci operator of a family of norm `q` is `H u = (q + 1) u − B u` (`B` the half-step sum), and the flow is
`u ↦ u − dt·H u` (`ricciStep`). The **photon** is the constants, `B 1 = (q + 1) 1` (Ward). As a pair of eigenvalues to
the power of the time (`ZeroPair`), it is the pole pair `q^β + q^{1−β}` at `β = 1` (`HalfStepFamily.vacuum_pair`),
whose mirror at `β = 0` is the **ghost**: in Ihara's pencil `1 − λu + qu²` the photon's factor is `(1 − u)(1 − qu)`,
the root `u = 1` and its mirror `u = 1/q`. Both are one eigenvalue, so the clip of the photon line takes both. What is
left is on the line: the bound of Ramanujan is exactly that every other pair has `β = ½`
(`HalfStepFamily.ramanujan_iff_onLine`).

## What is here

1. **The flow of a reversible walk** (`lazy`, `(1 − s) u + s P u`). It keeps the weighted sum (`wsum_lazy`) and the
   constants (`lazy_const`). **`lazy_contracts`**: if one step contracts the square norm off the constants by `r²`,
   the flow contracts it by `(1 − s(1 − r))²` for `0 ≤ s ≤ 1`. **`clip`**: after `N` steps the distance to the photon
   part `wsum u / total` is at most `(1 − s(1 − r))^N` times the distance at the start, for every observable.
   **`fixed_iff`**: for `s > 0` and `r < 1` the flow fixes exactly the constants (the kernel of `H` is the photon line).
2. **At a family with the bound.** `ricciStep_eq`: the Ricci flow at time step `dt` is the lazy walk at
   `s = dt (q + 1)`. **`ricci_clip`**: for `0 ≤ dt ≤ 1/(q + 1)` the flow clips to the photon at the rate
   `1 − dt (√q − 1)²` per step; **`ricci_fixed_iff`**: for `q ≥ 2` and `dt > 0` the photon line is all it fixes;
   **`ricci_clip_onLine`**: and what is left is on the line.
3. **Every level.** **`ricciClip_every_level`**: with `WeilEveryLevel` (the bound at every odd prime level, open
   here; its `sorry` is in `IcosianEveryLevel.lean`), at every odd prime level the flow of the 2-isogeny walk clips to
   the photon at the rate `1 − dt (3 − 2√2)`, `0 ≤ dt ≤ 1/3`, and fixes nothing else. With no hypothesis at the guide
   levels: **`ricciClip_level23`**, **`ricciClip_level167`** (the second is rh-lean's `ricci_flow_gap_167`, at every
   `dt ≤ 1/3`).
4. **Every layer of the tower, every prime.** The layers' Hecke operators are not constructed (`IcosianTower`, "What
   is not here"); the eigenvalues are, by base change. **`mode_clip`**: a mode of eigenvalue `λ` with `λ² ≤ 4N` under
   an operator of norm `N` is multiplied by at most `1 − dt (√N − 1)²` per step for `0 ≤ dt ≤ 1/(N + 1)`.
   **`dk_photon`**: `dk (q + 1) q x = q^x + 1`, so the photon of the level base-changes to the photon of every layer
   at every prime (`towerRungAt_photon`, `towerRung_photon`: `2^{2·5ⁿ} + 1` at the inert prime above 2), and the flow
   fixes it. **`tower_clip`**: for a family of norm 2 with the bound, every mode off the photon is clipped at every
   layer `n` at the rate `(2^{5ⁿ} − 1)²` (the norm of the prime above 2 is `2^{2·5ⁿ}`); **`tower_clip_weil`**: at
   every odd prime level, with `WeilEveryLevel`; **`tower_clip_at`**: at every prime `ℓ ≠ 5` of every layer, for a
   family of norm `ℓ` with the bound, at the rate `(√(ℓ^f) − 1)²`, `f` the residue degree. At the largest step,
   `dt = 1/(N + 1)`, the factor is `2√N/(N + 1)`, which goes to `0` up the tower.

## What this is and is not

Proved for the walks on the lattice classes, which have no gauge field. On the slice of the Wilson theory the Ricci
operator is the jump Laplacian of `D·K·D` with the vacuum's weights (`SpectralTriple.sliceEnergy`), its kernel the
photon `Ω`, and the rate of the same clip is the slice Poincaré inequality (`TripleJoin.SlicePoincare`): proved at
strong coupling uniformly in the volume (`StrongSlice`), open along the family (`TripleJoin.FamilySlicePoincare`).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.RicciClip

open Finset
open YangMills.IcosianBaseChange YangMills.IcosianTower

/-! ## 1. The flow of a reversible walk -/

section Flow

variable {ι : Type*} [Fintype ι] (w : Walk ι)

/-- **The flow**: `(1 − s) u + s P u`, the lazy step of the walk. -/
def lazy (s : ℝ) (u : ι → ℝ) : ι → ℝ := fun i => (1 - s) * u i + s * w.step u i

lemma step_const (a : ℝ) : w.step (fun _ => a) = fun _ => a := by
  funext i
  unfold Walk.step
  rw [← Finset.sum_mul, w.ward i, one_mul]

/-- The flow fixes the constants (the photon). -/
lemma lazy_const (s a : ℝ) : lazy w s (fun _ => a) = fun _ => a := by
  funext i
  unfold lazy
  rw [step_const]
  ring

lemma lazy_add_const (s : ℝ) (u : ι → ℝ) (a : ℝ) :
    lazy w s (fun i => u i + a) = fun i => lazy w s u i + a := by
  funext i
  unfold lazy
  rw [w.step_add_const u a i]
  ring

lemma iterate_lazy_add_const (s : ℝ) (u : ι → ℝ) (a : ℝ) (N : ℕ) :
    (lazy w s)^[N] (fun i => u i + a) = fun i => (lazy w s)^[N] u i + a := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, lazy_add_const]

/-- The flow keeps the weighted sum. -/
lemma wsum_lazy (s : ℝ) (u : ι → ℝ) : w.wsum (lazy w s u) = w.wsum u := by
  have h := w.wsum_step u
  unfold Walk.wsum at h ⊢
  unfold lazy
  have e : ∑ i, w.π i * ((1 - s) * u i + s * w.step u i)
      = (1 - s) * ∑ i, w.π i * u i + s * ∑ i, w.π i * w.step u i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, h]
  ring

lemma wsum_iterate_lazy (s : ℝ) (u : ι → ℝ) (N : ℕ) : w.wsum ((lazy w s)^[N] u) = w.wsum u := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Function.iterate_succ_apply', wsum_lazy, ih]

lemma ip_step_le {r : ℝ} (hr0 : 0 ≤ r) (hc : w.Contracts (r ^ 2)) (u : ι → ℝ) (hu : w.wsum u = 0) :
    w.ip u (w.step u) ≤ r * w.ip u u := by
  have h1 := hc u hu
  have hcs := w.ip_sq_le u (w.step u)
  have hsq : w.ip u (w.step u) ^ 2 ≤ (r * w.ip u u) ^ 2 := by
    calc w.ip u (w.step u) ^ 2 ≤ w.ip u u * w.ip (w.step u) (w.step u) := hcs
      _ ≤ w.ip u u * (r ^ 2 * w.ip u u) := mul_le_mul_of_nonneg_left h1 (w.ip_self_nonneg u)
      _ = (r * w.ip u u) ^ 2 := by ring
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq (mul_nonneg hr0 (w.ip_self_nonneg u)))

/-- **The algebra of the flow.** With `X = ‖u‖²`, `Y = ⟨u, Pu⟩ ≤ r X` and `Z = ‖Pu‖² ≤ r² X`, the square norm
`(1 − s)² X + 2(1 − s)s Y + s² Z` of `(1 − s)u + s Pu` is at most `(1 − s(1 − r))² X`, for `0 ≤ s ≤ 1`. -/
theorem lazy_bound {X Y Z r s : ℝ} (hY : Y ≤ r * X) (hZ : Z ≤ r ^ 2 * X) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 - s) ^ 2 * X + 2 * (1 - s) * s * Y + s ^ 2 * Z ≤ (1 - s * (1 - r)) ^ 2 * X := by
  have h1 : 2 * (1 - s) * s * Y ≤ 2 * (1 - s) * s * (r * X) :=
    mul_le_mul_of_nonneg_left hY (by nlinarith)
  have h2 : s ^ 2 * Z ≤ s ^ 2 * (r ^ 2 * X) := mul_le_mul_of_nonneg_left hZ (sq_nonneg s)
  have e : (1 - s * (1 - r)) ^ 2 * X = (1 - s) ^ 2 * X + 2 * (1 - s) * s * (r * X) + s ^ 2 * (r ^ 2 * X) := by
    ring
  rw [e]
  linarith

/-- **The flow contracts off the photon**: by `(1 − s(1 − r))²` in the square norm, for `0 ≤ s ≤ 1`, when one step of
the walk contracts it by `r²`. -/
theorem lazy_contracts {r s : ℝ} (hr0 : 0 ≤ r) (hc : w.Contracts (r ^ 2)) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (u : ι → ℝ) (hu : w.wsum u = 0) :
    w.ip (lazy w s u) (lazy w s u) ≤ (1 - s * (1 - r)) ^ 2 * w.ip u u := by
  have expand : w.ip (lazy w s u) (lazy w s u)
      = (1 - s) ^ 2 * w.ip u u + 2 * (1 - s) * s * w.ip u (w.step u)
        + s ^ 2 * w.ip (w.step u) (w.step u) := by
    unfold Walk.ip lazy
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [expand]
  exact lazy_bound (ip_step_le w hr0 hc u hu) (hc u hu) hs0 hs1

theorem iterate_lazy_contracts {r s : ℝ} (hr0 : 0 ≤ r) (hc : w.Contracts (r ^ 2)) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (u : ι → ℝ) (hu : w.wsum u = 0) (N : ℕ) :
    w.ip ((lazy w s)^[N] u) ((lazy w s)^[N] u) ≤ ((1 - s * (1 - r)) ^ 2) ^ N * w.ip u u := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have hN : w.wsum ((lazy w s)^[N] u) = 0 := by rw [wsum_iterate_lazy, hu]
    calc w.ip (lazy w s ((lazy w s)^[N] u)) (lazy w s ((lazy w s)^[N] u))
        ≤ (1 - s * (1 - r)) ^ 2 * w.ip ((lazy w s)^[N] u) ((lazy w s)^[N] u) :=
          lazy_contracts w hr0 hc hs0 hs1 _ hN
      _ ≤ (1 - s * (1 - r)) ^ 2 * (((1 - s * (1 - r)) ^ 2) ^ N * w.ip u u) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = ((1 - s * (1 - r)) ^ 2) ^ N * (1 - s * (1 - r)) ^ 2 * w.ip u u := by ring

/-- **The clip.** After `N` steps of the flow, every observable is within `(1 − s(1 − r))^N` of its photon part
`wsum u / total`, in the square norm against the variance. -/
theorem clip [Nonempty ι] {r s : ℝ} (hr0 : 0 ≤ r) (hc : w.Contracts (r ^ 2)) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (u : ι → ℝ) (N : ℕ) :
    w.ip (fun i => (lazy w s)^[N] u i - w.wsum u / w.total) (fun i => (lazy w s)^[N] u i - w.wsum u / w.total)
      ≤ ((1 - s * (1 - r)) ^ 2) ^ N * w.var u := by
  have hT := w.total_pos
  set a := -(w.wsum u) / w.total with ha
  set v : ι → ℝ := fun i => u i + a with hv
  have hvs : w.wsum v = 0 := by
    rw [hv, w.wsum_add_const, ha, div_mul_cancel₀ _ hT.ne']
    ring
  have hvar : w.var u = w.ip v v := by
    show w.ip u u - w.wsum u ^ 2 / w.total = w.ip v v
    rw [hv, w.ip_add_const, ha]
    field_simp
    ring
  have e : (fun i => (lazy w s)^[N] u i - w.wsum u / w.total) = (lazy w s)^[N] v := by
    rw [hv, iterate_lazy_add_const]
    funext i
    rw [ha]
    ring
  rw [e, hvar]
  exact iterate_lazy_contracts w hr0 hc hs0 hs1 v hvs N

lemma eq_zero_of_ip_self_eq_zero {v : ι → ℝ} (h : w.ip v v = 0) (i : ι) : v i = 0 := by
  unfold Walk.ip at h
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_nonneg (w.π_pos j).le (mul_self_nonneg (v j))).mp h i (Finset.mem_univ i)
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact absurd h1 (w.π_pos i).ne'
  · exact mul_self_eq_zero.mp h1

/-- **The flow fixes exactly the photon line**: for `s > 0` and `r < 1`, a fixed observable is constant. -/
theorem fixed_iff [Nonempty ι] {r s : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hc : w.Contracts (r ^ 2)) (hs0 : 0 < s)
    (hs1 : s ≤ 1) (u : ι → ℝ) : lazy w s u = u ↔ ∀ i j, u i = u j := by
  constructor
  · intro hfix
    have hT := w.total_pos
    set a := -(w.wsum u) / w.total with ha
    set v : ι → ℝ := fun i => u i + a with hv
    have hvs : w.wsum v = 0 := by
      rw [hv, w.wsum_add_const, ha, div_mul_cancel₀ _ hT.ne']
      ring
    have hvfix : lazy w s v = v := by rw [hv, lazy_add_const, hfix]
    have hcon := lazy_contracts w hr0 hc hs0.le hs1 v hvs
    rw [hvfix] at hcon
    have hρ0 : 0 ≤ 1 - s * (1 - r) := by nlinarith
    have hρ1 : 1 - s * (1 - r) < 1 := by nlinarith
    have hρ : (1 - s * (1 - r)) ^ 2 < 1 := by nlinarith
    have hX := w.ip_self_nonneg v
    have hX0 : w.ip v v = 0 := by nlinarith
    have hz := eq_zero_of_ip_self_eq_zero w hX0
    intro i j
    have hi := hz i
    have hj := hz j
    simp only [hv] at hi hj
    linarith
  · intro h
    obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
    have e : u = fun _ => u i₀ := funext fun i => h i i₀
    rw [e, lazy_const]

end Flow

/-! ## 2. The Ricci flow of a family with the bound -/

section Family

variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- **The Ricci flow of the family**: `u ↦ u − dt·H u`, `H u = (q + 1) u − B u`. -/
def ricciStep (dt : ℝ) (u : ι → ℝ) : ι → ℝ :=
  fun i => u i - dt * (((F.q : ℝ) + 1) * u i - ∑ j, (F.count i j : ℝ) * u j)

lemma walk_step_eq (u : ι → ℝ) (i : ι) :
    F.walk.step u i = (∑ j, (F.count i j : ℝ) * u j) / ((F.q : ℝ) + 1) := by
  show ∑ j, (F.count i j : ℝ) / ((F.q : ℝ) + 1) * u j = _
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The Ricci flow at time step `dt` is the lazy walk at `s = dt (q + 1)`. -/
theorem ricciStep_eq (dt : ℝ) : ricciStep F dt = lazy F.walk (dt * ((F.q : ℝ) + 1)) := by
  funext u i
  have hq : (0 : ℝ) < (F.q : ℝ) + 1 := by positivity
  unfold ricciStep lazy
  rw [walk_step_eq]
  field_simp
  ring

lemma one_sub_r_mul : ((F.q : ℝ) + 1) * (1 - F.r) = (Real.sqrt F.q - 1) ^ 2 := by
  have hq : (0 : ℝ) < (F.q : ℝ) + 1 := by positivity
  rw [F.one_sub_r]
  field_simp

lemma r_lt_one (hq : 2 ≤ F.q) : F.r < 1 := by
  have hq0 : (0 : ℝ) < (F.q : ℝ) + 1 := by positivity
  have h1 : (1 : ℝ) < Real.sqrt F.q := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast (show 1 < F.q by omega))
  have h2 : 0 < (Real.sqrt F.q - 1) ^ 2 / ((F.q : ℝ) + 1) := div_pos (by nlinarith) hq0
  have := F.one_sub_r
  linarith

/-- **The clip at a family with the bound.** For `0 ≤ dt ≤ 1/(q + 1)` the Ricci flow brings every observable to its
photon part at the rate `1 − dt (√q − 1)²` per step. -/
theorem ricci_clip [Nonempty ι] (hR : F.Ramanujan) {dt : ℝ} (hdt0 : 0 ≤ dt) (hdt1 : dt * ((F.q : ℝ) + 1) ≤ 1)
    (u : ι → ℝ) (N : ℕ) :
    F.walk.ip (fun i => (ricciStep F dt)^[N] u i - F.walk.wsum u / F.walk.total)
        (fun i => (ricciStep F dt)^[N] u i - F.walk.wsum u / F.walk.total)
      ≤ ((1 - dt * (Real.sqrt F.q - 1) ^ 2) ^ 2) ^ N * F.walk.var u := by
  have hc : F.walk.Contracts (F.r ^ 2) := by rw [F.r_sq]; exact F.contracts hR
  have hs0 : 0 ≤ dt * ((F.q : ℝ) + 1) := by positivity
  have h := clip F.walk F.r_nonneg hc hs0 hdt1 u N
  have e : 1 - dt * ((F.q : ℝ) + 1) * (1 - F.r) = 1 - dt * (Real.sqrt F.q - 1) ^ 2 := by
    rw [mul_assoc, one_sub_r_mul]
  rw [ricciStep_eq, ← e]
  exact h

/-- **The Ricci flow fixes exactly the photon line** (`ker H = span 1`), for `q ≥ 2` and `0 < dt ≤ 1/(q + 1)`. -/
theorem ricci_fixed_iff [Nonempty ι] (hR : F.Ramanujan) (hq : 2 ≤ F.q) {dt : ℝ} (hdt0 : 0 < dt)
    (hdt1 : dt * ((F.q : ℝ) + 1) ≤ 1) (u : ι → ℝ) : ricciStep F dt u = u ↔ ∀ i j, u i = u j := by
  have hc : F.walk.Contracts (F.r ^ 2) := by rw [F.r_sq]; exact F.contracts hR
  rw [ricciStep_eq]
  exact fixed_iff F.walk F.r_nonneg (r_lt_one F hq) hc (by positivity) hdt1 u

/-- **The photon is the pole pair at `β = 1`; its mirror `β = 0` is the ghost; with both clipped, every other pair
is on the line.** -/
theorem ricci_clip_onLine (hR : F.Ramanujan) (hq : 1 < F.q) :
    (∀ i, ∑ j, (F.count i j : ℝ) * 1 = ZeroPair.pairSum (F.q : ℝ) 1) ∧ F.OnLine :=
  ⟨F.vacuum_pair, F.onLine_of_ramanujan hq hR⟩

end Family

/-! ## 3. Every level -/

lemma sqrt_two_sub_one_sq : (Real.sqrt 2 - 1) ^ 2 = 3 - 2 * Real.sqrt 2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith [h]

/-- The clip at a level of the 2-isogeny walk with the bound: the rate `1 − dt (3 − 2√2)` for `0 ≤ dt ≤ 1/3`. -/
theorem ricciClip_of_level {p : ℕ} {K : Type} [Field K] [CharP K p] {ι : Type} [Fintype ι] [Nonempty ι]
    (L : TwoIsogenyLevel p K ι) (hR : L.F.Ramanujan) {dt : ℝ} (hdt0 : 0 ≤ dt) (hdt1 : dt * 3 ≤ 1)
    (u : ι → ℝ) (N : ℕ) :
    L.F.walk.ip (fun i => (ricciStep L.F dt)^[N] u i - L.F.walk.wsum u / L.F.walk.total)
        (fun i => (ricciStep L.F dt)^[N] u i - L.F.walk.wsum u / L.F.walk.total)
      ≤ ((1 - dt * (3 - 2 * Real.sqrt 2)) ^ 2) ^ N * L.F.walk.var u := by
  have hq : ((L.F.q : ℕ) : ℝ) = 2 := by rw [L.q_eq]; norm_num
  have hdt1' : dt * ((L.F.q : ℝ) + 1) ≤ 1 := by rw [hq]; linarith
  have h := ricci_clip L.F hR hdt0 hdt1' u N
  rw [hq, sqrt_two_sub_one_sq] at h
  exact h

/-- **At every odd prime level the Ricci flow clips to the photon at the rate `1 − dt (3 − 2√2)`**, from the bound
at every level (`WeilEveryLevel`, open here). -/
theorem ricciClip_every_level (hW : WeilEveryLevel) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (K : Type) [Field K]
    [CharP K p] (ι : Type) [Fintype ι] [Nonempty ι] (L : TwoIsogenyLevel p K ι) {dt : ℝ} (hdt0 : 0 ≤ dt)
    (hdt1 : dt * 3 ≤ 1) (u : ι → ℝ) (N : ℕ) :
    L.F.walk.ip (fun i => (ricciStep L.F dt)^[N] u i - L.F.walk.wsum u / L.F.walk.total)
        (fun i => (ricciStep L.F dt)^[N] u i - L.F.walk.wsum u / L.F.walk.total)
      ≤ ((1 - dt * (3 - 2 * Real.sqrt 2)) ^ 2) ^ N * L.F.walk.var u :=
  ricciClip_of_level L (hW p hp hp2 K ι L) hdt0 hdt1 u N

/-- **And at every odd prime level it fixes exactly the photon line.** -/
theorem ricciFixed_every_level (hW : WeilEveryLevel) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (K : Type) [Field K]
    [CharP K p] (ι : Type) [Fintype ι] [Nonempty ι] (L : TwoIsogenyLevel p K ι) {dt : ℝ} (hdt0 : 0 < dt)
    (hdt1 : dt * 3 ≤ 1) (u : ι → ℝ) : ricciStep L.F dt u = u ↔ ∀ i j, u i = u j := by
  have hq : ((L.F.q : ℕ) : ℝ) = 2 := by rw [L.q_eq]; norm_num
  exact ricci_fixed_iff L.F (hW p hp hp2 K ι L) (by rw [L.q_eq]) hdt0 (by rw [hq]; linarith) u

/-- **Level 23, no hypothesis.** -/
theorem ricciClip_level23 {dt : ℝ} (hdt0 : 0 ≤ dt) (hdt1 : dt * 3 ≤ 1) (u : Fin 3 → ℝ) (N : ℕ) :
    level23.F.walk.ip (fun i => (ricciStep level23.F dt)^[N] u i - level23.F.walk.wsum u / level23.F.walk.total)
        (fun i => (ricciStep level23.F dt)^[N] u i - level23.F.walk.wsum u / level23.F.walk.total)
      ≤ ((1 - dt * (3 - 2 * Real.sqrt 2)) ^ 2) ^ N * level23.F.walk.var u :=
  ricciClip_of_level level23 weil_level23 hdt0 hdt1 u N

/-- **Level 167, no hypothesis** (rh-lean's `ricci_flow_gap_167`, here at every `dt ≤ 1/3`). -/
theorem ricciClip_level167 {dt : ℝ} (hdt0 : 0 ≤ dt) (hdt1 : dt * 3 ≤ 1) (u : Fin 15 → ℝ) (N : ℕ) :
    level167.F.walk.ip
        (fun i => (ricciStep level167.F dt)^[N] u i - level167.F.walk.wsum u / level167.F.walk.total)
        (fun i => (ricciStep level167.F dt)^[N] u i - level167.F.walk.wsum u / level167.F.walk.total)
      ≤ ((1 - dt * (3 - 2 * Real.sqrt 2)) ^ 2) ^ N * level167.F.walk.var u :=
  ricciClip_of_level level167 weil_level167 hdt0 hdt1 u N

/-! ## 4. Every layer of the Iwasawa tower, every prime -/

/-- **One mode under the flow.** An eigenvalue `λ` with `λ² ≤ 4N` under an operator of norm `N` (photon `N + 1`) is
multiplied by at most `1 − dt (√N − 1)²` per step, for `0 ≤ dt ≤ 1/(N + 1)`. -/
theorem mode_clip {N lam dt : ℝ} (hN : 0 ≤ N) (hlam : lam ^ 2 ≤ 4 * N) (hdt0 : 0 ≤ dt) (hdt1 : dt * (N + 1) ≤ 1) :
    |1 - dt * (N + 1 - lam)| ≤ 1 - dt * (Real.sqrt N - 1) ^ 2 := by
  set t := Real.sqrt N with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg N
  have htt : t ^ 2 = N := Real.sq_sqrt hN
  have habs : |lam| ≤ 2 * t := by
    have h4 : Real.sqrt (4 * N) = 2 * t := by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [← h4]
    exact Real.abs_le_sqrt hlam
  obtain ⟨hl1, hl2⟩ := abs_le.mp habs
  rw [abs_le]
  constructor
  · -- `1 − dt (N + 1 − λ) ≥ 1 − dt (t + 1)² ≥ −(1 − dt (t − 1)²)`
    have h1 : dt * (N + 1 - lam) ≤ dt * (N + 1 + 2 * t) := mul_le_mul_of_nonneg_left (by linarith) hdt0
    nlinarith
  · have h1 : dt * (N + 1 - 2 * t) ≤ dt * (N + 1 - lam) := mul_le_mul_of_nonneg_left (by linarith) hdt0
    nlinarith

/-- **The photon base-changes to the photon**: `dk (q + 1) q x = q^x + 1`. -/
theorem dk_photon (q : ℝ) (x : ℕ) : dk (q + 1) q x = q ^ x + 1 := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    match x, ih with
    | 0, _ => simp [dk]; norm_num
    | 1, _ => simp [dk]
    | (x + 2), ih =>
      rw [dk_succ_succ, ih (x + 1) (by omega), ih x (by omega)]
      ring

/-- At every prime `ℓ` of every layer the photon of a family of norm `ℓ` is the photon `ℓ^f + 1` of the layer. -/
theorem towerRungAt_photon (ℓ : ℕ) (hℓ : ℓ.Coprime 5) (n : ℕ) :
    towerRungAt ℓ hℓ ((ℓ : ℝ) + 1) n = (ℓ : ℝ) ^ resDeg ℓ hℓ n + 1 := dk_photon _ _

/-- At the inert prime above 2: `towerRung 3 n = 2^{2·5ⁿ} + 1`. -/
theorem towerRung_photon (n : ℕ) : towerRung 3 n = 2 ^ (2 * 5 ^ n) + 1 := by
  have h := dk_photon (2 : ℝ) (2 * 5 ^ n)
  rw [show (2 : ℝ) + 1 = 3 by norm_num] at h
  unfold towerRung
  exact h

/-- The flow fixes the photon at every layer: its factor is `1`. -/
theorem tower_photon_fixed (n : ℕ) (dt : ℝ) :
    1 - dt * ((2 : ℝ) ^ (2 * 5 ^ n) + 1 - towerRung 3 n) = 1 := by
  rw [towerRung_photon]
  ring

lemma sqrt_two_pow (n : ℕ) : Real.sqrt ((2 : ℝ) ^ (2 * 5 ^ n)) = 2 ^ 5 ^ n := by
  rw [mul_comm 2 (5 ^ n), pow_mul, Real.sqrt_sq (by positivity)]

/-- **The clip at every layer of the tower.** For a family of norm 2 with the bound, every mode off the photon is
multiplied by at most `1 − dt (2^{5ⁿ} − 1)²` per step of the flow at layer `n` (norm `2^{2·5ⁿ}` at the prime above 2),
for `0 ≤ dt ≤ 1/(2^{2·5ⁿ} + 1)`. -/
theorem tower_clip {ι : Type*} [Fintype ι] (F : HalfStepFamily ι) (hR : F.Ramanujan) (hq : F.q = 2)
    (v : ι → ℝ) (lam : ℝ) (hv : step F v = lam • v) (hperp : ∑ i, F.mass i * v i = 0) (hne : v ≠ 0) (n : ℕ)
    {dt : ℝ} (hdt0 : 0 ≤ dt) (hdt1 : dt * ((2 : ℝ) ^ (2 * 5 ^ n) + 1) ≤ 1) :
    |1 - dt * ((2 : ℝ) ^ (2 * 5 ^ n) + 1 - towerRung lam n)| ≤ 1 - dt * ((2 : ℝ) ^ 5 ^ n - 1) ^ 2 := by
  rw [← sqrt_two_pow]
  exact mode_clip (by positivity) (tower_of_family F hR hq v lam hv hperp hne n) hdt0 hdt1

/-- **At every odd prime level and every layer**, with the bound at every level. -/
theorem tower_clip_weil (hW : WeilEveryLevel) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (K : Type) [Field K]
    [CharP K p] (ι : Type) [Fintype ι] (L : TwoIsogenyLevel p K ι) (v : ι → ℝ) (lam : ℝ)
    (hv : step L.F v = lam • v) (hperp : ∑ i, L.F.mass i * v i = 0) (hne : v ≠ 0) (n : ℕ) {dt : ℝ}
    (hdt0 : 0 ≤ dt) (hdt1 : dt * ((2 : ℝ) ^ (2 * 5 ^ n) + 1) ≤ 1) :
    |1 - dt * ((2 : ℝ) ^ (2 * 5 ^ n) + 1 - towerRung lam n)| ≤ 1 - dt * ((2 : ℝ) ^ 5 ^ n - 1) ^ 2 :=
  tower_clip L.F (hW p hp hp2 K ι L) L.q_eq v lam hv hperp hne n hdt0 hdt1

/-- **At every prime of every layer.** For a family of norm `ℓ` (`ℓ ≠ 5`) with the bound, at the primes above `ℓ` in
layer `n` (norm `ℓ^f`, `f` the residue degree) every mode off the photon is multiplied by at most
`1 − dt (√(ℓ^f) − 1)²` per step, for `0 ≤ dt ≤ 1/(ℓ^f + 1)`. -/
theorem tower_clip_at {ι : Type*} [Fintype ι] (F : HalfStepFamily ι) (hR : F.Ramanujan) (ℓ : ℕ) (hq : F.q = ℓ)
    (hℓ : ℓ.Coprime 5) (hℓ0 : 0 < ℓ) (v : ι → ℝ) (lam : ℝ) (hv : step F v = lam • v)
    (hperp : ∑ i, F.mass i * v i = 0) (hne : v ≠ 0) (n : ℕ) {dt : ℝ} (hdt0 : 0 ≤ dt)
    (hdt1 : dt * ((ℓ : ℝ) ^ resDeg ℓ hℓ n + 1) ≤ 1) :
    |1 - dt * ((ℓ : ℝ) ^ resDeg ℓ hℓ n + 1 - towerRungAt ℓ hℓ lam n)|
      ≤ 1 - dt * (Real.sqrt ((ℓ : ℝ) ^ resDeg ℓ hℓ n) - 1) ^ 2 :=
  mode_clip (by positivity) (tower_of_family_at F hR ℓ hq hℓ hℓ0 v lam hv hperp hne n) hdt0 hdt1

/-- **The largest step up the tower**: at `dt = 1/(N + 1)` the factor `1 − (√N − 1)²/(N + 1)` is `2√N/(N + 1)`. -/
theorem largest_step_factor {N : ℝ} (hN : 0 ≤ N) :
    1 - 1 / (N + 1) * (Real.sqrt N - 1) ^ 2 = 2 * Real.sqrt N / (N + 1) := by
  have hN1 : 0 < N + 1 := by linarith
  have htt : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN
  field_simp
  nlinarith [htt]

end YangMills.RicciClip
