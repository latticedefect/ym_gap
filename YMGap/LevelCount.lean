import YMGap.PeriodRateConnected
import YMGap.PeriodRateRefuted

/-!
# The count of levels: a gap and a count of the low levels give the period rate (2026-11-22)

Tom, 2026-11-22: "wehave one open statement about rates and confinement" (`PeriodRateConnected.FamilyPeriodRateConnected`,
another session's); to "Build the counting door into the period rate?": "Yes, build it".

## The idea

The period defect `2 log Z(n) − log Z(2n)` at the torus's own period is at most twice the excited weight
`Σ_{i ≠ top} (λᵢ/λ_top)ⁿ`. That is a sum over all excited levels, so a gap alone does not bound it: it also needs the
low levels to be few. Write `count S t` for the number of excited levels above `e^{−t}` times the top: the index of
`InertiaFlow` at the threshold `e^{−t}`, less the vacuum. A gap `t₀` and a count growing at most like
`A e^{b (t − t₀)}` give the excited weight at a period `n > b` (`excited_le_of_count`, layer by layer):

  `Σ_{i ≠ top} (λᵢ/λ_top)ⁿ ≤ A e^{bδ} e^{−n t₀} / (1 − e^{−(n − b) δ})`.

On their torus with side `n` and spacing `a`, take `t₀ = 2Δa`, layers `δ = Δa`, `b = n/2` and `A = e^{nΔa/4}`: with
`X = nΔa = Δ · (physical period)` the defect is at most `2 e^{−5X/4} / (1 − e^{−X/2})`, below `e^{−X}` once the period
is large (`defect_le_of_levelCount`, `periodRate_of_levelCount`). The count allowed is generous: the number of excited
levels with energy below `(3 + k) Δ` may grow like `e^{(k + 1) X / 2 + X / 4}`, a Hagedorn temperature twice the torus's
own temperature. A massive theory in a large box has far fewer (its free energy is extensive but its entropy at
these energies grows like a power of `X`); what the count rules out is a deconfined count of low levels.

## What is here

* `count`, `excited`; **`excited_le_of_count`**; `p_le_two_excited` (the defect at `n` is at most twice the excited
  weight at `n`).
* **`SliceLevelCount G β n τ`** (open, per torus): some family of finite spectra converging to their partition
  functions has, eventually, the gap `e^{−2τ}` and at most `exp(nτ/4 + (k + 1) nτ/2)` excited levels above
  `e^{−(3 + k) τ}`. **`defect_le_of_levelCount`**: the period defect at `n` is at most `2 e^{−5nτ/4} / (1 − e^{−nτ/2})`.
* `LevelCountAlong C o` (open): a rate `Δ > 0` with `SliceLevelCount` at `τ = Δ a` at all large lattices.
  **`periodRate_of_levelCount`**: the period rate `periodDefect ≤ e^{−Δ · period}` along the family, same `Δ`.
* Doors: **`periodRateAt_of_levelCountAt`** (`PeriodRateConnected.PeriodRateAt` at one group);
  **`jointExistenceWithGapConnected_of_levelCount`** (`FamilyLevelCountConnected`, every simple connected group,
  through `jointExistenceWithGapConnected_of_periodRate`); `jointExistenceWithGap_of_levelCount`
  (`FamilyLevelCount`, every simple group, through `jointExistenceWithGap_of_periodRate`).
* **`not_levelCount`**: `FamilyLevelCount` is false, since it gives `FamilyPeriodRate`, which another session refuted
  at `SO(3) × ℤ/2` (`PeriodRateRefuted.not_periodRate`). The live form is `FamilyLevelCountConnected`.

## What it means, and what it does not do

The one open statement for connected groups becomes two statements about the transfer spectra of their tori: a gap
`2Δ` in physical units, and a Hagedorn-type count of the levels above it. Along the coupling the count at each
threshold changes only when a level crosses it (`InertiaFlow`), and at `β = 0` it is zero; in the excited flux sectors
the levels that would be counted start empty (`SectorResonance`), and their staying low is confinement. Neither the
gap nor the count is proved at their couplings. The count is not needed at strong coupling for this door to be
meaningful, and it is not implied by the gap. Exactly the failure at `SO(3) × ℤ/2` is a count: eight flux sectors
whose tops sit at the vacuum, so the gap fails and the count of levels at the top is seven.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open YM YM.Spec
open MeasureTheory Filter Finset
open YangMills.TraceConcentration TimeDefectRoute ChessRoute
open scoped Topology

namespace LevelCount

section Spectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Spectrum ι)

/-- The excited levels above `e^{−t}` times the top. -/
def count (t : ℝ) : ℕ := ((univ.erase S.top).filter fun i => Real.exp (-t) * S.lam S.top < S.lam i).card

/-- The excited weight at the period `n`. -/
def excited (n : ℕ) : ℝ := ∑ i ∈ univ.erase S.top, (S.lam i / S.lam S.top) ^ n

theorem excited_le_of_count {t₀ δ A b : ℝ} (hδ : 0 < δ)
    (hgap : ∀ i, i ≠ S.top → S.lam i ≤ Real.exp (-t₀) * S.lam S.top)
    (hcount : ∀ k : ℕ, (count S (t₀ + ((k : ℝ) + 1) * δ) : ℝ) ≤ A * Real.exp (b * (((k : ℝ) + 1) * δ)))
    {n : ℕ} (hn : 0 < n) (hnb : b < n) :
    excited S n ≤ A * Real.exp (b * δ) * Real.exp (-(n * t₀)) / (1 - Real.exp (-((n - b) * δ))) := by
  classical
  set L := S.lam S.top with hLdef
  have hL : 0 < L := S.top_pos
  have hx0 : ∀ i, 0 ≤ S.lam i / L := fun i => div_nonneg (S.nonneg i) hL.le
  have hxg : ∀ i, i ≠ S.top → S.lam i / L ≤ Real.exp (-t₀) := fun i hi => (div_le_iff₀ hL).mpr (hgap i hi)
  have hA : 0 ≤ A := by
    have h := hcount 0
    have h0 : (0 : ℝ) ≤ (count S (t₀ + ((0 : ℕ) + 1) * δ) : ℝ) := Nat.cast_nonneg _
    have hpos := Real.exp_pos (b * (((0 : ℕ) : ℝ) + 1) * δ)
    by_contra hneg
    push Not at hneg
    have : A * Real.exp (b * ((((0 : ℕ) : ℝ) + 1) * δ)) < 0 := mul_neg_of_neg_of_pos hneg (Real.exp_pos _)
    push_cast at h this
    linarith
  set E := univ.erase S.top with hE
  set Ep := E.filter fun i => 0 < S.lam i / L with hEp
  set kf : ι → ℕ := fun i => ⌊(-Real.log (S.lam i / L) - t₀) / δ⌋₊ with hkf
  set w : ℕ → ℝ := fun k => Real.exp (-(n * (t₀ + k * δ))) with hw
  set q : ℝ := Real.exp (-((n - b) * δ)) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [sub_pos.mpr hnb])
  -- the levels at zero do not count
  have hsplit : excited S n = ∑ i ∈ Ep, (S.lam i / L) ^ n := by
    unfold excited
    rw [← Finset.sum_filter_add_sum_filter_not E (fun i => 0 < S.lam i / L)]
    have h0 : ∑ i ∈ E.filter (fun i => ¬ 0 < S.lam i / L), (S.lam i / L) ^ n = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have h := (Finset.mem_filter.mp hi).2
        have hz : S.lam i / L = 0 := le_antisymm (not_lt.mp h) (hx0 i)
        rw [hz, zero_pow hn.ne']
    rw [h0, add_zero]
  -- each level lies in its layer
  have hlayer : ∀ i ∈ Ep, t₀ + kf i * δ ≤ -Real.log (S.lam i / L) ∧
      -Real.log (S.lam i / L) < t₀ + ((kf i : ℝ) + 1) * δ := by
    intro i hi
    have hi' := Finset.mem_filter.mp hi
    have hpos : 0 < S.lam i / L := hi'.2
    have hne : i ≠ S.top := Finset.ne_of_mem_erase hi'.1
    have hlog : Real.log (S.lam i / L) ≤ -t₀ := by
      have := Real.log_le_log hpos (hxg i hne)
      rwa [Real.log_exp] at this
    have harg : 0 ≤ (-Real.log (S.lam i / L) - t₀) / δ := div_nonneg (by linarith) hδ.le
    have h1 := Nat.floor_le harg
    have h2 := Nat.lt_floor_add_one ((-Real.log (S.lam i / L) - t₀) / δ)
    refine ⟨?_, ?_⟩
    · have := (le_div_iff₀ hδ).mp h1
      simp only [hkf]; linarith
    · have := (div_lt_iff₀ hδ).mp h2
      simp only [hkf]; linarith
  have hterm : ∀ i ∈ Ep, (S.lam i / L) ^ n ≤ w (kf i) := by
    intro i hi
    have hpos : 0 < S.lam i / L := (Finset.mem_filter.mp hi).2
    have hle : S.lam i / L ≤ Real.exp (-(t₀ + kf i * δ)) := by
      rw [← Real.exp_log hpos]
      exact Real.exp_le_exp.mpr (by linarith [(hlayer i hi).1])
    have := pow_le_pow_left₀ (hx0 i) hle n
    rwa [← Real.exp_nat_mul, show (n : ℝ) * -(t₀ + kf i * δ) = -(n * (t₀ + kf i * δ)) by ring] at this
  have hfib : ∀ k, ((Ep.filter fun i => kf i = k).card : ℝ) ≤ (count S (t₀ + ((k : ℝ) + 1) * δ) : ℝ) := by
    intro k
    refine Nat.cast_le.mpr (Finset.card_le_card fun i hi => ?_)
    have hi' := Finset.mem_filter.mp hi
    have hiE := (Finset.mem_filter.mp hi'.1).1
    have hpos : 0 < S.lam i / L := (Finset.mem_filter.mp hi'.1).2
    refine Finset.mem_filter.mpr ⟨hiE, ?_⟩
    have h2 := (hlayer i hi'.1).2
    rw [hi'.2] at h2
    have h3 : Real.exp (-(t₀ + ((k : ℝ) + 1) * δ)) < S.lam i / L := by
      rw [← Real.exp_log hpos]
      exact Real.exp_lt_exp.mpr (by linarith)
    exact (lt_div_iff₀ hL).mp h3
  have hw0 : ∀ k, 0 ≤ w k := fun k => (Real.exp_pos _).le
  have hwq : ∀ k : ℕ, A * Real.exp (b * (((k : ℝ) + 1) * δ)) * w k =
      A * Real.exp (b * δ) * Real.exp (-(n * t₀)) * q ^ k := by
    intro k
    simp only [hw, hq]
    rw [← Real.exp_nat_mul, mul_assoc A, mul_assoc A, mul_assoc A, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  set K := Ep.image kf with hK
  have hsub : K ⊆ range (K.sup id).succ := Finset.subset_range_sup_succ K
  calc excited S n = ∑ i ∈ Ep, (S.lam i / L) ^ n := hsplit
    _ ≤ ∑ i ∈ Ep, w (kf i) := Finset.sum_le_sum hterm
    _ = ∑ k ∈ K, ∑ i ∈ Ep.filter (fun i => kf i = k), w k := by
        rw [← Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem kf hi)]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i hi => ?_
        rw [(Finset.mem_filter.mp hi).2]
    _ = ∑ k ∈ K, ((Ep.filter fun i => kf i = k).card : ℝ) * w k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ K, A * Real.exp (b * (((k : ℝ) + 1) * δ)) * w k :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ((hfib k).trans (hcount k)) (hw0 k)
    _ ≤ ∑ k ∈ range (K.sup id).succ, A * Real.exp (b * (((k : ℝ) + 1) * δ)) * w k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
          mul_nonneg (mul_nonneg hA (Real.exp_pos _).le) (hw0 k)
    _ = A * Real.exp (b * δ) * Real.exp (-(n * t₀)) * ∑ k ∈ range (K.sup id).succ, q ^ k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => hwq k
    _ ≤ A * Real.exp (b * δ) * Real.exp (-(n * t₀)) * (1 / (1 - q)) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg hA (Real.exp_pos _).le) (Real.exp_pos _).le)
        rw [geom_sum_eq hq1.ne]
        have h1 : 0 < 1 - q := by linarith
        have hqM : 0 ≤ q ^ (K.sup id).succ := pow_nonneg hq0 _
        have e : (q ^ (K.sup id).succ - 1) / (q - 1) = (1 - q ^ (K.sup id).succ) / (1 - q) := by
          have hq1' : q - 1 ≠ 0 := by linarith
          have h1' : 1 - q ≠ 0 := by linarith
          field_simp
          ring
        rw [e]
        exact div_le_div_of_nonneg_right (by linarith) h1.le
    _ = A * Real.exp (b * δ) * Real.exp (-(n * t₀)) / (1 - q) := by ring


/-- **The defect at a period is at most twice the excited weight there.** -/
theorem p_le_two_excited (n : ℕ) : S.p n ≤ 2 * excited S n := by
  have hL0 : 0 < S.lam S.top := S.top_pos
  have hr0 : ∀ i, 0 ≤ S.lam i / S.lam S.top := fun i => div_nonneg (S.nonneg i) hL0.le
  have hZ : ∀ m : ℕ, S.Z m = S.lam S.top ^ m * (1 + excited S m) := by
    intro m
    unfold Spectrum.Z excited
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ S.top), mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hL0.ne')]
  have hs0 : ∀ m, 0 ≤ excited S m := fun m => Finset.sum_nonneg fun i _ => pow_nonneg (hr0 i) m
  have h1 : 0 < 1 + excited S n := by linarith [hs0 n]
  have h2 : 1 ≤ 1 + excited S (2 * n) := by linarith [hs0 (2 * n)]
  have hp : S.p n ≤ 2 * Real.log (1 + excited S n) := by
    unfold Spectrum.p
    rw [hZ n, hZ (2 * n), Real.log_mul (pow_ne_zero _ hL0.ne') h1.ne',
      Real.log_mul (pow_ne_zero _ hL0.ne') (by linarith), Real.log_pow, Real.log_pow]
    have key : 2 * ((n : ℝ) * Real.log (S.lam S.top) + Real.log (1 + excited S n)) -
        (((2 * n : ℕ) : ℝ) * Real.log (S.lam S.top) + Real.log (1 + excited S (2 * n)))
        = 2 * Real.log (1 + excited S n) - Real.log (1 + excited S (2 * n)) := by
      push_cast
      ring
    rw [key]
    have := Real.log_nonneg h2
    linarith
  have hlog : Real.log (1 + excited S n) ≤ excited S n := by
    have := Real.log_le_sub_one_of_pos h1
    linarith
  linarith

end Spectrum

/-! ### On their torus -/

/-- **The count of levels on their torus (open, per torus).** Some family of finite spectra whose traces converge to
their partition functions over the spatial torus of side `n` has, eventually, every excited level at most `e^{−2τ}`
times the top, and for every `k` at most `exp(nτ/4 + (k + 1) nτ/2)` excited levels above `e^{−(3 + k) τ}` times the
top. -/
def SliceLevelCount (G : YM.Gauge) (β : ℝ) (n : YM.Lattice.Side) (τ : ℝ) : Prop :=
  ∃ (d : ℕ → ℕ) (S : ∀ j, Spectrum (Fin (d j))),
    (∀ N, 0 < N → Tendsto (fun j => (S j).Z N) atTop
      (𝓝 (SliceGaussLaw.periodZ (G := G) (n := n) YM.timeAxis β N).re)) ∧
    ∀ᶠ j in atTop, (∀ i, i ≠ (S j).top → (S j).lam i ≤ Real.exp (-(2 * τ)) * (S j).lam (S j).top) ∧
      ∀ k : ℕ, (count (S j) (2 * τ + ((k : ℝ) + 1) * τ) : ℝ) ≤
        Real.exp ((n : ℕ) * τ / 4) * Real.exp ((n : ℕ) / 2 * (((k : ℝ) + 1) * τ))

/-- **The count of levels bounds the period defect**: `2 e^{−5nτ/4} / (1 − e^{−nτ/2})` at the period `n`. -/
theorem defect_le_of_levelCount {G : YM.Gauge} {β : ℝ} (hβ : 0 ≤ β) {n : YM.Lattice.Side} {τ : ℝ} (hτ : 0 < τ)
    (h : SliceLevelCount G β n τ) :
    SliceDoubling.defect (G := G) (n := n) YM.timeAxis β (n : ℕ) ≤
      2 * Real.exp (-(5 / 4 * ((n : ℕ) * τ))) / (1 - Real.exp (-((n : ℕ) * τ / 2))) := by
  obtain ⟨d, S, hconv, hev⟩ := h
  have hnpos : 0 < (n : ℕ) := n.pos
  have h2n : 0 < 2 * (n : ℕ) := by omega
  have hlim : Tendsto (fun j => (S j).p (n : ℕ)) atTop
      (𝓝 (SliceDoubling.defect (G := G) (n := n) YM.timeAxis β (n : ℕ))) := by
    unfold Spectrum.p SliceDoubling.defect
    have h1 := (hconv (n : ℕ) hnpos).log
      (SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ hnpos).ne'
    have h2 := (hconv (2 * (n : ℕ)) h2n).log
      (SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ h2n).ne'
    exact (h1.const_mul 2).sub h2
  refine le_of_tendsto hlim ?_
  filter_upwards [hev] with j ⟨hgap, hcount⟩
  have hnR : (0 : ℝ) < (n : ℕ) := by exact_mod_cast hnpos
  have hb : ((n : ℕ) : ℝ) / 2 < (n : ℕ) := by linarith
  have hexc := excited_le_of_count (S j) (t₀ := 2 * τ) (δ := τ) (A := Real.exp ((n : ℕ) * τ / 4))
    (b := ((n : ℕ) : ℝ) / 2) hτ hgap hcount hnpos hb
  have e1 : Real.exp ((n : ℕ) * τ / 4) * Real.exp (((n : ℕ) : ℝ) / 2 * τ) * Real.exp (-((n : ℕ) * (2 * τ)))
      = Real.exp (-(5 / 4 * ((n : ℕ) * τ))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have e2 : -((((n : ℕ) : ℝ) - ((n : ℕ) : ℝ) / 2) * τ) = -((n : ℕ) * τ / 2) := by ring
  rw [e1, e2] at hexc
  have hp := p_le_two_excited (S j) (n : ℕ)
  calc (S j).p (n : ℕ) ≤ 2 * excited (S j) (n : ℕ) := hp
    _ ≤ 2 * (Real.exp (-(5 / 4 * ((n : ℕ) * τ))) / (1 - Real.exp (-((n : ℕ) * τ / 2)))) := by linarith
    _ = 2 * Real.exp (-(5 / 4 * ((n : ℕ) * τ))) / (1 - Real.exp (-((n : ℕ) * τ / 2))) := by ring

/-- **The count of levels along the family (open)**: a rate `Δ > 0` such that at all large lattices of the order
their torus has the count of levels at `τ = Δ a`, `a` the lattice spacing. -/
def LevelCountAlong {G : YM.Gauge} (C : YM.Family G) (o : YM.Extraction.Order) : Prop :=
  ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse, SliceLevelCount G (C.beta x.1 x.2) (C.side x.1 x.2) (Δ * C.S.a x.1)

/-- **The count of levels gives the period rate**, with the same `Δ`: `periodDefect ≤ e^{−Δ · period}` at all large
lattices. -/
theorem periodRate_of_levelCount {G : YM.Gauge} {C : YM.Family G} (hm : C.Makes) {o : YM.Extraction.Order}
    (h : LevelCountAlong C o) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse, periodDefect C x ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ))) := by
  obtain ⟨Δ, hΔ, hev⟩ := h
  refine ⟨Δ, hΔ, ?_⟩
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt (4 * Real.log 4 / Δ)
  filter_upwards [hev, CubicRoute.eventually_period_ge C o P₀] with x hx hp
  have ha := C.S.a_pos x.1
  have hτ : 0 < Δ * C.S.a x.1 := mul_pos hΔ ha
  have hD := defect_le_of_levelCount (TimeDefectRoute.beta_nonneg hm x.1 x.2) hτ hx
  -- `X = n Δ a = Δ · period`
  set X := (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) * (Δ * C.S.a x.1) with hX
  have hspan : C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) = (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) := by
    exact_mod_cast C.S.span_side x.1 x.2
  have hXP : X = Δ * (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) := by rw [hX, ← hspan]; ring
  have hP : (P₀ : ℝ) ≤ (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) := by exact_mod_cast hp
  have hXbig : 4 * Real.log 4 < X := by
    rw [hXP]
    have := (div_lt_iff₀ hΔ).mp hP₀
    nlinarith
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  -- `e^{−X/4} ≤ 1/4` and `e^{−X/2} ≤ 1/2`
  have hq4 : Real.exp (-(X / 4)) ≤ 1 / 4 := by
    rw [show (1 / 4 : ℝ) = Real.exp (-Real.log 4) by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
    exact Real.exp_le_exp.mpr (by linarith)
  have hq2 : Real.exp (-(X / 2)) ≤ 1 / 2 := by
    have : Real.exp (-(X / 2)) = Real.exp (-(X / 4)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [this]
    nlinarith [Real.exp_pos (-(X / 4))]
  have hden : 1 / 2 ≤ 1 - Real.exp (-(X / 2)) := by linarith
  have hD' : periodDefect C x ≤ 2 * Real.exp (-(5 / 4 * X)) / (1 - Real.exp (-(X / 2))) := by
    have e : (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) * (Δ * C.S.a x.1) / 2 = X / 2 := by rw [hX]
    unfold periodDefect
    rw [← e]
    exact hD
  have hsplit : Real.exp (-(5 / 4 * X)) = Real.exp (-(X / 4)) * Real.exp (-X) := by
    rw [← Real.exp_add]; congr 1; ring
  have hfinal : 2 * Real.exp (-(5 / 4 * X)) / (1 - Real.exp (-(X / 2))) ≤ Real.exp (-X) := by
    rw [div_le_iff₀ (by linarith), hsplit]
    have hx0 := Real.exp_pos (-X)
    have hq0 := Real.exp_pos (-(X / 4))
    nlinarith
  rw [← hXP]
  exact hD'.trans hfinal

/-- **The count of levels at one group (open)**: at every family of `g` at kernel penalty one, along every order with
their history, `LevelCountAlong`. -/
def LevelCountAt (g : GaugeGroup) : Prop :=
  ∀ C : YM.Family g.core, C.Makes → C.path.levels.clock.kernel.penalty = 1 →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S → LevelCountAlong C o

/-- **The count at one group gives the period rate there.** -/
theorem periodRateAt_of_levelCountAt {g : GaugeGroup} (h : LevelCountAt g) : PeriodRateConnected.PeriodRateAt g :=
  fun C hm hpen o S F => periodRate_of_levelCount hm (h C hm hpen o S F)

/-- **The count of levels at every simple connected group (open).** -/
def FamilyLevelCountConnected : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedStart.ConnectedGroup g → LevelCountAt g

/-- **The count of levels along every family of every simple group (open).** -/
def FamilyLevelCount : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S → LevelCountAlong C o

theorem familyPeriodRateConnected_of_levelCount (h : FamilyLevelCountConnected) :
    PeriodRateConnected.FamilyPeriodRateConnected :=
  fun g hg hc => periodRateAt_of_levelCountAt (h g hg hc)

theorem familyPeriodRate_of_levelCount (h : FamilyLevelCount) : FamilyPeriodRate :=
  fun g hg C hm o S F => periodRate_of_levelCount hm (h g hg C hm o S F)

/-- **The count asked of every simple group is false**: it gives `FamilyPeriodRate`, which fails at `SO(3) × ℤ/2`
(`PeriodRateRefuted.not_periodRate`: the deconfined `ℤ/2` part keeps the defect at the torus's own period above
`log(4/3)`). The count is to be asked of connected groups, `FamilyLevelCountConnected`. -/
theorem not_levelCount : ¬ FamilyLevelCount := fun h =>
  PeriodRateRefuted.not_periodRate (familyPeriodRate_of_levelCount h)

end LevelCount

open LevelCount

/-- **The terminal at every simple connected group from the count of levels.** -/
theorem jointExistenceWithGapConnected_of_levelCount (h : FamilyLevelCountConnected) :
    ConnectedStart.JointExistenceWithGapConnected :=
  PeriodRateConnected.jointExistenceWithGapConnected_of_periodRate (familyPeriodRateConnected_of_levelCount h)

/-- **The terminal from the count of levels along every family.** A valid door with a false input
(`LevelCount.not_levelCount`); kept as the all-groups form of `jointExistenceWithGapConnected_of_levelCount`. -/
theorem jointExistenceWithGap_of_levelCount (h : FamilyLevelCount) : JointExistenceWithGap :=
  jointExistenceWithGap_of_periodRate (familyPeriodRate_of_levelCount h)

end YangMills
