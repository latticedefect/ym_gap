import YMGap.ChessBound
import YMGap.GapCertificate

/-!
# The Hodge index of the transfer form (2026-11-17)

Tom, 2026-11-17: "have we tried the hodge index as well for a solution"; "boosh write it then hodge".

The Hodge index theorem says that an intersection form has one positive direction, the ample class, and is negative
on its complement; equivalently `(D · D)(H · H) ≤ (D · H)²` for every `D`. This module states it for the transfer
form of the time slices and proves what it is there.

## The form

For a finite spectrum `S` (eigenvalues of a transfer operator, `μ_i = λ_i / λ_top`) and `κ`, `shiftForm S κ` is the
form of `T − κ` in the eigenbasis, `B(u, v) = Σ_i (μ_i − κ) u_i v_i`. The class `H` is the top state, `vac S`:
`B(H, H) = 1 − κ > 0`.

## What is proved

* **`hasIndex_iff_gap`**: for `κ < 1`, the index inequality `B(v, v) B(H, H) ≤ B(H, v)²` for every `v`
  (`HasIndex S κ`) holds exactly when every eigenvalue other than the top one is at most `κ`. So the Hodge index
  of the transfer form is the gap of the spectrum together with a single top state: another state with eigenvalue
  one would be a second positive direction.
* **`hodge_reverse_cauchy`**: under the gap the form is Lorentzian: `B(u, u) B(v, v) ≤ B(u, v)²` whenever
  `B(u, u) ≥ 0`. `top_ne_zero_of_pos`: a vector of positive square has a component on the top state.
* **`pair_hodge`**: on a time circle. For a transfer form of pairs with weights `w ≥ 0`
  (`TimeDefectRoute.form`): the pair at shift `k` less `κ` times the pair at shift zero is at most `(1 − κ)` times
  the vacuum part `w_{top,top}`, plus the excited-state part (`thermalPart S w 0 (R + k)`). At a finite period the
  index inequality holds up to the excited states: each excited state `m` is a further positive direction of size
  `μ_m^{period}`. `vacuum_le_form`: the vacuum part is below every pair.
* **`sliceHodge_iff_sliceRatio`**, **`familyHodge_iff_sliceGapInput`**: the Hodge index of the spectra with the
  Wilson traces (`SliceHodge`, `FamilyHodge`) is the ratio input of line A (`SliceRatio`, `FamilySliceGapInput`).

## The doors

* **`YangMills.jointExistenceWithGap_of_hodge : FamilyHodge → FamilyPeriodDefect → JointExistenceWithGap`**.
* `YangMills.familyHodge_of_blockStart : FamilyBlockStart → FamilyHodge`: the block start gives the Hodge index at
  every large lattice.

## The ample class is the record's photon

Tom, 2026-11-17, on the first version of this file: "we've done that ample calss we can". The first version said
that nothing here plays the part of the ample class. That was wrong: it was written without reading
`GapCertificate.lean` (line C of the plan) or rh-lean's `RH.Hodge`.

* The record's form of the index is the **pole-paid certificate** `GapCertificate.PolePaid`: a pencil plus the
  photon's payment is a sum of squares, `P(u) + c · φ(u)² = Σ a_k l_k(u)²`. The photon is the ample class
  (rh-lean: `RH.Hodge.photon_is_ample_class`, `HodgeHyp`, `hodge_inequality`, and the surface theorem from the facts
  of OpenAI's Seshadri development, `hodge_index_theorem_surface`).
* **`polePaid_of_gap`, `gap_of_polePaid`, `hasIndex_iff_polePaid`**: for a transfer spectrum the index at `κ` is a
  pole-paid certificate with pencil `κ − T`, photon part the component on the top state, payment `1 − κ`; the
  squares are the other states, with weights `κ − μ_i`.
* The certificate is exhibited with no hypothesis on the walk of the lattice classes at level 167
  (`GapCertificate.level167_two_polePaid`, a kernel-checked sum of squares). On their chamber it is
  `GapCertificate.ConstructedPolePaid`, with the door `jointExistenceWithGap_of_polePaid`.

## What is open

For the Wilson spectra no sum of squares is exhibited: `FamilyHodge` is open, and is the same statement as
`FamilySliceGapInput`. Reflection positivity is the statement at `κ = 0` with the opposite sign (`T ≥ 0`, every
direction nonnegative).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.HodgeIndex

open YangMills.TraceConcentration YangMills.TimeDefectRoute

section spectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The form of `T − κ`** in the eigenbasis of a spectrum, normalised by the top eigenvalue. -/
def shiftForm (S : Spectrum ι) (κ : ℝ) (u v : ι → ℝ) : ℝ := ∑ i, (mu S i - κ) * (u i * v i)

/-- **The top state**, the class against which the index is taken. -/
def vac (S : Spectrum ι) : ι → ℝ := fun i => if i = S.top then 1 else 0

omit [DecidableEq ι] in
lemma mu_le_one (S : Spectrum ι) (i : ι) : mu S i ≤ 1 := (div_le_one S.top_pos).mpr (S.le_top i)

lemma shiftForm_vac (S : Spectrum ι) (κ : ℝ) (v : ι → ℝ) :
    shiftForm S κ (vac S) v = (1 - κ) * v S.top := by
  unfold shiftForm vac
  rw [Finset.sum_eq_single S.top]
  · simp [mu_top]
  · intro i _ hi
    simp [hi]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma shiftForm_vac_vac (S : Spectrum ι) (κ : ℝ) : shiftForm S κ (vac S) (vac S) = 1 - κ := by
  rw [shiftForm_vac]
  simp [vac]

/-- The form split into the top state and the rest. -/
lemma shiftForm_split (S : Spectrum ι) (κ : ℝ) (u v : ι → ℝ) :
    shiftForm S κ u v = (1 - κ) * (u S.top * v S.top)
      - ∑ i ∈ Finset.univ.erase S.top, (κ - mu S i) * (u i * v i) := by
  unfold shiftForm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ S.top), mu_top]
  have e : ∑ i ∈ Finset.univ.erase S.top, (mu S i - κ) * (u i * v i)
      = -∑ i ∈ Finset.univ.erase S.top, (κ - mu S i) * (u i * v i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  ring

/-- Under the gap the form is nonpositive on the vectors with no component on the top state. -/
lemma shiftForm_nonpos (S : Spectrum ι) {κ : ℝ} (hgap : ∀ i, i ≠ S.top → mu S i ≤ κ) {v : ι → ℝ}
    (hv : v S.top = 0) : shiftForm S κ v v ≤ 0 := by
  have hN : 0 ≤ ∑ i ∈ Finset.univ.erase S.top, (κ - mu S i) * (v i * v i) :=
    Finset.sum_nonneg fun i hi =>
      mul_nonneg (sub_nonneg.mpr (hgap i (Finset.ne_of_mem_erase hi))) (mul_self_nonneg _)
  rw [shiftForm_split, hv, mul_zero, mul_zero, zero_sub]
  exact neg_nonpos.mpr hN

/-- **The Hodge index of the transfer form at `κ`**: `B(v, v) B(H, H) ≤ B(H, v)²` for every `v`, `H` the top
state. -/
def HasIndex (S : Spectrum ι) (κ : ℝ) : Prop :=
  ∀ v : ι → ℝ, shiftForm S κ v v * shiftForm S κ (vac S) (vac S) ≤ shiftForm S κ (vac S) v ^ 2

/-- **The Hodge index of the transfer form is the gap of the spectrum.** For `κ < 1`: the index inequality against
the top state holds for every vector exactly when every other eigenvalue is at most `κ` times the top one. -/
theorem hasIndex_iff_gap (S : Spectrum ι) {κ : ℝ} (hκ : κ < 1) :
    HasIndex S κ ↔ ∀ i, i ≠ S.top → mu S i ≤ κ := by
  have hp : 0 < 1 - κ := by linarith
  constructor
  · intro h i hi
    have h1 : shiftForm S κ (fun j => if j = i then (1 : ℝ) else 0) (fun j => if j = i then (1 : ℝ) else 0)
        = mu S i - κ := by
      unfold shiftForm
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hv := h (fun j => if j = i then (1 : ℝ) else 0)
    have hvt : vac S S.top = 1 := if_pos rfl
    simp only [shiftForm_vac, h1, if_neg (Ne.symm hi), hvt, mul_one] at hv
    have h3 : (mu S i - κ) * (1 - κ) ≤ 0 := by
      have h4 : ((1 - κ) * (0 : ℝ)) ^ 2 = 0 := by ring
      linarith
    by_contra hc
    have hc' : 0 < mu S i - κ := by linarith [not_le.mp hc]
    linarith [mul_pos hc' hp]
  · intro hgap v
    have hN : 0 ≤ ∑ i ∈ Finset.univ.erase S.top, (κ - mu S i) * (v i * v i) :=
      Finset.sum_nonneg fun i hi =>
        mul_nonneg (sub_nonneg.mpr (hgap i (Finset.ne_of_mem_erase hi))) (mul_self_nonneg _)
    rw [shiftForm_vac_vac, shiftForm_vac, shiftForm_split]
    nlinarith [mul_nonneg hN hp.le]

omit [DecidableEq ι] in
lemma shiftForm_add_smul (S : Spectrum ι) (κ : ℝ) (u v : ι → ℝ) (x : ℝ) :
    shiftForm S κ (fun i => v i + x * u i) (fun i => v i + x * u i)
      = shiftForm S κ v v + 2 * x * shiftForm S κ u v + x ^ 2 * shiftForm S κ u u := by
  simp only [shiftForm, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **One positive direction**: under the gap a vector of positive square has a component on the top state. -/
theorem top_ne_zero_of_pos (S : Spectrum ι) {κ : ℝ} (hgap : ∀ i, i ≠ S.top → mu S i ≤ κ) {v : ι → ℝ}
    (hv : 0 < shiftForm S κ v v) : v S.top ≠ 0 :=
  fun h => absurd (shiftForm_nonpos S hgap h) (not_le.mpr hv)

/-- **The Hodge index theorem for the transfer form**: under the gap the form is Lorentzian,
`B(u, u) B(v, v) ≤ B(u, v)²` whenever `B(u, u) ≥ 0`. -/
theorem hodge_reverse_cauchy (S : Spectrum ι) {κ : ℝ} (hgap : ∀ i, i ≠ S.top → mu S i ≤ κ) (u v : ι → ℝ)
    (hu : 0 ≤ shiftForm S κ u u) :
    shiftForm S κ u u * shiftForm S κ v v ≤ shiftForm S κ u v ^ 2 := by
  rcases hu.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    exact sq_nonneg _
  · have hut : u S.top ≠ 0 := top_ne_zero_of_pos S hgap hpos
    have hw : shiftForm S κ (fun i => v i + -(v S.top / u S.top) * u i)
        (fun i => v i + -(v S.top / u S.top) * u i) ≤ 0 :=
      shiftForm_nonpos S hgap (by
        show v S.top + -(v S.top / u S.top) * u S.top = 0
        rw [neg_mul, div_mul_cancel₀ _ hut, add_neg_cancel])
    rw [shiftForm_add_smul] at hw
    nlinarith [sq_nonneg (-(v S.top / u S.top) * shiftForm S κ u u + shiftForm S κ u v),
      mul_nonneg hpos.le (neg_nonneg.mpr hw)]

/-! ### The record's form: the photon's payment -/

omit [DecidableEq ι] in
lemma shiftForm_single [DecidableEq ι] (S : Spectrum ι) (κ : ℝ) (i : ι) :
    shiftForm S κ (fun j => if j = i then (1 : ℝ) else 0) (fun j => if j = i then (1 : ℝ) else 0)
      = mu S i - κ := by
  unfold shiftForm
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The Hodge index of a transfer spectrum is a pole-paid certificate** (`GapCertificate.PolePaid`, the record's
form). Under the gap: the pencil is `κ − T`, the photon part is the component on the top state, the payment is
`1 − κ`, and the squares are the other states with the weights `κ − μ_i`. -/
theorem polePaid_of_gap (S : Spectrum ι) {κ : ℝ} (hgap : ∀ i, i ≠ S.top → mu S i ≤ κ) :
    GapCertificate.PolePaid (fun u : ι → ℝ => -shiftForm S κ u u) (fun u => u S.top) (1 - κ) := by
  refine ⟨Fintype.card ι,
    fun k => if (Fintype.equivFin ι).symm k = S.top then 0 else κ - mu S ((Fintype.equivFin ι).symm k),
    fun k u => u ((Fintype.equivFin ι).symm k), fun k => ?_, fun u => ?_⟩
  · show 0 ≤ if (Fintype.equivFin ι).symm k = S.top then 0 else κ - mu S ((Fintype.equivFin ι).symm k)
    split_ifs with h
    · exact le_rfl
    · exact sub_nonneg.mpr (hgap _ h)
  · have hR : ∑ k, (if (Fintype.equivFin ι).symm k = S.top then 0
          else κ - mu S ((Fintype.equivFin ι).symm k)) * u ((Fintype.equivFin ι).symm k) ^ 2
        = ∑ i ∈ Finset.univ.erase S.top, (κ - mu S i) * (u i * u i) := by
      rw [Equiv.sum_comp (Fintype.equivFin ι).symm
          (fun i => (if i = S.top then 0 else κ - mu S i) * u i ^ 2),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ S.top), if_pos rfl, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [if_neg (Finset.ne_of_mem_erase hi)]
      ring
    show -shiftForm S κ u u + (1 - κ) * u S.top ^ 2
      = ∑ k, (if (Fintype.equivFin ι).symm k = S.top then 0
          else κ - mu S ((Fintype.equivFin ι).symm k)) * u ((Fintype.equivFin ι).symm k) ^ 2
    rw [shiftForm_split, hR]
    ring

/-- **A pole-paid certificate of a transfer spectrum gives the gap**: a state other than the top one is a word (it
has no photon part), and its pencil is nonnegative. -/
theorem gap_of_polePaid (S : Spectrum ι) {κ c : ℝ}
    (h : GapCertificate.PolePaid (fun u : ι → ℝ => -shiftForm S κ u u) (fun u => u S.top) c) :
    ∀ i, i ≠ S.top → mu S i ≤ κ := by
  intro i hi
  have hw : 0 ≤ -shiftForm S κ (fun j => if j = i then (1 : ℝ) else 0) (fun j => if j = i then (1 : ℝ) else 0) :=
    h.word (u := fun j => if j = i then (1 : ℝ) else 0) (if_neg (Ne.symm hi))
  rw [shiftForm_single] at hw
  linarith

/-- **The Hodge index of a transfer spectrum is the record's pole-paid certificate**, with the top state as the
photon and the payment `1 − κ`. -/
theorem hasIndex_iff_polePaid (S : Spectrum ι) {κ : ℝ} (hκ : κ < 1) :
    HasIndex S κ ↔ GapCertificate.PolePaid (fun u : ι → ℝ => -shiftForm S κ u u) (fun u => u S.top) (1 - κ) :=
  (hasIndex_iff_gap S hκ).trans ⟨polePaid_of_gap S, gap_of_polePaid S⟩

/-! ### On a time circle: the pairs -/

omit [DecidableEq ι] in
/-- **The vacuum part is below every pair** of a transfer form with nonnegative weights. -/
lemma vacuum_le_form (S : Spectrum ι) (w : ι → ι → ℝ) (hw : ∀ m n, 0 ≤ w m n) (u v : ℕ) :
    w S.top S.top ≤ form S w u v := by
  unfold form
  have h1 : w S.top S.top = w S.top S.top * (mu S S.top ^ u * mu S S.top ^ v) := by
    rw [mu_top]
    simp
  have h2 : w S.top S.top * (mu S S.top ^ u * mu S S.top ^ v)
      ≤ ∑ n, w S.top n * (mu S n ^ u * mu S S.top ^ v) :=
    Finset.single_le_sum (f := fun n => w S.top n * (mu S n ^ u * mu S S.top ^ v))
      (fun n _ => mul_nonneg (hw _ _)
        (mul_nonneg (pow_nonneg (mu_nonneg S n) _) (pow_nonneg (mu_nonneg S _) _)))
      (Finset.mem_univ S.top)
  have h3 : ∑ n, w S.top n * (mu S n ^ u * mu S S.top ^ v)
      ≤ ∑ m, ∑ n, w m n * (mu S n ^ u * mu S m ^ v) :=
    Finset.single_le_sum (f := fun m => ∑ n, w m n * (mu S n ^ u * mu S m ^ v))
      (fun m _ => Finset.sum_nonneg fun n _ => mul_nonneg (hw _ _)
        (mul_nonneg (pow_nonneg (mu_nonneg S n) _) (pow_nonneg (mu_nonneg S _) _)))
      (Finset.mem_univ S.top)
  linarith

/-- **The index inequality for the pairs on a time circle, up to the excited states.** With every non-top
eigenvalue at most `r` and `rᵏ ≤ κ`: the pair at shift `k` less `κ` times the pair at shift zero is at most
`(1 − κ)` times the vacuum part, plus the excited-state part at the period `R + k`. -/
theorem pair_hodge (S : Spectrum ι) (w : ι → ι → ℝ) (hw : ∀ m n, 0 ≤ w m n) (k R : ℕ) {r κ : ℝ}
    (hr : ∀ i, i ≠ S.top → mu S i ≤ r) (hκ : r ^ k ≤ κ) (hκ0 : 0 ≤ κ) :
    form S w k (R + k) - κ * form S w 0 (R + 2 * k)
      ≤ (1 - κ) * w S.top S.top + thermalPart S w 0 (R + k) := by
  have e : form S w k (R + k) - κ * form S w 0 (R + 2 * k)
      = ∑ m, ∑ n, w m n * (mu S n ^ k * mu S m ^ (R + k) - κ * mu S m ^ (R + 2 * k)) := by
    simp only [form, pow_zero, one_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring
  rw [e, ← Finset.add_sum_erase _ _ (Finset.mem_univ S.top)]
  have htop : ∑ n, w S.top n * (mu S n ^ k * mu S S.top ^ (R + k) - κ * mu S S.top ^ (R + 2 * k))
      ≤ (1 - κ) * w S.top S.top := by
    rw [mu_top, one_pow, one_pow, ← Finset.add_sum_erase _ _ (Finset.mem_univ S.top), mu_top, one_pow]
    have hneg : ∑ n ∈ Finset.univ.erase S.top, w S.top n * (mu S n ^ k * 1 - κ * 1) ≤ 0 :=
      Finset.sum_nonpos fun n hn => mul_nonpos_of_nonneg_of_nonpos (hw _ _) (by
        have := (pow_le_pow_left₀ (mu_nonneg S n) (hr n (Finset.ne_of_mem_erase hn)) k).trans hκ
        linarith)
    linarith
  have hrest : ∑ m ∈ Finset.univ.erase S.top,
      ∑ n, w m n * (mu S n ^ k * mu S m ^ (R + k) - κ * mu S m ^ (R + 2 * k))
      ≤ thermalPart S w 0 (R + k) := by
    unfold thermalPart
    refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => ?_
    have h1 : mu S n ^ k ≤ 1 := pow_le_one₀ (mu_nonneg S n) (mu_le_one S n)
    have h2 : 0 ≤ mu S m ^ (R + k) := pow_nonneg (mu_nonneg S m) _
    have h3 : 0 ≤ mu S m ^ (R + 2 * k) := pow_nonneg (mu_nonneg S m) _
    have h4 : mu S n ^ k * mu S m ^ (R + k) - κ * mu S m ^ (R + 2 * k) ≤ mu S m ^ (R + k + 2 * 0) := by
      rw [Nat.mul_zero, Nat.add_zero]
      nlinarith [mul_nonneg hκ0 h3]
    exact mul_le_mul_of_nonneg_left h4 (hw m n)
  linarith

end spectrum

end YangMills.HodgeIndex

namespace YangMills

open YM YM.Spec
open MeasureTheory Filter
open YangMills.SliceGaussLaw YangMills.TraceConcentration
open BlockRoute TimeDefectRoute BlockPeriod ChessRoute HodgeIndex
open scoped Topology

/-- **The Hodge index of the time transfer spectra at one lattice**: for every family of finite spectra whose
traces converge to the Wilson partition functions at every time period, the index inequality at `r` eventually
holds. -/
def SliceHodge (G : YM.Gauge) (β : ℝ) (n : YM.Lattice.Side) (r : ℝ) : Prop :=
  ∀ (d : ℕ → ℕ) (S : ∀ j, Spectrum (Fin (d j))),
    (∀ N, 0 < N → Tendsto (fun j => (S j).Z N) atTop
      (𝓝 (periodZ (G := G) (n := n) YM.timeAxis β N).re)) →
    ∀ᶠ j in atTop, HasIndex (S j) r

/-- **The Hodge index of the transfer spectra is the ratio of line A.** -/
theorem sliceHodge_iff_sliceRatio {G : YM.Gauge} {β : ℝ} {n : YM.Lattice.Side} {r : ℝ} (hr : r < 1) :
    SliceHodge G β n r ↔ SliceRatio G β n r := by
  constructor
  · intro h d S hS
    exact (h d S hS).mono fun j hj => (hasIndex_iff_gap (S j) hr).mp hj
  · intro h d S hS
    exact (h d S hS).mono fun j hj => (hasIndex_iff_gap (S j) hr).mpr hj

/-- **The Hodge index along the family (open).** For every family carrying their history and every `Final` on it,
a `Δ > 0` such that at all large lattices the transfer spectra have the Hodge index at `exp(−Δ a_N)`. -/
def FamilyHodge : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), Final C o S → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ᶠ x in o.fuse, SliceHodge g.core (C.beta x.1 x.2) (C.side x.1 x.2) (Real.exp (-(Δ * C.S.a x.1)))

/-- **The Hodge index along the family is the input of line A on the spectra.** -/
theorem familyHodge_iff_sliceGapInput : FamilyHodge ↔ FamilySliceGapInput := by
  have hlt : ∀ {G : YM.Gauge} (C : YM.Family G) (Δ : ℝ), 0 < Δ → ∀ N : ℕ,
      Real.exp (-(Δ * C.S.a N)) < 1 := fun C Δ hΔ N =>
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hΔ (C.S.a_pos N)))
  constructor
  · intro h g hg C hm o S F
    obtain ⟨Δ, hΔ, hev⟩ := h g hg C hm o S F
    exact ⟨Δ, hΔ, hev.mono fun x hx => (sliceHodge_iff_sliceRatio (hlt C Δ hΔ x.1)).mp hx⟩
  · intro h g hg C hm o S F
    obtain ⟨Δ, hΔ, hev⟩ := h g hg C hm o S F
    exact ⟨Δ, hΔ, hev.mono fun x hx => (sliceHodge_iff_sliceRatio (hlt C Δ hΔ x.1)).mpr hx⟩

/-- **The terminal from the Hodge index of the transfer spectra and a vanishing time defect at the torus's own
period.** Both inputs are open. -/
theorem jointExistenceWithGap_of_hodge (hH : FamilyHodge) (hD : FamilyPeriodDefect) : JointExistenceWithGap :=
  jointExistenceWithGap_of_sliceGap_periodDefect (familyHodge_iff_sliceGapInput.mp hH) hD

/-- **The block start gives the Hodge index at every large lattice.** -/
theorem familyHodge_of_blockStart (h : FamilyBlockStart) : FamilyHodge :=
  familyHodge_iff_sliceGapInput.mpr (familySliceGapInput_of_blockDefect (familyBlockDefect_of_start h))

end YangMills
