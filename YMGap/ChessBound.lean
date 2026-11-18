import YMGap.PointBound
import YMGap.BlockPeriod

/-!
# The chessboard expectation is bounded along the family (2026-11-17)

Tom, 2026-11-17: "boosh write it then hodge" (the expansion left open in `PointBound.lean`, so that
`ChessRoute.FamilyChessBound` becomes a theorem).

`ChessRoute.chess` is the Wilson expectation of four copies of the combination of smeared insertions: the
combination, its reflection in the time plane, and the translates of both by half the time period. This module
writes it as a sum of lattice point functions and bounds each by their chessboard estimate
(`PointBound.pointBound_of_final`).

## The chain

* `moment_prod_sum_le`: an expectation of a product of sums is at most `A` times the product of the sums of the
  absolute values of the weights, when every expectation of a product of terms with non-zero weights is at most `A`.
* `weight_sum_le`: the Riemann sums of the absolute value of a test are bounded on every lattice of the family
  (a count of the lattice points in a box that holds the support).
* `fac_eq`: each of the four copies is a weighted sum of products of insertions: the reflected copies through
  their `Banks.reflectedK`, the translated ones through `SlabPairs.seen_add`. `density_eq_prod`: the integrand of
  `chess` is the product of the four copies.
* `moment_ins_eq`: a product of four terms, one from each copy, is one lattice point function (their `lifted`), at
  the points `(θ r₁, r₂, θ r₃ + τ, r₄ + τ)`, `τ` half the time period.
* `slot_sep`, `sep_uT`: where the weights do not vanish these points are separated in some coordinate, modulo the
  period: inside one copy by the support of its test (their `Gaps.someGrows`), between two copies in time, since
  the four copies sit in the four quarters of the time circle.
* **`chess_bounded`**: for a family with a `Final`, `chess` is bounded at all large volumes and all fine lattices.
* **`YangMills.familyChessBound : FamilyChessBound`**.

## The doors

* `YangMills.familyChessDefect_of_periodDefect : FamilyPeriodDefect → FamilyChessDefect`.
* `YangMills.sliceTransferBridge_of_blockStart : FamilyBlockStart → SliceTransferBridge`.
* **`YangMills.jointExistenceWithGap_of_blockStart : FamilyBlockStart → JointExistenceWithGap`**: the terminal from
  the block start alone. `FamilyBlockStart` is open: it asks for the block-defect inputs of `BlockRoute` on their
  lattices, from a start that does not grow.
* `YangMills.jointExistenceWithGap_of_sliceGap_periodDefect : FamilySliceGapInput → FamilyPeriodDefect →
  JointExistenceWithGap`: the terminal from the gap of the transfer spectra and the time defect at the torus's own
  period.

Nothing here says the mass gap is proved.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.ChessBound

open MeasureTheory Filter Function
open YM YM.Lattice YM.Wilson YM.Cells YM.Extraction YM.Extraction.Banks YM.Extraction.Gaps
open YangMills.SlabPairs YangMills.ChessRoute YangMills.PointBound
open scoped Topology

/-! ### An expectation of a product of sums -/

section generic

variable {G : YM.Gauge} {n : YM.Lattice.Side}

/-- **An expectation of a product of sums.** If every expectation of a product of terms, one from each sum, whose
weights do not vanish is at most `A`, the expectation of the product of the weighted sums is at most `A` times the
product of the sums of the absolute values of the weights. -/
lemma moment_prod_sum_le {B ι : Type*} [Fintype B] [DecidableEq B] [Fintype ι]
    (β : ℝ) (w : B → ι → ℂ) (M : B → ι → Config G n → ℂ) (hM : ∀ b s, Continuous (M b s)) {A : ℝ}
    (hA : ∀ x : B → ι, (∀ b, w b (x b) ≠ 0) → ‖moment β (fun U => ∏ b, M b (x b) U)‖ ≤ A) :
    ‖moment β (fun U => ∏ b, ∑ s, w b s * M b s U)‖ ≤ A * ∏ b, ∑ s, ‖w b s‖ := by
  have e1 : (fun U : Config G n => ∏ b, ∑ s, w b s * M b s U)
      = fun U => ∑ x : B → ι, (∏ b, w b (x b)) * ∏ b, M b (x b) U := by
    funext U
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun x _ => Finset.prod_mul_distrib
  have hint : ∀ x : B → ι,
      Integrable (fun U : Config G n => (∏ b, w b (x b)) * ∏ b, M b (x b) U) (law G n β) :=
    fun x => continuous_integrable β (continuous_const.mul (continuous_finsetProd _ fun b _ => hM b (x b)))
  unfold moment at hA ⊢
  rw [e1, integral_finsetSum _ (fun x _ => hint x)]
  calc ‖∑ x : B → ι, ∫ U, (∏ b, w b (x b)) * ∏ b, M b (x b) U ∂law G n β‖
      ≤ ∑ x : B → ι, ‖∫ U, (∏ b, w b (x b)) * ∏ b, M b (x b) U ∂law G n β‖ := norm_sum_le _ _
    _ ≤ ∑ x : B → ι, (∏ b, ‖w b (x b)‖) * A := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [integral_const_mul, norm_mul, norm_prod]
        by_cases h0 : ∀ b, w b (x b) ≠ 0
        · exact mul_le_mul_of_nonneg_left (hA x h0) (Finset.prod_nonneg fun b _ => norm_nonneg _)
        · push Not at h0
          obtain ⟨b, hb⟩ := h0
          have hz : ∏ b, ‖w b (x b)‖ = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ b) (by rw [hb, norm_zero])
          rw [hz, zero_mul, zero_mul]
    _ = A * ∏ b, ∑ s, ‖w b s‖ := by
        rw [← Finset.sum_mul, mul_comm, Finset.prod_univ_sum, Fintype.piFinset_univ]

end generic

/-! ### Separation modulo the period -/

section off

variable (S : Schedule) (p : ℕ)

lemma off_mono {d r r' : ℝ} (h : off S p d r) (hr : r' ≤ r) : off S p d r' := fun i => hr.trans (h i)

lemma someFine_mono {n : ℕ} {r r' : ℝ} {x : YM.Points n} (h : someFine S p r x) (hr : r' ≤ r) :
    someFine S p r' x := fun i j hij => by
  obtain ⟨a, ha⟩ := h i j hij
  exact ⟨a, off_mono S p ha hr⟩

lemma off_neg {d r : ℝ} (h : off S p d r) : off S p (-d) r := by
  intro i
  have h' := h (-i)
  rw [Real.dist_eq] at h' ⊢
  have e : -d - (i : ℝ) * length S p = -(d - ((-i : ℤ) : ℝ) * length S p) := by push_cast; ring
  rw [e, abs_neg]
  exact h'

/-- A difference in `[r, period − r]` is off the multiples of the period by `r`. -/
lemma off_of_between {d r : ℝ} (h1 : r ≤ d) (h2 : d ≤ 2 * S.radius p - r) : off S p d r := by
  intro i
  have hL : (0 : ℝ) ≤ length S p := Nat.cast_nonneg _
  have hLR : length S p = 2 * S.radius p := by unfold Schedule.radius; ring
  rw [Real.dist_eq]
  rcases le_or_gt i 0 with hi | hi
  · have hi' : (i : ℝ) ≤ 0 := by exact_mod_cast hi
    have h3 : (i : ℝ) * length S p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hi' hL
    exact le_trans (by linarith) (le_abs_self _)
  · have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have h3 : length S p ≤ (i : ℝ) * length S p := by nlinarith
    exact le_trans (by linarith) (neg_le_abs _)

lemma off_of_sep {d r : ℝ}
    (h : (r ≤ d ∧ d ≤ 2 * S.radius p - r) ∨ (r ≤ -d ∧ -d ≤ 2 * S.radius p - r)) : off S p d r := by
  rcases h with h | h
  · exact off_of_between S p h.1 h.2
  · have := off_neg S p (off_of_between S p h.1 h.2)
    rwa [neg_neg] at this

end off

/-- **The four quarters of the time circle are apart.** Times `s, s'` in `[ε, T]`, each reflected or not and moved
by half the period `R` or not: for two different choices the difference lies in `[ε, 2R − ε]`, up to sign, once
`2T + ε ≤ R`. -/
lemma time_sep (ρ σ ρ' σ' : Bool) (hne : (ρ, σ) ≠ (ρ', σ')) {ε T R s s' : ℝ} (hε : 0 < ε)
    (hs : ε ≤ s ∧ s ≤ T) (hs' : ε ≤ s' ∧ s' ≤ T) (hR : 2 * T + ε ≤ R) :
    (ε ≤ ((if ρ' then -s' else s') + (if σ' then R else 0)) - ((if ρ then -s else s) + (if σ then R else 0)) ∧
        ((if ρ' then -s' else s') + (if σ' then R else 0)) - ((if ρ then -s else s) + (if σ then R else 0))
          ≤ 2 * R - ε) ∨
      (ε ≤ -(((if ρ' then -s' else s') + (if σ' then R else 0))
            - ((if ρ then -s else s) + (if σ then R else 0))) ∧
        -(((if ρ' then -s' else s') + (if σ' then R else 0)) - ((if ρ then -s else s) + (if σ then R else 0)))
          ≤ 2 * R - ε) := by
  obtain ⟨h1, h2⟩ := hs
  obtain ⟨h3, h4⟩ := hs'
  cases ρ <;> cases σ <;> cases ρ' <;> cases σ' <;>
    first
      | exact absurd rfl hne
      | (left; simp only [if_true, if_false, Bool.false_eq_true]; constructor <;> linarith)
      | (right; simp only [if_true, if_false, Bool.false_eq_true]; constructor <;> linarith)

/-! ### The Riemann sums of a test are bounded -/

section family

variable {G : YM.Gauge} (C : YM.Family G) {N p : ℕ}

/-- **The Riemann sums of the absolute value of a test are bounded**, on every lattice of the family: the support
lies in a box, the test is bounded, and a box of side `2R₀` holds at most `(2R₀/a + 1)⁴` lattice points. -/
lemma weight_sum_le {a : Axis} (Q : YM.Table.PastTest C.book a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N p, ∑ r : Fin Q.n → Site (C.side N p),
      ‖((C.S.a N : ℂ) ^ (4 * Q.n)) * weightValue C Q N p r‖ ≤ B := by
  classical
  obtain ⟨M, hM⟩ := Q.f.continuous.bounded_above_of_compact_support Q.f.hasCompactSupport
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (Classical.arbitrary _))
  have hR : ∀ᶠ R : ℝ in atTop, ∀ (i : Fin Q.n) (b : Axis), ∀ x ∈ tsupport Q.f, |x i b| ≤ R := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun b => ?_
    obtain ⟨R, hR⟩ := (Q.f.hasCompactSupport.image
      (show Continuous fun x : YM.Points Q.n => |x i b| from
        (show Continuous fun x : YM.Points Q.n => x i b from by fun_prop).abs)).bddAbove
    filter_upwards [eventually_ge_atTop R] with R' hR' x hx
    exact (hR ⟨x, hx, rfl⟩).trans hR'
  obtain ⟨R₀, hR₀, hR0⟩ := (hR.and (eventually_ge_atTop 0)).exists
  refine ⟨M * (2 * R₀ + 1) ^ (4 * Q.n), by positivity, fun N p => ?_⟩
  have hapos : 0 < C.S.a N := C.S.a_pos N
  have hale : C.S.a N ≤ 1 := by
    unfold Schedule.a
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (C.S.denominator N).pos)
  set Z : ℕ := ⌊R₀ / C.S.a N⌋₊ with hZ
  have hZle : (Z : ℝ) * C.S.a N ≤ R₀ :=
    (le_div_iff₀ hapos).mp (Nat.floor_le (div_nonneg hR0 hapos.le))
  have hbox : (box Z).card = (2 * Z + 1) ^ 4 := by
    unfold box
    rw [Pi.card_Icc]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    omega
  let T : Finset (Fin Q.n → Cover) := Fintype.piFinset fun _ => box Z
  have hT : T.card = ((2 * Z + 1) ^ 4) ^ Q.n := by
    show (Fintype.piFinset fun _ : Fin Q.n => box Z).card = _
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hbox]
  let F : Finset (Fin Q.n → Site (C.side N p)) := Finset.univ.filter fun r => weightValue C Q N p r ≠ 0
  have hcard : F.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun r i => lift (r i)) (fun r hr => ?_) (fun r _ r' _ h => ?_)
    · have hr0 : weightValue C Q N p r ≠ 0 := (Finset.mem_filter.mp hr).2
      have hmem : Order.cells C N p r ∈ tsupport Q.f := subset_closure hr0
      refine Fintype.mem_piFinset.mpr fun i => ?_
      show lift (r i) ∈ box Z
      have hz : ∀ b, (lift (r i) b).natAbs ≤ Z := by
        intro b
        have h1 : |C.S.a N * ((lift (r i) b : ℤ) : ℝ)| ≤ R₀ := hR₀ i b _ hmem
        rw [abs_mul, abs_of_pos hapos] at h1
        have h2 : |((lift (r i) b : ℤ) : ℝ)| ≤ R₀ / C.S.a N := by
          rw [le_div_iff₀ hapos]; linarith
        apply Nat.le_floor
        rw [Nat.cast_natAbs, Int.cast_abs]
        exact h2
      rw [box_test]
      exact ⟨fun b => by have := hz b; omega, fun b => by have := hz b; omega⟩
    · funext i
      have hi : lift (r i) = lift (r' i) := congr_fun h i
      calc r i = wrap _ (lift (r i)) := (wrap_lift _).symm
        _ = wrap _ (lift (r' i)) := by rw [hi]
        _ = r' i := wrap_lift _
  have hsplit : ∑ r : Fin Q.n → Site (C.side N p), ‖((C.S.a N : ℂ) ^ (4 * Q.n)) * weightValue C Q N p r‖
      = ∑ r ∈ F, ‖((C.S.a N : ℂ) ^ (4 * Q.n)) * weightValue C Q N p r‖ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with h
    · rfl
    · rw [not_not.mp h, mul_zero, norm_zero]
  have hterm : ∀ r, ‖((C.S.a N : ℂ) ^ (4 * Q.n)) * weightValue C Q N p r‖ ≤ C.S.a N ^ (4 * Q.n) * M := by
    intro r
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hapos.le]
    exact mul_le_mul_of_nonneg_left (hM _) (pow_nonneg hapos.le _)
  have hstep : C.S.a N * (2 * (Z : ℝ) + 1) ≤ 2 * R₀ + 1 := by nlinarith
  have hstep0 : 0 ≤ C.S.a N * (2 * (Z : ℝ) + 1) := by positivity
  calc ∑ r : Fin Q.n → Site (C.side N p), ‖((C.S.a N : ℂ) ^ (4 * Q.n)) * weightValue C Q N p r‖
      = ∑ r ∈ F, ‖((C.S.a N : ℂ) ^ (4 * Q.n)) * weightValue C Q N p r‖ := hsplit
    _ ≤ ∑ _r ∈ F, C.S.a N ^ (4 * Q.n) * M := Finset.sum_le_sum fun r _ => hterm r
    _ = (F.card : ℝ) * (C.S.a N ^ (4 * Q.n) * M) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (T.card : ℝ) * (C.S.a N ^ (4 * Q.n) * M) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = M * (C.S.a N * (2 * (Z : ℝ) + 1)) ^ (4 * Q.n) := by
        rw [hT, ← pow_mul, mul_pow]; push_cast; ring
    _ ≤ M * (2 * R₀ + 1) ^ (4 * Q.n) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hstep0 hstep _) hM0

/-! ### The four copies as weighted sums of products of insertions -/

/-- The token of a copy: reflected in time, or not. -/
def tok (ρ : Bool) (v : C.book.Token) : C.book.Token :=
  if ρ then C.book.reflectedToken YM.timeAxis v else v

/-- Half the time period, as a translation of the lattice. -/
def tau (N p : ℕ) : Site (C.side N p) :=
  YM.Slice.Time.offset YM.timeAxis (((plane C N p YM.timeAxis).half.val : ℕ) : Per (C.side N p))

/-- The site of a copy: reflected in the time plane or not, moved by half the time period or not. -/
def pos (ρ σ : Bool) (y : Site (C.side N p)) : Site (C.side N p) :=
  (if ρ then (plane C N p YM.timeAxis).reflect y else y) + (if σ then tau C N p else 0)

variable {m : ℕ} (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ)

/-- A term of one copy: a test and the sites of its points. -/
abbrev Idx (N p : ℕ) := Σ j : Fin m, (Fin (W j).n → Site (C.side N p))

/-- The weight of a term of a copy. -/
def wt (N p : ℕ) (ρ : Bool) (s : Idx C W N p) : ℂ :=
  if ρ then star (c s.1 * (((C.S.a N : ℂ) ^ (4 * (W s.1).n)) * weightValue C (W s.1) N p s.2))
  else c s.1 * (((C.S.a N : ℂ) ^ (4 * (W s.1).n)) * weightValue C (W s.1) N p s.2)

/-- The insertions of a term of a copy. -/
def ins (N p : ℕ) (ρ σ : Bool) (s : Idx C W N p) (U : Config G (C.side N p)) : ℂ :=
  ∏ k, C.seen (tok C ρ ((W s.1).v k)) (pos C ρ σ (s.2 k)) U

/-- A copy of the combination: reflected or not, translated by half the time period or not. -/
def fac (N p : ℕ) (ρ σ : Bool) (U : Config G (C.side N p)) : ℂ :=
  if ρ then star (comb C W c N p ((plane C N p YM.timeAxis).pullC G
      (if σ then Lattice.translate (tau C N p) U else U)))
  else comb C W c N p (if σ then Lattice.translate (tau C N p) U else U)

lemma continuous_ins (ρ σ : Bool) (s : Idx C W N p) : Continuous (ins C W N p ρ σ s) :=
  continuous_finsetProd _ fun _ _ => C.continuousO N p _ _ _

/-- The combination is one sum over the tests and the sites of their points. -/
lemma comb_eq_sum (V : Config G (C.side N p)) :
    comb C W c N p V = ∑ s : Idx C W N p,
      (c s.1 * (((C.S.a N : ℂ) ^ (4 * (W s.1).n)) * weightValue C (W s.1) N p s.2))
        * ∏ k, C.seen ((W s.1).v k) (s.2 k) V := by
  unfold comb stem base
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- **Each copy is a weighted sum of products of insertions.** -/
lemma fac_eq (H : C.Makes) (hsuf : ∀ j, C.sufficient N (W j).v) (ρ σ : Bool) (U : Config G (C.side N p)) :
    fac C W c N p ρ σ U = ∑ s : Idx C W N p, wt C W c N p ρ s * ins C W N p ρ σ s U := by
  have htr : ∀ (σ : Bool) (v : C.book.Token), C.ref v.1 ≤ N → ∀ y : Site (C.side N p),
      C.seen v y (if σ then Lattice.translate (tau C N p) U else U)
        = C.seen v (y + (if σ then tau C N p else 0)) U := by
    intro σ v hv y
    cases σ
    · simp
    · simpa using (seen_add C H v hv y (tau C N p) U).symm
  cases ρ
  · show comb C W c N p (if σ then Lattice.translate (tau C N p) U else U) = _
    rw [comb_eq_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    show _ = (c s.1 * (((C.S.a N : ℂ) ^ (4 * (W s.1).n)) * weightValue C (W s.1) N p s.2))
      * ∏ k, C.seen ((W s.1).v k) (s.2 k + (if σ then tau C N p else 0)) U
    congr 1
    exact Finset.prod_congr rfl fun k _ => htr σ _ (hsuf s.1 k) _
  · show star (comb C W c N p ((plane C N p YM.timeAxis).pullC G
        (if σ then Lattice.translate (tau C N p) U else U))) = _
    rw [comb_eq_sum, star_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [star_mul', star_prod]
    show _ = star (c s.1 * (((C.S.a N : ℂ) ^ (4 * (W s.1).n)) * weightValue C (W s.1) N p s.2))
      * ∏ k, C.seen (C.book.reflectedToken YM.timeAxis ((W s.1).v k))
          ((plane C N p YM.timeAxis).reflect (s.2 k) + (if σ then tau C N p else 0)) U
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← htr σ (C.book.reflectedToken YM.timeAxis ((W s.1).v k)) (hsuf s.1 k) _]
    exact (reflectedK C (s.2 k) H ((W s.1).v k) (hsuf s.1 k) _).symm

/-- **The integrand of `chess` is the product of the four copies.** -/
lemma density_eq_prod (U : Config G (C.side N p)) :
    pairDensity C W c N p U * pairDensity C W c N p (Lattice.translate (tau C N p) U)
      = ∏ b : Bool × Bool, fac C W c N p b.1 b.2 U := by
  rw [Fintype.prod_prod_type]
  simp only [Fintype.prod_bool]
  show _ = star (comb C W c N p ((plane C N p YM.timeAxis).pullC G (Lattice.translate (tau C N p) U)))
      * star (comb C W c N p ((plane C N p YM.timeAxis).pullC G U))
      * (comb C W c N p (Lattice.translate (tau C N p) U) * comb C W c N p U)
  unfold pairDensity
  ring

lemma wt_sum (ρ : Bool) :
    ∑ s : Idx C W N p, ‖wt C W c N p ρ s‖
      = ∑ j, ‖c j‖ * ∑ r : Fin (W j).n → Site (C.side N p),
          ‖((C.S.a N : ℂ) ^ (4 * (W j).n)) * weightValue C (W j) N p r‖ := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  cases ρ
  · show ‖c j * (((C.S.a N : ℂ) ^ (4 * (W j).n)) * weightValue C (W j) N p r)‖ = _
    rw [norm_mul]
  · show ‖star (c j * (((C.S.a N : ℂ) ^ (4 * (W j).n)) * weightValue C (W j) N p r))‖ = _
    rw [norm_star, norm_mul]

/-- **At one lattice**: `chess` is at most `A` times the product of the four sums of the absolute values of the
weights, when every expectation of a product of four terms with non-zero weights is at most `A`. -/
lemma chess_le_at (H : C.Makes) (hsuf : ∀ j, C.sufficient N (W j).v) {A : ℝ}
    (hA : ∀ x : Bool × Bool → Idx C W N p, (∀ b, wt C W c N p b.1 (x b) ≠ 0) →
      ‖moment (C.beta N p) (fun U => ∏ b : Bool × Bool, ins C W N p b.1 b.2 (x b) U)‖ ≤ A) :
    chess C W c N p ≤ A * ∏ b : Bool × Bool, ∑ s : Idx C W N p, ‖wt C W c N p b.1 s‖ := by
  have hfun : (fun U : Config G (C.side N p) =>
      pairDensity C W c N p U * pairDensity C W c N p (Lattice.translate (tau C N p) U))
      = fun U => ∏ b : Bool × Bool,
          ∑ s : Idx C W N p, wt C W c N p b.1 s * ins C W N p b.1 b.2 s U :=
    funext fun U => (density_eq_prod C W c U).trans
      (Finset.prod_congr rfl fun b _ => fac_eq C W c H hsuf b.1 b.2 U)
  have e : chess C W c N p = (moment (C.beta N p) (fun U : Config G (C.side N p) =>
      pairDensity C W c N p U * pairDensity C W c N p (Lattice.translate (tau C N p) U))).re := rfl
  rw [e, hfun]
  exact (Complex.re_le_norm _).trans
    (moment_prod_sum_le (C.beta N p) (fun (b : Bool × Bool) (s : Idx C W N p) => wt C W c N p b.1 s)
      (fun (b : Bool × Bool) (s : Idx C W N p) => ins C W N p b.1 b.2 s)
      (fun b s => continuous_ins C W b.1 b.2 s) hA)

/-! ### A product of four terms is one lattice point function -/

/-- The representative on the cover of the site of a copy: time reflected or not, moved by `h` or not. -/
def cov (h : ℤ) (ρ σ : Bool) (z : Cover) : Cover :=
  fun a => if a = YM.timeAxis then (if ρ then -z a else z a) + (if σ then h else 0) else z a

lemma cov_time (h : ℤ) (ρ σ : Bool) (z : Cover) :
    cov h ρ σ z YM.timeAxis = (if ρ then -z YM.timeAxis else z YM.timeAxis) + (if σ then h else 0) := by
  simp [cov]

lemma cov_space (h : ℤ) (ρ σ : Bool) (z : Cover) {a : Axis} (ha : a ≠ YM.timeAxis) :
    cov h ρ σ z a = z a := by
  simp [cov, ha]

lemma wrap_cov (ρ σ : Bool) (y : Site (C.side N p)) :
    wrap (C.side N p) (cov ((plane C N p YM.timeAxis).half.val : ℤ) ρ σ (lift y)) = pos C ρ σ y := by
  funext a
  have hl : ∀ b, ((lift y b : ℤ) : Per (C.side N p)) = y b := fun b => ZMod.coe_valMinAbs (y b)
  show ((cov ((plane C N p YM.timeAxis).half.val : ℤ) ρ σ (lift y) a : ℤ) : Per (C.side N p)) = _
  by_cases ha : a = YM.timeAxis
  · subst ha
    have hr : (plane C N p YM.timeAxis).reflect y YM.timeAxis = - y YM.timeAxis := by
      have h := (plane C N p YM.timeAxis).reflect_here y
      simpa [plane, Kind.shift] using h
    rw [cov_time]
    cases ρ <;> cases σ <;> simp [pos, tau, hl, hr]
  · have hr : (plane C N p YM.timeAxis).reflect y a = y a :=
      (plane C N p YM.timeAxis).reflect_there y ha
    rw [cov_space _ _ _ _ ha]
    cases ρ <;> cases σ <;> simp [pos, tau, hl, hr, ha]

/-- Half the time side, in physical units, is the radius. -/
lemma a_half : C.S.a N * (((plane C N p YM.timeAxis).half.val : ℤ) : ℝ) = C.S.radius p := by
  have h1 := C.S.span_side N p
  have h2 : ((C.S.side N p).val : ℝ) = 2 * ((plane C N p YM.timeAxis).half.val : ℝ) := by
    exact_mod_cast (plane C N p YM.timeAxis).even
  unfold Schedule.radius
  rw [← h1, h2]
  push_cast
  ring

/-- The time of the site of a copy, in physical units. -/
lemma time_cov (ρ σ : Bool) (y : Site (C.side N p)) :
    C.S.a N * ((cov ((plane C N p YM.timeAxis).half.val : ℤ) ρ σ (lift y) YM.timeAxis : ℤ) : ℝ)
      = (if ρ then -(C.S.a N * ((lift y YM.timeAxis : ℤ) : ℝ)) else C.S.a N * ((lift y YM.timeAxis : ℤ) : ℝ))
        + (if σ then C.S.radius p else 0) := by
  rw [cov_time, ← a_half C (N := N) (p := p)]
  cases ρ <;> cases σ <;> simp <;> ring

/-- The slots of four terms: a copy and a point of its test. -/
abbrev Slot (jv : Bool × Bool → Fin m) := Σ b : Bool × Bool, Fin (W (jv b)).n

/-- The number of insertions of four terms. -/
def nT (jv : Bool × Bool → Fin m) : ℕ := Fintype.card (Slot C W jv)

/-- The slots, numbered. -/
def eT (jv : Bool × Bool → Fin m) : Fin (nT C W jv) ≃ Slot C W jv := (Fintype.equivFin _).symm

/-- The tokens of four terms. -/
def vT (jv : Bool × Bool → Fin m) : Fin (nT C W jv) → C.book.Token :=
  fun i => tok C (eT C W jv i).1.1 ((W (jv (eT C W jv i).1)).v (eT C W jv i).2)

/-- The points of four terms, on the cover. -/
def uT (N p : ℕ) (x : Bool × Bool → Idx C W N p) : Fin (nT C W fun b => (x b).1) → Cover :=
  fun i => cov ((plane C N p YM.timeAxis).half.val : ℤ) (eT C W (fun b => (x b).1) i).1.1
    (eT C W (fun b => (x b).1) i).1.2
    (lift ((x (eT C W (fun b => (x b).1) i).1).2 (eT C W (fun b => (x b).1) i).2))

/-- **A product of four terms is one lattice point function.** -/
lemma moment_ins_eq (x : Bool × Bool → Idx C W N p) :
    moment (C.beta N p) (fun U => ∏ b : Bool × Bool, ins C W N p b.1 b.2 (x b) U)
      = lifted C N p (vT C W fun b => (x b).1) (uT C W N p x) := by
  show (∫ U, (∏ b : Bool × Bool, ins C W N p b.1 b.2 (x b) U) ∂law G _ (C.beta N p))
    = ∫ U, (∏ i, C.seen (vT C W (fun b => (x b).1) i)
        ((wrap _ ∘ uT C W N p x) i) U) ∂law G _ (C.beta N p)
  congr 1
  funext U
  let F : Slot C W (fun b => (x b).1) → ℂ := fun s =>
    C.seen (tok C s.1.1 ((W (x s.1).1).v s.2)) (pos C s.1.1 s.1.2 ((x s.1).2 s.2)) U
  have h1 : ∀ i, C.seen (vT C W (fun b => (x b).1) i) ((wrap _ ∘ uT C W N p x) i) U
      = F (eT C W (fun b => (x b).1) i) := fun i => by
    show C.seen _ (wrap _ (cov _ _ _ _)) U = _
    rw [wrap_cov]
    rfl
  rw [Finset.prod_congr rfl fun i _ => h1 i, Equiv.prod_comp (eT C W fun b => (x b).1) F,
    Fintype.prod_sigma]
  rfl

/-! ### The points of four terms are separated -/

/-- **Two different slots are apart in some coordinate, modulo the period.** In one copy: by the support of its
test. In two copies: in time. -/
lemma slot_sep (jv : Bool × Bool → Fin m) (r : ∀ b, Fin (W (jv b)).n → Site (C.side N p))
    {ε T₀ : ℝ} (hε : 0 < ε)
    (hsupp : ∀ b, Order.cells C N p (r b) ∈ tsupport (W (jv b)).f)
    (hfine : ∀ j, ∀ y ∈ tsupport (W j).f, someFine C.S p ε y)
    (htime : ∀ j (i : Fin (W j).n), ∀ y ∈ tsupport (W j).f,
      ε ≤ y i YM.timeAxis ∧ y i YM.timeAxis ≤ T₀)
    (hR : 2 * T₀ + ε ≤ C.S.radius p)
    (s s' : Slot C W jv) (hne : s ≠ s') :
    ∃ a : Axis, off C.S p
      (C.S.a N * ((cov ((plane C N p YM.timeAxis).half.val : ℤ) s'.1.1 s'.1.2 (lift (r s'.1 s'.2)) a : ℤ) : ℝ)
        - C.S.a N * ((cov ((plane C N p YM.timeAxis).half.val : ℤ) s.1.1 s.1.2 (lift (r s.1 s.2)) a : ℤ) : ℝ))
      ε := by
  obtain ⟨b, k⟩ := s
  obtain ⟨b', k'⟩ := s'
  by_cases hb : b = b'
  · subst hb
    have hk : k ≠ k' := fun h => hne (by rw [h])
    obtain ⟨a, ha⟩ := hfine (jv b) _ (hsupp b) k k' hk
    refine ⟨a, ?_⟩
    have hd : distances (Order.cells C N p (r b)) k k' a
        = C.S.a N * ((lift (r b k') a : ℤ) : ℝ) - C.S.a N * ((lift (r b k) a : ℤ) : ℝ) := rfl
    rw [hd] at ha
    by_cases hat : a = YM.timeAxis
    · subst hat
      show off C.S p (C.S.a N * ((cov _ b.1 b.2 (lift (r b k')) YM.timeAxis : ℤ) : ℝ)
        - C.S.a N * ((cov _ b.1 b.2 (lift (r b k)) YM.timeAxis : ℤ) : ℝ)) ε
      rw [time_cov, time_cov]
      rcases hρ : b.1 with _ | _
      · simp only [Bool.false_eq_true, if_false]
        convert ha using 1
        ring
      · simp only [if_true]
        convert off_neg C.S p ha using 1
        ring
    · show off C.S p (C.S.a N * ((cov _ b.1 b.2 (lift (r b k')) a : ℤ) : ℝ)
        - C.S.a N * ((cov _ b.1 b.2 (lift (r b k)) a : ℤ) : ℝ)) ε
      rw [cov_space _ _ _ _ hat, cov_space _ _ _ _ hat]
      exact ha
  · refine ⟨YM.timeAxis, ?_⟩
    have h1 : ε ≤ C.S.a N * ((lift (r b k) YM.timeAxis : ℤ) : ℝ)
        ∧ C.S.a N * ((lift (r b k) YM.timeAxis : ℤ) : ℝ) ≤ T₀ := htime (jv b) k _ (hsupp b)
    have h2 : ε ≤ C.S.a N * ((lift (r b' k') YM.timeAxis : ℤ) : ℝ)
        ∧ C.S.a N * ((lift (r b' k') YM.timeAxis : ℤ) : ℝ) ≤ T₀ := htime (jv b') k' _ (hsupp b')
    show off C.S p (C.S.a N * ((cov _ b'.1 b'.2 (lift (r b' k')) YM.timeAxis : ℤ) : ℝ)
      - C.S.a N * ((cov _ b.1 b.2 (lift (r b k)) YM.timeAxis : ℤ) : ℝ)) ε
    rw [time_cov, time_cov]
    exact off_of_sep C.S p (time_sep b.1 b.2 b'.1 b'.2 (fun h => hb (Prod.ext_iff.mpr
      ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩)) hε h1 h2 hR)

/-- **The points of four terms with non-zero weights are separated**, in some coordinate, modulo the period. -/
lemma sep_uT (x : Bool × Bool → Idx C W N p) {ε T₀ : ℝ} (hε : 0 < ε)
    (hsupp : ∀ b, Order.cells C N p (x b).2 ∈ tsupport (W (x b).1).f)
    (hfine : ∀ j, ∀ y ∈ tsupport (W j).f, someFine C.S p ε y)
    (htime : ∀ j (i : Fin (W j).n), ∀ y ∈ tsupport (W j).f,
      ε ≤ y i YM.timeAxis ∧ y i YM.timeAxis ≤ T₀)
    (hR : 2 * T₀ + ε ≤ C.S.radius p) :
    someFine C.S p ε (tag (C.S.a N) (uT C W N p x)) := by
  intro i j hij
  have hne : eT C W (fun b => (x b).1) i ≠ eT C W (fun b => (x b).1) j :=
    fun h => hij ((eT C W fun b => (x b).1).injective h)
  exact slot_sep C W (fun b => (x b).1) (fun b => (x b).2) hε hsupp hfine htime hR _ _ hne

/-! ### Along the family -/

/-- **The chessboard expectation is bounded along a family with a `Final`.** -/
theorem chess_bounded (H : C.Makes) (o : YM.Extraction.Order) {S : YM.Table C.book}
    (F : YM.Spec.Final C o S) :
    ∃ B : ℝ, ∀ᶠ x in o.fuse, chess C W c x.1 x.2 ≤ B := by
  classical
  -- the Riemann sums of the tests
  choose Bw hBw0 hBw using fun j => weight_sum_le C (W j)
  -- a volume in which the tests fit: the times of their supports
  obtain ⟨p₀, hp₀⟩ := (eventually_all.mpr fun j => reading C.S (W j).f).exists
  have hlim : ∀ j (i : Fin (W j).n), ∃ t : ℝ, 0 < t ∧ ∀ y ∈ tsupport (W j).f,
      t ≤ y i YM.timeAxis ∧ y i YM.timeAxis ≤ C.S.radius p₀ - t :=
    fun j i => limits_test C (W j) p₀ (hp₀ j)
  have hsep : ∀ j, ∃ r : ℝ, 0 < r ∧ ∀ᶠ p : ℕ in atTop, ∀ y ∈ tsupport (W j).f, someFine C.S p r y :=
    fun j => someGrows C.S (W j).f.hasCompactSupport (W j).f.tsupport_subset
  -- one small ε below the times and the separations
  have hε1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ j (i : Fin (W j).n), ∀ y ∈ tsupport (W j).f,
      ε ≤ y i YM.timeAxis := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun i => ?_
    obtain ⟨t, ht, h⟩ := hlim j i
    filter_upwards [Ioc_mem_nhdsGT ht] with ε hε y hy
    exact hε.2.trans (h y hy).1
  have hε2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ j, ∀ᶠ p : ℕ in atTop, ∀ y ∈ tsupport (W j).f,
      someFine C.S p ε y := by
    refine eventually_all.mpr fun j => ?_
    obtain ⟨r, hr, h⟩ := hsep j
    filter_upwards [Ioc_mem_nhdsGT hr] with ε hε
    exact h.mono fun p hp y hy => someFine_mono C.S p (hp y hy) hε.2
  obtain ⟨ε, ⟨h1, h2⟩, hε0⟩ := ((hε1.and hε2).and self_mem_nhdsWithin).exists
  have hε : 0 < ε := hε0
  have hT : ∀ j (i : Fin (W j).n), ∀ y ∈ tsupport (W j).f,
      ε ≤ y i YM.timeAxis ∧ y i YM.timeAxis ≤ C.S.radius p₀ := by
    intro j i y hy
    obtain ⟨t, ht, h⟩ := hlim j i
    exact ⟨h1 j i y hy, by linarith [(h y hy).2]⟩
  -- their bound on the point functions, for each choice of four tests
  choose A hA0 hA using fun jv : Bool × Bool → Fin m => pointBound_of_final F (vT C W jv) hε
  refine ⟨(∑ jv, A jv) * ∏ _b : Bool × Bool, ∑ j, ‖c j‖ * Bw j, ?_⟩
  have hvol : ∀ᶠ x in o.fuse, (∀ j, ∀ y ∈ tsupport (W j).f, someFine C.S x.2 ε y)
      ∧ 2 * C.S.radius p₀ + ε ≤ C.S.radius x.2 := by
    rw [Order.fused, Order.late]
    have hp : ∀ᶠ p : ℕ in atTop, (∀ j, ∀ y ∈ tsupport (W j).f, someFine C.S p ε y)
        ∧ 2 * C.S.radius p₀ + ε ≤ C.S.radius p :=
      (eventually_all.mpr h2).and (C.S.radius_diverges.eventually (eventually_ge_atTop _))
    exact (o.per.cofinal.eventually hp).mono fun k hk => Eventually.of_forall fun _ => hk
  have hmesh : ∀ᶠ x in o.fuse, ∀ j, C.sufficient x.1 (W j).v := by
    rw [Order.fused, Order.late]
    exact Eventually.of_forall fun _ => eventually_all.mpr fun j => eventually_all.mpr fun l =>
      o.mesh.cofinal.eventually (eventually_ge_atTop (C.ref ((W j).v l).1))
  filter_upwards [hvol, hmesh, eventually_all.mpr hA] with x hv hsuf hpt
  obtain ⟨hfine, hR⟩ := hv
  have hle := chess_le_at C W c H hsuf (A := ∑ jv, A jv) (fun y hy => by
    rw [moment_ins_eq]
    have hsupp : ∀ b, Order.cells C x.1 x.2 (y b).2 ∈ tsupport (W (y b).1).f := fun b =>
      subset_closure (fun h0 => hy b (by
        have h0' : weightValue C (W (y b).1) x.1 x.2 (y b).2 = 0 := h0
        unfold wt
        rw [h0']
        simp))
    exact (hpt _ _ (sep_uT C W y hε hsupp hfine hT hR)).trans
      (Finset.single_le_sum (f := A) (fun jv _ => hA0 jv) (Finset.mem_univ _)))
  refine hle.trans (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun jv _ => hA0 jv))
  refine Finset.prod_le_prod (fun b _ => Finset.sum_nonneg fun s _ => norm_nonneg _) fun b _ => ?_
  rw [wt_sum]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hBw j _ _) (norm_nonneg _)

end family

end YangMills.ChessBound

namespace YangMills

open ChessRoute ChessBound TimeDefectRoute

/-- **The chessboard expectation is bounded along the family.** The input `FamilyChessBound` of the reduction of
T7c, from their chessboard bound on point functions. -/
theorem familyChessBound : FamilyChessBound :=
  fun _ _ C hm o _ F _ W c => ChessBound.chess_bounded C W c hm o F

/-- **What is left of T7c is the time defect at the torus's own period.** -/
theorem familyChessDefect_of_periodDefect (hD : FamilyPeriodDefect) : FamilyChessDefect :=
  familyChessDefect_of_bound familyChessBound hD

/-- **The bridge T7 from the block start alone.** -/
theorem sliceTransferBridge_of_blockStart (hA : FamilyBlockStart) : SliceTransferBridge :=
  sliceTransferBridge_of_blockStart_chessBound hA familyChessBound

/-- **The terminal from the block start alone.** `FamilyBlockStart` is open. -/
theorem jointExistenceWithGap_of_blockStart (hA : FamilyBlockStart) : JointExistenceWithGap :=
  jointExistenceWithGap_of_blockStart_chessBound hA familyChessBound

/-- **The terminal from a gap of the transfer spectra and a vanishing time defect at the torus's own period.**
Both inputs are statements about the Wilson partition functions; both are open. -/
theorem jointExistenceWithGap_of_sliceGap_periodDefect (hA : FamilySliceGapInput) (hD : FamilyPeriodDefect) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_sliceGap_thermal hA
    (thermalVanishes_of_chessDefect (familyChessDefect_of_periodDefect hD))

end YangMills
