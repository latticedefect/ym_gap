import YMGap.ReferenceLevel

/-!
# The readout at a field with no large-field flags

(2026-11-22, Tom: "Yes, start it", the bridge from the readouts to their polymer sum `gasPoly`.)

**What the polymer sum is at a fixed field.** `gasPoly P R D U` (`YMGap/ReferenceLevel.lean`) sums over the families
of packs in `Pack.clears (flags P.p.threshold U)`: packs with disjoint zones whose flagged sites `flagsAt`, each
nonempty, together are exactly the flags of `U`. Every pack is forced by a flag; there is no unforced polymer at a
fixed field. Their small-field polymers are already in the exponent `P.exponent U`, which cancels in every readout.
With no flags only the empty family clears (`clears_empty`), so:

* `gasPoly_quiet`, `gasUnit_quiet`: with no flags the polymer sum and its normalisation are `1`;
* `readout_eq_bulk_gasUnit`: at every field the readout of a group is the part at the group of the bulk factor
  times the normalised polymer sum (the step inside their `many_connected_split`, stated alone);
* **`readout_quiet`**, **`modeReadout_quiet`**: with no flags the readout of a group is the part at the group of the
  bulk factor `bulkPoly`, the product over the groups of insertions of `1 +` the bulk part of its pulse;
* `polymerTerm_quiet`: with no flags the polymer term of `many_connected_split` is `0`.

**The bulk parts are local up to tails.** Their exported bound on the pulses (`Rolling.accepts`, `Afield.present`)
is a `Credit` on the sites of the group: the bulk part is a constant plus a `Banked` sum of masked pieces
`masked t (T i) (H i)`, each reading the links of `T i ⊇ X`, with `∑ burn(T i) · b i ≤ c` and
`burn = exp((supportExponent + r) · coverNumber)`. Proved:

* `masked_localOn`: a masked piece reads only the links of its support and of the plaquettes that touch it (their
  `inspected`, through `flags_agree`);
* **`Banked.truncate`**: the pieces of cover number at most `L` give a function that reads only `reach B L X` (the
  sites of those supports and their plaquettes) and is within `c · exp(−(supportExponent + r)(L + 1))` of the banked
  function, at every field;
* `Credit.bulk_truncate`: the same for the bulk part of a pulse, with the bounds `2c`;
* `subset_halo_of_cover`: a support containing `x` with cover number at most `L` lies within lattice separation
  `L (4B + 2) + 2B` of `x` (their `Corona.extent`);
* `markSize_prod_le`, `markSize_prod_sub_prod_le`: the size of a product, and of the difference of two products,
  of marker polynomials;
* **`bulk_part_local`**: the part at a group `t` of the bulk factor is, at every field, within
  `(∑ c_T) · exp(−supportExponent (L + 1)) · ∏ (1 + 2 c_T)` of a function reading only the reaches of the groups
  inside `t` (sum and product over those groups);
* **`modeReadout_quiet_local`**: for their `Rolling`, at every level of the descent, the readout of a group at a
  field with no flags is within that bound (with their prices `f`) of such a function.

**What this corrects.** The record of 2026-11-22 (`PLAN.md` B2, the docstring of `YMGap/MarkedLog.lean`) said that
the readouts carry the global polymer gas, so that `DescentLocal` needs the logarithm identity for the marked polymer
sum. At a field with no flags the polymer sum is `1` and the readout is the bulk factor's part exactly, local up to
the tails of their own `Credit` bound: no logarithm identity enters. The resummation of the unforced polymers
(`Covered.exclusion`) and the marks it carries belong to their step, which their `rolling` already proves, with the
pulses at the next level again under `Credit`. `MarkedLog`, `MarkedLogN` and `MomentCumulant` are not on this path.
Also corrected: the docstring of `YangMills.ConditionalDecay` (2026-11-15) tried the marked identity "for fields with
no large-field region"; at those fields the polymer term it asks for is `0` (`polymerTerm_quiet`).

**What is still open for `DescentLocal`.**
1. Fields with flags. There the readout is `∑_{t₁ ⊔ t₂ = t} (bulk part at t₁) · (normalised polymer sum at t₂)`. For
   `t₂` nonempty the second factor carries the marks `(D T).2 q` on packs `q` whose zone contains the group (their
   `Credit`: nonzero only then, sizes `f q` with `∑ burn(zone q) · f q ≤ κ c`), times the covered sum with `q` pinned
   over the covered sum. The marks are exponentially small in the distance from the group to the flags; the ratio of
   covered sums with a pinned pack has no bound in their library, and its locality is a large-field expansion.
2. The geometry. Cover number to lattice separation is `subset_halo_of_cover`; to physical distance at the reference
   level it is the lattice spacing of that level, and `reach` adds one layer of plaquettes.
3. The descent to the reference level. `condDown_modeReadout` needs their `Rolling` down to that level, which their
   `rolling` builds from `C.ref d` up, with the points of the group `Spaced` (separation at least `coverSize²`) at
   every level; `DescentLocal` asks it for groups of points at any physical separation `η > 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace YM.Multi
open RG Wilson Lattice Marker Finset

/-! ## 1. With no flags the polymer sum is one -/

section Quiet
variable {V : Type*} [Fintype V] [DecidableEq V] {R : Census V} {n : Side} {G : Gauge}

/-- **With no flags only the empty family of packs clears**: every pack carries a nonempty set of flags. -/
theorem clears_empty : Pack.clears (∅ : Support n) = {∅} := by
  ext b
  simp only [Pack.clears, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨-, hb⟩
    by_contra hne
    obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨x, hx⟩ := q.property.1
    have hm : x ∈ b.biUnion Pack.flagsAt := Finset.mem_biUnion.mpr ⟨q, hq, hx⟩
    rw [hb] at hm
    simp at hm
  · rintro rfl
    simp

/-- **With no flags the polymer sum is one.** -/
theorem gasPoly_quiet (P : Rep G n) (D : Hot R → Pulse G n) (U : Config G n)
    (h : flags P.p.threshold U = ∅) : gasPoly P R D U = 1 := by
  unfold gasPoly
  rw [h, clears_empty, Finset.sum_singleton, Finset.prod_empty]

/-- With no flags the normalised polymer sum is one. -/
theorem gasUnit_quiet (P : Rep G n) (D : Hot R → Pulse G n) (U : Config G n)
    (h : flags P.p.threshold U = ∅) : gasUnit P R D U = 1 := by
  unfold gasUnit
  rw [gasPoly_quiet P D U h, Poly.one_part, if_pos rfl, inv_one, one_smul]

/-- **The readout is the bulk factor times the normalised polymer sum**, at every field: the part at `t` of their
grouped density over its part with no insertion. -/
theorem readout_eq_bulk_gasUnit (P : Rep G n) (D : Hot R → Pulse G n) (U : Config G n) (t : R.Mode) :
    (many P R D U).part t / (many P R D U).part R.quiet = (bulkPoly R D U * gasUnit P R D U).part t := by
  have hb : (bulkPoly R D U).part R.quiet = 1 := Poly.pass_part _ (part_lit_quiet _)
  have hE : (Real.exp (P.exponent U) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have e1 : ∀ s, (many P R D U).part s
      = (Real.exp (P.exponent U) : ℂ) * (bulkPoly R D U * gasPoly P R D U).part s := fun s => rfl
  rw [e1 t, e1 R.quiet, Poly.quiet_mul, hb, one_mul, mul_div_mul_left _ _ hE]
  unfold gasUnit
  rw [mul_smul_comm, Poly.part_smul, div_eq_inv_mul]

/-- **With no flags the readout of a group is the part at the group of the bulk factor.** -/
theorem readout_quiet (P : Rep G n) (D : Hot R → Pulse G n) (U : Config G n) (t : R.Mode)
    (h : flags P.p.threshold U = ∅) :
    (many P R D U).part t / (many P R D U).part R.quiet = (bulkPoly R D U).part t := by
  rw [readout_eq_bulk_gasUnit, gasUnit_quiet P D U h, mul_one]

/-- **With no flags the polymer term of the connected readout is zero** (`many_connected_split`): what remains is
the bulk term. -/
theorem polymerTerm_quiet (P : Rep G n) (D : Hot R → Pulse G n) (U : Config G n) (a b ab : R.Mode)
    (h : flags P.p.threshold U = ∅) :
    ((cutTo a (bulkPoly R D U) * cutTo b (bulkPoly R D U))
        * (gasUnit P R D U - cutTo a (gasUnit P R D U) * cutTo b (gasUnit P R D U))).part ab = 0 := by
  rw [gasUnit_quiet P D U h, cutTo_one, cutTo_one, mul_one, sub_self, mul_zero]
  rfl

end Quiet

section Level
variable {G : Gauge} {V : Type} [Fintype V] [DecidableEq V] {R : Census V} {C : Family G} {p : ℕ}

/-- **With no flags the readout of a group at a level is the part at the group of the bulk factor** of the pulses
at that level. Their density is the exponential weight times their gas, and the gas is one with no flags
(their `gas_one`). -/
theorem modeReadout_quiet (D : ∀ j, Roll C R p j) (N j : ℕ) (t : R.Mode) (U : Config G (C.side j p))
    (h : flags (C.path.rep N p j).p.threshold U = ∅) :
    modeReadout C R D N j t U = (bulkPoly R (D j) U).part t := by
  have hE : (Real.exp ((C.path.rep N p j).exponent U) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hev : ((C.path.rep N p j).eval U : ℂ) = (Real.exp ((C.path.rep N p j).exponent U) : ℂ) := by
    show ((Real.exp ((C.path.rep N p j).exponent U) * (C.path.rep N p j).activities.gas (C.path.rep N p j).p U
      : ℝ) : ℂ) = _
    rw [Activities.gas_one _ _ h, mul_one]
  unfold modeReadout
  rw [hev, many_eq_bulk_gas, Poly.part_smul, gasPoly_quiet _ _ _ h, mul_one, mul_div_cancel_left₀ _ hE]

end Level

/-! ## 2. The bulk parts are local up to tails -/

section Local
variable {n : Side} {G : Gauge}

/-- **A masked piece reads only its support and the plaquettes that touch it.** The mask tests the flags on the
support, and those are read on its `inspected` set (their `flags_agree`). -/
theorem masked_localOn {t : ℝ} {T : Support n} {H : Config G n → ℂ} (hH : LocalOn (T : Set (Site n)) H) :
    LocalOn (inspected T : Set (Site n)) (masked t T H) := by
  intro U V hUV
  have hf := flags_agree t U V T hUV
  have hiff : Healthy t T U ↔ Healthy t T V := by
    unfold Healthy
    rw [Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_iff_inter_eq_empty, hf]
  by_cases hU : Healthy t T U
  · rw [masked_eq _ _ _ _ hU, masked_eq _ _ _ _ (hiff.mp hU)]
    exact hH U V (agrees_mono hUV (Finset.coe_subset.mpr Finset.subset_union_left))
  · rw [masked_ne _ _ _ _ hU, masked_ne _ _ _ _ (fun hV => hU (hiff.mpr hV))]

/-- The sites read by the pieces of cover number at most `L` of a function banked on `X`: the supports containing
`X` of cover number at most `L`, with the plaquettes that touch them. -/
def reach (B L : ℕ) (X : Support n) : Set (Site n) :=
  {x | ∃ T : Support n, X ⊆ T ∧ coverNumber B T ≤ L ∧ x ∈ inspected T}

/-- **A banked function is local up to an exponential tail in the cover number.** Its pieces of cover number at
most `L` give a function reading only `reach B L X`, bounded by the budget, and within
`c · exp(−(supportExponent + r)(L + 1))` of the banked function at every field. -/
theorem Banked.truncate {P : BudgetPoint} {r : ℝ} {X : Support n} {F : Config G n → ℂ} {c : ℝ}
    (h : Banked P r X F c) (hr : 0 ≤ r) (hX : X.Nonempty) (L : ℕ) :
    ∃ F' : Config G n → ℂ, LocalOn (reach P.B L X) F' ∧ (∀ U, ‖F' U‖ ≤ c) ∧
      ∀ U, ‖F U - F' U‖ ≤ c * Real.exp (-((P.supportExponent + r) * (L + 1))) := by
  classical
  obtain ⟨T, H, b, hall, hSB, hF⟩ := h
  obtain ⟨-, hsum, hle⟩ := hSB
  obtain ⟨j, hj⟩ := hX
  have hgb : ∀ i U, ‖masked P.threshold (T i) (H i) U‖ ≤ b i := by
    intro i U
    obtain ⟨-, -, hbi, hsup⟩ := hall i
    by_cases hU : Healthy P.threshold (T i) U
    · rw [masked_eq _ _ _ _ hU]
      exact (hsup j hj).2 U hU [] (Nat.zero_le _) (by simp)
    · rw [masked_ne _ _ _ _ hU, norm_zero]
      exact hbi
  have hb0 : ∀ i, 0 ≤ b i := fun i => (hall i).2.2.1
  have hbB : ∀ i, b i ≤ burn P r (T i) * b i := fun i =>
    le_mul_of_one_le_left (hb0 i) (burn_ge P hr (T i))
  have hbs : Summable b := Summable.of_nonneg_of_le hb0 hbB hsum
  have hρ : 0 ≤ P.supportExponent + r := add_nonneg P.exponent_pos.le hr
  set e := Real.exp (-((P.supportExponent + r) * (L + 1))) with he_def
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have htail : ∀ i, L < coverNumber P.B (T i) → b i ≤ burn P r (T i) * b i * e := by
    intro i hi
    have hL : ((L : ℝ) + 1) ≤ coverNumber P.B (T i) := by exact_mod_cast hi
    have h1 : 1 ≤ burn P r (T i) * e := by
      rw [he_def]
      unfold burn
      rw [← Real.exp_add]
      apply Real.one_le_exp
      nlinarith
    calc b i = b i * 1 := (mul_one _).symm
      _ ≤ b i * (burn P r (T i) * e) := mul_le_mul_of_nonneg_left h1 (hb0 i)
      _ = burn P r (T i) * b i * e := by ring
  let cut : ℕ → Config G n → ℂ := fun i U =>
    if coverNumber P.B (T i) ≤ L then masked P.threshold (T i) (H i) U else 0
  have hcut : ∀ i U, ‖cut i U‖ ≤ b i := by
    intro i U
    show ‖if coverNumber P.B (T i) ≤ L then masked P.threshold (T i) (H i) U else 0‖ ≤ b i
    split_ifs
    · exact hgb i U
    · rw [norm_zero]; exact hb0 i
  refine ⟨fun U => ∑' i, cut i U, ?_, ?_, ?_⟩
  · intro U V hUV
    refine tsum_congr fun i => ?_
    show (if coverNumber P.B (T i) ≤ L then masked P.threshold (T i) (H i) U else 0)
      = (if coverNumber P.B (T i) ≤ L then masked P.threshold (T i) (H i) V else 0)
    split_ifs with hc
    · exact masked_localOn (hall i).2.1.sites U V
        (agrees_mono hUV fun x hx => ⟨T i, (hall i).1, hc, hx⟩)
    · rfl
  · intro U
    have hs : Summable fun i => ‖cut i U‖ := hbs.of_nonneg_of_le (fun _ => norm_nonneg _) (hcut · U)
    calc ‖∑' i, cut i U‖ ≤ ∑' i, ‖cut i U‖ := norm_tsum_le_tsum_norm hs
      _ ≤ ∑' i, b i := Summable.tsum_le_tsum (hcut · U) hs hbs
      _ ≤ ∑' i, burn P r (T i) * b i := Summable.tsum_le_tsum hbB hbs hsum
      _ ≤ c := hle
  · intro U
    rw [hF U]
    have hsg : Summable fun i => masked P.threshold (T i) (H i) U :=
      (hbs.of_nonneg_of_le (fun _ => norm_nonneg _) (hgb · U)).of_norm
    have hsc : Summable fun i => cut i U :=
      (hbs.of_nonneg_of_le (fun _ => norm_nonneg _) (hcut · U)).of_norm
    rw [← hsg.tsum_sub hsc]
    have hd : ∀ i, ‖masked P.threshold (T i) (H i) U - cut i U‖ ≤ burn P r (T i) * b i * e := by
      intro i
      show ‖masked P.threshold (T i) (H i) U
        - (if coverNumber P.B (T i) ≤ L then masked P.threshold (T i) (H i) U else 0)‖ ≤ _
      split_ifs with hc
      · rw [sub_self, norm_zero]
        exact mul_nonneg (mul_nonneg (burn_pos P r (T i)).le (hb0 i)) he0
      · rw [sub_zero]
        exact (hgb i U).trans (htail i (by omega))
    have hs : Summable fun i => ‖masked P.threshold (T i) (H i) U - cut i U‖ :=
      (hsum.mul_right e).of_nonneg_of_le (fun _ => norm_nonneg _) hd
    calc ‖∑' i, (masked P.threshold (T i) (H i) U - cut i U)‖
        ≤ ∑' i, ‖masked P.threshold (T i) (H i) U - cut i U‖ := norm_tsum_le_tsum_norm hs
      _ ≤ ∑' i, burn P r (T i) * b i * e := Summable.tsum_le_tsum hd hs (hsum.mul_right e)
      _ = (∑' i, burn P r (T i) * b i) * e := tsum_mul_right
      _ ≤ c * e := mul_le_mul_of_nonneg_right hle he0

/-- **The bulk part of a pulse is local up to an exponential tail.** Under a credit on `X`, the bulk part is within
`c · exp(−(supportExponent + r)(L + 1))` of a function reading only `reach B L X`; both are bounded by `2c`. -/
theorem Credit.bulk_truncate {P : BudgetPoint} {r κ : ℝ} {X : Support n} {D : Pulse G n} {c : ℝ}
    (h : Credit P r κ X D c) (L : ℕ) :
    ∃ g : Config G n → ℂ, LocalOn (reach P.B L X) g ∧ (∀ U, ‖D.1 U‖ ≤ 2 * c) ∧ (∀ U, ‖g U‖ ≤ 2 * c) ∧
      ∀ U, ‖D.1 U - g U‖ ≤ c * Real.exp (-((P.supportExponent + r) * (L + 1))) := by
  obtain ⟨hne, hr, -, -, ⟨i, F, hD, -, hi, hB⟩, -⟩ := h
  obtain ⟨F', hloc, hF'b, hF'e⟩ := hB.truncate hr hne L
  have hFb := hB.norm_le hr hne
  refine ⟨fun U => i + F' U, fun U V hUV => by simp only [hloc U V hUV], fun U => ?_, fun U => ?_,
    fun U => ?_⟩
  · rw [hD]
    show ‖i + F U‖ ≤ 2 * c
    calc ‖i + F U‖ ≤ ‖i‖ + ‖F U‖ := norm_add_le _ _
      _ ≤ c + c := add_le_add hi (hFb U)
      _ = 2 * c := by ring
  · show ‖i + F' U‖ ≤ 2 * c
    calc ‖i + F' U‖ ≤ ‖i‖ + ‖F' U‖ := norm_add_le _ _
      _ ≤ c + c := add_le_add hi (hF'b U)
      _ = 2 * c := by ring
  · rw [hD]
    show ‖i + F U - (i + F' U)‖ ≤ _
    rw [add_sub_add_left_eq_sub]
    exact hF'e U

/-- **A support of cover number at most `L` lies near each of its points**: within lattice separation
`L (4B + 2) + 2B` (their `Corona.extent`). -/
theorem subset_halo_of_cover {B L : ℕ} {X T : Support n} (hXT : X ⊆ T) (hT : coverNumber B T ≤ L)
    {x : Site n} (hx : x ∈ X) : T ⊆ halo (L * (4 * B + 2) + 2 * B) {x} := by
  intro y hy
  rw [halo_spec]
  refine ⟨x, Finset.mem_singleton_self x, ?_⟩
  have h1 := Corona.extent T B (hXT hx) hy
  have h2 : coverNumber B T * (4 * B + 2) ≤ L * (4 * B + 2) := Nat.mul_le_mul_right _ hT
  omega

end Local

/-! ## 3. The part of the bulk factor at a group is local up to tails -/

section Bulk
variable {V : Type*} [Fintype V] [DecidableEq V] {R : Census V} {n : Side} {G : Gauge}

/-- The size of a product of marker polynomials is at most the product of bounds on the sizes. -/
theorem markSize_prod_le {ι : Type*} [DecidableEq ι] (S : Finset ι) (a : ι → Poly R) (M : ι → ℝ)
    (ha : ∀ i ∈ S, markSize (a i) ≤ M i) : markSize (∏ i ∈ S, a i) ≤ ∏ i ∈ S, M i := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, markSize_one]
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have h1 := ih fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have h2 := ha j (Finset.mem_insert_self j S)
    calc markSize (a j * ∏ i ∈ S, a i) ≤ markSize (a j) * markSize (∏ i ∈ S, a i) := markSize_mul_le _ _
      _ ≤ M j * ∏ i ∈ S, M i :=
          mul_le_mul h2 h1 (markSize_nonneg _) ((markSize_nonneg _).trans h2)

/-- **The size of the difference of two products**: at most the sum of the sizes of the differences of the factors
times the product of bounds (at least one) on the sizes of the factors. -/
theorem markSize_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (S : Finset ι) (a b : ι → Poly R) (M : ι → ℝ)
    (ha : ∀ i ∈ S, markSize (a i) ≤ M i) (hb : ∀ i ∈ S, markSize (b i) ≤ M i) (hM : ∀ i ∈ S, 1 ≤ M i) :
    markSize (∏ i ∈ S, a i - ∏ i ∈ S, b i) ≤ (∑ i ∈ S, markSize (a i - b i)) * ∏ i ∈ S, M i := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, sub_self, markSize_zero, Finset.sum_empty, zero_mul]
  | insert j S hj ih =>
    have ih' := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi)) (fun i hi => hb i (Finset.mem_insert_of_mem hi))
      (fun i hi => hM i (Finset.mem_insert_of_mem hi))
    have hprod := markSize_prod_le S a M fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hPM : 0 ≤ ∏ i ∈ S, M i :=
      Finset.prod_nonneg fun i hi => zero_le_one.trans (hM i (Finset.mem_insert_of_mem hi))
    have hMj := hM j (Finset.mem_insert_self j S)
    have hbj := hb j (Finset.mem_insert_self j S)
    have hδ := markSize_nonneg (a j - b j)
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
    have e : a j * ∏ i ∈ S, a i - b j * ∏ i ∈ S, b i
        = (a j - b j) * ∏ i ∈ S, a i + b j * (∏ i ∈ S, a i - ∏ i ∈ S, b i) := by ring
    rw [e]
    calc markSize ((a j - b j) * ∏ i ∈ S, a i + b j * (∏ i ∈ S, a i - ∏ i ∈ S, b i))
        ≤ markSize (a j - b j) * markSize (∏ i ∈ S, a i)
          + markSize (b j) * markSize (∏ i ∈ S, a i - ∏ i ∈ S, b i) :=
          (markSize_add_le _ _).trans (add_le_add (markSize_mul_le _ _) (markSize_mul_le _ _))
      _ ≤ markSize (a j - b j) * ∏ i ∈ S, M i
          + M j * ((∑ i ∈ S, markSize (a i - b i)) * ∏ i ∈ S, M i) :=
          add_le_add (mul_le_mul_of_nonneg_left hprod hδ)
            (mul_le_mul hbj ih' (markSize_nonneg _) (zero_le_one.trans hMj))
      _ ≤ (markSize (a j - b j) + ∑ i ∈ S, markSize (a i - b i)) * (M j * ∏ i ∈ S, M i) := by
          nlinarith [mul_nonneg (mul_nonneg hδ hPM) (sub_nonneg.mpr hMj)]

theorem send_sub_send (x : R.Mode) (a b : ℂ) : Poly.send x a - Poly.send x b = Poly.send x (a - b) := by
  apply Marker.Poly.ext
  intro z
  show (Poly.send x a).part z - (Poly.send x b).part z = (Poly.send x (a - b)).part z
  simp only [Poly.part_send]
  split_ifs <;> simp

/-- The part at a group of a product over all groups of `1 + send`: only the groups inside it count. -/
theorem part_prod_one_add_send (t : R.Mode) (y : Hot R → ℂ) :
    (∏ T : Hot R, (1 + Poly.send T.val (y T))).part t
      = (∏ T ∈ Finset.univ.filter (fun T : Hot R => T.sites ⊆ t.val), (1 + Poly.send T.val (y T))).part t := by
  have h1 : ∀ P : Poly R, P.part t = (cutTo t P).part t := fun P => by
    rw [cutTo_part, if_pos subset_rfl]
  have h2 : cutTo t (∏ T : Hot R, (1 + Poly.send T.val (y T)))
      = ∏ T ∈ Finset.univ.filter (fun T : Hot R => T.sites ⊆ t.val), (1 + Poly.send T.val (y T)) := by
    rw [cutTo_prod, Finset.prod_filter]
    refine Finset.prod_congr rfl fun T _ => ?_
    rw [cutTo_add, cutTo_one, cutTo_send]
    split_ifs with hT
    · rfl
    · rw [add_zero]
  rw [h1, h2]

/-- **The part at a group of the bulk factor is local up to tails**, at every field. If every group's pulse is under
a credit on the sites of the group, then for every `L` the part at `t` is within
`(∑ c_T) · exp(−supportExponent (L + 1)) · ∏ (1 + 2 c_T)` of a function reading only the reaches of the groups
inside `t` (sum and product over those groups). -/
theorem bulk_part_local (P : BudgetPoint) (D : Hot R → Pulse G n) (o : V → Site n) (κ : ℝ) (c : Hot R → ℝ)
    (hD : ∀ T, Credit P 0 κ (T.sites.image o) (D T) (c T)) (t : R.Mode) (L : ℕ) :
    ∃ Φ : Config G n → ℂ,
      LocalOn (⋃ (T : Hot R) (_ : T.sites ⊆ t.val), reach P.B L (T.sites.image o)) Φ ∧
      ∀ U, ‖(bulkPoly R D U).part t - Φ U‖
        ≤ (∑ T ∈ Finset.univ.filter (fun T : Hot R => T.sites ⊆ t.val), c T)
            * Real.exp (-(P.supportExponent * (L + 1)))
            * ∏ T ∈ Finset.univ.filter (fun T : Hot R => T.sites ⊆ t.val), (1 + 2 * c T) := by
  classical
  choose g hg using fun T => (hD T).bulk_truncate L
  set S := Finset.univ.filter (fun T : Hot R => T.sites ⊆ t.val) with hS
  have hc0 : ∀ T, 0 ≤ c T := fun T => (hD T).2.2.2.1
  refine ⟨fun U => (∏ T ∈ S, (1 + Poly.send T.val (g T U))).part t, ?_, ?_⟩
  · intro U V hUV
    show (∏ T ∈ S, (1 + Poly.send T.val (g T U))).part t = (∏ T ∈ S, (1 + Poly.send T.val (g T V))).part t
    congr 1
    refine Finset.prod_congr rfl fun T hT => ?_
    have hsub : reach P.B L (T.sites.image o)
        ⊆ ⋃ (T : Hot R) (_ : T.sites ⊆ t.val), reach P.B L (T.sites.image o) :=
      Set.subset_iUnion₂ (s := fun (T : Hot R) (_ : T.sites ⊆ t.val) => reach P.B L (T.sites.image o)) T
        (Finset.mem_filter.mp hT).2
    rw [(hg T).1 U V (agrees_mono hUV hsub)]
  · intro U
    rw [bulkPoly_eq_prod, part_prod_one_add_send t]
    set e := Real.exp (-(P.supportExponent * (L + 1)))
    have hnorm : ‖(∏ T ∈ S, (1 + Poly.send T.val ((D T).1 U))).part t
        - (∏ T ∈ S, (1 + Poly.send T.val (g T U))).part t‖
        ≤ markSize (∏ T ∈ S, (1 + Poly.send T.val ((D T).1 U)) - ∏ T ∈ S, (1 + Poly.send T.val (g T U))) :=
      norm_part_le_markSize (∏ T ∈ S, (1 + Poly.send T.val ((D T).1 U))
        - ∏ T ∈ S, (1 + Poly.send T.val (g T U))) t
    refine hnorm.trans ?_
    have hfac : ∀ (T : Hot R) (z : ℂ), ‖z‖ ≤ 2 * c T →
        markSize (1 + Poly.send T.val z) ≤ 1 + 2 * c T := fun T z hz =>
      (markSize_add_le _ _).trans (by rw [markSize_one, markSize_send]; linarith)
    have hdiff : ∀ T ∈ S, markSize ((1 + Poly.send T.val ((D T).1 U)) - (1 + Poly.send T.val (g T U)))
        ≤ c T * e := fun T _ => by
      rw [add_sub_add_left_eq_sub, send_sub_send, markSize_send]
      have := (hg T).2.2.2 U
      rwa [add_zero] at this
    calc markSize (∏ T ∈ S, (1 + Poly.send T.val ((D T).1 U)) - ∏ T ∈ S, (1 + Poly.send T.val (g T U)))
        ≤ (∑ T ∈ S, markSize ((1 + Poly.send T.val ((D T).1 U)) - (1 + Poly.send T.val (g T U))))
            * ∏ T ∈ S, (1 + 2 * c T) :=
          markSize_prod_sub_prod_le S _ _ _ (fun T _ => hfac T _ ((hg T).2.1 U))
            (fun T _ => hfac T _ ((hg T).2.2.1 U)) (fun T _ => by linarith [hc0 T])
      _ ≤ (∑ T ∈ S, c T * e) * ∏ T ∈ S, (1 + 2 * c T) :=
          mul_le_mul_of_nonneg_right (Finset.sum_le_sum hdiff)
            (Finset.prod_nonneg fun T _ => by linarith [hc0 T])
      _ = (∑ T ∈ S, c T) * e * ∏ T ∈ S, (1 + 2 * c T) := by simp only [Finset.sum_mul]

end Bulk

/-! ## 4. At the levels of their descent -/

section Descent
variable {G : Gauge} {V : Type} [Fintype V] [DecidableEq V] {R : Census V} {C : Family G}
  {d p k i N : ℕ} {v : V → C.label d} {o : ∀ j, V → Site (C.side j p)} {D : ∀ j, Roll C R p j}

/-- **At every level of their descent, the readout of a group at a field with no flags is local up to tails.**
For their `Rolling` and a level `j` of it, with their prices `f` at that level (`Rolling.accepts`; on a single
insertion `f` is their tariff), for every `L` there is a function reading only the reaches of the groups inside `t`
within `(∑ f_T) · exp(−supportExponent (L + 1)) · ∏ (1 + 2 f_T)` of the readout at every field with no flags. -/
theorem modeReadout_quiet_local (hY : Rolling C R v o k i N D) {j : ℕ} (hij : i ≤ j) (hjN : j ≤ N)
    (t : R.Mode) (L : ℕ) :
    ∃ (f : Hot R → ℝ) (Φ : Config G (C.side j p) → ℂ),
      (∀ x, f (Hot.one R x) = Single.tariff C N p j (d := d) (v x)) ∧
      LocalOn (⋃ (T : Hot R) (_ : T.sites ⊆ t.val),
        reach (C.path.rep N p j).p.B L (T.sites.image (o j))) Φ ∧
      ∀ U, flags (C.path.rep N p j).p.threshold U = ∅ →
        ‖modeReadout C R D N j t U - Φ U‖
          ≤ (∑ T ∈ Finset.univ.filter (fun T : Hot R => T.sites ⊆ t.val), f T)
              * Real.exp (-((C.path.rep N p j).p.supportExponent * (L + 1)))
              * ∏ T ∈ Finset.univ.filter (fun T : Hot R => T.sites ⊆ t.val), (1 + 2 * f T) := by
  obtain ⟨f, hf, hA⟩ := hY.accepts j hij hjN
  obtain ⟨Φ, hloc, hb⟩ := bulk_part_local (C.path.rep N p j).p (D j) (o j) _ f hA.present t L
  refine ⟨f, Φ, fun x => (hf x).2, hloc, fun U hU => ?_⟩
  rw [modeReadout_quiet D N j t U hU]
  exact hb U

end Descent

end YM.Multi
