import YMGap.KreinPencil
import YMGap.LossContraction

/-!
# The spatial reflections as unitaries of the chamber; the open statement split by parity (2026-11-19)

## Where this comes from

Tom, 2026-11-19: "Yes, try the split", then "think harder you're not taking into account the guage and the complex
time directiorns" and "and the dimensional compression or expansion". `KreinPencil.Swap` (a unitary involution of
the chamber commuting with the transfer semigroup and fixing the vacuum) was a hypothesis; PLAN item G5 asks for one
from a lattice symmetry. Their table's axiom `RealSpin.mirror` makes every signed permutation of the four axes a
symmetry of the Schwinger functions. Those that fix the time axis without flipping it (the 48 symmetries of the
spatial cube) commute with the time reflection that defines the inner product (their `B08.compatible`) and with the
time shift, so they act on the chamber.

## What is here

* Words under a signed permutation: `act_mul'`, `act_one'`, `commutes_conjugate`, `compatible`, `acts_read`,
  `acts_positive` (their `YM/Work/B08.lean`, private there, reproved), `act_carry`, `move_basis`.
* `Spatial s`: `s` fixes the time axis and does not flip it. `spatial_one`, `Spatial.mul`, `Spatial.inv`,
  `spatial_mirror` (the mirror of a spatial axis).
* `move s hs`: the moved future word. **`gram_move`**: the Gram kernel of the chamber is invariant.
* **`rep H s hs`**: the operator of the chamber that sends the vector of a word to the vector of the moved word
  (`rep_plant`). It is a representation of the 48-element group (`rep_comp`, `rep_one`), unitary (`norm_rep`,
  `inner_rep`), commutes with the transfer semigroup (`rep_E`) and fixes the vacuum (`rep_omega`).
* **`swap H b hb`**: the reflection of a spatial axis `b` as a `Swap` of the chamber (G5, with a reflection).
* **`loss_even_add_odd`**: the loss of a vector at every step is the loss of its even part plus the loss of its odd
  part. **`contract_of_sectors`**: a contraction of the loss in each sector, at arbitrarily late steps, is a
  contraction of the loss of the vector at every step.
* **`SectorLossContraction b hb`**: the open statement asked sector by sector; door
  **`wordLossContraction_of_sectors`**, **`jointExistenceWithGap_of_sectors`**.

## What it does not do

The sector statement is a door, not a weaker statement: it asks the loss contraction of the even and of the odd part
of every word's vector, and the even part of a word is the vector of a combination of two words (the word and its
mirror image), which `WordLossContraction` does not speak about. The odd sector contains no vacuum
(`Swap.inner_omega_of_odd`); that alone does not give it a gap. What would make the split a reduction is a bound of
the odd sector by the even one: two odd excitations far apart in space make an even one, so an even gap `Δ` gives
the odd sector at least `Δ/2`. `OddFromEven` proves this without clustering, by doubling across a second spatial
mirror, in a chamber with a unique vacuum (the selected phase): door `jointExistenceWithGap_of_selectedEvenGap`.

The gauge enters only through the letters: they are colour-invariant already (`LetterBits.colour_glues`), so global
colour rotations act trivially on the chamber and give no sectors. Their table has no charge-conjugation axiom
(`Table.RealSpin` has `mirror` and `real` only), so charge conjugation gives no operator here. The signed permutations
that move the time axis do not act on this chamber; they carry it to the chamber of another axis (their
`B08.allGram`). The swap commutes with every `e^{−tH}`, so each sector is carried by the semigroup; the continuation
to complex time (`ComplexTime`, where the imaginary part of the time turns a phase) is on the Wightman side, and the
chamber has no spectral measure here, so the sectors are not continued in this file. Nothing here is on the lattice: the reflection commutes with their blocks and with the doubling of
the torus there, but the sector partition functions (tori glued through a reflection) are not formalised.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.ParitySwap

open YM YM.OS YM.Word
open scoped NNReal InnerProductSpace

/-! ## Words under a signed permutation -/

section words

variable {G : Gauge} {L : Register G} {T : Table L}

lemma act_mul' (s t : Signed) (w : L.Word) : act (s * t) w = act s (act t w) := by
  simp only [act, List.map_map]
  congr 1; ext1 p; rcases p with ⟨x, d, v⟩
  have he : (s * t).ortho = s.ortho * t.ortho := map_mul Signed.inclusionO s t
  simp [he, Ortho.move_mul, Register.move]

lemma act_one' (w : L.Word) : act 1 w = w := by
  have h1 : (1 : Signed).ortho = 1 := map_one Signed.inclusionO
  simp only [act]
  conv_rhs => rw [← List.map_id w]
  congr 1; ext1 p; rcases p with ⟨x, d, v⟩
  simp [h1, Register.move, Register.mirrorGroup]

lemma commutes_conjugate (s : Signed) (w : L.Word) : conjugate (act s w) = act s (conjugate w) := by
  simp only [conjugate, act, List.map_map]
  congr 1; ext1 p; rcases p with ⟨x, d, v⟩
  simp [Register.move, Register.conjugate]

lemma compatible (s : Signed) (a : Axis) (w : L.Word) :
    reflect (act s w) (s.perm a) = act s (reflect w a) := by
  have hm : Signed.mirror (s.perm a) * s = s * Signed.mirror a := by
    apply Signed.ext
    · ext i; simp [Signed.mirror]
    funext i
    by_cases h : i = a <;> cases hx : s.flip i <;> simp_all [Signed.mirror]
  rw [reflect, reflect, show (act s w).reverse = act s w.reverse from (List.map_reverse ..).symm,
    commutes_conjugate, ← act_mul', hm, act_mul']

lemma acts_read (s : Signed) (H : T.RealSpin) {w : L.Word} (h : distinct w) :
    T.expect (act s w) = T.expect w := by
  have he : act s w = realize (L.move s ∘ tokens w) (Points.move s.ortho (positions w)) := by
    let f := fun p : L.Plant => (Ortho.move s.ortho p.1, L.move s p.2)
    have hm : (List.ofFn w.get).map f = List.ofFn (f ∘ w.get) := List.map_ofFn
    rw [List.ofFn_get] at hm; exact hm
  rw [he, T.readAt]; exact H.mirror s h _

lemma acts_positive (s : Signed) {a : Axis} (hp : s.flip a = false)
    {w : L.Word} (h : Positive w a) : Positive (act s w) (s.perm a) := by
  constructor
  · rw [locations, show (act s w).map Prod.fst = (w.map Prod.fst).map (Ortho.move s.ortho) from by
      simp only [act, List.map_map]; rfl]
    exact (locations.mp h.1).map (Ortho.move_injective _)
  intro z hz; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  change 0 < Ortho.move s.ortho x.1 (s.perm a); simpa [Signed.ortho_move, hp] using h.2 x hx

lemma ortho_move_add (s : Ortho) (x y : E4) : Ortho.move s (x + y) = Ortho.move s x + Ortho.move s y := by
  simp only [Ortho.move, M4.move, map_add]

lemma ortho_move_smul (s : Ortho) (c : ℝ) (x : E4) : Ortho.move s (c • x) = c • Ortho.move s x := by
  simp only [Ortho.move, M4.move, map_smul]

/-- Moving a translated word: the translation is moved too. -/
lemma act_carry (s : Signed) (w : L.Word) (y : E4) :
    act s (carry w y) = carry (act s w) (Ortho.move s.ortho y) := by
  simp only [act, carry, List.map_map]
  congr 1; ext1 p
  simp [ortho_move_add]

end words

/-! ## Spatial signed permutations -/

/-- **A spatial signed permutation**: it fixes the time axis and does not flip it. -/
structure Spatial (s : Signed) : Prop where
  perm : s.perm timeAxis = timeAxis
  flip : s.flip timeAxis = false

lemma spatial_one : Spatial 1 := ⟨rfl, rfl⟩

lemma Spatial.mul {s t : Signed} (hs : Spatial s) (ht : Spatial t) : Spatial (s * t) :=
  ⟨by simp [ht.perm, hs.perm], by simp [ht.perm, hs.flip, ht.flip]⟩

lemma Spatial.perm_symm {s : Signed} (hs : Spatial s) : s.perm.symm timeAxis = timeAxis := by
  rw [Equiv.symm_apply_eq, hs.perm]

lemma Spatial.inv {s : Signed} (hs : Spatial s) : Spatial s⁻¹ :=
  ⟨by rw [Signed.inv_perm, hs.perm_symm], by rw [Signed.inv_flip, hs.perm_symm, hs.flip]⟩

/-- The mirror of a spatial axis is spatial. -/
lemma spatial_mirror {b : Axis} (hb : b ≠ timeAxis) : Spatial (Signed.mirror b) :=
  ⟨rfl, by simp [Signed.mirror, hb]⟩

lemma mirror_mul_self (b : Axis) : Signed.mirror b * Signed.mirror b = 1 := by
  calc Signed.mirror b * Signed.mirror b = (Signed.mirror b)⁻¹ * Signed.mirror b := by rw [Signed.mirror_inv]
    _ = 1 := inv_mul_cancel _

/-- A spatial signed permutation fixes the unit time vector. -/
lemma move_basis {s : Signed} (hs : Spatial s) : Ortho.move s.ortho (basis timeAxis) = basis timeAxis := by
  rw [Signed.ortho_move]
  apply PiLp.ext
  intro b
  obtain ⟨c, rfl⟩ := s.perm.surjective b
  by_cases h : c = timeAxis
  · subst h
    simp only [Signed.act_at]
    simp [hs.flip, hs.perm, basis_eq]
  · have h' : s.perm c ≠ timeAxis := fun e => h (s.perm.injective (e.trans hs.perm.symm))
    simp [basis_eq, h, h']

/-! ## The operators of the chamber -/

section chamber

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book} {V : YM.OS.Chamber S YM.timeAxis}

/-- The future word moved by a spatial signed permutation. -/
def move (s : Signed) (hs : Spatial s) (v : Future C.book timeAxis) : Future C.book timeAxis :=
  ⟨act s v.val, by
    have h := acts_positive s hs.flip v.property
    rwa [hs.perm] at h⟩

@[simp] lemma move_val (s : Signed) (hs : Spatial s) (v : Future C.book timeAxis) :
    (move s hs v).val = act s v.val := rfl

/-- **The Gram kernel of the chamber is invariant** under a spatial signed permutation. -/
lemma gram_move (H : S.RealSpin) {s : Signed} (hs : Spatial s) (v w : Future C.book timeAxis) :
    S.gram timeAxis (move s hs v).val (move s hs w).val = S.gram timeAxis v.val w.val := by
  simp only [move_val]
  unfold Table.gram
  have hc : reflect (act s v.val) timeAxis = act s (reflect v.val timeAxis) := by
    have h := compatible (L := C.book) s timeAxis v.val
    rwa [hs.perm] at h
  rw [hc, ← show act s (reflect v.val timeAxis ++ w.val) = act s (reflect v.val timeAxis) ++ act s w.val from
    List.map_append]
  exact acts_read s H (twoSides v.property w.property)

lemma move_travel (s : Signed) (hs : Spatial s) (v : Future C.book timeAxis) (t : ℝ≥0) :
    move s hs (travel v t) = travel (move s hs v) t := by
  apply Subtype.ext
  show act s (carry v.val ((t : ℝ) • basis timeAxis)) = carry (act s v.val) ((t : ℝ) • basis timeAxis)
  rw [act_carry, ortho_move_smul, move_basis hs]

lemma move_air (s : Signed) (hs : Spatial s) : move s hs (air timeAxis) = air (L := C.book) timeAxis :=
  Subtype.ext rfl

lemma inner_lc {X : Type} {M N : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    [NormedAddCommGroup N] [InnerProductSpace ℂ N] (p : X → M) (q : X → N)
    (h : ∀ x y, inner ℂ (p x) (p y) = inner ℂ (q x) (q y)) (f g : X →₀ ℂ) :
    inner ℂ (Finsupp.linearCombination ℂ p f) (Finsupp.linearCombination ℂ p g) =
      inner ℂ (Finsupp.linearCombination ℂ q f) (Finsupp.linearCombination ℂ q g) := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, h]

lemma norm_eq_of_inner {M N : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    [NormedAddCommGroup N] [InnerProductSpace ℂ N] {x : M} {y : N} (h : inner ℂ x x = inner ℂ y y) :
    ‖x‖ = ‖y‖ := by
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

variable (V) in
theorem exists_rep (H : S.RealSpin) {s : Signed} (hs : Spatial s) :
    ∃ W : V.H →L[ℂ] V.H, ‖W‖ ≤ 1 ∧ ∀ v, W (V.GNS.plant v) = V.GNS.plant (move s hs v) := by
  refine V.GNS.by_bound (fun v => V.GNS.plant (move s hs v)) 1 zero_le_one fun f => ?_
  rw [one_mul]
  refine le_of_eq (norm_eq_of_inner ?_)
  refine inner_lc (fun v => V.GNS.plant (move s hs v)) V.GNS.plant (fun x y => ?_) f f
  rw [V.GNS.measure, V.GNS.measure]
  exact gram_move H hs x y

variable (V) in
/-- **The unitary of a spatial signed permutation**: the vector of a word goes to the vector of the moved word. -/
def rep (H : S.RealSpin) (s : Signed) (hs : Spatial s) : V.H →L[ℂ] V.H := (exists_rep V H hs).choose

variable (H : S.RealSpin)

@[simp] lemma rep_plant {s : Signed} (hs : Spatial s) (v : Future C.book timeAxis) :
    rep V H s hs (V.GNS.plant v) = V.GNS.plant (move s hs v) :=
  (exists_rep V H hs).choose_spec.2 v

lemma rep_norm_le {s : Signed} (hs : Spatial s) : ‖rep V H s hs‖ ≤ 1 := (exists_rep V H hs).choose_spec.1

/-- **A representation of the spatial cube group.** -/
lemma rep_comp {s t : Signed} (hs : Spatial s) (ht : Spatial t) (hst : Spatial (s * t)) :
    (rep V H s hs).comp (rep V H t ht) = rep V H (s * t) hst := by
  apply V.GNS.by_bud
  intro v
  rw [ContinuousLinearMap.comp_apply, rep_plant, rep_plant, rep_plant]
  congr 1
  exact Subtype.ext (act_mul' s t v.val).symm

lemma rep_one : rep V H 1 spatial_one = ContinuousLinearMap.id ℂ V.H := by
  apply V.GNS.by_bud
  intro v
  rw [rep_plant, ContinuousLinearMap.id_apply]
  congr 1
  exact Subtype.ext (act_one' v.val)

lemma rep_comp_eq_id {s t : Signed} (hs : Spatial s) (ht : Spatial t) (hst : s * t = 1) (u : V.H) :
    rep V H s hs (rep V H t ht u) = u := by
  have e : (rep V H s hs).comp (rep V H t ht) = ContinuousLinearMap.id ℂ V.H := by
    apply V.GNS.by_bud
    intro v
    rw [ContinuousLinearMap.comp_apply, rep_plant, rep_plant, ContinuousLinearMap.id_apply]
    congr 1
    apply Subtype.ext
    simp only [move_val]
    rw [← act_mul', hst, act_one']
  exact congrArg (fun A : V.H →L[ℂ] V.H => A u) e

/-- The representation is unitary. -/
lemma norm_rep {s : Signed} (hs : Spatial s) (u : V.H) : ‖rep V H s hs u‖ = ‖u‖ := by
  have h1 : ‖rep V H s hs u‖ ≤ ‖u‖ := by
    simpa using (rep V H s hs).le_of_opNorm_le (rep_norm_le H hs) u
  have h2 : ‖u‖ ≤ ‖rep V H s hs u‖ := by
    have e := rep_comp_eq_id H hs.inv hs (inv_mul_cancel s) u
    calc ‖u‖ = ‖rep V H s⁻¹ hs.inv (rep V H s hs u)‖ := by rw [e]
      _ ≤ ‖rep V H s hs u‖ := by
        simpa using (rep V H s⁻¹ hs.inv).le_of_opNorm_le (rep_norm_le H hs.inv) (rep V H s hs u)
  exact le_antisymm h1 h2

lemma inner_rep {s : Signed} (hs : Spatial s) (u v : V.H) :
    inner ℂ (rep V H s hs u) (rep V H s hs v) = inner ℂ u v := by
  let Wi : V.H →ₗᵢ[ℂ] V.H := { toLinearMap := (rep V H s hs).toLinearMap, norm_map' := norm_rep H hs }
  exact Wi.inner_map_map u v

/-- **The representation commutes with the transfer semigroup.** -/
lemma rep_E {s : Signed} (hs : Spatial s) (t : ℝ≥0) (u : V.H) :
    rep V H s hs (V.flow.E t u) = V.flow.E t (rep V H s hs u) := by
  have e : (rep V H s hs).comp (V.flow.E t) = (V.flow.E t).comp (rep V H s hs) := by
    apply V.GNS.by_bud
    intro v
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← V.atBirth, rep_plant, rep_plant,
      ← V.atBirth, move_travel]
  exact congrArg (fun A : V.H →L[ℂ] V.H => A u) e

/-- **The representation fixes the vacuum.** -/
lemma rep_omega {s : Signed} (hs : Spatial s) : rep V H s hs V.omega = V.omega := by
  show rep V H s hs (V.GNS.plant (air timeAxis)) = V.GNS.plant (air timeAxis)
  rw [rep_plant, move_air]

variable (V) in
/-- **The reflection of a spatial axis is a swap of the chamber** (PLAN G5, with a reflection). -/
def swap (b : Axis) (hb : b ≠ timeAxis) : Swap V where
  W := (rep V H (Signed.mirror b) (spatial_mirror hb)).toLinearMap
  sq u := rep_comp_eq_id H (spatial_mirror hb) (spatial_mirror hb) (mirror_mul_self b) u
  isometry u v := inner_rep H (spatial_mirror hb) u v
  comm t u := rep_E H (spatial_mirror hb) t u
  omega := rep_omega H (spatial_mirror hb)

@[simp] lemma swap_plant (b : Axis) (hb : b ≠ timeAxis) (v : Future C.book timeAxis) :
    (swap V H b hb).W (V.GNS.plant v) = V.GNS.plant (move (Signed.mirror b) (spatial_mirror hb) v) :=
  rep_plant H _ v

end chamber

/-! ## The loss, sector by sector -/

section loss

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book} {V : YM.OS.Chamber S YM.timeAxis}

/-- **The loss splits by parity**: at every step it is the loss of the even part plus the loss of the odd part. -/
theorem loss_even_add_odd (σ : Swap V) (h : ℝ≥0) (z : V.H) (k : ℕ) :
    loss V h (σ.even z) k + loss V h (σ.odd z) k = loss V h z k := by
  have h1 := σ.norm_sq_even_add_odd (V.flow.E (k • h) z)
  have h2 := σ.norm_sq_even_add_odd (V.flow.E ((k + 1) • h) z)
  unfold loss
  simp only [σ.E_even, σ.E_odd]
  linear_combination h1 - h2

/-- **A contraction in each sector is a contraction of the vector**, at every step. -/
theorem contract_of_sectors (σ : Swap V) {h : ℝ≥0} {κ : ℝ} (hκ : 0 ≤ κ) (z : V.H)
    (he : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ loss V h (σ.even z) (m + 1) ≤ κ * loss V h (σ.even z) m)
    (ho : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ loss V h (σ.odd z) (m + 1) ≤ κ * loss V h (σ.odd z) m) (k : ℕ) :
    loss V h z (k + 1) ≤ κ * loss V h z k := by
  have e := contract_of_frequently (loss_nonneg h _) (loss_sq_le h _) hκ he k
  have o := contract_of_frequently (loss_nonneg h _) (loss_sq_le h _) hκ ho k
  have s1 := loss_even_add_odd σ h z (k + 1)
  have s2 := loss_even_add_odd σ h z k
  have s3 : κ * loss V h z k = κ * loss V h (σ.even z) k + κ * loss V h (σ.odd z) k := by
    rw [← s2]; ring
  linarith

end loss

/-! ## The open statement, sector by sector -/

section main

open YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary

/-- **The open statement, sector by sector (open).** For the reflection of a spatial axis `b`: for every family with
the data of the construction there are a half step `h` and a ratio `κ < 1` such that for every word, the loss of
the even part of its vector and the loss of its odd part each contract by `κ` at arbitrarily late steps. -/
def SectorLossContraction (b : Axis) (hb : b ≠ timeAxis) : Prop :=
  ∀ (g : GaugeGroup), g.IsSimple → ∀ (C : YM.Family g.core) (o : Extraction.Order) (S : Table C.book)
    (F : Final C o S) (_ : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin),
    ∃ h : ℝ≥0, 0 < h ∧ ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
      ∀ (n : ℕ) (a : Fin n → S.Tag) (x : Fin n → Spacetime) (hx : Hierarchy.FutureOrdered x),
        let σ := swap F.α.room F.room.kernel.spin b hb
        let z := F.α.room.GNS.plant (futureWord a x hx)
        (∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ loss F.α.room h (σ.even z) (m + 1) ≤ κ * loss F.α.room h (σ.even z) m) ∧
        (∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ loss F.α.room h (σ.odd z) (m + 1) ≤ κ * loss F.α.room h (σ.odd z) m)

/-- **The door**: the open statement sector by sector gives the open statement. -/
theorem wordLossContraction_of_sectors (b : Axis) (hb : b ≠ timeAxis) (h : SectorLossContraction b hb) :
    WordLossContraction := by
  intro g hg C o S F Q
  obtain ⟨hh, hh0, κ, hκ0, hκ1, hsec⟩ := h g hg C o S F Q
  refine ⟨2 * (hh : ℝ), κ, by positivity, hκ0, hκ1, ?_⟩
  intro n a x hx N
  refine ⟨N, le_rfl, ?_⟩
  rw [wordLoss_eq_loss F Q hh a x hx, wordLoss_eq_loss F Q hh a x hx]
  obtain ⟨he, ho⟩ := hsec n a x hx
  exact contract_of_sectors (swap F.α.room F.room.kernel.spin b hb) hκ0.le _ he ho N

/-- **The terminal from the open statement, sector by sector.** -/
theorem jointExistenceWithGap_of_sectors (b : Axis) (hb : b ≠ timeAxis) (h : SectorLossContraction b hb) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_lossContraction (wordLossContraction_of_sectors b hb h)

end main

end YangMills.ParitySwap
