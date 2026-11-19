import YMGap.HalfStepNoise
import YMGap.ClassField
import Mathlib.Probability.ProductMeasure
import YM.Gauge.MatrixGroup

/-!
# The half-step carries Haar measure to Haar measure (2026-11-16)

Tom: "All, 1a first" (item 2d of the list of 2026-11-16).

`YMGap/ClassField.lean` has a structure `FieldFamily` whose laws must be carried by the half-steps (`consistent`),
and only a member that the half-steps leave alone (`FieldFamily.passive`). This file proves the consistency for a
gauge field at zero coupling: the half-step by each of the four quaternion sublattices of norm `3` carries the Haar
product over all the links of `ℤ⁴` to the Haar product over all the coarse links. That gives a member of
`FieldFamily` with a gauge field, with its consistency proved.

## The criterion

* `split_of_count_eq_one`, `transport_append`: a path that reads a link exactly once splits there, and its transport is
  (before) · (that link or its inverse) · (after): the transport of a joined path is the product of the two.
* **`map_eq_pi_of_private`** (finite, any group with a two-sided and inversion invariant probability measure `μ`): if
  each coarse link `c` is `A_c · (W_{p c})^{±1} · B_c`, with the fine links `p c` distinct and `A_c`, `B_c` not
  reading any of them, then the coarse links are independent and `μ`-distributed: the image of the product of `μ`
  is the product of `μ`. Proof: split the fine links into the `p c` and the rest; for the rest fixed, each coarse
  link is a two-sided translate of one private link, which keeps `μ` (`measurePreserving_twist`).
* `PrivateLinks M`: each coarse link of the half-step onto `M` reads its private fine link once, and no other
  coarse link reads it. **`map_halfStepF`**: then the half-step carries the infinite product of `μ` over the links
  of `ℤ⁴` to itself (`Measure.eq_infinitePi`: on every finite set of coarse links, through the finite set of fine
  links their staircases read, by `map_eq_pi_of_private`).

## The four sublattices of norm 3

* `PrivCert α d ν`: a decidable certificate that the fine link `(d μ, ν μ)` from the origin is private to direction
  `μ`: it is read once by its own staircase, and any other staircase reading it would need `α(y' − y)` to equal a
  difference that is not divisible by `N(α)` after multiplying by `ᾱ`. **`privateLinks_of_cert`**: a certificate
  gives `PrivateLinks` at every coarse site.
* `reps3 = 1 + i + j, 1 + i + k, 1 + i − k, 1 + i − j`: the four half-step sublattices of norm `3`
  (`count_three`: 32 quaternions, 8 units). **`cert3`**: the four certificates, by `decide`.
  **`map_halfStep_three`**: each of the four half-steps carries the Haar product to itself.

## The member of `FieldFamily`

* `oneClass3`: one class with four half-steps (`q = 3`), the family of `ℤ⁴` under its four half-steps of norm 3.
  The bound of Ramanujan and Deligne is empty for one class.
* **`haarField μ`**: the `FieldFamily oneClass3` whose field is a gauge field on all the links of `ℤ⁴`, whose law at
  every depth is the Haar product, and whose four half-steps are the quaternion half-steps; `consistent` is
  `map_halfStep_three`. `haarField_gauge G` for the submission's gauge groups.

## What is not here

* A coupling. The law is the Haar product, the Wilson law at `β = 0`. At `β ≠ 0` a deterministic half-step does
  not carry the Wilson law to a Wilson law; that is the renormalisation group, and `consistent` is then open.
* The fifteen classes at level 167. Their lattices and half-steps as integer bases are not entered; with them and
  their certificates the same theorem gives the member over the fifteen classes at zero coupling.
* The noisy kernel at Haar measure (that `halfStepDensity` integrated against the Haar product of the fine field is
  the Haar product of the coarse links) is not stated.
* Anything on `WordLossContraction`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.HalfBlock

open MeasureTheory

/-! ### Paths: append, and the split at a link read once -/

section paths

variable {G : Type*} [Group G]

lemma transport_append (U : Config G) (x : Q4) (p p' : List Step) :
    transport U x (p ++ p') = transport U x p * transport U (pathEnd x p) p' := by
  induction p generalizing x with
  | nil => simp [transport, pathEnd]
  | cons s p ih => simp only [List.cons_append, transport, ih, pathEnd, mul_assoc]

lemma pathLinks_append (x : Q4) (p p' : List Step) :
    pathLinks x (p ++ p') = pathLinks x p ++ pathLinks (pathEnd x p) p' := by
  induction p generalizing x with
  | nil => rfl
  | cons s p ih => simp only [List.cons_append, pathLinks, ih, pathEnd]

/-- **A link read once splits the path** into the part before it, its step, and the part after it, neither of
which reads it. -/
lemma split_of_count_eq_one {ℓ : Q4 × Fin 4} : ∀ (x : Q4) (p : List Step), (pathLinks x p).count ℓ = 1 →
    ∃ l₁ s l₂, p = l₁ ++ s :: l₂ ∧ stepLink (pathEnd x l₁) s = ℓ ∧ ℓ ∉ pathLinks x l₁ ∧
      ℓ ∉ pathLinks (stepEnd (pathEnd x l₁) s) l₂
  | x, [] => by simp [pathLinks]
  | x, s :: p => by
    intro h
    simp only [pathLinks] at h
    by_cases hs : stepLink x s = ℓ
    · refine ⟨[], s, p, rfl, hs, by simp [pathLinks], ?_⟩
      rw [hs, List.count_cons_self] at h
      show ℓ ∉ pathLinks (stepEnd x s) p
      exact List.count_eq_zero.mp (by omega)
    · rw [List.count_cons_of_ne hs] at h
      obtain ⟨l₁, s', l₂, rfl, h1, h2, h3⟩ := split_of_count_eq_one (stepEnd x s) p h
      refine ⟨s :: l₁, s', l₂, rfl, h1, ?_, h3⟩
      simp only [pathLinks, List.mem_cons, not_or]
      exact ⟨fun h => hs h.symm, h2⟩

end paths

/-! ### The criterion on finitely many links -/

/-- `x` or `x⁻¹`. -/
def twist {G : Type*} [Group G] (σ : Bool) (x : G) : G := if σ then x else x⁻¹

section finite

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] [MeasurableInv G]
variable (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  [μ.IsInvInvariant]

omit [IsProbabilityMeasure μ] in
/-- A two-sided translate of `x` or of `x⁻¹` keeps `μ`. -/
lemma measurePreserving_twist (a b : G) (σ : Bool) :
    MeasurePreserving (fun x => a * twist σ x * b) μ μ := by
  cases σ
  · have h := ((measurePreserving_mul_right μ b).comp (measurePreserving_mul_left μ a)).comp
      (Measure.measurePreserving_inv μ)
    convert h using 1
    funext x
    simp [twist]
  · have h := (measurePreserving_mul_right μ b).comp (measurePreserving_mul_left μ a)
    convert h using 1
    funext x
    simp [twist]

/-- **The private-link criterion.** If every coarse link `c` is `A_c · (W_{p c})^{±1} · B_c` with distinct private
fine links `p c`, and `A_c`, `B_c` do not read the private links, the image of the product of `μ` over the fine links
is the product of `μ` over the coarse links. -/
theorem map_eq_pi_of_private {F C : Type*} [Fintype F] [Fintype C] [DecidableEq F]
    (p : C → F) (hp : Function.Injective p) (σ : C → Bool) (A B : C → (F → G) → G)
    (hA : ∀ c W W', (∀ f, f ∉ Set.range p → W f = W' f) → A c W = A c W')
    (hB : ∀ c W W', (∀ f, f ∉ Set.range p → W f = W' f) → B c W = B c W')
    (Q : (F → G) → C → G) (hQm : Measurable Q)
    (hQ : ∀ W c, Q W c = A c W * twist (σ c) (W (p c)) * B c W) :
    (Measure.pi fun _ : F => μ).map Q = Measure.pi fun _ : C => μ := by
  classical
  symm
  refine Measure.pi_eq fun t ht => ?_
  rw [Measure.map_apply hQm (MeasurableSet.univ_pi ht)]
  let P : F → Prop := fun f => ∃ c, p c = f
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : F => G) P
  have he := measurePreserving_piEquivPiSubtypeProd (fun _ : F => μ) P
  have hS : MeasurableSet (Q ⁻¹' Set.univ.pi t) := hQm (MeasurableSet.univ_pi ht)
  have hS' : MeasurableSet (e.symm ⁻¹' (Q ⁻¹' Set.univ.pi t)) := e.symm.measurable hS
  have hpre : Q ⁻¹' Set.univ.pi t = e ⁻¹' (e.symm ⁻¹' (Q ⁻¹' Set.univ.pi t)) := by
    ext W
    simp [e]
  rw [hpre, he.measure_preimage hS'.nullMeasurableSet, Measure.prod_apply_symm hS']
  let ep : C ≃ Subtype P := Equiv.ofInjective p hp
  have hslice : ∀ y : {f // ¬ P f} → G, (Measure.pi fun _ : Subtype P => μ)
      ((fun x => (x, y)) ⁻¹' (e.symm ⁻¹' (Q ⁻¹' Set.univ.pi t))) = ∏ c, μ (t c) := by
    intro y
    let W₀ : F → G := e.symm ((fun _ => 1), y)
    let s : C → Set G := fun c => (fun x => A c W₀ * twist (σ c) x * B c W₀) ⁻¹' t c
    have hoff : ∀ x : Subtype P → G, ∀ f, f ∉ Set.range p → e.symm (x, y) f = W₀ f := fun x f hf => by
      show (Equiv.piEquivPiSubtypeProd P (fun _ : F => G)).symm (x, y) f =
        (Equiv.piEquivPiSubtypeProd P (fun _ : F => G)).symm ((fun _ => 1), y) f
      rw [Equiv.piEquivPiSubtypeProd_symm_apply, Equiv.piEquivPiSubtypeProd_symm_apply,
        dif_neg (show ¬ P f from hf), dif_neg (show ¬ P f from hf)]
    have hon : ∀ x : Subtype P → G, ∀ c, e.symm (x, y) (p c) = x (ep c) := fun x c => by
      show (Equiv.piEquivPiSubtypeProd P (fun _ : F => G)).symm (x, y) (p c) = _
      rw [Equiv.piEquivPiSubtypeProd_symm_apply, dif_pos ⟨c, rfl⟩]
      rfl
    have hset : (fun x => (x, y)) ⁻¹' (e.symm ⁻¹' (Q ⁻¹' Set.univ.pi t)) =
        Set.univ.pi fun f : Subtype P => s (ep.symm f) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      have hc : ∀ c, Q (e.symm (x, y)) c = A c W₀ * twist (σ c) (x (ep c)) * B c W₀ := fun c => by
        rw [hQ, hA c _ W₀ (hoff x), hB c _ W₀ (hoff x), hon]
      constructor
      · intro h f
        have := h (ep.symm f)
        rw [hc, Equiv.apply_symm_apply] at this
        exact this
      · intro h c
        have := h (ep c)
        rw [Equiv.symm_apply_apply] at this
        rw [hc]
        exact this
    rw [hset, Measure.pi_pi]
    rw [Fintype.prod_equiv ep.symm (fun f => μ (s (ep.symm f))) (fun c => μ (s c)) (fun f => rfl)]
    exact Finset.prod_congr rfl fun c _ =>
      (measurePreserving_twist μ (A c W₀) (B c W₀) (σ c)).measure_preimage (ht c).nullMeasurableSet
  simp_rw [hslice]
  rw [lintegral_const, measure_univ, mul_one]

end finite

/-! ### Fields on all the links of `ℤ⁴` -/

section lattice

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

/-- A field as a function of the links `(x, μ)`. -/
abbrev LinkField (G : Type*) := Q4 × Fin 4 → G

/-- The field read as a configuration. -/
def cur (U : LinkField G) : Config G := fun x ν => U (x, ν)

/-- **The half-step on fields as functions of links.** -/
def halfStepF (M : Fin 4 → Q4) (U : LinkField G) : LinkField G := fun c => halfStep M (cur U) c.1 c.2

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] in
lemma measurable_cur : Measurable (cur (G := G)) :=
  measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun ν => measurable_pi_apply (x, ν)

lemma measurable_halfStepF (M : Fin 4 → Q4) : Measurable (halfStepF (G := G) M) :=
  measurable_pi_lambda _ fun c => (measurable_halfStep M c.1 c.2).comp measurable_cur

/-- The fine links read by the staircase of the coarse link `c`. -/
def coarsePath (M : Fin 4 → Q4) (c : Q4 × Fin 4) : List (Q4 × Fin 4) :=
  pathLinks (lin M c.1) (stair (M c.2))

/-- **Private links**: each coarse link reads its private fine link exactly once, and no other coarse link reads
it. -/
structure PrivateLinks (M : Fin 4 → Q4) where
  priv : Q4 × Fin 4 → Q4 × Fin 4
  once : ∀ c, (coarsePath M c).count (priv c) = 1
  only : ∀ c c', c' ≠ c → priv c ∉ coarsePath M c'

variable (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  [μ.IsInvInvariant]

/-- **With private links, the half-step carries the Haar product over the links of `ℤ⁴` to itself.** -/
theorem map_halfStepF (M : Fin 4 → Q4) (hP : PrivateLinks M) :
    (Measure.infinitePi fun _ : Q4 × Fin 4 => μ).map (halfStepF M) =
      Measure.infinitePi fun _ : Q4 × Fin 4 => μ := by
  classical
  apply Measure.eq_infinitePi
  intro S t ht
  rw [Measure.map_apply (measurable_halfStepF M) (MeasurableSet.pi S.countable_toSet fun i _ => ht i)]
  -- the fine links read by the coarse links of `S`
  set FS : Finset (Q4 × Fin 4) := S.biUnion fun c => (coarsePath M c).toFinset with hFS
  have hsub : ∀ c ∈ S, ∀ l ∈ coarsePath M c, l ∈ FS := fun c hc l hl =>
    Finset.mem_biUnion.mpr ⟨c, hc, List.mem_toFinset.mpr hl⟩
  let ext : (FS → G) → LinkField G := fun W l => if h : l ∈ FS then W ⟨l, h⟩ else 1
  have hext : Measurable ext := measurable_pi_lambda _ fun l => by
    by_cases h : l ∈ FS
    · simp only [ext, h, dif_pos]
      exact measurable_pi_apply _
    · simp only [ext, h, dif_neg, not_false_eq_true]
      exact measurable_const
  let Q : (FS → G) → S → G := fun W c => halfStepF M (ext W) c
  have hQm : Measurable Q :=
    measurable_pi_lambda _ fun c => (measurable_pi_apply (c : Q4 × Fin 4)).comp ((measurable_halfStepF M).comp hext)
  -- a coarse link of `S` reads only links of `FS`
  have hread : ∀ U : LinkField G, ∀ c ∈ S, halfStepF M U c = halfStepF M (ext (FS.restrict U)) c := by
    intro U c hc
    apply transport_congr
    intro l hl
    have hl' : l ∈ FS := hsub c hc l hl
    simp only [cur, ext, hl', dif_pos, Finset.restrict]
  have hcyl : halfStepF M ⁻¹' Set.pi (↑S) t =
      FS.restrict ⁻¹' (Q ⁻¹' Set.univ.pi fun c : S => t c) := by
    ext U
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_univ, true_implies, Q]
    constructor
    · intro h c
      rw [← hread U c c.2]
      exact h c c.2
    · intro h c hc
      rw [hread U c hc]
      exact h ⟨c, hc⟩
  have hTm : MeasurableSet (Q ⁻¹' Set.univ.pi fun c : S => t c) :=
    hQm (MeasurableSet.univ_pi fun c => ht c)
  rw [hcyl, ← Measure.map_apply (Finset.measurable_restrict FS) hTm,
    Measure.infinitePi_map_restrict, ← Measure.map_apply hQm (MeasurableSet.univ_pi fun c => ht c)]
  -- the private-link decomposition of every coarse link of `S`
  have hmemFS : ∀ c : S, hP.priv c ∈ FS := fun c =>
    hsub c c.2 _ (List.count_pos_iff.mp (by rw [hP.once c]; norm_num))
  let p : S → FS := fun c => ⟨hP.priv c, hmemFS c⟩
  have hp : Function.Injective p := by
    intro c c' h
    by_contra hne
    have h1 : hP.priv c' = hP.priv c := (congrArg Subtype.val h).symm
    have hmem : hP.priv c' ∈ coarsePath M c' := List.count_pos_iff.mp (by rw [hP.once c']; norm_num)
    exact hP.only c (c' : Q4 × Fin 4) (fun h' => hne (Subtype.ext h'.symm)) (h1 ▸ hmem)
  have hsplit : ∀ c : S, ∃ l₁ s l₂, stair (M (c : Q4 × Fin 4).2) = l₁ ++ s :: l₂ ∧
      stepLink (pathEnd (lin M (c : Q4 × Fin 4).1) l₁) s = hP.priv c ∧
      hP.priv c ∉ pathLinks (lin M (c : Q4 × Fin 4).1) l₁ ∧
      hP.priv c ∉ pathLinks (stepEnd (pathEnd (lin M (c : Q4 × Fin 4).1) l₁) s) l₂ :=
    fun c => split_of_count_eq_one _ _ (hP.once c)
  choose l₁ s l₂ hst hlink hnot₁ hnot₂ using hsplit
  let A : S → (FS → G) → G := fun c W => transport (cur (ext W)) (lin M (c : Q4 × Fin 4).1) (l₁ c)
  let B : S → (FS → G) → G := fun c W =>
    transport (cur (ext W)) (stepEnd (pathEnd (lin M (c : Q4 × Fin 4).1) (l₁ c)) (s c)) (l₂ c)
  -- the links of a coarse path that are not its private link are nobody's private link
  have hpath : ∀ c : S, coarsePath M c =
      pathLinks (lin M (c : Q4 × Fin 4).1) (l₁ c) ++ hP.priv c ::
        pathLinks (stepEnd (pathEnd (lin M (c : Q4 × Fin 4).1) (l₁ c)) (s c)) (l₂ c) := fun c => by
    show pathLinks (lin M (c : Q4 × Fin 4).1) (stair (M (c : Q4 × Fin 4).2)) = _
    rw [hst c, pathLinks_append]
    simp only [pathLinks]
    rw [hlink c]
  have hnotpriv : ∀ c : S, ∀ l, l ∈ coarsePath M c → l ≠ hP.priv c → ∀ c' : S, l ≠ hP.priv c' := by
    intro c l hl hne c' h
    subst h
    by_cases hcc : c' = c
    · exact hne (by rw [hcc])
    · exact hP.only c' c (fun h => hcc (Subtype.ext h.symm)) hl
  have hagree : ∀ c : S, ∀ W W' : FS → G, (∀ f, f ∉ Set.range p → W f = W' f) →
      ∀ l, l ∈ coarsePath M c → l ≠ hP.priv c → ext W l = ext W' l := by
    intro c W W' hW l hl hne
    have hlFS : l ∈ FS := hsub c c.2 l hl
    simp only [ext, hlFS, dif_pos]
    apply hW
    rintro ⟨c', hc'⟩
    exact hnotpriv c l hl hne c' (congrArg Subtype.val hc').symm
  have hA : ∀ c W W', (∀ f, f ∉ Set.range p → W f = W' f) → A c W = A c W' := by
    intro c W W' hW
    apply transport_congr
    intro l hl
    have hl' : l ∈ coarsePath M c := by rw [hpath c]; exact List.mem_append_left _ hl
    exact hagree c W W' hW l hl' (fun h => hnot₁ c (h ▸ hl))
  have hB : ∀ c W W', (∀ f, f ∉ Set.range p → W f = W' f) → B c W = B c W' := by
    intro c W W' hW
    apply transport_congr
    intro l hl
    have hl' : l ∈ coarsePath M c := by
      rw [hpath c]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hl)
    exact hagree c W W' hW l hl' (fun h => hnot₂ c (h ▸ hl))
  have hQ : ∀ W c, Q W c = A c W * twist (s c).2 (W (p c)) * B c W := by
    intro W c
    show transport (cur (ext W)) (lin M (c : Q4 × Fin 4).1) (stair (M (c : Q4 × Fin 4).2)) = _
    rw [hst c, transport_append]
    simp only [transport]
    rw [stepVar_eq_link, hlink c]
    have hv : cur (ext W) (hP.priv c).1 (hP.priv c).2 = W (p c) := by
      simp only [cur, ext, hmemFS c, dif_pos]
      rfl
    rw [hv]
    simp only [A, B, twist, mul_assoc]
  rw [map_eq_pi_of_private μ p hp (fun c => (s c).2) A B hA hB Q hQm hQ, Measure.pi_pi]
  exact Finset.prod_coe_sort S fun c => μ (t c)

end lattice

/-! ### Certificates for the quaternion half-steps -/

/-- Every coordinate divisible by `q`, as a remainder. -/
def DivAll (q : ℤ) (v : Q4) : Prop := v.1 % q = 0 ∧ v.2.1 % q = 0 ∧ v.2.2.1 % q = 0 ∧ v.2.2.2 % q = 0

instance (q : ℤ) (v : Q4) : Decidable (DivAll q v) := by unfold DivAll; infer_instance

lemma mul_sub' (a x y : Q4) : mul a (x - y) = mul a x - mul a y := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  obtain ⟨y0, y1, y2, y3⟩ := y
  simp only [mul, Prod.mk_sub_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- A point of `α ℤ⁴`, multiplied by `ᾱ`, has every coordinate divisible by `N(α)`. -/
lemma divAll_of_mul (α z : Q4) : DivAll (normSq α) (mul (conj α) (mul α z)) := by
  rw [conj_mul_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Int.mul_emod_right]

/-- **The certificate that `(d μ, ν μ)` is the private link of direction `μ`.** It is read once by its own staircase
from the origin, and any link of the same direction on another staircase differs from it by a point that fails the
divisibility test unless it is the same link of the same staircase. -/
def PrivCert (α : Q4) (d : Fin 4 → Q4) (ν : Fin 4 → Fin 4) : Prop :=
  (∀ μ, (pathLinks 0 (stair (mul α (e μ)))).count (d μ, ν μ) = 1) ∧
  ∀ μ μ', ∀ c ∈ pathLinks 0 (stair (mul α (e μ'))), c.2 = ν μ →
    DivAll (normSq α) (mul (conj α) (d μ - c.1)) → μ' = μ ∧ c.1 = d μ

instance (α : Q4) (d : Fin 4 → Q4) (ν : Fin 4 → Fin 4) : Decidable (PrivCert α d ν) := by
  unfold PrivCert
  infer_instance

/-- The coarse path of the quaternion half-step, from the origin, translated. -/
lemma coarsePath_mul (α : Q4) (c : Q4 × Fin 4) :
    coarsePath (fun μ => mul α (e μ)) c =
      (pathLinks 0 (stair (mul α (e c.2)))).map fun l => (l.1 + mul α c.1, l.2) := by
  unfold coarsePath
  rw [lin_mul, show mul α c.1 = 0 + mul α c.1 by simp, pathLinks_add]
  simp

/-- **A certificate gives the private links of the quaternion half-step at every coarse site.** -/
def privateLinks_of_cert (α : Q4) (hα : normSq α ≠ 0) (d : Fin 4 → Q4) (ν : Fin 4 → Fin 4)
    (h : PrivCert α d ν) : PrivateLinks (fun μ => mul α (e μ)) where
  priv := fun c => (d c.2 + mul α c.1, ν c.2)
  once := fun c => by
    rw [coarsePath_mul]
    have hinj : Function.Injective fun l : Q4 × Fin 4 => (l.1 + mul α c.1, l.2) := by
      intro l l' hl
      simp only [Prod.mk.injEq, add_left_inj] at hl
      exact Prod.ext hl.1 hl.2
    rw [show (d c.2 + mul α c.1, ν c.2) = (fun l : Q4 × Fin 4 => (l.1 + mul α c.1, l.2)) (d c.2, ν c.2) from rfl,
      List.count_map_of_injective _ _ hinj]
    exact h.1 c.2
  only := fun c c' hne hmem => by
    rw [coarsePath_mul] at hmem
    obtain ⟨l, hl, hleq⟩ := List.mem_map.mp hmem
    simp only [Prod.mk.injEq] at hleq
    obtain ⟨h1, h2⟩ := hleq
    -- `α (c'.1 − c.1) = d − l.1`
    have hdiff : mul α (c'.1 - c.1) = d c.2 - l.1 := by
      rw [mul_sub']
      have : l.1 = d c.2 + mul α c.1 - mul α c'.1 := by rw [← h1]; abel
      rw [this]
      abel
    have hdiv : DivAll (normSq α) (mul (conj α) (d c.2 - l.1)) := by
      rw [← hdiff]
      exact divAll_of_mul α _
    obtain ⟨hμ, hd⟩ := h.2 c.2 c'.2 l hl h2 hdiv
    have hz : mul α (c'.1 - c.1) = 0 := by rw [hdiff, hd, sub_self]
    have hy : c'.1 - c.1 = 0 := by
      have h3 := congrArg (mul (conj α)) hz
      rw [conj_mul_mul'] at h3
      have h0 : mul (conj α) (0 : Q4) = scale (normSq α) 0 := by simp [mul, scale]
      rw [h0] at h3
      exact scale_cancel hα h3
    exact hne (Prod.ext (sub_eq_zero.mp hy) hμ)

/-- The four half-step sublattices of norm `3`: `1 + i + j`, `1 + i + k`, `1 + i − k`, `1 + i − j`. -/
def reps3 : Fin 4 → Q4 := ![(1, 1, 1, 0), (1, 1, 0, 1), (1, 1, 0, -1), (1, 1, -1, 0)]

/-- Their private links from the origin, direction by direction (found by search, checked by `cert3`). -/
def d3 : Fin 4 → Fin 4 → Q4 :=
  ![![(0, 0, 0, 0), (-1, 0, 0, 0), (-1, 0, 0, 0), (0, 0, 0, 0)],
    ![(0, 0, 0, 0), (-1, 0, 0, 0), (0, -1, 0, 0), (-1, 0, -1, 0)],
    ![(1, 0, 0, 0), (-1, 0, 0, 0), (0, 0, 0, 0), (1, 0, -1, 0)],
    ![(1, 0, 0, 0), (-1, 0, 0, 0), (1, 0, 0, 0), (0, -1, 0, 0)]]

def ν3 : Fin 4 → Fin 4 → Fin 4 := ![![0, 1, 2, 1], ![0, 1, 1, 2], ![1, 0, 1, 2], ![1, 0, 2, 1]]

lemma normSq_reps3 (s : Fin 4) : normSq (reps3 s) = 3 := by fin_cases s <;> decide

/-- **The four certificates.** -/
theorem cert3 (s : Fin 4) : PrivCert (reps3 s) (d3 s) (ν3 s) := by
  fin_cases s <;> decide

/-- **Each of the four half-steps of norm `3` carries the Haar product over the links of `ℤ⁴` to itself.** -/
theorem map_halfStep_three {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    (s : Fin 4) :
    (Measure.infinitePi fun _ : Q4 × Fin 4 => μ).map (halfStepF fun ν => mul (reps3 s) (e ν)) =
      Measure.infinitePi fun _ : Q4 × Fin 4 => μ :=
  map_halfStepF μ _ (privateLinks_of_cert (reps3 s) (by rw [normSq_reps3]; norm_num) (d3 s) (ν3 s) (cert3 s))

end YangMills.HalfBlock

/-! ### The member of `FieldFamily` at zero coupling -/

namespace YangMills

open MeasureTheory YangMills.HalfBlock

/-- **One class, four half-steps of norm `3`**: `ℤ⁴` under its four quaternion half-steps. -/
def oneClass3 : HalfStepFamily Unit where
  q := 3
  count := fun _ _ => 4
  mass := fun _ => 1
  mass_pos := fun _ => one_pos
  ward := fun _ => by simp
  balance := fun _ _ => rfl

/-- **A gauge field over `oneClass3` with its consistency proved.** The field is a gauge field on all the links of
`ℤ⁴`, its law at every depth is the Haar product (the Wilson law at `β = 0`), and its four half-steps are the
quaternion half-steps of norm `3`. -/
def haarField {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [μ.IsInvInvariant] :
    FieldFamily oneClass3 (fun _ : Unit => LinkField G) where
  μ := fun _ _ => Measure.infinitePi fun _ : Q4 × Fin 4 => μ
  prob := fun _ _ => inferInstance
  target := fun _ _ => ()
  count_eq := fun _ _ => by
    rw [Finset.filter_true_of_mem (fun _ _ => rfl), Finset.card_univ]
    rfl
  block := fun _ s => halfStepF fun ν => mul (reps3 s) (e ν)
  block_meas := fun _ s => measurable_halfStepF _
  consistent := fun _ _ s => map_halfStep_three μ s

/-- **The member for the submission's gauge groups**: a gauge field on all the links of `ℤ⁴` with values in
`G.El`, its law the Haar product `G.probHaar` over the links at every depth, blocked by the four half-steps of
norm `3`. -/
def haarField_gauge (G : YM.Gauge) : FieldFamily oneClass3 (fun _ : Unit => LinkField G.El) :=
  haarField G.probHaar

end YangMills
