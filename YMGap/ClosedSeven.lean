import YMGap.CoarseFano

/-!
# Every closed set of seven on the coarse loop is a Fano surface (2026-11-18)

## Where this comes from

Tom, 2026-11-18, on joining the coarse plaquette's Fano plane to the transfer kernel through `D`: "Yes, the D term".

`YMGap/SpatialClosedSet.lean` proves that through the potential `D` of the kernel (the plaquette couplings, in the
Haar kinetic law) a coarse plaquette of the half-step by `1 + i + j` moves at order seven or later: every closed
set on its loop has at least seven plaquettes (`seven_le_card`, by a kernel search `noClosed`), and a word moves
only through the closed sets (`integral_prod_mul_sub`, `abs_tilt_haar_sub_le`). So the term of order seven is a
sum over the closed sets of exactly seven plaquettes. `YMGap/CoarseFano.lean` shows that one of them, the surface
of `CoarseLoopPairs`, is the Fano plane. This file finds all of them.

## What is here

* `allClosed A cap n P`: the search of `noClosed`, collecting instead of refusing: the lists, found by completing
  `P` along deficient links, that have no deficient link. **`allClosed_complete`**: every set closed on `A` that
  contains `P` and has at most `P.length + n` plaquettes contains one of them.
* `closedSeven k`: the search on the coarse loop of the plane `k` to depth seven. `Searched7 k`, `searched7_0` …
  `searched7_5` (the kernel's): each list found is closed, has seven different plaquettes, one in each coordinate
  plane and two in the plane of projected area two (`CoarseFano.dbl`). `closedSeven_length`: two, two, three, five,
  two and five in the six planes.
* **`closed_seven_eq`**: every set of seven plaquettes closed on the coarse loop is one of them;
  `closedOn_closedSeven`: and each of them is closed.
* **`closedSeven_fano`**: each of them carries the thesis's Fano plane (`E8Names.thesisFano`) by the labelling of
  `CoarseFano`, lines built from the planes: the four three-dimensional sublattices and the three pairs of
  complementary planes with the extra plaquette.

* `allLinks`, `linkEnds`, `euler`, **`closedSeven_sphere`**: each of them, with the loop, is a sphere: every link lies
  on exactly two of the eight loops, and `V − E + F = 2`. The seven plaquettes are a disc bounded by the coarse loop,
  with seven independent plaquette holonomies.

So the closed sets through which `D` can move the coarse plaquette at the first order allowed are nineteen Fano
surfaces, all with the same incidence.

## What is not here

* **The coefficient.** That the term of order seven of the coarse plaquette's mean is
  `(−1/2)⁷ Σ_C ∏_{p ∈ C} t_p ∫ (φ(hol γ) − ∫φ) ∏_{p ∈ C} v_p` over these sets, with a remainder of order eight, is
  not proved here; nor that it is not zero (`SpatialClosedSet.lean`, "What is not here") (since:
  `SevenTerm.coarse_seven_term`, `SevenTerm.coarse_term_fano`; not zero: `SevenNonzero.coefficient_ne_zero_su`,
  `SevenNonzero.coefficient_ne_zero_su2`).
* The Haar kinetic law (zero temporal coupling) only, as in `SpatialClosedSet`; one half-step, `1 + i + j`.
* Nothing on `WordLossContraction`.
-/

set_option autoImplicit false

namespace YangMills.ClosedSeven

open YangMills.SpatialClosedSet

/-! ### The collecting search -/

/-- **The collecting search**: the completions of `P` along deficient links, to depth `n`, that have no deficient
link; pruned, as `noClosed` is, when the uncovered links are more than the remaining plaquettes can cover. -/
def allClosed (A : List Link) (cap : ℕ) : ℕ → List Face → List (List Face)
  | 0, P => if deficient A P = none then [P] else []
  | n + 1, P =>
    if cap * (n + 1) < (uncov A P).length then [] else
    match deficient A P with
    | none => [P]
    | some u => (around u).flatMap fun f => if inFaces f P then [] else allClosed A cap n (f :: P)

/-- **The search is complete**: every set closed on `A` that contains `P` and has at most `P.length + n`
plaquettes contains one of the lists it returns. -/
theorem allClosed_complete {A : List Link} (hA : A.Nodup) {cap : ℕ} (hcap : capOK A cap = true) :
    ∀ (n : ℕ) (P : List Face), P.Nodup → ∀ C : Finset Face, (∀ f ∈ P, f ∈ C) →
      (∀ u ∈ A, ∃ p ∈ C, u ∈ faceLinks p) →
      (∀ p ∈ C, ∀ u ∈ faceLinks p, u ∈ A ∨ ∃ q ∈ C, q ≠ p ∧ u ∈ faceLinks q) →
      C.card ≤ P.length + n → ∃ Q ∈ allClosed A cap n P, ∀ f ∈ Q, f ∈ C := by
  intro n
  induction n with
  | zero =>
    intro P hPn C hP hi hii hcard
    simp only [allClosed]
    by_cases hd : deficient A P = none
    · rw [if_pos hd]
      exact ⟨P, List.mem_singleton_self _, hP⟩
    · rw [if_neg hd]
      exfalso
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hd
      obtain ⟨f, _, hfP, hfC⟩ := exists_new_face hu hP hi hii
      have h1 := length_le_card (List.nodup_cons.mpr ⟨hfP, hPn⟩) (C := C) (by
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact hfC
        · exact hP g hg)
      rw [List.length_cons] at h1
      omega
  | succ n ih =>
    intro P hPn C hP hi hii hcard
    have h2 := uncov_length_le hA hcap hPn hP hi
    have hle : cap * (C.card - P.length) ≤ cap * (n + 1) := Nat.mul_le_mul_left _ (by omega)
    simp only [allClosed]
    rw [if_neg (not_lt.mpr (h2.trans hle))]
    cases hd : deficient A P with
    | none => exact ⟨P, List.mem_singleton_self _, hP⟩
    | some u =>
      obtain ⟨f, hfa, hfP, hfC⟩ := exists_new_face hd hP hi hii
      obtain ⟨Q, hQ, hQC⟩ := ih (f :: P) (List.nodup_cons.mpr ⟨hfP, hPn⟩) C (by
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact hfC
        · exact hP g hg) hi hii (by rw [List.length_cons]; omega)
      refine ⟨Q, ?_, hQC⟩
      have hin : inFaces f P = false := by
        cases h : inFaces f P
        · rfl
        · exact absurd (inFaces_iff.mp h) hfP
      exact List.mem_flatMap.mpr ⟨f, hfa, by simp [hin, hQ]⟩

/-! ### The closed sets of seven on the coarse loop -/

/-- The search on the coarse loop of the plane `k`, to depth seven. -/
def closedSeven (k : Fin 6) : List (List Face) :=
  allClosed ((coarseLoop k).map Prod.fst) (capOf k) 7 []

/-- The number of plaquettes of `L` in the plane `c`. -/
def planeCount (L : List Face) (c : Fin 6) : ℕ := (L.filter fun f => f.2 = c).length

/-- What the kernel checks of the search in the plane `k`. -/
def Searched7 (k : Fin 6) : Prop :=
  capOK ((coarseLoop k).map Prod.fst) (capOf k) = true ∧
    ∀ L ∈ closedSeven k, isClosed ((coarseLoop k).map Prod.fst) L = true ∧ L.Nodup ∧ L.length = 7 ∧
      ∀ c : Fin 6, planeCount L c = if c = CoarseFano.dbl k then 2 else 1

instance (k : Fin 6) : Decidable (Searched7 k) := by unfold Searched7; infer_instance

set_option maxRecDepth 1000000 in
lemma searched7_0 : Searched7 0 := by decide +kernel
set_option maxRecDepth 1000000 in
lemma searched7_1 : Searched7 1 := by decide +kernel
set_option maxRecDepth 1000000 in
lemma searched7_2 : Searched7 2 := by decide +kernel
set_option maxRecDepth 1000000 in
lemma searched7_3 : Searched7 3 := by decide +kernel
set_option maxRecDepth 1000000 in
lemma searched7_4 : Searched7 4 := by decide +kernel
set_option maxRecDepth 1000000 in
lemma searched7_5 : Searched7 5 := by decide +kernel

theorem searched7 : ∀ k : Fin 6, Searched7 k := by
  intro k
  fin_cases k
  · exact searched7_0
  · exact searched7_1
  · exact searched7_2
  · exact searched7_3
  · exact searched7_4
  · exact searched7_5

set_option maxRecDepth 1000000 in
/-- Two, two, three, five, two and five closed sets of seven in the six planes. -/
theorem closedSeven_length : ∀ k : Fin 6, (closedSeven k).length = ![2, 2, 3, 5, 2, 5] k := by
  decide +kernel

/-- Each set found is closed on the coarse loop. -/
theorem closedOn_closedSeven (k : Fin 6) {L : List Face} (hL : L ∈ closedSeven k) :
    ClosedOn faceWord (coarseLoop k) L.toFinset :=
  closedOn_of_isClosed ((searched7 k).2 L hL).1

/-- **Every set of seven fine plaquettes closed on the coarse loop is one the search found.** -/
theorem closed_seven_eq (k : Fin 6) (C : Finset Face) (h : ClosedOn faceWord (coarseLoop k) C)
    (h7 : C.card = 7) : ∃ L ∈ closedSeven k, L.toFinset = C := by
  have hs := searched7 k
  obtain ⟨Q, hQ, hQC⟩ := allClosed_complete (coarseLoop_nodup k) hs.1 7 [] List.nodup_nil C (by simp) h.1 h.2
    (by simp [h7])
  refine ⟨Q, hQ, ?_⟩
  obtain ⟨-, hnd, hlen, -⟩ := hs.2 Q hQ
  apply Finset.eq_of_subset_of_card_le (fun f hf => hQC f (List.mem_toFinset.mp hf))
  rw [h7, List.toFinset_card_of_nodup hnd, hlen]

/-! ### Each is a Fano surface -/

/-- The plane of the `i`-th plaquette of `L`. -/
def planeAt (L : List Face) (i : Fin 7) : Fin 6 := (L[i.val]!).2

/-- The extra plaquette of `L`: the second of the two in the plane `dbl k`. -/
def IsExtraAt (k : Fin 6) (L : List Face) (i : Fin 7) : Prop :=
  planeAt L i = CoarseFano.dbl k ∧ ∃ j : Fin 7, j < i ∧ planeAt L j = CoarseFano.dbl k

instance (k : Fin 6) (L : List Face) (i : Fin 7) : Decidable (IsExtraAt k L i) := by
  unfold IsExtraAt; infer_instance

/-- The Fano lines of `L` from its planes, as in `CoarseFano.surfaceLines`: the four three-dimensional sublattices,
and the three pairs of complementary planes with the extra plaquette. -/
def linesAt (k : Fin 6) (L : List Face) : List (List (Fin 7)) :=
  ((List.finRange 4).map fun m => (List.finRange 7).filter fun i =>
      !(decide (IsExtraAt k L i)) && !(CoarseFano.onAxis (planeAt L i) m)) ++
    [((0 : Fin 6), (5 : Fin 6)), (1, 4), (2, 3)].map fun cc => (List.finRange 7).filter fun i =>
      decide (IsExtraAt k L i) || (!(decide (IsExtraAt k L i)) && (planeAt L i == cc.1 || planeAt L i == cc.2))

/-- The labelling of `CoarseFano.label` on `L`. -/
def labelAt (k : Fin 6) (L : List Face) (i : Fin 7) : Fin 7 :=
  if IsExtraAt k L i then 0 else ![1, 3, 6, 5, 4, 2] (planeAt L i)

set_option maxRecDepth 1000000 in
/-- **Every closed set of seven on the coarse loop carries the thesis's Fano plane**: the labelling is a bijection
and takes its lines to the lines of `E8Names.thesisFano`. -/
theorem closedSeven_fano : ∀ k : Fin 6, ∀ L ∈ closedSeven k,
    ((List.finRange 7).map (labelAt k L)).Nodup ∧
      ((linesAt k L).map fun M => (M.map (labelAt k L)).insertionSort (· ≤ ·)).Perm E8Names.thesisFano := by
  decide +kernel

/-- **The closed sets of seven are Fano surfaces**: every set of seven plaquettes closed on the coarse loop is a
list the search found, and that list carries the thesis's Fano plane. -/
theorem closed_seven_fano (k : Fin 6) (C : Finset Face) (h : ClosedOn faceWord (coarseLoop k) C)
    (h7 : C.card = 7) : ∃ L ∈ closedSeven k, L.toFinset = C ∧
      ((linesAt k L).map fun M => (M.map (labelAt k L)).insertionSort (· ≤ ·)).Perm E8Names.thesisFano := by
  obtain ⟨L, hL, hLC⟩ := closed_seven_eq k C h h7
  exact ⟨L, hL, hLC, (closedSeven_fano k L hL).2⟩

/-! ### Each, with the loop, is a sphere -/

/-- The links of the loop and of the seven plaquettes of `L`, with repetition. -/
def allLinks (k : Fin 6) (L : List Face) : List Link := (coarseLoop k).map Prod.fst ++ L.flatMap faceLinks

/-- The two ends of a link. -/
def linkEnds (u : Link) : List HalfBlock.Q4 := [u.1, u.1 + HalfBlock.e u.2]

/-- The vertices, the edges and the eight faces (the seven plaquettes and the loop). -/
def euler (k : Fin 6) (L : List Face) : ℤ :=
  ((allLinks k L).dedup.flatMap linkEnds).dedup.length - (allLinks k L).dedup.length + 8

set_option maxRecDepth 1000000 in
/-- **Each closed set of seven, with the loop, is a sphere**: every link lies on exactly two of the eight loops (the
seven plaquettes and the coarse loop), and `V − E + F = 2`. So the plaquettes form a disc whose boundary is the
coarse loop, and its seven plaquette holonomies are independent (`E − V + 1 = 7` after a spanning tree). -/
theorem closedSeven_sphere : ∀ k : Fin 6, ∀ L ∈ closedSeven k,
    (∀ u ∈ allLinks k L, (allLinks k L).count u = 2) ∧ euler k L = 2 := by
  decide +kernel

end YangMills.ClosedSeven
