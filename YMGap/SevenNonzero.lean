import YMGap.SphereOrient
import YMGap.SphereValue
import YMGap.SevenTerm

/-!
# The coefficient of order seven is not zero (2026-11-18)

## Where this comes from

Tom, 2026-11-18: "Finish the coefficient"; then "now do SU(2)"; then "now do U(N)".

`YMGap/SevenTerm.lean`: through the potential `D` the coarse plaquette of `1 + i + j` moves first at order seven, with
coefficient `termA`, a sum over the closed sets of seven plaquettes, which are the nineteen Fano spheres
(`ClosedSeven`). `YMGap/SphereCerts.lean`, `SphereOrient.lean`, `SphereValue.lean`: each sphere, consistently oriented,
integrates to `d^{2−8}`, the complementary orientation too, and the centre kills the other orientations. This file
expands the real parts of the Wilson action and loop into orientations and puts the pieces together.

## What is here

The expansion.

* `val_flip`, **`hol_revW`**: the holonomy of the reversed word is the inverse; **`trW_revW`**: its trace is the
  conjugate.
* **`ret_hol_eq`**: `ret(hol w) = (tr w + tr w̄) / (2d)`, the real part of the normalised trace.
* **`prod_ret_eq`**: the product of the real parts of the traces of `n` words is `(1/(2d))ⁿ` times the sum over the
  `2ⁿ` orientations of the product of traces.
* `integral_list_sum`, `sum_two`, `mem_signs`, `ne_flipS`: the sum of integrals, a sum over a list vanishing off two
  of its members, and the signs.

One sphere, carried to any finite set of links by a map injective on its links.

* `revW_map`, `orientW_map`, `linkSet_orientW`, `netS_map`, `all_empty`, `signs_eight_nodup`, `mem_linkSet_of_net`.
* **`sphere_integral`**: for each of the nineteen surfaces, the eight words (seven plaquettes and the coarse loop)
  give `∫ ∏ ret(hol w) = 2 (1/(2d))⁸ (1/d)⁶`: of the `2⁸` orientations, the one found and its complement each run to
  `d^{2−8}` (`SphereCerts`, `SphereOrient`; twenty links, eight words, `V − E + F = 2`), and the centre kills every
  other (`SphereValue.integral_prodTr_eq_zero`, `ω² ≠ 1`).

Groups whose traces are real: `SU(2)`.

* `star_trace_fin_two`, **`star_trace_su2`**: a `2 × 2` unitary of determinant one has `A* = adj A`, so its trace is
  real.
* `trW_revW_self`, **`prodTr_orientW_self`**: with real traces every orientation of a system has the same product of
  traces; `prod_trW_div`.
* **`found_integral`**: the found orientation of each sphere integrates to `(1/d)⁶` for any group with
  `ScalarCommutant`, no centre.
* **`sphere_integral_self`**: with real traces, `ret = tr/d` and the sphere integrates to `(1/d)⁸ (1/d)⁶`: all `2⁸`
  orientations count, each `(1/d)⁶`, where with `ω² ≠ 1` only two do.

The coefficient in a finite region.

* `toRegion`, `restrictWord_eq_mapWord`, `toRegion_injOn`, `linkSet_sys_subset`: the region's words are the
  surface's words under one map, injective on the region.
* `integral_ret_eq_zero`: the centre makes the Haar mean of `ret` zero (`LetterCoupling.letter_zero_eq_zero`).
* `surfaceValue G = 2 (1/(2d))⁸ (1/d)⁶ > 0`; `selfValue G = (1/d)⁸ (1/d)⁶ > 0`, `(1/2)¹⁴` for `SU(2)`.
  `SphereValueIs G L k c`: every sphere of the plane `k`, carried into the region, has the value `c`;
  `sphereValueIs_center` (`c = surfaceValue`), `sphereValueIs_self` (`c = selfValue`).
* **`term_closed_of`**: with `v_p = price = 1 − ret` and `φ = ret` of mean zero, the price expands over the subsets;
  the proper subsets have fewer than seven plaquettes and give nothing (`integral_prod_mul_sub`); the whole set
  gives `(−1)⁷ · c`. `term_closed`: with the centre.
* **`coefficient_eq_of`**: `termA = −#(closed sets of seven) · c`; `coefficient_eq` (with the centre),
  **`coefficient_ne_zero_of`**, `coefficient_ne_zero`: it is not zero when the region holds one.
* `exists_central_su_sq`: `SU(N)`, `N ≥ 3`, holds `e^{2πi/N} · 1`, whose square is not one.
  **`coefficient_ne_zero_su`**: for `SU(N)`, `N ≥ 3`, no hypothesis left but the surface in the region.
* **`coarse_loop_seven_of`**: joined to `SevenTerm.coarse_seven_term`: the tilted mean of `ret` on the coarse loop
  is `(s/2)⁷ · #(closed sets) · c + O(s⁸)`; **`coarse_loop_seven_su`**: `c = 2 (1/(2N))⁸ (1/N)⁶`. It is positive at
  order seven for `s > 0`: the coarse plaquette of `1 + i + j` sees the Fano surfaces, one term each, and nothing at
  a lower order.
* `SU(2)`: `integral_ret_su2` (the centre `−1`), `sphereValueIs_su2`; **`coefficient_eq_su2`**:
  `termA = −(1/2)¹⁴ · #(closed sets)`; **`coefficient_ne_zero_su2`**; **`coarse_loop_seven_su2`**: the tilted mean
  is `(s/2)⁷ · #(closed sets) · (1/2)¹⁴ + O(s⁸)`.

* `U(N)`, every `N ≥ 1`: `exists_central_unitary_sq` (`i · 1`, `i² = −1`); **`coefficient_eq_u`**,
  **`coefficient_ne_zero_u`**, **`coarse_loop_seven_u`**: the value of `SU(N)`, `N ≥ 3`, `2 (1/(2N))⁸ (1/N)⁶`.

## What is not here

* Other gauge groups (any closed subgroup of `U(N)` is a `Gauge`): the results above need `ScalarCommutant`, the mean
  of `ret` zero, and either a central `ω` with `|ω| = 1`, `ω² ≠ 1` or real traces; no other group is checked here.
* The constant of `O(s⁸)` grows with the number of plaquettes of the region (`SevenTerm`); uniform in the volume in
  `YMGap/SevenUniform.lean`. The Haar kinetic law only (zero temporal coupling); one half-step.
* Nothing on the weak-coupling levels below their reference coupling, nor on `WordLossContraction`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.SevenNonzero

open MeasureTheory YM Function
open YangMills.LatticeLetter YangMills.SliceTensor YangMills.WordHolonomy YangMills.SphereFusion
  YangMills.SphereRun YangMills.SphereCerts YangMills.SphereOrient YangMills.SphereValue

variable (G : Gauge) {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
lemma val_flip (X : ι → G.El) (p : ι × Bool) : val G X (p.1, !p.2) = (val G X p)⁻¹ := by
  obtain ⟨u, s⟩ := p
  cases s <;> simp [val]

omit [DecidableEq ι] in
/-- **The holonomy of the reversed word is the inverse.** -/
lemma hol_revW (X : ι → G.El) : ∀ w : Word ι, hol G (revW w) X = (hol G w X)⁻¹
  | [] => by simp [revW, WordHalfStep.hol_nil]
  | p :: w => by
    have e : revW (p :: w) = revW w ++ [(p.1, !p.2)] := by simp [revW]
    rw [e, hol_append, hol_revW X w, WordHalfStep.hol_singleton, val_flip, hol_cons, mul_inv_rev]

omit [DecidableEq ι] in
/-- **The trace of the reversed word is the conjugate.** -/
lemma trW_revW (X : ι → G.El) (w : Word ι) : trW G (revW w) X = star (trW G w X) := by
  unfold trW
  rw [hol_revW, Gauge.mat_inv, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]

omit [DecidableEq ι] in
/-- **The real part of the normalised trace**: `ret(hol w) = (tr w + tr w̄) / (2d)`. -/
lemma ret_hol_eq (X : ι → G.El) (w : Word ι) :
    ((ret G (hol G w X) : ℝ) : ℂ) = (trW G w X + trW G (revW w) X) / (2 * (G.repDim : ℂ)) := by
  rw [trW_revW, ret_eq]
  unfold trW
  have hd : (G.repDim : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr G.dimPos.ne'
  have h2 : (G.mat (hol G w X)).trace + star (G.mat (hol G w X)).trace
      = (((2 * (G.mat (hol G w X)).trace.re : ℝ)) : ℂ) := by
    rw [Complex.star_def, Complex.add_conj]
  rw [h2]
  push_cast
  field_simp

omit [DecidableEq ι] in
/-- **The product of the real parts over the orientations**: for `n` words,
`∏ ret(hol w) = (1/(2d))ⁿ Σ_σ ∏ tr(σ-oriented words)`. -/
lemma prod_ret_eq (X : ι → G.El) : ∀ W : List (Word ι),
    (W.map fun w => ((ret G (hol G w X) : ℝ) : ℂ)).prod
      = (1 / (2 * (G.repDim : ℂ))) ^ W.length * ((signs W.length).map fun σ => prodTr G (orientW σ W) X).sum
  | [] => by simp [signs, orientW, prodTr]
  | w :: W => by
    rw [List.map_cons, List.prod_cons, prod_ret_eq X W, ret_hol_eq]
    have hflat : ∀ (l : List (List Bool)),
        ((l.flatMap fun σ => [true :: σ, false :: σ]).map fun σ => prodTr G (orientW σ (w :: W)) X).sum
          = (trW G w X + trW G (revW w) X) * (l.map fun σ => prodTr G (orientW σ W) X).sum := by
      intro l
      induction l with
      | nil => simp
      | cons σ l ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons,
          List.map_nil, List.sum_nil, add_zero]
        simp only [orientW, List.zipWith_cons_cons, if_true, Bool.false_eq_true, if_false, prodTr,
          List.map_cons, List.prod_cons]
        ring
    simp only [List.length_cons, signs]
    rw [hflat]
    ring

omit [DecidableEq ι] in
lemma integral_list_sum [Fintype ι] {α : Type*} (l : List α) (f : α → (ι → G.El) → ℂ)
    (hf : ∀ a, Continuous (f a)) :
    ∫ X, (l.map fun a => f a X).sum ∂(law G ι) = (l.map fun a => ∫ X, f a X ∂(law G ι)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have hc : Continuous fun X => (l.map fun a => f a X).sum := continuous_list_sum l fun a _ => hf a
    rw [integral_add ((hf a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), ih]

omit G in
/-- A sum over a list without repetition that vanishes off two of its members. -/
lemma sum_two {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup) {a b : α} (ha : a ∈ l) (hb : b ∈ l)
    (hab : a ≠ b) (f : α → ℂ) (hf : ∀ c ∈ l, c ≠ a → c ≠ b → f c = 0) : (l.map f).sum = f a + f b := by
  have p1 := List.perm_cons_erase ha
  have hb' : b ∈ l.erase a := (List.mem_erase_of_ne (Ne.symm hab)).mpr hb
  have p2 := List.perm_cons_erase hb'
  have hz : ∀ c ∈ (l.erase a).erase b, f c = 0 := by
    intro c hc
    have hc1 : c ∈ l.erase a := List.mem_of_mem_erase hc
    have hcb : c ≠ b := fun h => by
      subst h
      exact (List.Nodup.not_mem_erase (hl.erase a)) hc
    have hca : c ≠ a := fun h => by
      subst h
      exact (List.Nodup.not_mem_erase hl) hc1
    exact hf c (List.mem_of_mem_erase hc1) hca hcb
  rw [(p1.map f).sum_eq, List.map_cons, List.sum_cons, (p2.map f).sum_eq, List.map_cons, List.sum_cons]
  have h0 : (((l.erase a).erase b).map f).sum = 0 := by
    rw [List.sum_eq_zero]
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact hz c hc
  rw [h0, add_zero]

omit G in
lemma mem_signs : ∀ (n : ℕ) (σ : List Bool), σ.length = n → σ ∈ signs n
  | 0, [], _ => by simp [signs]
  | n + 1, b :: σ, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [signs, List.mem_flatMap]
    refine ⟨σ, mem_signs n σ h, ?_⟩
    cases b <;> simp

omit G in
lemma ne_flipS {σ : List Bool} (h : σ ≠ []) : σ ≠ flipS σ := by
  intro e
  obtain ⟨b, τ, rfl⟩ := List.exists_cons_of_ne_nil h
  simp only [flipS, List.map_cons, List.cons.injEq] at e
  cases b <;> simp at e

/-! ### One sphere, on any finite set of links -/

section sphere

variable {κ : Type*} [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
lemma revW_map (m : κ → ι) (w : Word κ) : revW (mapWord m w) = mapWord m (revW w) := by
  simp [revW, mapWord, List.map_reverse]

omit [DecidableEq ι] [DecidableEq κ] in
lemma orientW_map (m : κ → ι) : ∀ (σ : List Bool) (S : List (Word κ)),
    orientW σ (S.map (mapWord m)) = (orientW σ S).map (mapWord m)
  | [], _ => by simp [orientW]
  | _ :: _, [] => by simp [orientW]
  | b :: σ, w :: S => by
    have ih := orientW_map m σ S
    simp only [orientW] at ih ⊢
    simp only [List.map_cons, List.zipWith_cons_cons, ih]
    cases b <;> simp [revW_map]

omit [DecidableEq κ] in
lemma linkSet_orientW : ∀ (σ : List Bool) (S : List (Word κ)), linkSet (orientW σ S) ⊆ linkSet S
  | [], _ => by simp [orientW, linkSet]
  | _ :: _, [] => by simp [orientW, linkSet]
  | b :: σ, w :: S => by
    rintro u ⟨v, hv, p, hp, rfl⟩
    simp only [orientW, List.zipWith_cons_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · cases b
      · simp only [Bool.false_eq_true, if_false, revW, List.mem_map, List.mem_reverse] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        exact ⟨w, List.mem_cons_self .., q, hq, rfl⟩
      · exact ⟨w, List.mem_cons_self .., p, by simpa using hp, rfl⟩
    · obtain ⟨v', hv', q, hq, e⟩ := linkSet_orientW σ S (show p.1 ∈ linkSet (orientW σ S) from
        ⟨v, by simpa [orientW] using hv, p, hp, rfl⟩)
      exact ⟨v', List.mem_cons_of_mem _ hv', q, hq, e⟩

omit [DecidableEq ι] [DecidableEq κ] in
lemma all_empty {T : List (Word κ)} (h : T.all (·.isEmpty) = true) : T = List.replicate T.length [] := by
  rw [List.eq_replicate_iff]
  refine ⟨rfl, fun b hb => ?_⟩
  have h1 := List.all_eq_true.mp h b hb
  simpa using h1

lemma netS_map [Fintype ι] (m : κ → ι) (S : List (Word κ)) (e : κ) (he : e ∈ linkSet S)
    (hinj : Set.InjOn m (linkSet S)) : netS (m e) (S.map (mapWord m)) = netSys e S := by
  unfold netS netSys
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro w hw
  simp only [Function.comp, net, netW, mapWord, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  simp only [Function.comp]
  have hiff : m p.1 = m e ↔ p.1 = e :=
    ⟨fun h => hinj (mem_linkSet hw hp) he h, fun h => by rw [h]⟩
  by_cases h : p.1 = e
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

set_option maxRecDepth 100000 in
theorem signs_eight_nodup : (signs 8).Nodup := by decide +kernel

omit [DecidableEq ι] in
lemma mem_linkSet_of_net {e : κ} {S : List (Word κ)} (h : netSys e S ≠ 0) : e ∈ linkSet S := by
  by_contra hn
  apply h
  unfold netSys netW
  rw [List.sum_eq_zero]
  intro x hx
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
  rw [List.sum_eq_zero]
  intro y hy
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
  rw [if_neg]
  intro hpe
  exact hn ⟨w, hw, p, hp, hpe⟩

/-- **One Fano sphere, carried to a finite set of links**: the product of the real parts of its eight traces
integrates to `2 (1/(2d))⁸ (1/d)⁶`, when the image of the group contains a scalar `ω` with `ω² ≠ 1`. -/
theorem sphere_integral [Fintype ι] (hirr : ScalarCommutant G) {z : G.El} {ω : ℂ}
    (hz : G.mat z = ω • (1 : G.Mat)) (hω : ‖ω‖ = 1) (hω2 : ω ^ 2 ≠ 1)
    (k : Fin 6) (Lst : List SpatialClosedSet.Face) (hL : Lst ∈ ClosedSeven.closedSeven k) (m : SpatialClosedSet.Link → ι)
    (hinj : Set.InjOn m (linkSet (sys k Lst))) :
    ∫ X, (((sys k Lst).map (mapWord m)).map fun w => ((ret G (hol G w X) : ℝ) : ℂ)).prod ∂(law G ι)
      = 2 * (1 / (2 * (G.repDim : ℂ))) ^ 8 * (1 / (G.repDim : ℂ)) ^ 6 := by
  obtain ⟨hc, hcert⟩ := SphereCerts.sphere_certs k Lst hL
  obtain ⟨hlen, hσlen, hflip, hall⟩ := sphere_orients k Lst hL
  set S := sys k Lst with hS
  set σ₀ := orientOf S with hσ₀
  have hW : ((S.map (mapWord m)).length) = 8 := by rw [List.length_map, hlen]
  simp_rw [prod_ret_eq G _ (S.map (mapWord m)), hW]
  rw [integral_const_mul, integral_list_sum G _ _ (fun σ => continuous_prodTr G _)]
  simp_rw [orientW_map m]
  -- the value of an orientation with a run
  have hval : ∀ (τ : List Bool) (sts : List (SphereRun.Step SpatialClosedSet.Link)) (T : List (Word SpatialClosedSet.Link)),
      Chain (orientW τ S) sts T → T.all (·.isEmpty) = true → links sts = T.length + 6 →
      ∫ X, prodTr G ((orientW τ S).map (mapWord m)) X ∂(law G ι) = (1 / (G.repDim : ℂ)) ^ 6 := by
    intro τ sts T hch hT hl
    have hT' := all_empty hT
    rw [hT'] at hch
    rw [value_map G hirr m _ sts T.length (hinj.mono (linkSet_orientW τ S)) hch, hl, pow_add]
    have hd : (G.repDim : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr G.dimPos.ne'
    rw [show (1 / (G.repDim : ℂ)) ^ T.length * (1 / (G.repDim : ℂ)) ^ 6 * (G.repDim : ℂ) ^ T.length
        = ((1 / (G.repDim : ℂ)) * G.repDim) ^ T.length * (1 / (G.repDim : ℂ)) ^ 6 by ring,
      one_div, inv_mul_cancel₀ hd, one_pow, one_mul]
  have h0 : σ₀ ≠ [] := by intro h; rw [h] at hσlen; simp at hσlen
  have hmem₀ : σ₀ ∈ signs 8 := mem_signs 8 σ₀ hσlen
  have hmem₁ : flipS σ₀ ∈ signs 8 := mem_signs 8 _ (by simp [flipS, hσlen])
  rw [sum_two signs_eight_nodup hmem₀ hmem₁ (ne_flipS h0) _ ?zero]
  · have v0 : ∫ X, prodTr G ((orientW σ₀ S).map (mapWord m)) X ∂(law G ι) = (1 / (G.repDim : ℂ)) ^ 6 := by
      unfold SphereCerts.cert at hcert
      revert hcert
      cases autoRun (oriented k Lst) (allLinksOf (oriented k Lst)) with
      | none => intro h; exact h.elim
      | some p => intro h; exact hval σ₀ p.1 p.2 h.1 h.2.1 h.2.2
    have v1 : ∫ X, prodTr G ((orientW (flipS σ₀) S).map (mapWord m)) X ∂(law G ι) = (1 / (G.repDim : ℂ)) ^ 6 := by
      unfold certFlip at hflip
      revert hflip
      cases autoRun (orientW (flipS (orientOf (sys k Lst))) (sys k Lst))
          (allLinksOf (orientW (flipS (orientOf (sys k Lst))) (sys k Lst))) with
      | none => intro h; exact h.elim
      | some p => intro h; exact hval (flipS σ₀) p.1 p.2 h.1 h.2.1 h.2.2
    rw [v0, v1]
    ring
  case zero =>
    intro σ hσ h1 h2
    rcases hall σ hσ with (h | h) | ⟨e, he, hn⟩
    · exact absurd h h1
    · exact absurd h h2
    · have hne : netSys e (orientW σ S) ≠ 0 := by rcases hn with h | h <;> rw [h] <;> norm_num
      have heS : e ∈ linkSet (orientW σ S) := mem_linkSet_of_net hne
      have hinj' := hinj.mono (linkSet_orientW σ S)
      apply integral_prodTr_eq_zero hz hω (m e)
      rw [netS_map m _ e heS hinj']
      have hω0 : ω ≠ 0 := by intro h; rw [h, norm_zero] at hω; exact zero_ne_one hω
      rcases hn with h | h <;> rw [h]
      · rw [show ((2 : ℤ)) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
        exact hω2
      · rw [zpow_neg, show ((2 : ℤ)) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
        exact inv_ne_one.mpr hω2

end sphere

/-! ### Groups whose traces are real: `SU(2)` -/

/-- **A `2 × 2` matrix of determinant one with `A* A = 1` has a real trace**: `A* = adj A`, whose trace is `tr A`. -/
lemma star_trace_fin_two {A : Matrix (Fin 2) (Fin 2) ℂ} (hdet : A.det = 1) (hA : star A * A = 1) :
    star A.trace = A.trace := by
  have hinv : star A = A.adjugate := by
    calc star A = star A * (A * A.adjugate) := by rw [Matrix.mul_adjugate, hdet, one_smul, Matrix.mul_one]
      _ = (star A * A) * A.adjugate := by rw [Matrix.mul_assoc]
      _ = A.adjugate := by rw [hA, Matrix.one_mul]
  rw [← Matrix.trace_conjTranspose, ← Matrix.star_eq_conjTranspose, hinv, Matrix.adjugate_fin_two,
    Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp
  ring

/-- **The traces of `SU(2)` are real.** -/
lemma star_trace_su2 (g : (SpecialUnitary.suGauge 1).El) :
    star ((SpecialUnitary.suGauge 1).mat g).trace = ((SpecialUnitary.suGauge 1).mat g).trace :=
  star_trace_fin_two (A := (SpecialUnitary.suGauge 1).mat g) ((SpecialUnitary.mem_suSubgroup 1 g.1).mp g.2)
    ((SpecialUnitary.suGauge 1).mat_star_mul g)

omit [DecidableEq ι] in
/-- With real traces, the reversed word has the same trace. -/
lemma trW_revW_self (hself : ∀ g : G.El, star (G.mat g).trace = (G.mat g).trace) (X : ι → G.El) (w : Word ι) :
    trW G (revW w) X = trW G w X := by
  rw [trW_revW]
  unfold trW
  exact hself _

omit [DecidableEq ι] in
/-- **With real traces, every orientation has the same product of traces.** -/
lemma prodTr_orientW_self (hself : ∀ g : G.El, star (G.mat g).trace = (G.mat g).trace) (X : ι → G.El) :
    ∀ (σ : List Bool) (W : List (Word ι)), σ.length = W.length → prodTr G (orientW σ W) X = prodTr G W X
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | b :: σ, w :: W, h => by
    have ih := prodTr_orientW_self hself X σ W (by simpa using h)
    simp only [orientW, prodTr] at ih ⊢
    rw [List.zipWith_cons_cons, List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons]
    cases b
    · simp only [Bool.false_eq_true, if_false]
      rw [trW_revW_self G hself]
    · simp only [if_true]

omit [DecidableEq ι] in
lemma prod_trW_div (X : ι → G.El) : ∀ W : List (Word ι),
    (W.map fun w => trW G w X / (G.repDim : ℂ)).prod = (1 / (G.repDim : ℂ)) ^ W.length * prodTr G W X
  | [] => by simp [prodTr]
  | w :: W => by
    rw [List.map_cons, List.prod_cons, prod_trW_div X W]
    simp only [prodTr, List.map_cons, List.prod_cons, List.length_cons]
    ring

/-- **The found orientation of a Fano sphere**, carried to a finite set of links, integrates to `(1/d)⁶`, for any
group with `ScalarCommutant` (the run of `SphereCerts`; no centre). -/
theorem found_integral [Fintype ι] (hirr : ScalarCommutant G) (k : Fin 6) (Lst : List SpatialClosedSet.Face)
    (hL : Lst ∈ ClosedSeven.closedSeven k) (m : SpatialClosedSet.Link → ι)
    (hinj : Set.InjOn m (linkSet (sys k Lst))) :
    ∫ X, prodTr G ((orientW (orientOf (sys k Lst)) (sys k Lst)).map (mapWord m)) X ∂(law G ι)
      = (1 / (G.repDim : ℂ)) ^ 6 := by
  obtain ⟨-, hcert⟩ := SphereCerts.sphere_certs k Lst hL
  show ∫ X, prodTr G ((oriented k Lst).map (mapWord m)) X ∂(law G ι) = _
  unfold SphereCerts.cert at hcert
  revert hcert
  cases autoRun (oriented k Lst) (allLinksOf (oriented k Lst)) with
  | none => intro h; exact h.elim
  | some p =>
    intro h
    obtain ⟨hch, hT, hl⟩ := h
    rw [all_empty hT] at hch
    rw [value_map G hirr m (oriented k Lst) p.1 p.2.length
      (hinj.mono (linkSet_orientW (orientOf (sys k Lst)) (sys k Lst))) hch, hl, pow_add]
    have hd : (G.repDim : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr G.dimPos.ne'
    rw [show (1 / (G.repDim : ℂ)) ^ p.2.length * (1 / (G.repDim : ℂ)) ^ 6 * (G.repDim : ℂ) ^ p.2.length
        = ((1 / (G.repDim : ℂ)) * G.repDim) ^ p.2.length * (1 / (G.repDim : ℂ)) ^ 6 by ring,
      one_div, inv_mul_cancel₀ hd, one_pow, one_mul]

/-- **One Fano sphere for a group whose traces are real** (`SU(2)`): every orientation has the same trace, so the
eight real parts are `tr/d`, and the sphere integrates to `(1/d)⁸ (1/d)⁶`, with no centre. -/
theorem sphere_integral_self [Fintype ι] (hirr : ScalarCommutant G)
    (hself : ∀ g : G.El, star (G.mat g).trace = (G.mat g).trace)
    (k : Fin 6) (Lst : List SpatialClosedSet.Face) (hL : Lst ∈ ClosedSeven.closedSeven k)
    (m : SpatialClosedSet.Link → ι) (hinj : Set.InjOn m (linkSet (sys k Lst))) :
    ∫ X, (((sys k Lst).map (mapWord m)).map fun w => ((ret G (hol G w X) : ℝ) : ℂ)).prod ∂(law G ι)
      = (1 / (G.repDim : ℂ)) ^ 8 * (1 / (G.repDim : ℂ)) ^ 6 := by
  obtain ⟨hlen, hσlen, -, -⟩ := sphere_orients k Lst hL
  have hd : (G.repDim : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr G.dimPos.ne'
  have hpt : ∀ X : ι → G.El, (((sys k Lst).map (mapWord m)).map fun w => ((ret G (hol G w X) : ℝ) : ℂ)).prod
      = (1 / (G.repDim : ℂ)) ^ 8
        * prodTr G ((orientW (orientOf (sys k Lst)) (sys k Lst)).map (mapWord m)) X := by
    intro X
    have e1 : ∀ w : Word ι, ((ret G (hol G w X) : ℝ) : ℂ) = trW G w X / (G.repDim : ℂ) := fun w => by
      rw [ret_hol_eq, trW_revW_self G hself]
      field_simp
      ring
    simp_rw [e1]
    rw [prod_trW_div, List.length_map, hlen, ← orientW_map m,
      prodTr_orientW_self G hself X _ _ (by rw [List.length_map, hlen, hσlen])]
  simp_rw [hpt]
  rw [integral_const_mul, found_integral G hirr k Lst hL m hinj]

/-! ### The coarse loop in a finite region: the coefficient -/

section region

open YangMills.SpatialClosedSet YangMills.SevenTerm

variable (L : Finset Link) (F : Finset Face) (hF : ∀ f ∈ F, ∀ r ∈ faceWord f, r.1 ∈ L)

/-- The links of `ℤ⁴` into the region, with a default for those outside it. -/
def toRegion {u₀ : Link} (h₀ : u₀ ∈ L) (u : Link) : {u : Link // u ∈ L} :=
  if h : u ∈ L then ⟨u, h⟩ else ⟨u₀, h₀⟩

lemma restrictWord_eq_mapWord {u₀ : Link} (h₀ : u₀ ∈ L) (γ : List (Link × Bool)) (h : ∀ r ∈ γ, r.1 ∈ L) :
    restrictWord L γ h = mapWord (toRegion L h₀) γ := by
  induction γ with
  | nil => rfl
  | cons r γ ih =>
    have h' : ∀ r' ∈ γ, r'.1 ∈ L := fun r' hr' => h r' (List.mem_cons_of_mem _ hr')
    have e1 := ih h'
    simp only [restrictWord, mapWord] at e1 ⊢
    rw [List.pmap_cons, List.map_cons, e1]
    simp [toRegion, h r List.mem_cons_self]

lemma toRegion_injOn {u₀ : Link} (h₀ : u₀ ∈ L) : Set.InjOn (toRegion L h₀) (L : Set Link) := by
  intro u hu v hv huv
  simp only [Finset.mem_coe] at hu hv
  simp only [toRegion, dif_pos hu, dif_pos hv, Subtype.mk.injEq] at huv
  exact huv

include hF in
lemma linkSet_sys_subset (k : Fin 6) (Lst : List Face) (hLF : ∀ f ∈ Lst, f ∈ F)
    (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) : linkSet (sys k Lst) ⊆ (L : Set Link) := by
  rintro u ⟨w, hw, p, hp, rfl⟩
  simp only [sys, List.mem_append, List.mem_map, List.mem_singleton] at hw
  rcases hw with ⟨f, hf, rfl⟩ | rfl
  · exact Finset.mem_coe.mpr (hF f (hLF f hf) p hp)
  · exact Finset.mem_coe.mpr (hk p hp)

/-- **The Haar mean of `ret` is zero** when the image holds a scalar `ω · 1` with `ω ≠ 1` (`letter 0 = 0`). -/
lemma integral_ret_eq_zero (G : Gauge) {z : G.El} {ω : ℂ} (hz : G.mat z = ω • (1 : G.Mat)) (hω1 : ω ≠ 1) :
    ∫ g, ret G g ∂G.probHaar = 0 := by
  rw [← letter_zero]
  exact LetterCoupling.letter_zero_eq_zero G hz hω1

lemma ne_one_of_sq_ne_one {ω : ℂ} (hω2 : ω ^ 2 ≠ 1) : ω ≠ 1 := fun h => hω2 (by rw [h, one_pow])

/-- The value of one Fano surface's term: `2 (1/(2d))⁸ (1/d)⁶`. -/
def surfaceValue (G : Gauge) : ℝ := 2 * (1 / (2 * (G.repDim : ℝ))) ^ 8 * (1 / (G.repDim : ℝ)) ^ 6

lemma surfaceValue_pos (G : Gauge) : 0 < surfaceValue G := by
  unfold surfaceValue
  have hd : (0 : ℝ) < G.repDim := Nat.cast_pos.mpr G.dimPos
  positivity

/-- The value of one Fano surface's term for a group whose traces are real: `(1/d)⁸ (1/d)⁶`. -/
def selfValue (G : Gauge) : ℝ := (1 / (G.repDim : ℝ)) ^ 8 * (1 / (G.repDim : ℝ)) ^ 6

lemma selfValue_pos (G : Gauge) : 0 < selfValue G := by
  unfold selfValue
  have hd : (0 : ℝ) < G.repDim := Nat.cast_pos.mpr G.dimPos
  positivity

lemma selfValue_su2 : selfValue (SpecialUnitary.suGauge 1) = (1 / 2) ^ 14 := by
  unfold selfValue
  norm_num [Gauge.repDim, SpecialUnitary.suGauge]

/-- Every Fano sphere of the plane `k`, carried into the region by a map injective on its links, has the value `c`. -/
def SphereValueIs (k : Fin 6) (c : ℝ) : Prop :=
  ∀ Lst ∈ ClosedSeven.closedSeven k, ∀ m : Link → {u : Link // u ∈ L}, Set.InjOn m (linkSet (sys k Lst)) →
    ∫ X, (((sys k Lst).map (mapWord m)).map fun w => ((ret G (hol G w X) : ℝ) : ℂ)).prod
      ∂(law G {u : Link // u ∈ L}) = (c : ℂ)

/-- With a central `ω`, `|ω| = 1`, `ω² ≠ 1` (`SU(N)`, `N ≥ 3`): the value is `2 (1/(2d))⁸ (1/d)⁶`. -/
lemma sphereValueIs_center (hirr : ScalarCommutant G) {z : G.El} {ω : ℂ} (hz : G.mat z = ω • (1 : G.Mat))
    (hω : ‖ω‖ = 1) (hω2 : ω ^ 2 ≠ 1) (k : Fin 6) : SphereValueIs G L k (surfaceValue G) := by
  intro Lst hLst m hinj
  rw [sphere_integral G hirr hz hω hω2 k Lst hLst m hinj]
  unfold surfaceValue
  push_cast
  ring

/-- With real traces (`SU(2)`): the value is `(1/d)⁸ (1/d)⁶`. -/
lemma sphereValueIs_self (hirr : ScalarCommutant G) (hself : ∀ g : G.El, star (G.mat g).trace = (G.mat g).trace)
    (k : Fin 6) : SphereValueIs G L k (selfValue G) := by
  intro Lst hLst m hinj
  rw [sphere_integral_self G hirr hself k Lst hLst m hinj]
  unfold selfValue
  push_cast
  ring

/-- **The term of one closed set of seven.** With the Wilson potential `v_p = price` on every plaquette, the loop
observable `φ = ret` of mean zero, and every Fano sphere of value `c`: every closed set of seven plaquettes of the
region contributes `−c` to `termA`. -/
theorem term_closed_of (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) (c : ℝ) (hsph : SphereValueIs G L k c)
    (hret : ∫ g, ret G g ∂G.probHaar = 0) (S : Finset {f : Face // f ∈ F}) (hS7 : S.card = 7)
    (hcl : ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S) :
    ∫ Y, (∏ p ∈ S, G.price (hol G (regionWord L F hF p) Y))
        * (ret G (hol G (restrictWord L (coarseLoop k) hk) Y) - ∫ y, ret G y ∂G.probHaar)
        ∂(law G {u : Link // u ∈ L}) = -c := by
  classical
  -- the surface in `ℤ⁴`
  have hZ := closedOn_region L F hF hk S hcl
  obtain ⟨Lst, hLst, hLeq⟩ := ClosedSeven.closed_seven_eq k _ hZ (by rw [Finset.card_map, hS7])
  have hnd : Lst.Nodup := ((ClosedSeven.searched7 k).2 Lst hLst).2.1
  have hLF : ∀ f ∈ Lst, f ∈ F := by
    intro f hf
    have : f ∈ S.map (Function.Embedding.subtype _) := by rw [← hLeq]; exact List.mem_toFinset.mpr hf
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp this
    exact p.2
  obtain ⟨r₀, hr₀⟩ : ∃ r, r ∈ coarseLoop k := List.exists_mem_of_ne_nil _ (by
    intro h; have := coarseLoop_length k; rw [h] at this; split_ifs at this)
  have h₀ := hk r₀ hr₀
  set m := toRegion L h₀ with hm
  have hinj : Set.InjOn m (linkSet (sys k Lst)) :=
    (toRegion_injOn L h₀).mono (linkSet_sys_subset L F hF k Lst hLF hk)
  rw [hret]
  simp only [sub_zero]
  -- expand the price over the subsets
  have hprice : ∀ Y : {u : Link // u ∈ L} → G.El, (∏ p ∈ S, G.price (hol G (regionWord L F hF p) Y))
      = ∑ T ∈ S.powerset, ∏ p ∈ T, -ret G (hol G (regionWord L F hF p) Y) := by
    intro Y
    have e := Finset.prod_add (fun p => -ret G (hol G (regionWord L F hF p) Y)) (fun _ => (1 : ℝ)) S
    simp only [Finset.prod_const_one, mul_one] at e
    rw [← e]
    refine Finset.prod_congr rfl fun p _ => ?_
    simp [ret]
  simp_rw [hprice, Finset.sum_mul]
  have hcont : ∀ T : Finset {f : Face // f ∈ F}, Continuous fun Y : {u : Link // u ∈ L} → G.El =>
      (∏ p ∈ T, -ret G (hol G (regionWord L F hF p) Y)) * ret G (hol G (restrictWord L (coarseLoop k) hk) Y) :=
    fun T => (continuous_finsetProd _ fun p _ => ((continuous_ret G).comp (continuous_hol G _)).neg).mul
      ((continuous_ret G).comp (continuous_hol G _))
  rw [integral_finsetSum _ fun T _ => integrable_compact _ (hcont T)]
  rw [Finset.sum_eq_single S]
  · -- the term of the whole set
    have hneg : ∀ Y, (∏ p ∈ S, -ret G (hol G (regionWord L F hF p) Y))
        = (-1) ^ 7 * ∏ p ∈ S, ret G (hol G (regionWord L F hF p) Y) := by
      intro Y
      rw [Finset.prod_neg, hS7]
    simp_rw [hneg, mul_assoc]
    rw [integral_const_mul]
    -- the product over the set as the product over the list of the surface
    have hlist : ∀ Y : {u : Link // u ∈ L} → G.El,
        (∏ p ∈ S, ret G (hol G (regionWord L F hF p) Y)) * ret G (hol G (restrictWord L (coarseLoop k) hk) Y)
          = (((sys k Lst).map (mapWord m)).map fun w => ret G (hol G w Y)).prod := by
      intro Y
      have e1 : ∀ p : {f : Face // f ∈ F}, regionWord L F hF p = mapWord m (faceWord p.1) := fun p =>
        restrictWord_eq_mapWord L h₀ _ _
      simp_rw [e1]
      rw [show (∏ p ∈ S, ret G (hol G (mapWord m (faceWord p.1)) Y))
          = ∏ f ∈ S.map (Function.Embedding.subtype _), ret G (hol G (mapWord m (faceWord f)) Y) by
        rw [Finset.prod_map]; rfl, ← hLeq, List.prod_toFinset _ hnd, restrictWord_eq_mapWord L h₀]
      simp [sys, List.map_append, List.prod_append, List.map_map, hm, Function.comp_def]
    simp_rw [hlist]
    have hc := hsph Lst hLst m hinj
    have hc2 : ∫ Y, (((sys k Lst).map (mapWord m)).map fun w => ret G (hol G w Y)).prod
        ∂(law G {u : Link // u ∈ L}) = c := by
      apply Complex.ofReal_injective
      rw [← integral_complex_ofReal]
      have e : ∀ Y : {u : Link // u ∈ L} → G.El,
          (((((sys k Lst).map (mapWord m)).map fun w => ret G (hol G w Y)).prod : ℝ) : ℂ)
            = (((sys k Lst).map (mapWord m)).map fun w => ((ret G (hol G w Y) : ℝ) : ℂ)).prod := fun Y => by
        exact (map_list_prod Complex.ofRealHom _).trans (by rw [List.map_map]; rfl)
      simp_rw [e]
      rw [hc]
    rw [hc2]
    ring
  · -- the proper subsets give nothing
    intro T hT hTS
    have hTsub : T ⊆ S := Finset.mem_powerset.mp hT
    have hTlt : T.card < 7 := by
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTsub, hTS⟩)
      omega
    have h0 := integral_prod_mul_sub G (regionWord L F hF) (regionWord_nodup L F hF)
      (fun _ y => -ret G y) (fun _ => (continuous_ret G).neg) (continuous_ret G) _
      (restrictWord_nodup L hk (coarseLoop_nodup k)) T fun C hC hclC => by
        have h1 := seven_le_card_region L F hF k hk C hclC
        have h2 := Finset.card_le_card hC
        omega
    simpa [hret] using h0
  · intro h
    exact absurd (Finset.mem_powerset.mpr (le_refl S)) h

/-- **The term of one closed set of seven**, with a scalar `ω` with `|ω| = 1`, `ω² ≠ 1` in the image: `−2 (1/(2d))⁸
(1/d)⁶`. -/
theorem term_closed (hirr : ScalarCommutant G) {z : G.El} {ω : ℂ} (hz : G.mat z = ω • (1 : G.Mat))
    (hω : ‖ω‖ = 1) (hω2 : ω ^ 2 ≠ 1)
    (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) (S : Finset {f : Face // f ∈ F}) (hS7 : S.card = 7)
    (hcl : ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S) :
    ∫ Y, (∏ p ∈ S, G.price (hol G (regionWord L F hF p) Y))
        * (ret G (hol G (restrictWord L (coarseLoop k) hk) Y) - ∫ y, ret G y ∂G.probHaar)
        ∂(law G {u : Link // u ∈ L}) = -surfaceValue G :=
  term_closed_of G L F hF k hk _ (sphereValueIs_center G L hirr hz hω hω2 k)
    (integral_ret_eq_zero G hz (ne_one_of_sq_ne_one hω2)) S hS7 hcl

open Classical in
/-- **The coefficient of order seven.** With the Wilson potential on every plaquette of the region, the loop
observable `ret` of mean zero, and every Fano sphere of value `c`: `termA` is `−c` times the number of closed sets of
seven plaquettes in the region. -/
theorem coefficient_eq_of (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) (c : ℝ) (hsph : SphereValueIs G L k c)
    (hret : ∫ g, ret G g ∂G.probHaar = 0) :
    termA G (fun _ => G.price) (regionWord L F hF) (ret G) (restrictWord L (coarseLoop k) hk) 7
      = -(((Finset.univ : Finset {f : Face // f ∈ F}).powersetCard 7 |>.filter fun S =>
          ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S).card : ℝ) * c := by
  classical
  rw [termA_eq_closed G (fun _ => G.price) (fun _ => G.continuous_price) (regionWord L F hF)
    (regionWord_nodup L F hF) (continuous_ret G) _ (restrictWord_nodup L hk (coarseLoop_nodup k)) 7
    (seven_le_card_region L F hF k hk)]
  rw [Finset.sum_congr rfl fun S hS => term_closed_of G L F hF k hk c hsph hret S
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2 (Finset.mem_filter.mp hS).2]
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

open Classical in
/-- **The coefficient of order seven**, with a scalar `ω` with `|ω| = 1`, `ω² ≠ 1` in the image (for `SU(N)`,
`N ≥ 3`): `termA` is `−2 (1/(2d))⁸ (1/d)⁶` times the number of closed sets of seven plaquettes in the region. -/
theorem coefficient_eq (hirr : ScalarCommutant G) {z : G.El} {ω : ℂ} (hz : G.mat z = ω • (1 : G.Mat))
    (hω : ‖ω‖ = 1) (hω2 : ω ^ 2 ≠ 1)
    (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) :
    termA G (fun _ => G.price) (regionWord L F hF) (ret G) (restrictWord L (coarseLoop k) hk) 7
      = -(((Finset.univ : Finset {f : Face // f ∈ F}).powersetCard 7 |>.filter fun S =>
          ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S).card : ℝ) * surfaceValue G :=
  coefficient_eq_of G L F hF k hk _ (sphereValueIs_center G L hirr hz hω hω2 k)
    (integral_ret_eq_zero G hz (ne_one_of_sq_ne_one hω2))

/-- **The coefficient of order seven is not zero** as soon as the region holds a closed set of seven, for every
Fano sphere of a positive value `c`. -/
theorem coefficient_ne_zero_of (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) (c : ℝ) (hc : 0 < c)
    (hsph : SphereValueIs G L k c) (hret : ∫ g, ret G g ∂G.probHaar = 0)
    (hS : ∃ S : Finset {f : Face // f ∈ F}, S.card = 7 ∧
      ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S) :
    termA G (fun _ => G.price) (regionWord L F hF) (ret G) (restrictWord L (coarseLoop k) hk) 7 ≠ 0 := by
  classical
  rw [coefficient_eq_of G L F hF k hk c hsph hret]
  obtain ⟨S, hS7, hcl⟩ := hS
  have hpos : 0 < (((Finset.univ : Finset {f : Face // f ∈ F}).powersetCard 7 |>.filter fun S =>
      ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS7⟩, hcl⟩⟩
  intro h
  nlinarith

/-- **The coefficient of order seven is not zero** as soon as the region holds a closed set of seven, a Fano
surface, with a scalar `ω` with `|ω| = 1`, `ω² ≠ 1` in the image. -/
theorem coefficient_ne_zero (hirr : ScalarCommutant G) {z : G.El} {ω : ℂ} (hz : G.mat z = ω • (1 : G.Mat))
    (hω : ‖ω‖ = 1) (hω2 : ω ^ 2 ≠ 1)
    (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L)
    (hS : ∃ S : Finset {f : Face // f ∈ F}, S.card = 7 ∧
      ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S) :
    termA G (fun _ => G.price) (regionWord L F hF) (ret G) (restrictWord L (coarseLoop k) hk) 7 ≠ 0 :=
  coefficient_ne_zero_of G L F hF k hk _ (surfaceValue_pos G) (sphereValueIs_center G L hirr hz hω hω2 k)
    (integral_ret_eq_zero G hz (ne_one_of_sq_ne_one hω2)) hS

/-- `SU(n + 1)`, `n ≥ 2`, holds `e^{2πi/(n+1)} · 1`, of modulus one, whose square is not one. -/
lemma exists_central_su_sq (n : ℕ) (hn : 2 ≤ n) :
    ∃ (z : (SpecialUnitary.suGauge n).El) (ω : ℂ), (SpecialUnitary.suGauge n).mat z = ω • 1 ∧ ‖ω‖ = 1 ∧ ω ^ 2 ≠ 1 := by
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / ((n + 1 : ℕ) : ℂ))) (n + 1) :=
    Complex.isPrimitiveRoot_exp (n + 1) (Nat.succ_ne_zero n)
  obtain ⟨ω, hωdef⟩ : ∃ ω : ℂ, ω = Complex.exp (2 * Real.pi * Complex.I / ((n + 1 : ℕ) : ℂ)) := ⟨_, rfl⟩
  rw [← hωdef] at hprim
  have hsq : ω ^ 2 ≠ 1 := hprim.pow_ne_one_of_pos_of_lt (by norm_num) (by omega)
  have hnorm : ‖ω‖ = 1 := hprim.norm'_eq_one (Nat.succ_ne_zero n)
  have hωs : ω * star ω = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hU := LetterCoupling.scalar_mem_unitary (d := n + 1) hωs
  have hdet : (ω • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)).det = 1 := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, hprim.pow_eq_one]
  exact ⟨⟨⟨ω • 1, hU⟩, (SpecialUnitary.mem_suSubgroup n _).mpr hdet⟩, ω, rfl, hnorm, hsq⟩

/-- **For `SU(N)`, `N ≥ 3`, the coefficient of order seven is not zero** in any region holding a closed set of seven
plaquettes on the coarse loop, a Fano surface: `termA = −2 (1/(2N))⁸ (1/N)⁶ · #(closed sets) < 0`. -/
theorem coefficient_ne_zero_su (n : ℕ) (hn : 2 ≤ n) (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L)
    (hS : ∃ S : Finset {f : Face // f ∈ F}, S.card = 7 ∧
      ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S) :
    termA (SpecialUnitary.suGauge n) (fun _ => (SpecialUnitary.suGauge n).price) (regionWord L F hF) (ret (SpecialUnitary.suGauge n))
      (restrictWord L (coarseLoop k) hk) 7 ≠ 0 := by
  obtain ⟨z, ω, hz, hω, hω2⟩ := exists_central_su_sq n hn
  exact coefficient_ne_zero (SpecialUnitary.suGauge n) L F hF (SpecialUnitary.scalarCommutant_suGauge n) hz hω hω2 k hk hS

open Classical in
/-- **The coarse loop of `1 + i + j` first moves at order seven, by the Fano surfaces**, for any group, given the
value `c` of every sphere and the mean zero of `ret`: on a finite region of `ℤ⁴` holding the coarse loop, with the
Wilson action `s Σ_p price_p` on the plaquettes `F` and `|s| ≤ 1`, the tilted mean of `ret` on the coarse loop is
`(s/2)⁷ · #(closed sets of seven) · c` up to `K |s|⁸` (`SevenTerm.coarse_seven_term` with `M = 2`, `Mφ = 1`). -/
theorem coarse_loop_seven_of (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) (c : ℝ) (hsph : SphereValueIs G L k c)
    (hret : ∫ g, ret G g ∂G.probHaar = 0) {s : ℝ} (hs : |s| ≤ 1) (X : {u : Link // u ∈ L} → G.El) :
    |SpatialFirstOrder.tilt G 0 s (fun Y => ∑ p, G.price (hol G (regionWord L F hF p) Y))
        (fun Y => ret G (hol G (restrictWord L (coarseLoop k) hk) Y)) X
        - (s / 2) ^ 7 * (((Finset.univ : Finset {f : Face // f ∈ F}).powersetCard 7 |>.filter fun S =>
          ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S).card : ℝ) * c|
      ≤ 2 * 1 * ((1 + (2 / 2 * Real.exp (2 / 2) + 2 ^ 2 / 4)) ^ F.card
          + (1 + 2) ^ F.card * (F.card * 2 / 2 * Real.exp (F.card * 2 / 2)))
        * Real.exp (F.card * 2 / 2) * |s| ^ 8 := by
  have hprice : ∀ y : G.El, |G.price y| ≤ 2 := fun y => by
    have h := ret_mem G y
    simp only [ret] at h
    exact abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩
  have h := coarse_seven_term G L F hF k hk (fun _ => G.price) (fun _ => G.continuous_price)
    (M := 2) (by norm_num) (fun _ y => hprice y) (continuous_ret _) (Mφ := 1)
    (fun y => abs_le.mpr (ret_mem _ y)) hs (by linarith [hs]) X
  rw [coefficient_eq_of G L F hF k hk c hsph hret, hret, sub_zero] at h
  convert h using 3
  ring

open Classical in
/-- **For `SU(N)`, `N ≥ 3`**: the tilted mean of `ret` on the coarse loop is
`(s/2)⁷ · #(closed sets of seven) · 2 (1/(2N))⁸ (1/N)⁶` up to `K |s|⁸`. -/
theorem coarse_loop_seven_su (n : ℕ) (hn : 2 ≤ n) (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) {s : ℝ}
    (hs : |s| ≤ 1) (X : {u : Link // u ∈ L} → (SpecialUnitary.suGauge n).El) :
    |SpatialFirstOrder.tilt (SpecialUnitary.suGauge n) 0 s
        (fun Y => ∑ p, (SpecialUnitary.suGauge n).price (hol (SpecialUnitary.suGauge n) (regionWord L F hF p) Y))
        (fun Y => ret (SpecialUnitary.suGauge n)
          (hol (SpecialUnitary.suGauge n) (restrictWord L (coarseLoop k) hk) Y)) X
        - (s / 2) ^ 7 * (((Finset.univ : Finset {f : Face // f ∈ F}).powersetCard 7 |>.filter fun S =>
          ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S).card : ℝ)
          * surfaceValue (SpecialUnitary.suGauge n)|
      ≤ 2 * 1 * ((1 + (2 / 2 * Real.exp (2 / 2) + 2 ^ 2 / 4)) ^ F.card
          + (1 + 2) ^ F.card * (F.card * 2 / 2 * Real.exp (F.card * 2 / 2)))
        * Real.exp (F.card * 2 / 2) * |s| ^ 8 := by
  obtain ⟨z, ω, hz, hω, hω2⟩ := exists_central_su_sq n hn
  exact coarse_loop_seven_of (SpecialUnitary.suGauge n) L F hF k hk _
    (sphereValueIs_center _ L (SpecialUnitary.scalarCommutant_suGauge n) hz hω hω2 k)
    (integral_ret_eq_zero _ hz (ne_one_of_sq_ne_one hω2)) hs X

/-! ### `SU(2)` -/

/-- The mean of `ret` under `SU(2)` is zero (its centre holds `−1`). -/
lemma integral_ret_su2 : ∫ g, ret (SpecialUnitary.suGauge 1) g ∂(SpecialUnitary.suGauge 1).probHaar = 0 := by
  obtain ⟨z, ω, hz, hω1⟩ := LetterCoupling.exists_central_su 1 le_rfl
  exact integral_ret_eq_zero _ hz hω1

/-- Every Fano sphere under `SU(2)` has the value `(1/2)¹⁴`. -/
lemma sphereValueIs_su2 (k : Fin 6) : SphereValueIs (SpecialUnitary.suGauge 1) L k ((1 / 2) ^ 14) := by
  rw [← selfValue_su2]
  exact sphereValueIs_self _ L (SpecialUnitary.scalarCommutant_suGauge 1) star_trace_su2 k

open Classical in
/-- **The coefficient of order seven for `SU(2)`**: `termA = −(1/2)¹⁴ · #(closed sets of seven)`. The traces of
`SU(2)` are real, so all `2⁸` orientations of a sphere count, each `2^{−6}`, where for `SU(N)`, `N ≥ 3`, only two
do. -/
theorem coefficient_eq_su2 (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) :
    termA (SpecialUnitary.suGauge 1) (fun _ => (SpecialUnitary.suGauge 1).price) (regionWord L F hF)
      (ret (SpecialUnitary.suGauge 1)) (restrictWord L (coarseLoop k) hk) 7
      = -(((Finset.univ : Finset {f : Face // f ∈ F}).powersetCard 7 |>.filter fun S =>
          ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S).card : ℝ) * (1 / 2) ^ 14 :=
  coefficient_eq_of _ L F hF k hk _ (sphereValueIs_su2 L k) integral_ret_su2

/-- **For `SU(2)`, the coefficient of order seven is not zero** in any region holding a closed set of seven
plaquettes on the coarse loop, a Fano surface. -/
theorem coefficient_ne_zero_su2 (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L)
    (hS : ∃ S : Finset {f : Face // f ∈ F}, S.card = 7 ∧
      ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S) :
    termA (SpecialUnitary.suGauge 1) (fun _ => (SpecialUnitary.suGauge 1).price) (regionWord L F hF)
      (ret (SpecialUnitary.suGauge 1)) (restrictWord L (coarseLoop k) hk) 7 ≠ 0 :=
  coefficient_ne_zero_of _ L F hF k hk _ (by positivity) (sphereValueIs_su2 L k) integral_ret_su2 hS

open Classical in
/-- **For `SU(2)`**: the tilted mean of `ret` on the coarse loop is `(s/2)⁷ · #(closed sets of seven) · (1/2)¹⁴` up
to `K |s|⁸`. -/
theorem coarse_loop_seven_su2 (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) {s : ℝ} (hs : |s| ≤ 1)
    (X : {u : Link // u ∈ L} → (SpecialUnitary.suGauge 1).El) :
    |SpatialFirstOrder.tilt (SpecialUnitary.suGauge 1) 0 s
        (fun Y => ∑ p, (SpecialUnitary.suGauge 1).price (hol (SpecialUnitary.suGauge 1) (regionWord L F hF p) Y))
        (fun Y => ret (SpecialUnitary.suGauge 1)
          (hol (SpecialUnitary.suGauge 1) (restrictWord L (coarseLoop k) hk) Y)) X
        - (s / 2) ^ 7 * (((Finset.univ : Finset {f : Face // f ∈ F}).powersetCard 7 |>.filter fun S =>
          ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S).card : ℝ) * (1 / 2) ^ 14|
      ≤ 2 * 1 * ((1 + (2 / 2 * Real.exp (2 / 2) + 2 ^ 2 / 4)) ^ F.card
          + (1 + 2) ^ F.card * (F.card * 2 / 2 * Real.exp (F.card * 2 / 2)))
        * Real.exp (F.card * 2 / 2) * |s| ^ 8 :=
  coarse_loop_seven_of _ L F hF k hk _ (sphereValueIs_su2 L k) integral_ret_su2 hs X

/-! ### `U(N)` -/

/-- `U(n + 1)` holds `i · 1`, of modulus one, whose square is `−1`. -/
lemma exists_central_unitary_sq (n : ℕ) :
    ∃ (z : (UnitaryCommutant.unitaryGauge n).El) (ω : ℂ),
      (UnitaryCommutant.unitaryGauge n).mat z = ω • 1 ∧ ‖ω‖ = 1 ∧ ω ^ 2 ≠ 1 := by
  have hωs : Complex.I * star Complex.I = 1 := by
    rw [Complex.star_def, Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg]
  refine ⟨⟨⟨Complex.I • 1, LetterCoupling.scalar_mem_unitary hωs⟩, Subgroup.mem_top _⟩, Complex.I, rfl,
    Complex.norm_I, ?_⟩
  rw [Complex.I_sq]
  norm_num

open Classical in
/-- **The coefficient of order seven for `U(N)`**, every `N ≥ 1`: `termA = −2 (1/(2N))⁸ (1/N)⁶ · #(closed sets of
seven)`. The centre of `U(N)` is the whole circle; `i · 1` kills every orientation but the two. -/
theorem coefficient_eq_u (n : ℕ) (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) :
    termA (UnitaryCommutant.unitaryGauge n) (fun _ => (UnitaryCommutant.unitaryGauge n).price) (regionWord L F hF)
      (ret (UnitaryCommutant.unitaryGauge n)) (restrictWord L (coarseLoop k) hk) 7
      = -(((Finset.univ : Finset {f : Face // f ∈ F}).powersetCard 7 |>.filter fun S =>
          ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S).card : ℝ)
          * surfaceValue (UnitaryCommutant.unitaryGauge n) := by
  obtain ⟨z, ω, hz, hω, hω2⟩ := exists_central_unitary_sq n
  exact coefficient_eq _ L F hF (UnitaryCommutant.scalarCommutant_unitaryGauge n) hz hω hω2 k hk

/-- **For `U(N)`, `N ≥ 1`, the coefficient of order seven is not zero** in any region holding a closed set of seven
plaquettes on the coarse loop, a Fano surface. -/
theorem coefficient_ne_zero_u (n : ℕ) (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L)
    (hS : ∃ S : Finset {f : Face // f ∈ F}, S.card = 7 ∧
      ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S) :
    termA (UnitaryCommutant.unitaryGauge n) (fun _ => (UnitaryCommutant.unitaryGauge n).price) (regionWord L F hF)
      (ret (UnitaryCommutant.unitaryGauge n)) (restrictWord L (coarseLoop k) hk) 7 ≠ 0 := by
  obtain ⟨z, ω, hz, hω, hω2⟩ := exists_central_unitary_sq n
  exact coefficient_ne_zero _ L F hF (UnitaryCommutant.scalarCommutant_unitaryGauge n) hz hω hω2 k hk hS

open Classical in
/-- **For `U(N)`, `N ≥ 1`**: the tilted mean of `ret` on the coarse loop is
`(s/2)⁷ · #(closed sets of seven) · 2 (1/(2N))⁸ (1/N)⁶` up to `K |s|⁸`. -/
theorem coarse_loop_seven_u (n : ℕ) (k : Fin 6) (hk : ∀ r ∈ coarseLoop k, r.1 ∈ L) {s : ℝ} (hs : |s| ≤ 1)
    (X : {u : Link // u ∈ L} → (UnitaryCommutant.unitaryGauge n).El) :
    |SpatialFirstOrder.tilt (UnitaryCommutant.unitaryGauge n) 0 s
        (fun Y => ∑ p, (UnitaryCommutant.unitaryGauge n).price
          (hol (UnitaryCommutant.unitaryGauge n) (regionWord L F hF p) Y))
        (fun Y => ret (UnitaryCommutant.unitaryGauge n)
          (hol (UnitaryCommutant.unitaryGauge n) (restrictWord L (coarseLoop k) hk) Y)) X
        - (s / 2) ^ 7 * (((Finset.univ : Finset {f : Face // f ∈ F}).powersetCard 7 |>.filter fun S =>
          ClosedOn (regionWord L F hF) (restrictWord L (coarseLoop k) hk) S).card : ℝ)
          * surfaceValue (UnitaryCommutant.unitaryGauge n)|
      ≤ 2 * 1 * ((1 + (2 / 2 * Real.exp (2 / 2) + 2 ^ 2 / 4)) ^ F.card
          + (1 + 2) ^ F.card * (F.card * 2 / 2 * Real.exp (F.card * 2 / 2)))
        * Real.exp (F.card * 2 / 2) * |s| ^ 8 := by
  obtain ⟨z, ω, hz, hω, hω2⟩ := exists_central_unitary_sq n
  exact coarse_loop_seven_of _ L F hF k hk _
    (sphereValueIs_center _ L (UnitaryCommutant.scalarCommutant_unitaryGauge n) hz hω hω2 k)
    (integral_ret_eq_zero _ hz (ne_one_of_sq_ne_one hω2)) hs X

end region

end YangMills.SevenNonzero
