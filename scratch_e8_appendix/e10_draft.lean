import YMGap.TriangleLattice

/-! Draft (2026-11-18): the star of `(2, 3, 7)` is rh-lean's Hodge model `U ⊕ E₈`, up to sign. -/

open Finset Matrix

noncomputable section

namespace YangMills.TriangleLattice

open RH.Plans.E8Hodge

def e10Form (v : Fin 10 → ℝ) : ℝ :=
  starForm 2 3 7 (fun _ => v 0) (fun i => if i = 0 then v 1 else v 2)
    (fun i => if i = 0 then v 3 else if i = 1 then v 4 else if i = 2 then v 5 else if i = 3 then v 6
      else if i = 4 then v 7 else v 8) (v 9)

def toStar {R : Type*} [CommRing R] (u : Idx → R) : Fin 10 → R :=
  ![u (Sum.inr 1) + 3 * (u (Sum.inl 0) + u (Sum.inl 1)), u (Sum.inr 0) + 2 * (u (Sum.inl 0) + u (Sum.inl 1)),
    u (Sum.inr 2) + 4 * (u (Sum.inl 0) + u (Sum.inl 1)), u (Sum.inl 1), u (Sum.inl 0) + u (Sum.inl 1),
    u (Sum.inr 7) + 2 * (u (Sum.inl 0) + u (Sum.inl 1)), u (Sum.inr 6) + 3 * (u (Sum.inl 0) + u (Sum.inl 1)),
    u (Sum.inr 5) + 4 * (u (Sum.inl 0) + u (Sum.inl 1)), u (Sum.inr 4) + 5 * (u (Sum.inl 0) + u (Sum.inl 1)),
    u (Sum.inr 3) + 6 * (u (Sum.inl 0) + u (Sum.inl 1))]

def fromStar {R : Type*} [CommRing R] (v : Fin 10 → R) : Idx → R :=
  Sum.elim ![v 4 - v 3, v 3]
    ![v 1 - 2 * v 4, v 0 - 3 * v 4, v 2 - 4 * v 4, v 9 - 6 * v 4, v 8 - 5 * v 4, v 7 - 4 * v 4, v 6 - 3 * v 4,
      v 5 - 2 * v 4]

theorem toStar_fromStar {R : Type*} [CommRing R] (v : Fin 10 → R) : toStar (fromStar v) = v := by
  funext i
  fin_cases i <;> simp [toStar, fromStar] <;> ring

theorem fromStar_toStar {R : Type*} [CommRing R] (u : Idx → R) : fromStar (toStar u) = u := by
  funext i
  rcases i with i | j
  · fin_cases i <;> simp [toStar, fromStar]
  · fin_cases j <;> simp [toStar, fromStar]

theorem toStar_cast (u : Idx → ℤ) : toStar (fun i => (u i : ℝ)) = fun j => ((toStar u j : ℤ) : ℝ) := by
  funext j
  fin_cases j <;> simp [toStar]

theorem fromStar_cast (v : Fin 10 → ℤ) : fromStar (fun i => (v i : ℝ)) = fun j => ((fromStar v j : ℤ) : ℝ) := by
  funext j
  rcases j with i | j
  · fin_cases i <;> simp [fromStar]
  · fin_cases j <;> simp [fromStar]

theorem e10_hodge (u : Idx → ℝ) : e10Form (toStar u) = -latB u u := by
  rw [latB_self, e8_form_expand]
  simp [e10Form, starForm, pathForm, arm, sum_range_succ, toStar]
  ring

theorem toStar_ample : toStar Hcls = ![6, 4, 8, 1, 2, 4, 6, 8, 10, 12] := by
  funext i
  fin_cases i <;> simp [toStar, Hcls] <;> norm_num

theorem e10_ample : e10Form (toStar Hcls) = -2 := by
  rw [e10_hodge, latB_H_H]

theorem e10_shioda (w : Fin 8 → ℝ) : e10Form (toStar (ι8 w)) = w ⬝ᵥ (C8 *ᵥ w) := by
  rw [e10_hodge, latB_ι8, neg_neg]

end YangMills.TriangleLattice
