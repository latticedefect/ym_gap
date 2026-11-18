import YMGap.E8Paths
import E8Hodge

/-! Draft of the join (c) (2026-11-18): the paper's roots are rh-lean's 240 (`RH.Plans.E8Hodge.rootList`), the
classes of Shioda height two in `U ⊕ E₈(−1)`. Checked against the compiled modules before it goes into
`YMGap/E8Paths.lean`. -/

namespace YangMills.E8Paths

open YangMills.E8Names Matrix

def paperNode : Fin 8 → Fin 8 := ![4, 7, 5, 6, 3, 2, 1, 0]

theorem paperNode_bijective : Function.Bijective paperNode := by decide

theorem cartan_eq_E8 :
    ∀ i j : Fin 8, (cartan.getD (paperNode i) []).getD (paperNode j) 0 = CartanMatrix.E₈ i j := by
  decide

def toMathlib (r : List ℤ) : Fin 8 → ℤ := fun i => r.getD (paperNode i) 0

theorem rows_eq_rootList :
    ((rows.filter isRoot).map fun r => toMathlib r.rt).Perm RH.Plans.E8Hodge.rootList := by decide +kernel

theorem rows_shioda_height :
    ∀ r ∈ rows, isRoot r = true →
      -RH.Plans.E8Hodge.latB (RH.Plans.E8Hodge.ι8 fun i => ((toMathlib r.rt i : ℤ) : ℝ))
          (RH.Plans.E8Hodge.ι8 fun i => ((toMathlib r.rt i : ℤ) : ℝ)) = 2 := by
  intro r hr hroot
  have hmem : toMathlib r.rt ∈ RH.Plans.E8Hodge.rootList :=
    rows_eq_rootList.mem_iff.1 (List.mem_map.2 ⟨r, List.mem_filter.2 ⟨hr, hroot⟩, rfl⟩)
  have hq : toMathlib r.rt ⬝ᵥ (CartanMatrix.E₈ *ᵥ toMathlib r.rt) = 2 := by
    have h := Set.ext_iff.1 RH.Plans.E8Hodge.roots_eq_rootList (toMathlib r.rt)
    simp only [Set.mem_setOf_eq] at h
    exact h.2 hmem
  rw [RH.Plans.E8Hodge.height_int, hq]
  norm_num

end YangMills.E8Paths
