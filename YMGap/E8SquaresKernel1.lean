import YMGap.LatticePlaquettes

/-!
# The common neighbours of `E₈`, by the kernel, roots 0–79 (2026-11-23)

Part 1 of three of the kernel check of `E8Squares` (`rootOK_i`: every orthogonal partner of root `i` leaves 12 common
neighbours, paired by `t ↦ r + s − t`). Split in three so that no module needs more than about sixteen gigabytes:
one module of 240 roots peaked at 26 GB, against Lean's limit of 30.
-/

set_option autoImplicit false

namespace YangMills.LatticePlaquettes

/-- The neighbours of a root (inner product 1, doubled 4) and the common neighbours of two. -/
def nbr (r : List ℤ) : List (List ℤ) := E8.filter fun t => dt t r == 4
def cn (r s : List ℤ) : List (List ℤ) := (nbr r).filter fun t => dt t s == 4

/-- 12 common neighbours, closed under `t ↦ r + s − t`, each partner orthogonal to `t`. -/
def pairOK (r s : List ℤ) : Bool :=
  (cn r s).length == 12 && (cn r s).all fun t =>
    (cn r s).contains (subv (addv r s) t) && dt t (subv (addv r s) t) == 0


/-- `pairOK r s` for every root `s ⊥ r`. -/
def rootOK (r : List ℤ) : Bool := (E8.filter fun s => dt r s == 0).all fun s => pairOK r s

theorem rootOK_0 : rootOK (E8.getD 0 []) = true := by decide +kernel
theorem rootOK_1 : rootOK (E8.getD 1 []) = true := by decide +kernel
theorem rootOK_2 : rootOK (E8.getD 2 []) = true := by decide +kernel
theorem rootOK_3 : rootOK (E8.getD 3 []) = true := by decide +kernel
theorem rootOK_4 : rootOK (E8.getD 4 []) = true := by decide +kernel
theorem rootOK_5 : rootOK (E8.getD 5 []) = true := by decide +kernel
theorem rootOK_6 : rootOK (E8.getD 6 []) = true := by decide +kernel
theorem rootOK_7 : rootOK (E8.getD 7 []) = true := by decide +kernel
theorem rootOK_8 : rootOK (E8.getD 8 []) = true := by decide +kernel
theorem rootOK_9 : rootOK (E8.getD 9 []) = true := by decide +kernel
theorem rootOK_10 : rootOK (E8.getD 10 []) = true := by decide +kernel
theorem rootOK_11 : rootOK (E8.getD 11 []) = true := by decide +kernel
theorem rootOK_12 : rootOK (E8.getD 12 []) = true := by decide +kernel
theorem rootOK_13 : rootOK (E8.getD 13 []) = true := by decide +kernel
theorem rootOK_14 : rootOK (E8.getD 14 []) = true := by decide +kernel
theorem rootOK_15 : rootOK (E8.getD 15 []) = true := by decide +kernel
theorem rootOK_16 : rootOK (E8.getD 16 []) = true := by decide +kernel
theorem rootOK_17 : rootOK (E8.getD 17 []) = true := by decide +kernel
theorem rootOK_18 : rootOK (E8.getD 18 []) = true := by decide +kernel
theorem rootOK_19 : rootOK (E8.getD 19 []) = true := by decide +kernel
theorem rootOK_20 : rootOK (E8.getD 20 []) = true := by decide +kernel
theorem rootOK_21 : rootOK (E8.getD 21 []) = true := by decide +kernel
theorem rootOK_22 : rootOK (E8.getD 22 []) = true := by decide +kernel
theorem rootOK_23 : rootOK (E8.getD 23 []) = true := by decide +kernel
theorem rootOK_24 : rootOK (E8.getD 24 []) = true := by decide +kernel
theorem rootOK_25 : rootOK (E8.getD 25 []) = true := by decide +kernel
theorem rootOK_26 : rootOK (E8.getD 26 []) = true := by decide +kernel
theorem rootOK_27 : rootOK (E8.getD 27 []) = true := by decide +kernel
theorem rootOK_28 : rootOK (E8.getD 28 []) = true := by decide +kernel
theorem rootOK_29 : rootOK (E8.getD 29 []) = true := by decide +kernel
theorem rootOK_30 : rootOK (E8.getD 30 []) = true := by decide +kernel
theorem rootOK_31 : rootOK (E8.getD 31 []) = true := by decide +kernel
theorem rootOK_32 : rootOK (E8.getD 32 []) = true := by decide +kernel
theorem rootOK_33 : rootOK (E8.getD 33 []) = true := by decide +kernel
theorem rootOK_34 : rootOK (E8.getD 34 []) = true := by decide +kernel
theorem rootOK_35 : rootOK (E8.getD 35 []) = true := by decide +kernel
theorem rootOK_36 : rootOK (E8.getD 36 []) = true := by decide +kernel
theorem rootOK_37 : rootOK (E8.getD 37 []) = true := by decide +kernel
theorem rootOK_38 : rootOK (E8.getD 38 []) = true := by decide +kernel
theorem rootOK_39 : rootOK (E8.getD 39 []) = true := by decide +kernel
theorem rootOK_40 : rootOK (E8.getD 40 []) = true := by decide +kernel
theorem rootOK_41 : rootOK (E8.getD 41 []) = true := by decide +kernel
theorem rootOK_42 : rootOK (E8.getD 42 []) = true := by decide +kernel
theorem rootOK_43 : rootOK (E8.getD 43 []) = true := by decide +kernel
theorem rootOK_44 : rootOK (E8.getD 44 []) = true := by decide +kernel
theorem rootOK_45 : rootOK (E8.getD 45 []) = true := by decide +kernel
theorem rootOK_46 : rootOK (E8.getD 46 []) = true := by decide +kernel
theorem rootOK_47 : rootOK (E8.getD 47 []) = true := by decide +kernel
theorem rootOK_48 : rootOK (E8.getD 48 []) = true := by decide +kernel
theorem rootOK_49 : rootOK (E8.getD 49 []) = true := by decide +kernel
theorem rootOK_50 : rootOK (E8.getD 50 []) = true := by decide +kernel
theorem rootOK_51 : rootOK (E8.getD 51 []) = true := by decide +kernel
theorem rootOK_52 : rootOK (E8.getD 52 []) = true := by decide +kernel
theorem rootOK_53 : rootOK (E8.getD 53 []) = true := by decide +kernel
theorem rootOK_54 : rootOK (E8.getD 54 []) = true := by decide +kernel
theorem rootOK_55 : rootOK (E8.getD 55 []) = true := by decide +kernel
theorem rootOK_56 : rootOK (E8.getD 56 []) = true := by decide +kernel
theorem rootOK_57 : rootOK (E8.getD 57 []) = true := by decide +kernel
theorem rootOK_58 : rootOK (E8.getD 58 []) = true := by decide +kernel
theorem rootOK_59 : rootOK (E8.getD 59 []) = true := by decide +kernel
theorem rootOK_60 : rootOK (E8.getD 60 []) = true := by decide +kernel
theorem rootOK_61 : rootOK (E8.getD 61 []) = true := by decide +kernel
theorem rootOK_62 : rootOK (E8.getD 62 []) = true := by decide +kernel
theorem rootOK_63 : rootOK (E8.getD 63 []) = true := by decide +kernel
theorem rootOK_64 : rootOK (E8.getD 64 []) = true := by decide +kernel
theorem rootOK_65 : rootOK (E8.getD 65 []) = true := by decide +kernel
theorem rootOK_66 : rootOK (E8.getD 66 []) = true := by decide +kernel
theorem rootOK_67 : rootOK (E8.getD 67 []) = true := by decide +kernel
theorem rootOK_68 : rootOK (E8.getD 68 []) = true := by decide +kernel
theorem rootOK_69 : rootOK (E8.getD 69 []) = true := by decide +kernel
theorem rootOK_70 : rootOK (E8.getD 70 []) = true := by decide +kernel
theorem rootOK_71 : rootOK (E8.getD 71 []) = true := by decide +kernel
theorem rootOK_72 : rootOK (E8.getD 72 []) = true := by decide +kernel
theorem rootOK_73 : rootOK (E8.getD 73 []) = true := by decide +kernel
theorem rootOK_74 : rootOK (E8.getD 74 []) = true := by decide +kernel
theorem rootOK_75 : rootOK (E8.getD 75 []) = true := by decide +kernel
theorem rootOK_76 : rootOK (E8.getD 76 []) = true := by decide +kernel
theorem rootOK_77 : rootOK (E8.getD 77 []) = true := by decide +kernel
theorem rootOK_78 : rootOK (E8.getD 78 []) = true := by decide +kernel
theorem rootOK_79 : rootOK (E8.getD 79 []) = true := by decide +kernel

end YangMills.LatticePlaquettes
