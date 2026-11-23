import YMGap.E8Names

open YangMills.E8Names

def R : List (List ℤ) := (rows.filter isRoot).map Row.v
def dt (a b : List ℤ) : ℤ := (List.zipWith (· * ·) a b).sum
def addv (a b : List ℤ) : List ℤ := List.zipWith (· + ·) a b
def subv (a b : List ℤ) : List ℤ := List.zipWith (· - ·) a b
def nbr (r : List ℤ) : List (List ℤ) := R.filter fun t => dt t r == 4
def cn (r s : List ℤ) : List (List ℤ) := (nbr r).filter fun t => dt t s == 4
def pairOK (r s : List ℤ) : Bool :=
  (cn r s).length == 12 && (cn r s).all fun t =>
    (cn r s).contains (subv (addv r s) t) && dt t (subv (addv r s) t) == 0
def rootOK (r : List ℤ) : Bool := (R.filter fun s => dt r s == 0).all fun s => pairOK r s

theorem p0 : rootOK (R.getD 0 []) = true := by decide +kernel
theorem p1 : rootOK (R.getD 1 []) = true := by decide +kernel
theorem p2 : rootOK (R.getD 2 []) = true := by decide +kernel
theorem p3 : rootOK (R.getD 3 []) = true := by decide +kernel
theorem p4 : rootOK (R.getD 4 []) = true := by decide +kernel
theorem p5 : rootOK (R.getD 5 []) = true := by decide +kernel
theorem p6 : rootOK (R.getD 6 []) = true := by decide +kernel
theorem p7 : rootOK (R.getD 7 []) = true := by decide +kernel
theorem p8 : rootOK (R.getD 8 []) = true := by decide +kernel
theorem p9 : rootOK (R.getD 9 []) = true := by decide +kernel
theorem p10 : rootOK (R.getD 10 []) = true := by decide +kernel
theorem p11 : rootOK (R.getD 11 []) = true := by decide +kernel
