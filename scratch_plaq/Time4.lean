import YMGap.E8Names

open YangMills.E8Names

def R : List (List ℤ) := (rows.filter isRoot).map Row.v
def dt (a b : List ℤ) : ℤ := (List.zipWith (· * ·) a b).sum
def addv (a b : List ℤ) : List ℤ := List.zipWith (· + ·) a b
def subv (a b : List ℤ) : List ℤ := List.zipWith (· - ·) a b

def nbr (r : List ℤ) : List (List ℤ) := R.filter fun t => dt t r == 4
def cn (r s : List ℤ) : List (List ℤ) := (nbr r).filter fun t => dt t s == 4

/-- 12 common neighbours, closed under `t ↦ r + s − t`, each partner orthogonal to `t`. -/
def pairOK (r s : List ℤ) : Bool :=
  (cn r s).length == 12 && (cn r s).all fun t =>
    (cn r s).contains (subv (addv r s) t) && dt t (subv (addv r s) t) == 0

set_option maxHeartbeats 0 in
theorem cn_twelve : R.all (fun r => (R.filter fun s => dt r s == 0).all fun s => pairOK r s) = true := by
  decide +kernel
