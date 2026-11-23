import YMGap.E8Names

open YangMills.E8Names

def R : List (List ℤ) := (rows.filter isRoot).map Row.v
def dt (a b : List ℤ) : ℤ := (List.zipWith (· * ·) a b).sum
def addv (a b : List ℤ) : List ℤ := List.zipWith (· + ·) a b
def subv (a b : List ℤ) : List ℤ := List.zipWith (· - ·) a b

/-- E₈ in the record's doubled coordinates: all even or all odd, coordinate sum ≡ 0 mod 4. -/
def inE8 (v : List ℤ) : Bool :=
  ((v.all fun x => x % 2 == 0) || (v.all fun x => x % 2 != 0)) && v.sum % 4 == 0

/-- `P` holds on every vector of `vals^k` prefixed to `acc`, with no list of vectors built. -/
def allBox (vals : List ℤ) (P : List ℤ → Bool) : ℕ → List ℤ → Bool
  | 0, acc => P acc
  | k + 1, acc => vals.all fun x => allBox vals P k (x :: acc)

/-- Every vector of `E₈` of doubled norm 8 in the box `[−2, 2]⁸` is one of the 240 roots. -/
theorem roots_complete : allBox [-2, -1, 0, 1, 2] (fun v => !(inE8 v && dt v v == 8) || R.contains v) 8 [] = true := by
  decide +kernel

def nbr (r : List ℤ) : List (List ℤ) := R.filter fun t => dt t r == 4

/-- For every orthogonal pair: 12 common neighbours, and each `t` of them leaves `r + s − t` a vector of E₈ of norm 8. -/
def pairOK (r s : List ℤ) : Bool :=
  let c := (nbr r).filter fun t => dt t s == 4
  c.length == 12 && c.all fun t => inE8 (subv (addv r s) t) && dt (subv (addv r s) t) (subv (addv r s) t) == 8

set_option maxHeartbeats 0 in
theorem cn_twelve : R.all (fun r => (R.filter fun s => dt r s == 0).all fun s => pairOK r s) = true := by
  decide +kernel
