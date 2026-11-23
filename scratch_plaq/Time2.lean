import YMGap.E8Names

open YangMills.E8Names

def R : List (List ℤ) := (rows.filter isRoot).map Row.v
def dt (a b : List ℤ) : ℤ := (List.zipWith (· * ·) a b).sum

/-- E₈ in doubled coordinates: all even with sum ≡ 0 mod 4, or all odd with sum ≡ 0 mod 4. -/
def inE8 (v : List ℤ) : Bool :=
  v.length == 8 && ((v.all fun x => x % 2 == 0) || (v.all fun x => x % 2 != 0)) && v.sum % 4 == 0

def box (k : ℕ) (vals : List ℤ) : List (List ℤ) :=
  (List.range k).foldl (fun acc _ => acc.flatMap fun w => vals.map fun x => x :: w) [[]]

-- every norm-2 vector of E₈ (doubled norm 8) is one of the 240 roots
theorem roots_complete : (box 8 [-2, -1, 0, 1, 2]).all
    (fun v => !(inE8 v && dt v v == 8) || R.contains v) = true := by
  decide +kernel

-- the common neighbours of every orthogonal pair, the neighbours of r computed once
theorem cn_twelve : R.all (fun r =>
    let Nr := R.filter fun t => dt t r == 4
    (R.filter fun s => dt r s == 0).all fun s => (Nr.filter fun t => dt t s == 4).length == 12) = true := by
  decide +kernel
