import YMGap.E8Names

open YangMills.E8Names

def R : List (List ℤ) := (rows.filter isRoot).map Row.v
def dt (a b : List ℤ) : ℤ := (List.zipWith (· * ·) a b).sum
def cnt (r : List ℤ) (k : ℤ) : ℕ := (R.filter fun s => dt r s == k).length

-- inner products of every root with the 240 (doubled units: 8, 4, 0, −4, −8)
theorem dist_all : R.all (fun r => cnt r 8 == 1 && cnt r 4 == 56 && cnt r 0 == 126 && cnt r (-4) == 56 && cnt r (-8) == 1) = true := by
  decide +kernel

def addv (a b : List ℤ) : List ℤ := List.zipWith (· + ·) a b
-- sample: for the first root, every orthogonal partner s has 14 roots at inner product 2 (doubled 8) with r + s
theorem fib_sample : (R.take 1).all (fun r => (R.filter fun s => dt r s == 0).all fun s =>
    (R.filter fun t => dt t (addv r s) == 8).length == 14) = true := by
  decide +kernel
