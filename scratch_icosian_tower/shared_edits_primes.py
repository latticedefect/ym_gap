# The every-prime lines of IcosianTower in README.md and PLAN.md (working tree or HEAD for staging).
# Run from ym_gap/:  python3 scratch_icosian_tower/shared_edits_primes.py work|stage
import subprocess, sys
rowold = "`iwasawa_invariants_zero`. Not on a route |"
rownew = ("`iwasawa_invariants_zero`; every prime `ℓ ≠ 5`: `card_galLayer`, `resDeg_dvd`, `resDeg_dvd_succ`, `towerRungAt_succ`, "
          "`towerRungAt_sq_le`, `tower_of_family_at`. Not on a route |")
secold = "**`iwasawa_invariants_zero`**: if `5 ∤ h(layer n)` at every layer (`IwasawaZero`), Iwasawa's `μ = λ = ν = 0`."
secnew = secold + (" **Every prime of every layer** (Tom: \"its over more q's\", \"yeah all of htem\"): the layer's Galois group "
          "`(ℤ/5^{n+1})ˣ/{±1}` has order `2·5ⁿ` (`card_galLayer`); the Frobenius class of each `ℓ ≠ 5` has order the residue "
          "degree `f`, dividing `2·5ⁿ` with `2·5ⁿ/f` primes above `ℓ` (`resDeg_dvd`, `resDeg_mul_numPrimes`), and `f(n) ∣ f(n+1)` "
          "(`resDeg_dvd_succ`, through `restrict`); the eigenvalue above `ℓ` is the rung `dk(λ, ℓ, f)`, one layer up a rung of "
          "it (`towerRungAt_succ`), inside `2√N(𝔭)` at every prime of every layer (`towerRungAt_sq_le`, `tower_of_family_at`).")
planold = "if `5 ∤ h(layer n)` (`IwasawaZero`, open)."
plannew = planold + (" At every prime `ℓ ≠ 5` of every layer: residue degree the order of Frobenius, dividing `2·5ⁿ` and growing by "
           "divisors up the tower, and the bound at every `q = N(𝔭)` (`resDeg_dvd_succ`, `towerRungAt_succ`, `towerRungAt_sq_le`, "
           "`tower_of_family_at`).")
def edit(path, s):
    if path == 'README.md':
        if '`tower_of_family_at`. Not on a route |' not in s:
            assert s.count(rowold) == 1; s = s.replace(rowold, rownew)
        if '**Every prime of every layer** (Tom' not in s:
            assert s.count(secold) == 1; s = s.replace(secold, secnew)
    elif path == 'PLAN.md':
        if 'At every prime `ℓ ≠ 5` of every layer' not in s:
            assert s.count(planold) == 1; s = s.replace(planold, plannew)
    return s
mode = sys.argv[1]
for path in ['README.md', 'PLAN.md']:
    if mode == 'work':
        s = open(path).read(); t = edit(path, s); open(path, 'w').write(t); print(path, 'work', len(t) - len(s))
    else:
        head = subprocess.run(['git', 'show', 'HEAD:ym_gap/' + path], capture_output=True, text=True, check=True).stdout
        t = edit(path, head)
        h = subprocess.run(['git', 'hash-object', '-w', '--stdin'], input=t, capture_output=True, text=True, check=True).stdout.strip()
        subprocess.run(['git', 'update-index', '--cacheinfo', '100644,%s,ym_gap/%s' % (h, path)], check=True)
        print(path, 'staged', h)
