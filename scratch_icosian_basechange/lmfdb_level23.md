# LMFDB at the guide level 23: the base change of 23.2.a.a to ℚ(√5) (2026-11-21)

Read-only queries through the LMFDB connector (`run_sql`), for `YMGap/IcosianBaseChange.lean` (`bc23_poly`).

1. `SELECT label, level_norm, level_ideal, dimension, is_base_change, weight FROM hmf_forms WHERE field_label =
   '2.2.5.1' AND level_norm IN (529, 27889)` → four orbits at norm 529, level ideal `[529, 23, -23]` = (23), weight
   [2, 2]: `-a` (dim 1, base change), `-b` (dim 2, not), `-c` (dim 2, base change), `-d` (dim 4, base change). Nothing
   at norm 27889 = 167²: LMFDB does not reach level (167).
2. `hmf_hecke` for the four: `-c` has `hecke_polynomial` `x^2 + 5*x + 5` and first eigenvalues
   `[e, -2*e - 6, -1, 2*e + 2, 2*e + 2, -2, -2, -3]`.
3. `hmf_fields` for 2.2.5.1: the primes in order `[4, 2, 2]`, `[5, 5, -2w+1]`, `[9, 3, 3]`, `[11, 11, -3w+2]`,
   `[11, 11, -3w+1]`, `[19, …]`, `[19, …]`, `[29, …]`: the first eigenvalue is at the inert prime 2 (norm 4).
4. `mf_hecke_charpolys` for 23.2.a.a (orbit code 33554455): `T₂: x² + x − 1`, `T₃: x² − 5`, `T₅: x² + 2x − 4`,
   `T₇: x² − 2x − 4`, `T₁₁: x² + 6x + 4`.

Checks (exact): with `a₂² + a₂ − 1 = 0`, `A = a₂² − 4` satisfies `A² + 5A + 5 = 0` (the eigenvalue at norm 4 is the
doubled angle); at the ramified prime √5, `y = −2e − 6` satisfies `y² + 2y − 4 = 4(e² + 5e + 5) = 0` (= a₅); at the
inert 3, `a₃² − 2·3 = 5 − 6 = −1`; at the split 11, `y = 2e + 2` satisfies `y² + 6y + 4 = 4(e² + 5e + 5) = 0` (= a₁₁).
The roots `(−5 ± √5)/2 ≈ −1.38, −3.62` are inside `2√N(2) = 4`.
