# The thesis's fold against Moxness's eq. (1) (2026-11-18)

Tom: "compare the thesis fold matrix with eq 1".

- `R`: the thesis's Elser–Sloane matrix, Ch 4 §4.5.2b. `Π`: the rows 1–4 of eq. (1) of Moxness's E8toH4fold.pdf
  (the thesis's receipt 56 has it as Schmidt–Irwin–Urakhchina's block; it is `YMGap/H4Fold.lean`'s `fold` rows 1–4).
- `compare.sage` (exact over ℚ(√5)): in the same coordinates the row planes of `Π`, `R` and `R̄` all differ (the
  thesis's `sol_projection_exact.sage` found this for `Π` and `R̄`). Searching for symmetries `g` of the `E₈` lattice
  with `g(plane of Π) = plane of X` (eight simple roots sent to eight roots with the same Cartan matrix and the same
  projected inner products): 14400 for `X = R̄` and 14400 for `X = R` (|W(H₄)| = 14400).
  - `X = R`: the simplest `g` is a signed permutation and `R g = U Π` with `U` = `φ` × a signed permutation of the
    four coordinates. Entrywise `R = ± φ Π` with permuted rows and columns. In Lean: `H4Fold.esR_eq_fold`,
    `esR_mulVec`, `esR_sq`, `esPerm_roots`; for the conjugates `esRbar_eq_twin`.
  - `X = R̄`: the simplest `g` is a signed permutation too, with `U` orthogonal with entries `0, ±½, ±φ/2, ±ϕ/2`
    (an icosian rotation), not a signed permutation (`compare.json`, `U_Rbar`).
- `R → R̄` and `Π → Π̄`: 14400 symmetries each; each simplest one is a signed permutation exchanging the two shells
  (`compare.json`).
- `quarter_turn.sage`: for `R` the simplest one, `h`, has `h² = −1` (quarter turns in four coordinate planes) and
  `R̄ h = U₂ R` with `U₂U₂ᵀ = ϕ²`; for `Π`, `gᵀ h g` is a quarter turn with `Π̄ (gᵀhg) = U₃ Π`, `U₃U₃ᵀ = φ²`. In Lean:
  `H4Fold.quarter`, `quarter_quarter`, `twin_quarter`, `U3_orth`, `quarter_par`, `quarter_shells`.

Run from `ym_gap/`: `sage scratch_fold_compare/compare.sage` (about two minutes), then
`sage scratch_fold_compare/quarter_turn.sage`.
