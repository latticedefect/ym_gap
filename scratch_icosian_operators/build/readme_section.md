### `IcosianOperators.lean`: The icosian half-steps as operators: zero up to spin `11/2`, a Hecke eigenvalue at spin 6

**Kind.** Computation (`decide +kernel` on integer data: the 120 units, two generators and the words, the sums of the
symmetric-power matrices over the units in degree 2, 4, 6 at once and in degree 8, 10, 12 in chunks of 60, 30, 20, the projection `P12`,
the representatives and their products with the units, the Hecke products at spin 6); Theorem (`rep_mul`, `rep_gsmul`,
`closure_of_words` hence `units_mul`, `sum_odd_zero`, `cosetSum`, `coset_inj`, `halfSteps_sum_zero`,
`halfSteps_sum_twelve`); Imported, not used by a proof (Jacquet and Langlands, Blasius; class number one for the
completeness of the lists).

**What it proves.** Tom, 2026-11-18: "Yes, build them"; 2026-11-20: "in the ymgap can you start and finish the icosine
work please". The icosian version of `HalfStepOperators.lean`, with the 120 unit icosians of `H4Fold` (`units_eq`) in
place of the 24 Hurwitz units. Over `ℂ`, a doubled icosian acts on binary forms of degree `n` by `rep n x`, and
**`rep_mul`**: `rep n (xy) = rep n x · rep n y`. **`units_mul`**: the product of two units is twice a unit (the group
`H4Fold` left open), from two generators and words of length at most 8 (`gen_step`, `words_eval`). **`unitSum_zero`**:
for `n = 1, …, 11` the sum over the units of `rep n u` is the zero matrix; **`unitSum_twelve`**: at `n = 12` it is the
matrix `P` (`P12`), with `P² = 2¹²·120·P` and `tr P = 2¹²·120` (`P_sq`, `P_trace`). For the norms `π = 2`, `φ√5`,
`3 + φ` the half-steps are the units times 5, 6, 12 representatives, halved: 600, 720, 1440 doubled icosians of reduced
norm `π`, all different (`halfSteps_count`, `halfSteps_norm`, `halfSteps_nodup`). **`P_hecke_two`**,
**`P_hecke_sqrt5`**, **`P_hecke_eleven`**: `P · T π = 2¹²·t_π·P` with `t = −100`, `−450 − 720φ`, `11916 + 19152φ`.
**`halfSteps_sum_zero`**: the half-step average of each norm is the zero operator up to spin `11/2`;
**`halfSteps_sum_twelve`**: at spin 6 it is `t_π · P`. `ramanujan_two`, `ramanujan_sqrt5`, `ramanujan_eleven`: `t_π`
is inside Ramanujan's bound in both real embeddings of `ℚ(√5)`.

**The proof, in words.** The list matrices of the kernel are read as polynomials over `ℂ` (`toPoly`, `toMat`); column
`k` of `rep n x` is `(α + γX)^{n−k}(β + δX)^k` for the plane matrix `(α β; γ δ)` of `x`. The plane matrix of a product is
the product of the plane matrices (`αc_mul` … `δc_mul`, from the Hamilton product and `φ² = φ + 1`), and the
homogenisation of a product of linear forms is the product of the homogenised forms (`homog_lin_pow`); together they
give `rep_mul`. The group: if each generator sends the units into twice the units and every unit is a word, the
product of two units is twice a unit, by induction on the word (`closure_of_words`). Odd degree: `u ↦ −u` permutes
the units and acts by `−1`, so the sum equals its negative (`sum_odd_zero`). Even degree: the kernel adds the matrices
in chunks (`chunk_two` … `chunk_twelve_5`; one symmetric-power matrix of degree 12 costs the kernel about 0.8 s and
0.25 GB, so the draft's single sum over 120 units did not fit). The half-steps: `2ⁿ Σ_x rep n x = (Σ_u rep n u)
(Σ_a rep n a)` over the cosets (`cosetSum`, from `rep_mul` and `rep_gsmul`), so the averages vanish with the units'
and at spin 6 are `t_π · P` by `P_hecke_*`; no sum over the half-steps is computed. Different units or
representatives give different half-steps (`coset_inj`, by conjugation and the cancellation `x α ᾱ = N(α) x`).

**Route.** No door's proof uses it. It imports `H4Fold.lean` and nothing imports it.

**Status.** Not on a route. Settled: the unit icosians are a group; their average is the zero operator on
`SU(2)` up to spin `11/2` and `2¹²·120` times a projection of rank one at spin 6; the half-steps of norms `2`, `φ√5`,
`3 + φ` are `120 (N π + 1)` distinct icosians of that norm, and their average is zero up to spin `11/2` and `t_π` times
the projection at spin 6, inside Ramanujan's bound. Not here: that the lists are all the icosians of these norms
(Sage finds the same sets in a box, `scratch_icosian_operators/compute.sage`; in Lean it needs the icosian ring mod 2
and an enumeration); that `t_π` are Hecke eigenvalues of a Hilbert modular form of weight `(14, 2)` over `ℚ(√5)`
(Jacquet and Langlands); other primes and spins (Blasius); a kinetic step with this weight on the submission's objects.
