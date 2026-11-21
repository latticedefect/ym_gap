/-!
# The icosian half-steps as operators: zero up to spin `11/2`, a Hecke eigenvalue at spin 6

Tom, 2026-11-18, on what else the fold of `E₈` onto `H₄` can do in the Yang–Mills work: "Yes, build them" (the
icosian half-steps: `HalfStepOperators.lean` with the 120 unit icosians in place of the 24 Hurwitz units). The draft
of that day (`scratch_icosian_operators/IcosianOperators.lean`) never compiled: its `decide +kernel` tables summed
120 symmetric-power matrices in one declaration and searched `120³` products, and passed 29 GB. Tom, 2026-11-20:
"in the ymgap can you start and finish the icosine work please". This file is that work finished: the same
statements, the heavy tables replaced by the representation theory they stand for (the receipts of the rewrite are
in `scratch_icosian_operators/`, `check_capped.sh` and `exp/`).

## Where it stood

`HalfStepOperators.lean` proves, by the kernel, that the Hurwitz half-steps of norm `1, 2, 3` add up to the zero
operator on every representation of `SU(2)` of spin `1/2, …, 5/2`, and from spin 3 act as Hecke operators with the
eigenvalues of LMFDB's newforms of level 2. `H4Fold.lean` has the 120 doubled unit icosians (`units600`, the big
shell of the fold, halved) and proves that their traces vanish up to spin `11/2` (`ico_design`); it leaves open that
they are a group and that the averages are zero as operators.

## What is here

The coefficients are `ℤ[φ][i]` (`Zφi`). A doubled icosian `x₀ + x₁i + x₂j + x₃k`, `x_k = a_k + b_k φ`
(`E8Block.Ico`), acts on the plane by the matrix with rows `(x₀ + x₁i, x₂ + x₃i)`, `(−x₂ + x₃i, x₀ − x₁i)`, and on
binary forms of degree `n` by substitution: `symMat n x`, by columns, as in `HalfStepOperators`; `opSum n L` is the
sum over a list. Over `ℂ` (`φ ↦ goldenRatio`, `i ↦ I`) the same matrix is `rep n x`.

* **The representation is multiplicative.** **`rep_mul`**: `rep n (x y) = rep n x · rep n y` for all doubled icosians
  and all `n` (the plane matrix is a homomorphism, `αc_mul` … `δc_mul`, and the substitution of a product is the
  product of the substitutions, `homog_lin_pow`: the homogenisation of a product of linear forms). **`rep_gsmul`**:
  `rep n (c x) = cⁿ rep n x`. The list matrices of the kernel are the matrices over `ℂ` (`toMat_opSum`,
  `toMat_mmul`, `toMat_mscale`, `toC_mtrace`). This is the step `HalfStepOperators` left ("that `symMat` is
  multiplicative is not proved").
* **The units are a group.** `units` is `H4Fold.units600` (**`units_eq`**), 120 distinct (`units_nodup`), of reduced
  norm 1 (`units_norm`), with `2·1` and the conjugates (`units_one`, `units_conj`). Two of them generate:
  each sends the units into twice the units (`gen_step`) and every unit is a word in them (**`words_eval`**, words of
  length at most 8). Hence **`units_mul`**: the product of two units is twice a unit (`closure_of_words`), the gap
  `H4Fold` left, and `units_neg`.
* **Up to spin `11/2`, the zero operator.** **`unitSum_zero`**: for `n = 1, …, 11`, `Σ_u rep n u = 0`. In odd
  degree from `−1` alone (`unitSum_odd`, `sum_odd_zero`); in degree `2, 4, 6` by the kernel over all 120 at once, in
  degree `8, 10` in chunks of 60 and 30 (`chunk_two` … `chunks_ten`). The Hurwitz units of `HalfStepOperators` stop at `5/2`; this is
  Klein's degree 12 of the icosahedral invariants.
* **Spin 6: a projection of rank one.** **`unitSum_twelve`**: `Σ_u rep 12 u = P`, the matrix `P12` written out, in six
  chunks of 20 (`chunks_twelve`). **`P_sq`**: `P² = 2¹²·120·P`; **`P_trace`**: `tr P = 2¹²·120`. So `P` is `2¹²·120`
  times the projection on the one line of spin 6 fixed by the units.
* **The half-steps of three prime norms.** For `π = 2` (inert, `N π = 4`), `π = φ√5 = 2 + φ` (ramified, `N π = 5`)
  and `π = 3 + φ` (split, `N π = 11`): `halfStepsTwo`, `halfStepsSqrt5`, `halfStepsEleven` are the units times
  `N π + 1` representatives, halved (`cosetList`), and the halving is exact (`even_two` …). They have reduced norm `π`
  (**`halfSteps_norm`**), there are `120 (N π + 1)` of them, 600, 720, 1440 (`halfSteps_count`), all different
  (**`halfSteps_nodup`**: the representatives lie in different cosets, `inequiv_two` …, and `coset_inj`). Each
  representative is an integer combination of eight units (`reps_in_ring`).
* **The Hecke operator at spin 6.** With `T π = Σ_a rep 12 a` over the representatives: **`P_hecke_two`**,
  **`P_hecke_sqrt5`**, **`P_hecke_eleven`**: `P · T π = 2¹²·t_π·P` with `t_2 = −100`, `t_{φ√5} = −450 − 720φ`,
  `t_{3+φ} = 11916 + 19152φ` (the kernel's `hecke_two` …). On the line fixed by the units, `T π / 2¹²` acts by `t_π`.
* **The half-step averages themselves.** **`halfSteps_sum_zero`**: for `n = 1, …, 11` the sum of `rep n x` over the
  600, 720, 1440 half-steps of each norm is the zero matrix; **`halfSteps_sum_twelve`**: at spin 6 it is `t_π · P`.
  These come from `rep_mul` and the cosets (`cosetSum`: `2ⁿ Σ_x rep n x = (Σ_u rep n u)(Σ_a rep n a)`), with no
  sum over the half-steps computed. They were item (i) of the draft's open list.
* **Ramanujan at spin 6.** `ramanujan_two`, `ramanujan_sqrt5`, `ramanujan_eleven`: `t_π² ≤ 4 N π · π¹²` in both real
  embeddings of `ℚ(√5)` (`atφ`, `atψ`): the eigenvalue of the normalised operator `T π / π⁶`, a sum of `N π + 1`
  unitaries, is at most `2√(N π)` in size: `1.56 ≤ 4`, `0.72 ≤ 4.47`, and `4.42` (and `0.43`) `≤ 6.63`.

## What this settles and what it does not

Settled, by the kernel and by proof: the unit icosians are a group; their average is the zero operator up to spin
`11/2` and `2¹²·120` times a projection of rank one at spin 6; the half-steps of norms `2, φ√5, 3 + φ` are
`120 (N π + 1)` distinct doubled icosians of that norm, the units times `N π + 1` representatives; their average is
the zero operator up to spin `11/2`, and at spin 6 it is `t_π` times the projection, inside Ramanujan's bound.

Not settled here. (ii) That the lists are all the icosians of these norms: Sage enumerates them in a box and finds
the same sets (`scratch_icosian_operators/compute.sage`, `halfsteps.json`); the count `120 (N π + 1)` is the
classical one (the icosian ring has one class). In Lean this needs the icosian ring mod 2 (its residues are a code
of 16 words, the span of the eight basis units, `scratch_icosian_operators/`) and an enumeration of its vectors of
norm `8` and `12`; not written. (iii) That `t_π` are Hecke eigenvalues of a Hilbert modular form over `ℚ(√5)` of
weight `(14, 2)` (Jacquet–Langlands); LMFDB's tables over `ℚ(√5)` are of parallel weight and are not compared. (iv)
The bound for all primes and spins (Blasius).

For the Yang–Mills statement: the gauge group here is `SU(2)`, while `JointExistenceWithGap` asks for every simple
gauge group; and, as in `HalfStepOperators`, no kinetic step with this weight is built on the submission's objects.
The icosians have one class, so there is no walk on classes: the gain is in the letters (zero on a band of spins
twice as wide as the Hurwitz one), not on the class side. Not on a route.
-/
