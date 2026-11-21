# The ℤ/2 sectors' time defects at weak coupling — plan (2026-11-19)

Tom: "Yes, start them" (after `SectorProduct`: at `SO(3) × ℤ/2` each sector's time defect is `SO(3) ⊕ 1₄`'s plus
the `ℤ/2` sector's at `4β/7`; `jointExistenceWithGapAt₂` needs the second to fall like `e^{−ΔP}`).

## The target

For the `ℤ/2` gauge field `Z2G` at coupling `β'` (huge on their families), the spatial cube of side `n`, the three
spatial sheets with the twist by `negEl`: for every joint sector `e ∈ (ZMod 2)³`,
`δ_e(n) = 2 log Z_e(n) − log Z_e(2n) ≤ C n⁴ e^{−a n}`, `Z_e(M) = brickSectorZ (G := Z2G) β' negEl_sq … e M`, and
`Z_e(n), Z_e(2n) > 0`.

## The argument

`y = e^{−2β'}`, `V = n³ M` sites of the torus `n³ × M`.

1. **(A) slice → 4D.** `Z_e(M) = (1/8) Σ_k χ(k·e) Z_k(M)`, `Z_k` the partition function of the torus `n³ × M` with
   the 't Hooft twist by `negEl^{k_i}` in the planes `(i, time)`. Slice half: **done**, `SectorFourier.joint_fourier`
   (joint sector = character sum of twisted traces). 4D half: **done**, `SectorTorus` (2026-11-19): the one-sheet
   proof of `TorusTwist.xtwistZ_eq_twTrace` for any central leaf keeping the spatial plaquettes
   (`xleafZ_eq_twTrace`); three sheets (`xtripleTwist`, the product of the three 't Hooft twists,
   `xtripleZ_eq_twTrace`); carried to the cube by a cast (`twTrace_eq_xleafZ_of_rest`); and
   **`brickSectorZ_xtwist`**: `brickSectorZ … e M = Re[(1/q³) Σ_r χ(−r·e) xtwistZ (slabX n M) (xtripleTwist …)]`, the
   torus with periods `(M; n, n, n)` (`slabX`). Receipt `axioms_torus.out`.
2. **(B) low temperature, general periods.** **Done, in another form**, `SectorCycles` (2026-11-19). The form above
   needs `H²` of the four-torus (a closed field with no flux is a coboundary). Poisson over the 2-cycles avoids it:
   `Σ_s y^{|c + d1 s|} = 2^{|E| − |F|} Σ_{τ : d1ᵀτ = 0} (−1)^{τ·c} G(τ)`, `G(τ) = Σ_{ω closed} y^{|ω|} (−1)^{τ·ω}`
   (`sum_twisted`, `Z2Poisson.poisson` with the weight on closed fields), the same low-temperature weight. With
   `d1`, `d2`, `d2 d1 = 0`, the `ℤ/2` sheets (closed) and the twisted torus as an explicit sum on `XSite`
   (`xd2_xd1`, `xsheetZ_closed`, `xtwistZ_sig`, `xtripleTwist_sig`), the sector average selects the cycles by their
   intersection numbers with the three sheets: **`brickSectorZ_cycles`**, `Z_e(M) = 2^{−|F|} S_e(M)`,
   `S_e(M) = Σ_{τ cycle, τ·sheet_k = e_k} G(τ)`; the `2^{−|F|}` cancels exactly in the time defect
   (`brickSectorDefect_cycles`), and the door **`jointExistenceWithGapAt₂_cycles`** takes the cycle sums as the
   `ℤ/2` input. Receipt `axioms_cycles.out`.
3. **(C) a gas with characters.** Fourier over the spatial-plane constraint: `Z_e = c · Σ_m Σ_{ω closed}
   y^{|ω|} χ((e, m)·flux(ω))`; each term is a hard-core gas of connected closed polymers with activities
   `y^{|γ|} χ(·flux(γ))` (`|·| = y^{|γ|}`; flux is additive over the polymers; non-wrapping polymers have flux 0).
   Cubic analogue: `ClosedGas` (`closedSum_eq_gas`), `ClosedGasReady` (`ready`, `log_closedSum`) — redo on `XSite`
   with signed weights (their `Gas` takes any real/complex weights with `‖w‖` in `Ready`).
4. **(D) the time covering, fibre two.** `n³ × 2M → n³ × M`: clusters that do not wrap in time go down with their term
   and have two lifts, so `2 logSum(M) − logSum(2M)` is the time-wrapping clusters only, `≤ C n³ M e^{−aM}` by cover
   number. Cubic analogue: `TorusCover`, `TorusPoly`, `TorusClusters`, `ClusterReach`, `DualStart` (fibre 16 there).
   The characters: a cluster that does not wrap at all has character 1, so the gases for different `(e, m)` differ
   only in wrapping clusters, `≤ C n³ M e^{−a min(n, M)}`.
5. **(E) the constants.** Checked by hand: `2 log|ker d1(M)| − log|ker d1(2M)| = 3 log 2` (`|ker d1| = 2^{V+3}`),
   the `1/8` of the sector average gives `−3 log 2`, the spatial constraint's `1/8` and `Σ_m e^{R_m} ≈ 8` cancel; the
   Haar `2^{−4V}` cancels. So `δ_e(M) = [2 logSum(M) − logSum(2M)] + [2 log(Σ_m e^{R_m(M)}/8) − log(Σ_m e^{R_m(2M)}/8)]`,
   both `≤ C n⁴ e^{−a n}` at `M = n`.

## Size

(A) 4D half ~ 150 lines; (B) ~ 300; (C)–(D) the eight DualStart modules on general periods with signed weights, the
bulk; (E) ~ 150. Several sessions.

## Order

(A) 4D half (done, `SectorTorus`) → (B) (done, `SectorCycles`, cycle form) → (C) (done, `SignedGas`, `SignedGasReady`) → (D) (done: (D1) `SmallExact`, (D2) `SignedTail`, (D3) `TimeCover`) → (E) (done: `CycleCount`, `CycleDefect`, `CycleDoor`) → into `SectorProduct.jointExistenceWithGapAt₂`'s second input.

## After (B): what (C)–(E) ask in the cycle form

`δ_e(n) = 2 log S_e(n) − log S_e(2n)`, `S_e(M) = Σ_{τ ∈ cyc, ι(τ) = e} G(τ)`, `ι_k(τ) = τ·sheet_k`.

* (C) `G(τ)` is a hard-core gas of connected closed polymers `γ` with activities `y^{|γ|} (−1)^{τ·γ}` (closedness is
  local; `τ·ω` is additive over components). **The identity is done**, `SignedGas` (2026-11-19): `ClosedGas`'s
  argument written once for any cube coboundary `D` (`closed_eq_gas`), on the torus with four periods `xG_eq_gas`;
  a polymer that is a coboundary has the unsigned activity for every cycle (`activity_eq_of_exact`). **The readiness is
  done**, `SignedGasReady` (same day): supports pushed to `Site n` by reduction mod `n` (1-Lipschitz on steps,
  `sep_adj`; at most `fib`-to-one, `fib` the size of its kernel), `tests`, `coverNumber_le` (`81 |γ|`), the candidate
  neighbours (`adj_nb`), `hit` (`972 · fib · t`), `ready`; **`log_xG`**: `log G(τ) = Gas.logSum (Clash) (activity τ)`
  and **`xG_pos`**: `G(τ) > 0`, for every field `τ`, under `486² · fib · y e^{81(a+1)} ≤ 1/2`, on every torus whose
  periods are multiples of `n` (`dvd_slabX`: `(M; n, n, n)` with `n ∣ M`). (C) is done.
* (D) A polymer that does not wrap is a coboundary on a box, so `τ·γ = 0` for every cycle `τ`: `log G(τ) − log G(0)`
  is a sum over wrapping clusters only, `|·| ≤ ε(M) ~ C n³ M e^{−a min(n, M)}`, uniformly in `τ`. The time covering
  of fibre two for `G(0)`: `2 log G_M(0) − log G_{2M}(0)` is the time-wrapping clusters, `≤ C n³ M e^{−aM}`.
  **(D1) done**, `SmallExact` (2026-11-20; Tom: "let attack ym"), in a stronger form than "does not wrap": a closed
  field with fewer nonzero faces than each of the periods `x 0`, `x 1`, `x 2` is `d1 s` (`exact_of_wt_lt`; no
  connectedness, nothing asked of the time period). A level with no face exists on each of the three axes
  (`exists_level`); `s` is the primitive of the faces `(0, b)` along the axis `0` from that level (`lineP`), and on the
  links along `0` across the level the primitive along the axis `1` of the whole-line sums (`hP`), which are a closed
  field of the transverse axes (`lineS_closed`); the sum over the whole plane `(0, 1)` is constant along the axis `2`
  and zero at its empty level (`planeS_zero`). **`activity_eq_of_small_slab`**: on `(M; n, n, n)` a polymer with fewer
  than `n` faces has the activity `y^{|γ|}` for every 2-cycle, whatever `M`. Receipt `scratch_smallexact/axioms.out`
  (standard axioms). So `log G(τ) − log G(0)` is a sum over the clusters holding a polymer with at least `n` faces.
  **(D2) done**, `SignedTail` (2026-11-20; an Opus agent's module, checked here: single-file check clean, axioms
  standard, `scratch_signedtail/verify_main.out`, `verify_axioms.out`). **`log_xG_sub_le`**: on `(M; n, n, n)` with
  `n ∣ M`, for every 2-cycle `τ` and every `t ≥ y` at which `log_xG`'s readiness holds,
  `|log G(τ) − log G(0)| ≤ 2 (y/t)^n · n⁴ γ_t (1 − 4γ_t)⁻¹`, `γ_t = 972 · fib · t · e^{81(a+1)}` (`epsTail`); at
  `t = √y`, `2 (√y)^n · …` (`log_xG_sub_le_sqrt`). No cover-number lower bound is needed: a polymer with at least `n`
  faces pays `y^{|γ|} ≤ (y/t)^n t^{|γ|}` from its own activity, every other entry of the cluster is bounded by
  `t^{|γ|}`, and the cluster sum at `t` is their `Gas.absolute`. Written for any gas: `abs_term_sub_le`,
  `abs_logSum_sub_le` (two weights that agree off a set `P` of labels). `fib` stays an abstract number (`fib = M/n`
  is not proved).
  **(D3) done**, `TimeCoverPoly`, `TimeCoverClusters`, `TimeCover` (2026-11-20; Tom: "deploy an opus on d3"; an Opus
  agent's modules, recompiled here in order from their source, all clean, axioms standard:
  `scratch_timecover/verify_status.out`, `verify_axioms.out`). **`time_defect_le`**: on `(M; n, n, n)` and
  `(2M; n, n, n)` with `n ∣ M`, for every `t ≥ y` at which `log_xG`'s readiness holds on both tori and every `r` with
  `2r + 4 < M`, `|2 log G_M(0) − log G_{2M}(0)| ≤ (y/t)^{r+2} (2 budget(K_M) + budget(K_{2M}))`,
  `budget K = n⁴ γ (1 − 4γ)⁻¹`, `γ = 972 K t e^{81(a+1)}`, `K` the `fib` of each torus;
  **`time_defect_le_self`**: at `M = n ≥ 5`, with `r = (n − 5)/2`. The cubic doubling (`TorusCover`, `TorusPoly`,
  `TorusClusters`, `DualStart`) ported with the separation replaced by the time distance `td`: the covering
  `proj` by `ZMod.castHom` (`TimeCov`), polymers and clusters within the radius project and lift (`term_projClu`,
  `nearEquiv`, `anear_proj`), the fibre is two (`fibK_slab`), `sum_anear_eq`; a cluster reaching time distance `d`
  holds at least `d + 1` faces (`reach_faces`, from the connected conflict graph, no cover number), and pays
  `(y/t)^{r+2}` from its own activity (`term_le_ratio`, `abs_sum_bfar_le`, the device of `SignedTail`).
  **(D) is done.**
* **(E) done**, `CycleCount`, `CycleDefect`, `CycleDoor` (2026-11-20; Tom: "Yes, Opus on (E)"; an Opus agent's modules,
  recompiled here in order from their source: exit 0, no error, `CycleCount` with unused-simp-argument warnings only;
  axioms standard on the 15 main theorems: `scratch_cycle_e/verify_status.out`, `verify_axioms.out`).
  **The count** (`CycleCount`): `card_kerM`: `|ker d1| = 2^{V+3}` on every torus with four periods (upper bound by the
  tree-gauge argument of `Z2Count` ported, lower bound by gradients plus windings); `card_kerT`: `2^{3V+3}` 2-cycles;
  `xtorus_dot_sheet`: the coordinate torus of the plane `(i, t)` meets the sheet of `j` once if `i = j` and not
  otherwise, so `card_sectorCycles`: every sector has `2^{3V}` cycles, `card_sector_double`: the count at `2M` is the
  square of the count at `M`. **`fib`**: `fib_slab`: `fib = M/n` (`fib_self` = 1, `fib_double` = 2).
  **The defect** (`CycleDefect`): `log_sum_defect_le` (abstract), `cycleSum_defect_le`: both cycle sums positive and
  `2 log S_e(n) − log S_e(2n) ≤ (y/t)^{(n−5)/2+2}(2 budget(K_n) + budget(K_{2n})) + 2 epsTail(K_n) + epsTail(K_{2n})`.
  **The door** (`CycleDoor`): `cycle_input_at` (for `n ≥ 5`, `β ≥ 875`, `P ≤ n`: the defect at `4β/7` is `≤ e^{−P}`,
  with `t = e^{−4β/7}`), `beta_ge` (`875 ≤ C.beta` on every lattice, from their band and `final_bar_gt`),
  `period_le_side`, **`cycleInput₂`** (the second input of `jointExistenceWithGapAt₂_cycles`, with `Δ = 1`), and
  **`jointExistenceWithGapAt₂_of_SO`**: the terminal at `SO(3) × ℤ/2` from the time defect of `SO(3) ⊕ 1₄` alone.
  **This plan is complete.** What remains for the terminal at `SO(3) × ℤ/2` is the first input only.
* (E) The count: `|{τ ∈ cyc : ι(τ) = e}| = |cyc|/8` (`ι` is onto: the coordinate torus of type `(i, t)` meets
  `sheet_i` once and the other sheets not at all); `|cyc| = 2^{|F| − |E|} |ker d1|` (`Z2Poisson.card_ker_mul`), and
  with `|ker d1| = 2^{V+3}` on general periods `2 log(|cyc(M)|/8) − log(|cyc(2M)|/8) = 0`. So
  `δ_e(n) = [2 log G_n(0) − log G_{2n}(0)] + O(ε)`.
