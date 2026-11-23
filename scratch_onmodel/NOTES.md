# S5 against what we have: rh-lean, openai-math, and our own stiffness door (2026-11-23)

Tom, 2026-11-23: "I doubt you have looked at everything that could solve s5 .. challeng the assumptions"; "why are you
not modeling this an brinding it into the kernal.. again YOU ARE NOT sersiouly looking at rh-lean"; "or seriously
looking at what we have"; "not just that but all the dimensional stuff is in here". A reading and a model, not a
proof. Nothing here is in Lean yet.

## Read in full

* rh-lean `dag/YM_MAP.md`; intake `plans_2026-11-15/hecke_blocking`, `hecke_walk`; `plans_2026-11-19/heat_step`;
  `plans_2026-11-18/overlap_gap`.
* openai-math `overview.tex`, families 215 (planar O(n)), 265, 268, 270, 271, 282, 216; the paper
  `Exponential-decay-in-two-dimensional-classical-On-models` (`main.tex`, `rotation.tex`, `annulus.tex`; `clusters.tex`
  not yet).
* ours: `PenaltyOne.doublingDefect_eq_levelZero`, `StiffnessIteration` (header), `ProofPath` P1–P3, `CommutatorForm`
  (header), `FourthWard` (header), the spec (`ChallengeSpec.lean`, `PublicWilson.lean`).

## What they give S5

1. **The time defect is rh-lean's home/swap count.** `hecke_walk`: `(Tr Bᵏ)²` counts two walkers both coming home,
   `Tr B²ᵏ` counts them swapping homes, and `home_ge_swap` is `D ≥ 0`. Our defect `2 log Z(n) − log Z(2n)` is
   `log(home/swap)` for the transfer kernel. `cloud_forgets167` is S5's shape at level 167: one-step contraction `8/9`
   off the photon, and the walk forgets its start. Brought to the lattice, the same bound reads
   `D(n) ≤ 2 log(1 + Σ_{i≥1} r_iⁿ)`, with `Σ_{i≥1} r_i^{2t} = ∫ χ²(Pᵗ(a,·) ‖ π) dπ(a)` for the ground-state walk `P`.
   So S5 is mixing of the vacuum walk in half its period. The factor rh-lean carries, `M/m_s` (fixed at 15 states), is
   `e^{O(n³)}` on a torus: that is the volume obstruction, in rh-lean's own formula.
2. **Their kernel already carries the cutoff to level 0.** `History.partition_eq` (used in
   `PenaltyOne.doublingDefect_eq_levelZero`): each Wilson partition function at the cutoff is the integral of the
   level-0 effective density on the torus of spacing one, at `bar`. S5 is then a statement about level-0 densities at
   one fixed coupling, once the two volumes share their bare coupling (F6 of PLAN: not known for their families).
3. **openai-math family 215 is the two-dimensional twin of the whole problem.** It proves exponential decay for the 2D
   O(n) model, n ≥ 3, at every temperature, and constructs the massive continuum limit of O(3). It also gives the exact
   O(4) mass, `m(β) ~ 32 e^{π/4−1/2} √β e^{−πβ}`. O(4) spins live on S³ = SU(2). The engine:
   * the Ward identities of spatially varying rotations about two non-commuting axes, at fourth order, give the
     family inequality `R(Q, Q̄) ≤ K_rot(β) ‖T‖²_HS + β Σ min(…)`, uniform in the graph and in the pins;
   * on an annulus pinned at relative angle `t`, `R_t = −Z''/Z` is the twist stiffness. Modes with shell `r` weighted
     `r^{−3/2}` give the commutator response `λ_N ≥ ½ log N`, at cost `O(log N)`. So `R_t ≤ C_β/log N`, and
     `Z(π)/Z(0) ≥ 1 − C_β/log N` at every β;
   * the crossing probability of a sign cluster is exactly `1 − Z(π)/Z(0)`. Disjoint pinned annuli are independent,
     and coarse paths give exponential decay.
4. **Our ProofPath P1–P3 is that architecture, transcribed on 2026-11-18** (from the O(3) paper's stiffness iteration).
   * `StiffAt` is the twist stiffness of a pinned cell; P2 is the annulus bound; P3 is the cluster step.
   * The Ward identities are proved through fourth order: `CommutatorForm.ward_wedge`, `FourthWard.fourth_noncommuting`,
     `fourth_plane`. The gauge commutator of two link functions is their wedge at the plaquette's base corner,
     `½ (f ∧ h) [A, B]`.
   * The record left open the inequality on commutator forms, hence the gain: "in four dimensions the counterpart has
     to be re-derived".

## The model: where 4D differs from 2D

* **2D O(n).** The commutator signal `S(f, f̄)` and the twist directions `df` are both first order in the momentum.
  Over shells, the gain is `Σ r · r^{−3} · r = log N` and the Hilbert–Schmidt cost is `Σ_p r_p^{−2} = log N`. The cross
  terms `S(f_i, f_j)` become derivative-small by the gradient adjustment `S(f,g) ± ½ d(fg)`.
* **4D gauge, link tests.** The wedge signal is zeroth order: constant non-commuting potentials already make field
  strength, `F = [A, A]`.
  * With one common polarization `ε`, the unconjugated cross wedges vanish identically (`ε ∧ ε = 0`), so every cross
    term of the O(n) proof drops out.
  * If the twist directions were the exterior derivative `dF` (first order), the count would be gain
    `Σ r³ · r^{−4} = log N` and cost `log N`: the same log as in 2D, because 4D is the gauge field's marginal
    dimension.
  * But in the exact corner bookkeeping (`FourthWard`: `F₁ − F₄` at the base corner, `F₂`, `−F₃` at the other two),
    the twist directions are zeroth order component by component. Only their sum around the plaquette is `dF`. So
    the Hilbert–Schmidt cost is as large as the gain, and the bound gives nothing.
  * Collecting the corners at the base conjugates by partial holonomies: the covariant derivative `d_U F`. Its error
    `[log U, F]` is of order `g`, and it does not shrink with `N`.
* **So the 4D gain needs a background in which the links are smooth at the scale of the annulus.** That is what a
  renormalisation-group step supplies. Their kernel has an exact probability kernel from each level to the next, with
  bounds on the effective action at every level (P2 of PLAN §"their proof"). The model: run the O(n) annulus estimate
  on their level-m effective densities, where the field is small and smooth on blocks, instead of on the Wilson weight.
  This is untested. The first check is the cost of the covariant family on a smooth background, against `λ_N²`.

## The test (Tom: "Yes, test it")

**What it computes.** Deterministic quantities only: the family against three frozen backgrounds. The family
inequality itself is not tested under the measure.
* **The family:** link functions `c_p φ ε e^{iP·x}` along one su(2) axis, for `1 ≤ |p|∞ ≤ N`, on a 4D torus of side
  `L = 4N`. They share one polarization `ε = (e₁ + i e₂)/√2`.
* **The twist directions:** the four corner pieces of each plaquette, carried to the base point by the background, as
  in `FourthWard`.
* **The cost:** `‖G‖²_F`, where `G` is the Gram matrix of the twist directions, computed through the FFT of the corner
  correlations.
* **The figure of merit:** `Γ = λ² ‖h̃‖² / ‖G‖²_F`. It is the factor by which the family bound beats the trivial bound
  `R ≤ β ‖h̃‖²`, up to `K_rot` and `β`.
* **Structural facts used:** the unconjugated cross wedges vanish identically, since only links 1 and 4 enter the base
  word and `ε ∧ ε = 0`. The gain `λ = ½ Σ w_p` does not depend on the background.

**Checked.** On the trivial background, `G` is diagonal (off-diagonal share `2·10⁻¹⁶`). `Γ` equals the closed form to
every printed digit (`twist4d.py`).

**First run: the torus with nothing pinned (`twist4d.out`, `twist4d_opt.out`). The wrong target.**
* There, a uniform twist can be removed by constant non-commuting link shifts.
* The pure-gauge mode `p = (N, −N, 0, 0)`, whose polarization is parallel to `e^{iP} − 1`, carries the signal at zero
  cost (`Γ_opt ~ 10²⁸`).
* The O(n) paper pins its boundaries for this reason. The correct target is `StiffAt`'s: the uniform twist inside a
  pinned cell.

**The pinned cell (`twist4d_cell.py`, `twist4d_cell.out`).** Each link function carries a profile
`φ = Π cos²(π x_k/(4N))` that vanishes on the boundary layer. The target is `h̃ = φ²` on the (1,2) plaquettes.
`Γ_opt` uses the best weights for the diagonal cost, `Γ_opt = (‖h̃‖²/4) Σ_p 1/d_p²`.

| background | N = 2 | 4 | 6 | 8 | 10 | 12 |
|---|---|---|---|---|---|---|
| trivial | 0.091 | 0.152 | 0.196 | 0.229 | 0.254 | 0.275 |
| smooth (`2π/L` per link) | 0.029 | 0.062 | 0.108 | 0.144 | 0.157 | 0.186 |
| rough, `g = 0.05` | 0.088 | 0.136 | 0.164 | 0.179 | 0.188 | 0.193 |
| rough, `g = 0.1` | 0.079 | 0.107 | 0.116 | 0.120 | 0.121 | 0.122 |
| rough, `g = 0.2` | 0.060 | 0.061 | 0.060 | 0.060 | 0.059 | 0.058 |
| rough, `g = 0.4` | 0.033 | 0.026 | 0.024 | 0.022 | 0.022 | 0.021 |
| rough, `g = 0.8` | 0.018 | 0.012 | 0.010 | 0.009 | 0.009 | 0.009 |

* **Trivial and smooth backgrounds:** the gain grows like `log N`. On the trivial background `Γ_opt/H_N` rises from
  0.061 to 0.089.
* **Rough backgrounds (independent link noise `g`, a stand-in for lattice-scale fluctuation):** the gain is capped in
  `N`, and the cap rises as `g` falls. The cap holds for every choice of weights, because
  `‖G‖²_F ≥ Σ_p G_pp²`: the diagonal bounds the full `Γ` from above. The cap is where the first-order signal of a
  shell, `r/N`, meets the noise `g`.

**The off-diagonal terms (`twist4d_offdiag.out`, `twist4d_offdiag_N6.out`, `twist4d_shells.py`,
`twist4d_shells_N8.out`).**
* With the profile they are about 85% of the cost. The full-to-diagonal ratio, trivial background, N = 2 … 6:
  6.04, 6.52, 6.82, 7.05, 7.23.
* Shell by shell at N = 8, with 200 sampled rows, the factor `Σ_q |G_pq|²/G_pp²` is 5.2 at `r = 1`, from 12.5 to 13.9 on
  `r = 2 … 7`, and 11.0 on the edge shell.
* It is bounded: the profile couples a mode only to neighbours within distance 2. Every shell contributes about
  equally to the cost, so the ratio converges, and the log gain survives the full Gram matrix.

**Reading.**
* The O(n) log gain carries over to 4D gauge theory in the pinned cell, on backgrounds smooth at the cell's scale.
* On a background rough at the lattice scale, one cell gives a bounded improvement, not the decay. That is the shape of
  P2 as stated (`OneDoublingAt`: a fixed drop per doubling).
* For that to iterate, each level must be smooth at its own block scale. Their kernel's levels are such a sequence, at
  couplings with `g ≤ 1/√bar ≈ 1.2·10⁻³`.
* **Open, and now concrete:** the family inequality under the measure on such a level, and whether the levels compound
  the bounded drops into P2.

## Not done

* `clusters.tex` and the Lean `ClassicalON` (117 files, Lean 4.34.1, another Mathlib) are not read file by file.
* rh-lean `plans_2026-11-22/hecke_touch/NOTES.md` (1413 lines) is not read.
* Families 268 (Haldane gap, 1D), 265 (2D area law), 271 (3D Bloch), 270 (SU(N) BFSS), 282 (4D scale to conformal) are
  read at the summary only.
