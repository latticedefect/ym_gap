# The 4D theory against the closed 2D form (2026-11-23)

Tom, 2026-11-23: "the 4D ym gaps project to 2D in reality why quarks are confied it compresses think of those
traingles rotating and compressing down then flipping which the high level are off but the start is right"; "so make
them closed force it"; "Yes, run it". A laboratory, not a proof.

Files: `proj.py` (the loops), `run.sh` (the nine jobs), `runs/*.json` (receipts: every measurement), `analyze.py`,
`analyze.out`.

## The question

In two dimensions the theory is closed. The plaquettes are independent, every Wilson loop of area `A` is exactly
`u(b)^A` with `u = I₂(b)/I₁(b)`, every Creutz ratio is `−log u`, and there is no perimeter term (`TorusTwoD`; Migdal).
Compression is exact: gluing four plaquettes gives `u⁴`. Here the question is which 2D coupling `b` a 4D loop of size
`R` corresponds to, and whether it is one number.

## Method

* SU(2), their Wilson action `exp(−β Σ (1 − tr U_p/2))`. The crossover lab's heat bath and overrelaxation
  (`scratch_crossover/su2_lab.py`). Hot start, 200 thermal sweeps, 400 measurements two sweeps apart.
* Tori: `12⁴` at `β = 1.8–2.5`, `16⁴` at `2.5–2.7`.
* All `R × T` loops up to `6 × 6`, in all six planes, at every position, both orientations.
* `χ(R) = −log[W(R,R) W(R−1,R−1)/W(R,R−1)²]`, with `χ(1) = −log W(1,1)`. **`b(R)` solves `−log u(b) = χ(R)`**: the
  coupling of the closed 2D theory with the same Creutz ratio at scale `R`. Errors: jackknife over 20 bins. Only scales
  with relative error below 25% are kept.
* **Checks.** The plaquette is 0.6023, 0.6298, 0.6520 at `β = 2.3, 2.4, 2.5` (literature 0.6022, 0.6300, 0.6522). At
  `β = 2.5`, `12⁴` and `16⁴` agree within errors at every `R`.

## Results

The 2D coupling `b(R)`, as a multiple of `β`:

| β | R = 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|
| 1.8 | 1.14 | 1.21 | 1.17 | | |
| 2.0 | 1.23 | 1.42 | 1.56 | | |
| 2.2 | 1.37 | 1.87 | 2.34 | 2.41 | |
| 2.3 | 1.45 | 2.24 | 3.22 | 3.82 | |
| 2.4 | 1.52 | 2.65 | 4.33 | 6.07 | |
| 2.5 (`16⁴`) | 1.57 | 2.99 | 5.56 | 8.43 | 10.2 |
| 2.6 | 1.60 | 3.25 | 6.53 | 11.3 | 16.5 |
| 2.7 | 1.63 | 3.47 | 7.39 | 12.7 | 18.5 |

* **The start is right.** At the plaquette, `b(1)` is 1.1–1.6 times `β`. A 4D plaquette is close to the closed 2D
  theory at its own coupling. At strong coupling (`β = 1.8`) the 2D coupling hardly moves with the scale: 1.14, 1.21,
  1.17 times `β`.
* **The higher levels are off: the 2D coupling runs.** In two dimensions `b(R) = β` at every `R`. In four it grows with
  the scale, faster at weaker coupling: by `R = 5` it is 18 times `β` at `β = 2.7`. Across `β = 2.2–2.7` the largest
  reliable `b(R)` grows like `e^{4.7 β}`.
* **That is not yet its limit.** At `R = 5` the Creutz ratio still carries the Coulomb part: at `β = 2.5` it is
  0.060–0.064, while the string tension is `σa² = 0.0350` (`a√σ = 0.1871`, the value `scratch_classdefect` cites). The
  string tension's own 2D coupling is `b(∞) = 43` at `β = 2.5` and `181` at `2.74`. That is a growth `e^{5.96 β}`
  between the two, near asymptotic freedom's `e^{(6π²/11) β} = e^{5.38 β}` (since `b ≈ 3/(2σa²)` and `σa² ∝ a²`).
* **The 4D loop has a perimeter term the closed form lacks.** Fitting `−log W = s RT + p(R + T) + c` on `R, T ≥ 3` gives
  `p ≈ 0.36–0.50` at `β = 2.4–2.7`. That is the self-energy of the boundary, from the two directions the plane does not
  see. The fits at `β ≤ 2.2` are dominated by noise and are not used.
* **Migdal–Kadanoff, per unit area** (`scratch_mkflow`'s step; the block of side `2ᵏ` has `−log a⁽ᵏ⁾/4ᵏ`), against the
  measured `χ` at `R = 2, 4`: at `β = 2.7` it gives 0.145 and 0.040 against 0.169 and 0.044. At `β = 2.3` it gives 0.172
  and 0.048 against 0.318 and 0.181. Migdal–Kadanoff puts too little action on each unit of area at short distance and
  strong coupling (its moved bonds are too strong), and comes closer at weaker coupling. The comparison is rough: its
  block letter is not a Creutz ratio.

## What it says

* **The projection holds for the area part, with a running coupling.** Once the perimeter is removed, the 4D loop's
  area dependence is that of a 2D theory, as dimensional reduction (Ambjørn–Olesen–Peterson, Greensite) says. Its
  coupling is not `β`: it flows with the scale and settles only beyond the correlation length, at a value exponentially
  larger in `β`. That is dimensional transmutation, seen in the 2D coupling. It is the same object as `ClassDefect`'s
  `β_eff`. There the matching was the mass, `∝ a`, giving `e^{2.69 β}`. Here it is the string tension, `∝ a²`, giving
  about `e^{5.4–6 β}`.
* **Closing it is the compression step.** The 2D theory is closed at each scale, but which 2D theory depends on the
  scale. Forcing the 4D theory onto one closed 2D theory would fix `b(R) = b`, which the data rule out. What a proof
  needs is that the running stays on the confining side at every scale, with a uniform rate. That is
  `CompressionDoor.CompressionAt`, open, and `BondMoving` shows a two-sided bond-moving bound alone cannot give it.
* **Not shown.** Anything at `β > 2.7`, loops beyond `6 × 6`, adjoint loops (which screen at large distance, so the 2D
  reduction holds only for the fundamental string), or any statement about their family at their couplings.
