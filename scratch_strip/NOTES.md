# The Vitali door's input, measured on SU(2) (2026-11-24)

Tom, 2026-11-24: "what is one things that we are missing and can we take a swing to move towards the proof. use your
intuittion and give it a shot".

**The one thing.** Every door needs the gap at weak coupling; the record proves it only at strong coupling (the flip's
base, `β ≤ 1/20`). The one bridge proved in Lean is analytic: `VitaliDoor.tendsto_of_localBound`. If `Zc(n⁴; z) ≠ 0` and
the doubling ratio `Zc(2n × n³; z)/Zc(n⁴; z)²` is locally bounded on a complex neighbourhood `U` of the segment, at all
large `n`, then the defect `P(β, n) → 0` at every real `β` of `U` (`LocalBoundAt`); with `TrajectoryCompressionAt` it is
S5 at their reference coupling (`TrajectoryDoor.FamilyTrajectoryLocal`). This lab measures that input for SU(2).

**Literature, the zeros** (not checked against the full texts; from the abstracts): the Iowa group (Denbleyker, Du, Liu,
Meurice, Zou, arXiv:1005.1993; arXiv:0810.1792) finds that the Fisher zeros of the 4D SU(2) Wilson theory on `L⁴`
stabilise at a distance greater than 0.15 from the real `β` axis as the volume grows.

**Run.** `strip.py` (SU(2) heat bath, Kennedy–Pendleton, checked: `⟨½ tr U_P⟩ = β/4` at `β = 0.5`, `0.610` at `β = 2.3`),
`scan.py` (`sage -python scan.py 2,4,6 4000`, 226 s on 15 cores), output `scan_2_4_6.out`, `scan_2_4_6.json`. Energy
`E = Σ (1 − ½ tr U_P)`, their `xenergy` for SU(2); tori `n⁴` and `2n × n³`, their `cubeT`, `longT`.
* `D1 = ⟨E⟩_long − 2⟨E⟩_cube = P'(β)`, and `P(β) = ∫₀^β D1` since `Z(0) = 1`: the doubling defect itself.
* `D2 = Var_long − 2 Var_cube = −P''(β)`: at `z = β + iy`, `log|ratio| = −P + (y²/2) P'' + O(y⁴)`, so a bounded `P''` is
  a bounded ratio in a strip.

**Found.**
1. **The defect jumps at each torus's own deconfinement point, and the jump runs to weak coupling with the size.**
   `P(β, n)` is zero within errors at strong coupling and rises to 3–4 above a coupling that grows with `n`: about
   `1.75` (`n = 2`), `2.25` (`n = 4`), `2.5` (`n = 6`), the deconfinement couplings at `N_t = 2, 4, 6` (with
   `scratch_halfturn`: `1.85`, `2.25`). So at a fixed coupling the defect falls once the torus is past its own
   deconfinement point, which is what the Vitali door concludes.
2. **The curvature of the defect stays of order one where it can be measured.** `|P''| ≲ 7` at `n = 2` (`+7.0 ± 2.0`
   at the jump) and within `±30` (errors `±20–50`) at `n = 4`. At `n = 6` the errors are `±100–280` (a difference of
   variances of order `10⁴`) and nothing can be said. The direct reweighting `R(y)` is noise beyond `n = 2` except at
   `y = 0.05`.
3. **Reading.** In the scaling regime `P(β, n)` depends on `n a(β)`, `log(1/a) ≈ β/slope`, so its jump has a fixed width
   in `β` and `P''` a bounded size, while the jump itself leaves every fixed segment `[0, B]` as `n` grows. The only
   zeros that come near the axis would be those of each torus's own deconfinement crossover, and they run off; the
   infinite-volume zeros stay `> 0.15` away (Iowa). Both point to `LocalBoundAt` round any fixed `[0, B]` for SU(2).

**What it does not.** It is SU(2) on tori up to `6⁴`, `β ≤ 3`, statistics that cannot see `P''` at `n = 6`; their reference
coupling is `6.5·10⁵`. It is evidence for an input, not a proof of it. SU(3) (now `SU3Group.gauge₃`) is not run; its
Fisher zeros come closer to the axis near the fundamental–adjoint endpoint, and it is the case to measure next.
