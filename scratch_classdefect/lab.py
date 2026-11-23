"""The within-class defect on their kernel: SU(2), the class model's step against the glueball (2026-11-23).

Tom, 2026-11-23: "Yes, onto their kernel" (the within-class defect of scratch_fold: compressing E8's nodes by the
half-step leaves the slow mode inside the classes, as up the tower, IcosianTower.rate_eq_floor).

The class route (ClassClock, IcosianTower.ClassTimeInputTower) asks a class model of their reference-level theory:
its truncated two-point function at time distance t (in level-0 lattice steps) equal to ⟨EΦ, Sᵗ E₀Ψ⟩, S the half-step
with a holonomy, whose rate is max(κ, a²) with a the within-class step (HolonomyLetter: a one-link bound; the best is
the top letter, letterBound_iff). Up the tower κ → 0 and the within-class step is all that is left.

The test. The time field forces the within-class step to decay at their physical rate per lattice step, a·m. The free
within-class step at their own coupling is the spin-½ letter of their link weight e^{−β(1 − Re tr/2)}:
ℓ(β) = I₂(β)/I₁(β) (scratch_holonomy: the step's eigenvalues are the letters). The defect is the ratio of the two
rates, and the effective coupling β_eff with −log ℓ(β_eff) = a·m.

Data (SU(2), Wilson action, β = 4/g²):
  a√σ = 0.1871(10) at β = 2.50, 0.0911(4) at β = 2.74 (Teper's review hep-th/9812187; Bali et al. hep-lat/9308003);
  m(0++)/√σ = 3.781(23), continuum (Athenodorou–Teper 2021, Table 34).
Beyond the data: two-loop asymptotic freedom, a√σ = C (b0 g²)^(−b1/(2 b0²)) exp(−1/(2 b0 g²)), normalised at β = 2.74
(physics, not Lean; SU(2) is known to scale only roughly at these β, and the check below says how roughly).
"""
import math

b0 = 11 / (24 * math.pi ** 2)                 # SU(2): 11N/(48π²)
b1 = 34 * 4 / (3 * (16 * math.pi ** 2) ** 2)  # SU(2): 34N²/(3(16π²)²)


def log_I(n, x, K=400):
    """log of the modified Bessel function I_n(x): the series for moderate x, the asymptotic expansion for large."""
    if x < 60:
        terms = [(2 * k + n) * math.log(x / 2) - math.lgamma(k + 1) - math.lgamma(k + n + 1) for k in range(K)]
        m = max(terms)
        return m + math.log(sum(math.exp(t - m) for t in terms))
    mu = 4 * n * n
    s, term = 1.0, 1.0
    for k in range(1, 8):
        term *= -(mu - (2 * k - 1) ** 2) / (k * 8 * x)
        s += term
    return x - 0.5 * math.log(2 * math.pi * x) + math.log(s)


def letter(beta):
    return math.exp(log_I(2, beta) - log_I(1, beta))


def letter_rate(beta):
    """−log of the spin-½ letter; for large β it is ≈ 3/(2β) (I₂/I₁ ≈ 1 − 3/(2β))."""
    if beta > 1e6:
        return 1.5 / beta + 1.5 / beta ** 2
    return -math.log(letter(beta))


def log_asqrt_sigma(beta, ref=(2.74, 0.0911)):
    g2 = 4 / beta
    g2r = 4 / ref[0]
    f = lambda g: -b1 / (2 * b0 ** 2) * math.log(b0 * g) - 1 / (2 * b0 * g)
    return math.log(ref[1]) + f(g2) - f(g2r)


ratio_mass = 3.781
print("== the scaling check ==")
pred = math.exp(log_asqrt_sigma(2.5))
print(f"   two-loop from β = 2.74 to 2.50: a√σ = {pred:.4f}; measured 0.1871(10): off by {pred / 0.1871:.2f}×")

print("\n== the measured couplings ==")
for beta, s in [(2.50, 0.1871), (2.74, 0.0911)]:
    am = ratio_mass * s
    lr = letter_rate(beta)
    lo, hi = 1e-3, 1e7
    for _ in range(200):
        mid = math.sqrt(lo * hi)
        (lo, hi) = (mid, hi) if letter_rate(mid) > am else (lo, mid)
    print(f"   β = {beta}: a·m(0++) = {am:.4f};  free within-class step at β: rate −log ℓ = {lr:.4f}"
          f" (ℓ = {letter(beta):.4f});  defect (step / glueball) = {lr / am:.3f};  β_eff = {lo:.3f} (β_eff/β = {lo / beta:.3f})")
    print(f"      strong coupling's glueball, a tube of four plaquettes, −4 log ℓ = {4 * lr:.4f}: {4 * lr / am:.2f}× the measured a·m")

print("\n== carried by asymptotic freedom to larger β ==")
print(f"{'β':>12} {'log(a·m)':>16} {'−log ℓ(β)':>12} {'log(defect)':>14} {'log β_eff':>14}")
for beta in [3.0, 4.0, 6.0, 10.0, 30.0, 100.0, 1e3, 1e4, 6.5e5]:
    lam = math.log(ratio_mass) + log_asqrt_sigma(beta)
    lr = letter_rate(beta)
    # β_eff: −log ℓ(β_eff) = a m, and −log ℓ(x) ≈ 3/(2x) for large x, so log β_eff ≈ log(3/2) − log(a m)
    lbe = math.log(1.5) - lam
    print(f"{beta:>12.4g} {lam:>16.6g} {lr:>12.4e} {math.log(lr) - lam:>14.6g} {lbe:>14.6g}")
print("\n   at their reference coupling (above 6.5·10⁵): the free within-class step is too fast by e^(1.75·10⁶) in rate;")
print("   a class model must put its holonomy at β_eff ≈ e^(1.75·10⁶). The within-class defect is asymptotic freedom's")
print("   exponential: it is not a property of one link at any polynomial coupling.")
