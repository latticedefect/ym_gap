"""Their SO(3) + 1_4 action has a first-order bulk transition (2026-11-23). Laboratory, not a proof.

SO3Lift.price_ad_adj: their SO Wilson action at beta is the SU(2) adjoint action (3 beta/7)(1 - chi_1/3), chi_1 =
|tr U|^2 - 1. The literature (Greensite-Lautrup 1981, Bhanot-Creutz 1981; cited in Datta-Gavai hep-lat/9708026) puts
the first-order bulk transition of that action at beta_A ~ 2.5, i.e. beta = 7 beta_A / 3 ~ 5.8 in their units.

Metropolis on an L^4 torus of SU(2) links (quaternions), action S = sum_p (beta/7)(4 - (tr U_p)^2) (their price,
(4 - (Re tr U)^2)/7, times beta). Checkerboard by direction and site parity: links of one direction at sites of one
parity share no plaquette. Two runs: a cold start lowered from beta = 8, a hot start raised from beta = 4, the same
number of sweeps at each beta. Printed: <chi_1>/3 (the adjoint plaquette) and the density of Z_2 monopoles
(SO3Lift.Monopole: cubes whose six face signs multiply to -1). A hysteresis loop is the mark of coexisting phases.

Usage: /opt/homebrew/bin/python3 bulk.py L sweeps > bulk_L<L>.out
       /opt/homebrew/bin/python3 bulk.py L sweeps fine > bulk_L<L>_fine.out   (the window 5.6 <= beta <= 6.2)
"""
import sys
import numpy as np

L = int(sys.argv[1]) if len(sys.argv) > 1 else 4
SWEEPS = int(sys.argv[2]) if len(sys.argv) > 2 else 60
rng = np.random.default_rng(20261123)
D = 4


def qmul(a, b):
    a0, a1, a2, a3 = a[..., 0], a[..., 1], a[..., 2], a[..., 3]
    b0, b1, b2, b3 = b[..., 0], b[..., 1], b[..., 2], b[..., 3]
    return np.stack([a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
                     a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
                     a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
                     a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0], axis=-1)


def qinv(a):
    return a * np.array([1, -1, -1, -1])


def sh(x, mu, s):
    """x(site + s e_mu)."""
    return np.roll(x, -s, axis=mu)


grid = np.indices((L,) * D).sum(axis=0) % 2


def staples(U, mu):
    """The six staples A_k with plaquette tr(U_mu(x) A_k) for each nu != mu (forward and backward)."""
    out = []
    for nu in range(D):
        if nu == mu:
            continue
        # forward: U_nu(x+mu) U_mu(x+nu)^-1 U_nu(x)^-1
        f = qmul(qmul(sh(U[nu], mu, 1), qinv(sh(U[mu], nu, 1))), qinv(U[nu]))
        # backward: U_nu(x+mu-nu)^-1 U_mu(x-nu)^-1 U_nu(x-nu)
        bnu = sh(sh(U[nu], mu, 1), nu, -1)
        b = qmul(qmul(qinv(bnu), qinv(sh(U[mu], nu, -1))), sh(U[nu], nu, -1))
        out.append(f)
        out.append(b)
    return out


def random_near(shape, eps):
    v = rng.normal(size=shape + (3,)) * eps
    a0 = np.sqrt(np.maximum(1 - np.sum(v * v, axis=-1), 0))[..., None]
    q = np.concatenate([a0, v], axis=-1)
    return q / np.linalg.norm(q, axis=-1, keepdims=True)


def sweep(U, beta, eps=0.5, hits=3):
    acc = 0
    for mu in range(D):
        for par in (0, 1):
            mask = grid == par
            A = staples(U, mu)
            for _ in range(hits):
                R = random_near((L,) * D, eps)
                Unew = qmul(R, U[mu])
                dS = np.zeros((L,) * D)
                for Ak in A:
                    t_old = 2 * qmul(U[mu], Ak)[..., 0]
                    t_new = 2 * qmul(Unew, Ak)[..., 0]
                    dS += (beta / 7.0) * ((4 - t_new ** 2) - (4 - t_old ** 2))
                ok = mask & (rng.random((L,) * D) < np.exp(-np.minimum(dS, 50)))
                U[mu][ok] = Unew[ok]
                acc += ok.sum()
    return acc / (D * L ** D * hits)


def measure(U):
    """<chi_1>/3 over the plaquettes, and the density of Z_2 monopoles: cubes whose six face signs sign(tr U_p) multiply
    to -1 (SO3Lift.Monopole; invariant under U_l -> -U_l, which the adjoint action does not see)."""
    sg = {}
    chi, cnt = 0.0, 0
    for mu in range(D):
        for nu in range(mu + 1, D):
            P = qmul(qmul(U[mu], sh(U[nu], mu, 1)), qinv(qmul(U[nu], sh(U[mu], nu, 1))))
            tr = 2 * P[..., 0]
            chi += np.sum(tr ** 2 - 1)
            cnt += tr.size
            sg[(mu, nu)] = np.sign(tr)
    mono, cubes = 0.0, 0
    for a in range(D):
        for b in range(a + 1, D):
            for c in range(b + 1, D):
                prod = (sg[(a, b)] * sh(sg[(a, b)], c, 1) * sg[(a, c)] * sh(sg[(a, c)], b, 1)
                        * sg[(b, c)] * sh(sg[(b, c)], a, 1))
                mono += np.sum(prod < 0)
                cubes += prod.size
    return chi / (3 * cnt), mono / cubes


betas = [4.0, 4.5, 5.0, 5.4, 5.7, 6.0, 6.3, 6.6, 7.0, 7.5, 8.0]
if len(sys.argv) > 3 and sys.argv[3] == "fine":
    betas = [5.6, 5.7, 5.75, 5.8, 5.85, 5.9, 5.95, 6.0, 6.1, 6.2]
res = {}
for label, order, start in [("cold, lowered", betas[::-1], "cold"), ("hot, raised", betas, "hot")]:
    if start == "cold":
        U = np.zeros((D,) + (L,) * D + (4,))
        U[..., 0] = 1.0
    else:
        U = random_near((D,) + (L,) * D, 10.0)
    for b in order:
        for _ in range(SWEEPS):
            sweep(U, b)
        ms = []
        for _ in range(SWEEPS):
            sweep(U, b)
            ms.append(measure(U))
        ms = np.array(ms)
        res[(label, b)] = (ms[:, 0].mean(), ms[:, 1].mean())
print(f"L = {L}, {SWEEPS} sweeps to settle and {SWEEPS} to measure at each beta (their units; beta_A = 3 beta/7)")
print(f"{'beta':>5} {'beta_A':>6} | {'<chi1>/3 cold':>13} {'mono cold':>9} | {'<chi1>/3 hot':>12} {'mono hot':>8} | gap")
for b in betas:
    c = res[("cold, lowered", b)]
    h = res[("hot, raised", b)]
    print(f"{b:5.2f} {3 * b / 7:6.3f} | {c[0]:13.4f} {c[1]:9.4f} | {h[0]:12.4f} {h[1]:8.4f} | {c[0] - h[0]:6.3f}")
