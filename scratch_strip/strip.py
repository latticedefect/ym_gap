"""The Vitali door's input, measured: the doubling ratio of SU(2) at complex coupling (2026-11-24).

Laboratory, not a proof. VitaliDoor.LocalBoundAt / StripBoundAt ask, on a complex neighbourhood of the real coupling
segment and at all large sides n: (a) Zc(n^4; z) != 0 (no Fisher zeros), (b) |ratio(n; z)| bounded, where
ratio = Zc(n^3 x 2n; z) / Zc(n^4; z)^2 (= e^{-P} on the real axis, P the doubling defect). Zc(x; z) = ∫ e^{-z E},
E = Σ_plaquettes (1 - ½ tr U_P) (their price for SU(2)). The Iowa group (Denbleyker et al., arXiv:1005.1993) measured
(a) for SU(2): the zeros stabilise at distance > 0.15 from the real axis. This measures (b).

At real b and complex z = b + iy: |ratio(z)| = e^{-P(b)} R(y),  R(y) = |<e^{-iyE}>_long| / |<e^{-iyE}>_cube|^2, the
reweighting factors from a heat-bath run at b on each torus. e^{-P} <= 1, so (b) holds where R stays bounded.
Second order: log R ≈ -(y²/2)(Var_long - 2 Var_cube) = (y²/2) d²P/db²: (b) is the boundedness of the curvature of the
defect, which is a finite-size effect.
"""
import sys, time
import numpy as np

rng = np.random.default_rng(20261124)

def qmul(a, b):
    a0, av = a[..., 0], a[..., 1:]
    b0, bv = b[..., 0], b[..., 1:]
    c0 = a0 * b0 - np.sum(av * bv, axis=-1)
    cv = a0[..., None] * bv + b0[..., None] * av - np.cross(av, bv)
    return np.concatenate([c0[..., None], cv], axis=-1)

def qconj(a):
    return np.concatenate([a[..., :1], -a[..., 1:]], axis=-1)

def sh(U, mu, s):  # U(x + s mu) as an array indexed by x
    return np.roll(U, -s, axis=mu)

class Lattice:
    def __init__(self, dims):
        self.dims = tuple(dims)
        self.U = np.zeros((4,) + self.dims + (4,)); self.U[..., 0] = 1.0
        grids = np.indices(self.dims)
        self.par = (grids.sum(axis=0) % 2)
        self.nplaq = 6 * int(np.prod(self.dims))

    def staple(self, mu):
        U = self.U
        A = np.zeros(self.dims + (4,))
        for nu in range(4):
            if nu == mu: continue
            # forward: U_nu(x+mu) U_mu(x+nu)^† U_nu(x)^†
            A += qmul(qmul(sh(U[nu], mu, 1), qconj(sh(U[mu], nu, 1))), qconj(U[nu]))
            # backward: U_nu(x+mu-nu)^† U_mu(x-nu)^† U_nu(x-nu)
            Unm = sh(U[nu], nu, -1)
            A += qmul(qmul(qconj(sh(Unm, mu, 1)), qconj(sh(U[mu], nu, -1))), Unm)
        return A

    def heatbath(self, beta):
        for mu in range(4):
            for p in (0, 1):
                A = self.staple(mu)
                mask = self.par == p
                a = A[mask]
                k = np.sqrt(np.sum(a * a, axis=-1))
                V = a / k[:, None]
                alpha = beta * k
                w0 = kp(alpha)
                r = rng.normal(size=(len(w0), 3)); r /= np.linalg.norm(r, axis=1)[:, None]
                W = np.concatenate([w0[:, None], np.sqrt(np.clip(1 - w0 ** 2, 0, None))[:, None] * r], axis=1)
                # U A = k W V^† V ... we need U with ½tr(U V) = w0: U = W V^†
                self.U[mu][mask] = qmul(W, qconj(V))

    def energy(self):
        U = self.U
        E = 0.0
        for mu in range(4):
            for nu in range(mu + 1, 4):
                P = qmul(qmul(U[mu], sh(U[nu], mu, 1)), qmul(qconj(sh(U[mu], nu, 1)), qconj(U[nu])))
                E += np.sum(1.0 - P[..., 0])
        return E

def kp(alpha):  # Kennedy-Pendleton: w0 with density ∝ sqrt(1 - w0²) e^{alpha w0}
    out = np.empty_like(alpha); todo = np.arange(len(alpha))
    while len(todo):
        a = alpha[todo]
        r1, r2, r3, r4 = (1 - rng.random((4, len(todo))))
        lam2 = -(np.log(r1) + np.cos(2 * np.pi * r2) ** 2 * np.log(r3)) / (2 * a)
        ok = r4 ** 2 <= 1 - lam2
        out[todo[ok]] = 1 - 2 * lam2[ok]
        todo = todo[~ok]
    return out

def run(dims, beta, ntherm, nmeas):
    L = Lattice(dims)
    for _ in range(ntherm): L.heatbath(beta)
    Es = np.empty(nmeas)
    for i in range(nmeas):
        L.heatbath(beta); Es[i] = L.energy()
    return Es

def reweight(Es, y):
    """<e^{-iyE}> as modulus, with the mean factored out (the phase does not matter for |.|)."""
    d = Es - Es.mean()
    return np.abs(np.mean(np.exp(-1j * y * d)))

if __name__ == "__main__":
    ns = [int(a) for a in sys.argv[1].split(",")] if len(sys.argv) > 1 else [2, 4, 6]
    betas = [float(a) for a in sys.argv[2].split(",")] if len(sys.argv) > 2 else [1.0, 2.0, 2.3, 2.6, 3.0]
    nmeas = int(sys.argv[3]) if len(sys.argv) > 3 else 4000
    ys = [0.05, 0.10, 0.15, 0.20]
    print(f"SU(2) Wilson, heat bath; cube n^4 and long 2n x n^3; {nmeas} measurements after {nmeas // 10} sweeps")
    for n in ns:
        for b in betas:
            t0 = time.time()
            Ec = run((n, n, n, n), b, nmeas // 10, nmeas)
            El = run((2 * n, n, n, n), b, nmeas // 10, nmeas)
            vc, vl = Ec.var(), El.var()
            row = [f"n={n} b={b:.2f}", f"<e>_cube={Ec.mean() / (6 * n ** 4):.4f}",
                   f"Var_long-2Var_cube={vl - 2 * vc:+.3f} (Var_cube={vc:.2f})"]
            for y in ys:
                rc, rl = reweight(Ec, y), reweight(El, y)
                errc = 1 / np.sqrt(nmeas)
                R = rl / rc ** 2
                gauss = np.exp(-(y ** 2 / 2) * (vl - 2 * vc))
                flag = "" if rl > 3 * errc and rc > 3 * errc else " (noise)"
                row.append(f"y={y:.2f}: R={R:.3f} gauss={gauss:.3f}{flag}")
            print("  " + " | ".join(row) + f"  [{time.time() - t0:.0f}s]", flush=True)
