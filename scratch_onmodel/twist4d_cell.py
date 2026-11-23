"""The 4D twist family in a pinned cell (2026-11-23): twist4d.py with a profile that vanishes on the boundary layer.

twist4d.out used the torus with nothing pinned. There a uniform twist is removable by constant non-commuting link
shifts, and the pure-gauge mode p = (N, -N, 0, 0) (polarization parallel to e^{iP} - 1) gave the signal at zero cost
(twist4d_opt.out, Gamma_opt ~ 1e28). The target of StiffAt is the uniform twist inside a pinned cell, which is not
removable. Here every link function carries the profile phi(x) = prod_k cos^2(pi x_k / (4N)) on |x_k| < 2N (zero on the
boundary layer, torus side L = 4N), so u_p has the corner values phi(x + o_c) and a closed mode pays for d(phi).
Target h~ = phi^2 on the (1,2) plaquettes; Gamma = lambda^2 ||h~||^2 / ||G||_F^2.
"""
import importlib.util, sys, time
import numpy as np
spec = importlib.util.spec_from_file_location("t", "twist4d.py"); t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)


def profile(N):
    L = 4 * N
    s = (np.arange(L) + 2 * N) % L - 2 * N            # coordinates in [-2N, 2N)
    b = np.where(np.abs(s) < 2 * N, np.cos(np.pi * s / (4 * N)) ** 2, 0.0)
    return np.einsum("a,b,c,d->abcd", b, b, b, b)


def gamma_cell(N, U, full=True, block=16):
    L = 4 * N
    V = L ** 4
    p = t.modes(N)
    r = np.abs(p).max(axis=1).astype(float)
    phi = profile(N)
    h2 = float(np.sum(phi ** 4))
    used = [(k, l) for (k, l) in t.ORIENT if t.EPS[k] != 0 or t.EPS[l] != 0]
    Phat, et = [], []
    diag = np.zeros(len(p))
    for (k, l) in used:
        v = t.corner_vectors(U, k, l)                                     # (V, 4, 3)
        Pm = np.einsum("xci,xdi->xcd", v, v)                              # (V, 4, 4)
        f = np.stack([phi, t.shift(phi, k), t.shift(phi, l), phi], axis=-1).reshape(V, 4)
        Pm = Pm * f[:, :, None] * f[:, None, :]
        e = t.eta(p, L, k, l)
        diag += np.real(np.einsum("mc,cd,md->m", e.conj(), Pm.sum(axis=0), e))
        if full:
            Phat.append(np.fft.fftn(Pm.reshape((L,) * 4 + (4, 4)), axes=(0, 1, 2, 3)).reshape(V, 4, 4))
            et.append(e)
    out = {"N": N}
    for name, w in [("r^-4", r ** -4.0), ("opt", 1.0 / diag ** 2)]:
        lam = 0.5 * w.sum()
        out["Gamma_diag_" + name] = lam ** 2 * h2 / float(np.sum((w * diag) ** 2))
    if full:
        w = r ** -4.0
        sqw = np.sqrt(w)
        F = 0.0
        for i0 in range(0, len(p), block):
            I = slice(i0, min(i0 + block, len(p)))
            d = (p[I][:, None, :] - p[None, :, :]) % L
            flat = np.ravel_multi_index(np.moveaxis(d, -1, 0), (L,) * 4)
            Gb = np.zeros(flat.shape, dtype=complex)
            for Ph, e in zip(Phat, et):
                for c in range(4):
                    for dd in range(4):
                        Gb += (e[I, c].conj()[:, None] * e[None, :, dd]) * Ph[:, c, dd][flat]
            Gb *= sqw[I][:, None] * sqw[None, :]
            F += float(np.sum(np.abs(Gb) ** 2))
        lam = 0.5 * w.sum()
        out["Gamma_full_r^-4"] = lam ** 2 * h2 / F
        out["offdiag_share"] = 1 - float(np.sum((w * diag) ** 2)) / F
    return out


if __name__ == "__main__":
    t0 = time.time()
    for kind, g in [("trivial", 0.0), ("smooth", 0.0), ("rough", 0.05), ("rough", 0.1), ("rough", 0.2), ("rough", 0.4), ("rough", 0.8)]:
        for N in [2, 3, 4, 6, 8, 10, 12]:
            full = N <= 3
            o = gamma_cell(N, t.background(kind, 4 * N, g=g), full=full)
            msg = (f"{kind:8s} g={g:4.2f} N={N:2d} Gopt={o['Gamma_diag_opt']:.4e} Gopt/H_N={o['Gamma_diag_opt'] / t.harmonic(N):.4e} "
                   f"G(r^-4)={o['Gamma_diag_r^-4']:.4e}")
            if full:
                msg += f" Gfull(r^-4)={o['Gamma_full_r^-4']:.4e} offdiag={o['offdiag_share']:.3f}"
            print(msg, f"[{time.time() - t0:.0f}s]", flush=True)
