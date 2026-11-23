"""Per-shell off-diagonal factor of the pinned-cell Gram matrix (twist4d_cell.py), trivial background.

f(r) = mean over rows p in shell r of  sum_q |G_pq|^2 / G_pp^2  (weights r^-4), from 200 sampled rows per shell.
Every shell contributes about equally to the diagonal cost (r^3 modes of weight r^-8 d_p^2 ~ 1/r each), so if f(r)
levels off, the full-to-diagonal ratio converges and the log gain survives the off-diagonal terms.
"""
import importlib.util, sys, time
import numpy as np
spec = importlib.util.spec_from_file_location("c", "twist4d_cell.py"); c = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c)
t = c.t
rng = np.random.default_rng(7)
N = int(sys.argv[1]) if len(sys.argv) > 1 else 8
L = 4 * N; V = L ** 4
U = t.background(sys.argv[2] if len(sys.argv) > 2 else "trivial", L, g=float(sys.argv[3]) if len(sys.argv) > 3 else 0.0)
p = t.modes(N); r = np.abs(p).max(axis=1)
w = r.astype(float) ** -4.0; sqw = np.sqrt(w)
phi = c.profile(N)
used = [(k, l) for (k, l) in t.ORIENT if t.EPS[k] != 0 or t.EPS[l] != 0]
Phat, et = [], []
for (k, l) in used:
    v = t.corner_vectors(U, k, l)
    Pm = np.einsum("xci,xdi->xcd", v, v)
    f = np.stack([phi, t.shift(phi, k), t.shift(phi, l), phi], axis=-1).reshape(V, 4)
    Pm = Pm * f[:, :, None] * f[:, None, :]
    Phat.append(np.fft.fftn(Pm.reshape((L,) * 4 + (4, 4)), axes=(0, 1, 2, 3)).reshape(V, 4, 4))
    et.append(t.eta(p, L, k, l))
t0 = time.time()
for s in sorted(set([1, 2, 3, 4, 6, N] + list(range(1, N + 1, 2)))):
    rows = np.flatnonzero(r == s)
    rows = rng.choice(rows, size=min(200, len(rows)), replace=False)
    num = den = 0.0
    for i0 in range(0, len(rows), 8):
        I = rows[i0:i0 + 8]
        d = (p[I][:, None, :] - p[None, :, :]) % L
        flat = np.ravel_multi_index(np.moveaxis(d, -1, 0), (L,) * 4)
        Gb = np.zeros(flat.shape, dtype=complex)
        for Ph, e in zip(Phat, et):
            for a in range(4):
                for b in range(4):
                    Gb += (e[I, a].conj()[:, None] * e[None, :, b]) * Ph[:, a, b][flat]
        Gb *= sqw[I][:, None] * sqw[None, :]
        diag = np.abs(Gb[np.arange(len(I)), I]) ** 2
        num += float(np.sum(np.abs(Gb) ** 2)); den += float(np.sum(diag))
    print(f"N={N} shell r={s:2d} rows={len(rows)} f(r)={num / den:.4f} [{time.time() - t0:.0f}s]", flush=True)
