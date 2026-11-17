# Laboratory step of ym_gap/PLAN.md, "The attack", order item 2 (Tom, 2026-11-17: "and go").
#
# QUESTION (registered before the run). The trace route reduces the gap to one inequality between torus partition
# functions: the doubling defect is below a threshold at one box (PLAN.md, T8; TraceDoubling.lean uses 2^-10 for
# two directions). On the exact Z2 tori of this folder (the 3D Z2 gauge theory in the submission's slice form
# T = D K D), how large is the three-direction defect at the smallest box,
#       Delta_3(2) = 8 log Z(2,2,2) - log Z(4,4,4),
# and how does it compare with 2^-10, as a function of the coupling?
#
# WHAT IS COMPUTED. S(slice, n) = sum over the electric-flux sectors e of Tr (T_e)^n, with T_e the transfer step of
# torus_core.py on the flux sector e (gauge-invariant functions of the slice). The partition function of the
# torus slice x n (probability Haar measure on every link) is
#       Z = linkZ^(#links of the slice * n) * S(slice, n),     linkZ = (1 + e^(-2 beta)) / 2,
# because K is the kinetic kernel divided by linkZ^(#links) and the temporal gauge average kills every function
# that is not gauge invariant. The power of linkZ is proportional to the volume and cancels in Delta_3:
#       Delta_3(2) = 8 log S(2x2, 2) - log S(4x4, 4).
# Also printed: the one-direction (time) defects p(n) = 2 log S(slice, n) - log S(slice, 2n) of SliceDoubling.lean,
# and the correlation length xi = 1 / (-log r0), r0 = lambda_2 / lambda_1 on the no-flux sector of the 4x4 slice.
#
# CHECKS.
#   (A) the formula for Z above against a brute-force sum over all 2^24 fields of the 2x2x2 torus;
#   (B) Tr T^k from batched columns against Tr T^k from a dense eigensolver, on the 3x3 slice, k = 1..4;
#   (C) the cycle bases are good (as in the receipt of 2026-11-16).
# Not claimed: anything about the threshold of a three- or four-direction recursion (PLAN.md, fact F4 is open);
# 2^-10 is the two-direction number of TraceDoubling.lean and is used here as the yardstick only.
#
# Run:  sage doubling_defect_2026_11_17.sage      (from this folder). Sage leaves a .sage.py behind; delete it.
# slice_data is copied from small_torus_transfer_2026_11_16.sage.
import sys, os, json, itertools, time
HERE = os.path.dirname(os.path.abspath(sys.argv[0])) if sys.argv[0] else os.getcwd()
sys.path.insert(0, HERE)
import numpy as np
import torus_core as tc

ok = True
checks = []
def check(name, cond):
    global ok
    ok = ok and bool(cond)
    print(("PASS  " if cond else "FAIL  ") + name)
    checks.append(("PASS  " if cond else "FAIL  ") + name)
    sys.stdout.flush()

F2 = GF(2)

def slice_data(dims):
    d = len(dims)
    sites = list(itertools.product(*[range(n) for n in dims]))
    sidx = {s: i for i, s in enumerate(sites)}
    links = [(s, mu) for s in sites for mu in range(d)]
    lidx = {l: i for i, l in enumerate(links)}
    def shift(s, mu):
        t = list(s); t[mu] = (t[mu] + 1) % dims[mu]; return tuple(t)
    Lc, Sc = len(links), len(sites)
    bd = matrix(F2, Sc, Lc)
    for (s, mu), j in lidx.items():
        bd[sidx[s], j] += 1; bd[sidx[shift(s, mu)], j] += 1
    plaqs = []
    for s in sites:
        for mu in range(d):
            for nu in range(mu + 1, d):
                plaqs.append([lidx[(s, mu)], lidx[(shift(s, mu), nu)], lidx[(shift(s, nu), mu)], lidx[(s, nu)]])
    Pm = matrix(F2, len(plaqs), Lc)
    for i, p in enumerate(plaqs):
        for j in p:
            Pm[i, j] += 1
    zdim = bd.right_kernel().dimension()
    piv = Pm.pivot_rows()
    lines = []
    for mu in range(d):
        v = vector(F2, Lc)
        for k in range(dims[mu]):
            s = [0] * d; s[mu] = k
            v[lidx[(tuple(s), mu)]] = 1
        lines.append(v)
    Bm = matrix(F2, [Pm.row(i) for i in piv] + lines)
    good = (zdim == Lc - Sc + 1 and Bm.rank() == zdim and Bm.nrows() == zdim
            and (bd * Bm.transpose()).is_zero())
    mlow = len(piv)
    alphas = []
    for i in range(Pm.nrows()):
        a = Bm.solve_left(Pm.row(i))
        good = good and all(a[k] == 0 for k in range(mlow, zdim))
        alphas.append(sum(int(1) << int(k) for k in range(mlow) if a[k] != 0))
    tomask = lambda v: sum(int(1) << int(j) for j in range(Lc) if v[j] != 0)
    sl = tc.Slice([tomask(Bm.row(i)) for i in range(mlow)], [tomask(v) for v in lines], alphas, Lc)
    return sl, good, Lc, Sc, len(plaqs)


def wht_cols(a):
    """Unnormalised Walsh-Hadamard transform along axis 0 of an (N, B) array."""
    N, B = a.shape
    h = 1
    while h < N:
        a = a.reshape(N // (2 * h), 2, h, B)
        x = a[:, 0] + a[:, 1]
        y = a[:, 0] - a[:, 1]
        a = np.stack((x, y), axis=1).reshape(N, B)
        h *= 2
    return a


def traces_upto4(sl, beta, e, batch=1024):
    """Tr T_e^k, k = 1..4, from columns: A = T E, C = T A; Tr T = sum diag A, Tr T^2 = |A|^2, Tr T^3 = <A, C>,
    Tr T^4 = |C|^2 (T is symmetric)."""
    N = sl.N
    D = np.exp(-float(beta) * sl.frustrated.astype(np.float64))
    lam = np.tanh(float(beta)) ** sl.weights(e).astype(np.float64)
    t = np.zeros(4)
    for start in range(0, N, batch):
        B = min(batch, N - start)
        E = np.zeros((N, B)); E[start + np.arange(B), np.arange(B)] = 1.0
        A = D[:, None] * wht_cols(lam[:, None] * wht_cols(D[:, None] * E)) / N
        C = D[:, None] * wht_cols(lam[:, None] * wht_cols(D[:, None] * A)) / N
        t[0] += A[start + np.arange(B), np.arange(B)].sum()
        t[1] += (A * A).sum()
        t[2] += (A * C).sum()
        t[3] += (C * C).sum()
    return t


def spectrum(sl, beta, e):
    D, mv = tc.sector_operator(sl, float(beta), float(beta), e)
    N = sl.N
    M = np.column_stack([mv(col) for col in np.eye(N)])
    return np.linalg.eigvalsh(0.5 * (M + M.T))


def all_sectors(sl):
    return list(itertools.product([0, 1], repeat=sl.d))


def S_small(sl, beta, powers):
    """sum over flux sectors of Tr T_e^k for k in powers, by dense spectra (small slices)."""
    out = {k: 0.0 for k in powers}
    for e in all_sectors(sl):
        w = spectrum(sl, beta, e)
        for k in powers:
            out[k] += float((w ** k).sum())
    return out


def brute_Z_222(beta):
    """mean over all fields of the 2x2x2 torus of exp(-beta * sum of plaquette prices), price = 1 - g."""
    dims = (2, 2, 2)
    sites = list(itertools.product(range(2), repeat=3))
    links = [(s, mu) for s in sites for mu in range(3)]
    lidx = {l: i for i, l in enumerate(links)}
    def shift(s, mu):
        t = list(s); t[mu] = (t[mu] + 1) % 2; return tuple(t)
    masks = []
    for s in sites:
        for mu in range(3):
            for nu in range(mu + 1, 3):
                m = 0
                for l in [(s, mu), (shift(s, mu), nu), (shift(s, nu), mu), (s, nu)]:
                    m ^^= (1 << lidx[l])   # Sage reads ^ as a power; ^^ is xor
                masks.append(int(m))
    n = 1 << 24
    c = np.arange(n, dtype=np.uint32)
    frustrated = np.zeros(n, dtype=np.int16)
    for m in masks:
        frustrated += (np.bitwise_count(c & np.uint32(m)) & 1).astype(np.int16)
    return float(np.exp(-2.0 * float(beta) * frustrated.astype(np.float64)).mean()), len(masks)


out = []
def emit(s=""):
    print(s); out.append(s); sys.stdout.flush()

t0 = time.time()
s22, g22, L22, _, P22 = slice_data((2, 2))
s33, g33, L33, _, P33 = slice_data((3, 3))
s44, g44, L44, _, P44 = slice_data((4, 4))
check("(C) cycle bases of 2x2, 3x3, 4x4 are good", g22 and g33 and g44)
emit("slices: 2x2 (%d links, %d plaquettes, sector dim %d), 3x3 (%d, %d, %d), 4x4 (%d, %d, %d)"
     % (L22, P22, s22.N, L33, P33, s33.N, L44, P44, s44.N))

# (A) the normalisation, against brute force on the 2x2x2 torus
for beta in (0.25, 0.5):
    zb, nplaq = brute_Z_222(beta)
    linkZ = (1.0 + float(np.exp(-2.0 * beta))) / 2.0
    S = S_small(s22, beta, [2])[2]
    zt = linkZ ** (L22 * 2) * S
    check("(A) beta = %.2f: brute force over 2^24 fields of 2x2x2 (%d plaquettes) = linkZ^16 * S(2x2, 2): %.12e vs %.12e"
          % (beta, nplaq, zb, zt), abs(zb - zt) <= 1e-9 * abs(zb))

# "sage doubling_defect_2026_11_17.sage checkA": the checks (C) and (A) only, written to their own file.
if len(sys.argv) > 1 and sys.argv[1] == "checkA":
    os.makedirs(os.path.join(HERE, "_out"), exist_ok=True)
    with open(os.path.join(HERE, "_out", "doubling_defect_z2_checkA.txt"), "w") as f:
        f.write("\n".join(checks) + "\nchecks (C), (A) pass: %s\n" % ok)
    sys.exit(0)

# (B) batched columns against the dense eigensolver, 3x3
for beta in (0.5,):
    dense = S_small(s33, beta, [1, 2, 3, 4])
    col = np.zeros(4)
    for e in all_sectors(s33):
        col += traces_upto4(s33, beta, e, batch=64)
    check("(B) beta = %.2f, 3x3: Tr T^k from columns = from spectra, k = 1..4 (max rel. diff %.2e)"
          % (beta, max(abs(col[k - 1] - dense[k]) / abs(dense[k]) for k in (1, 2, 3, 4))),
          all(abs(col[k - 1] - dense[k]) <= 1e-9 * abs(dense[k]) for k in (1, 2, 3, 4)))

emit("")
emit("three-direction defect at the smallest box, Delta_3(2) = 8 log S(2x2, 2) - log S(4x4, 4); yardstick 2^-10 = %.3e" % (2.0 ** -10))
emit("%6s %14s %14s %12s %10s %8s %8s  %s" % ("beta", "log S(2x2,2)", "log S(4x4,4)", "Delta_3(2)", "r0(4x4)", "xi", "2/xi", "below 2^-10"))
rows = []
for beta in (0.05, 0.10, 0.15, 0.20, 0.25, 0.30, 0.40, 0.50, 0.76, 1.00):
    S22 = S_small(s22, beta, [1, 2, 4, 8])
    S33 = S_small(s33, beta, [1, 2, 4, 8])
    t44 = np.zeros(4)
    for e in all_sectors(s44):
        t44 += traces_upto4(s44, beta, e)
    w0 = tc.top_eigs(s44, float(beta), float(beta), (0, 0), k=2)
    r0 = float(w0[1] / w0[0]); xi = 1.0 / (-np.log(r0))
    d3 = 8.0 * np.log(S22[2]) - np.log(t44[3])
    p22 = [2 * np.log(S22[n]) - np.log(S22[2 * n]) for n in (1, 2, 4)]
    p33 = [2 * np.log(S33[n]) - np.log(S33[2 * n]) for n in (1, 2, 4)]
    p44 = [2 * np.log(t44[0]) - np.log(t44[1]), 2 * np.log(t44[1]) - np.log(t44[3])]
    rows.append(dict(beta=float(beta), logS22_2=float(np.log(S22[2])), logS44_4=float(np.log(t44[3])), delta3=float(d3),
                     r0_44=r0, xi=float(xi), p22=[float(x) for x in p22], p33=[float(x) for x in p33],
                     p44=[float(x) for x in p44]))
    emit("%6.2f %14.8f %14.8f %12.4e %10.3e %8.4f %8.2f  %s"
         % (beta, np.log(S22[2]), np.log(t44[3]), d3, r0, xi, 2.0 / xi, "yes" if d3 <= 2.0 ** -10 else "no"))

emit("")
emit("one-direction (time) defects p(n) = 2 log S(slice, n) - log S(slice, 2n)")
emit("%6s | %10s %10s %10s | %10s %10s %10s | %10s %10s" % ("beta", "2x2 p(1)", "p(2)", "p(4)", "3x3 p(1)", "p(2)", "p(4)", "4x4 p(1)", "p(2)"))
for r in rows:
    emit("%6.2f | %10.3e %10.3e %10.3e | %10.3e %10.3e %10.3e | %10.3e %10.3e"
         % (r["beta"], r["p22"][0], r["p22"][1], r["p22"][2], r["p33"][0], r["p33"][1], r["p33"][2], r["p44"][0], r["p44"][1]))

emit("")
emit("all checks pass: %s; wall time %.0f s" % (ok, time.time() - t0))
os.makedirs(os.path.join(HERE, "_out"), exist_ok=True)
with open(os.path.join(HERE, "_out", "doubling_defect_z2.txt"), "w") as f:
    f.write("\n".join(out) + "\n")
with open(os.path.join(HERE, "_out", "doubling_defect_z2.json"), "w") as f:
    json.dump(dict(rows=rows, checks_pass=bool(ok)), f, indent=1)
