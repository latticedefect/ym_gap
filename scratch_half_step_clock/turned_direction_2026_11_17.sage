# The clock in a turned direction, on the exact Z2 tori (Tom, 2026-11-17: "the half step of the torus is the
# clock"; "Yes, write and test"). Receipt for YMGap/HalfStepClock.lean.
#
# QUESTION (registered before the run). Two half-steps of norm two double the torus and turn it a quarter turn
# ((1 + i)^2 = 2i), so the clock of the trace route (the doubling defect squares at each tick) has to tick in a
# space direction as well as in time. On the exact Z2 tori (the 3D Z2 gauge theory in the submission's slice form,
# isotropic coupling), for a torus with periods (N; n1, n2):
#   (1) is the partition function unchanged when the time period is exchanged with a space period (the turned
#       torus is the same theory)?
#   (2) at a tall box (N large, slice 2x2), is the torus past the cusp in the space direction? The defect of
#       doubling the space period n1 is  p_x = 2 log Z(N; n1, n2) - log Z(N; 2 n1, n2);  the ladder value is
#       s = 2/(1 - exp(-p)); past the cusp means s > 4, that is p < log 2.
#   (3) at the cubic boxes 2^3, 3^3, 4^3, where by (1) the three directions have one defect d(L): is the box past
#       the cusp, and does d fall as the box grows?
#
# WHAT IS COMPUTED. S(slice, n) = sum over the electric-flux sectors of Tr T^n (torus_core.py of
# scratch_small_torus), Z = linkZ^(#links) S; the powers of linkZ cancel in every defect below, because the two
# sides have the same number of links. Small slices by dense spectra; the 4x4 slice by columns (Tr T^4 = |T^2 E|^2,
# Tr T^8 = |T^4 E|^2).
#
# CONTROLS. (C) cycle bases good; (B) Tr T^4 on the 3x3 slice from columns against spectra; (1) is itself a control
# of the code: an error in a slice shows up as an asymmetry.
#
# Run:  sage turned_direction_2026_11_17.sage      (from this folder). Sage leaves a .sage.py behind; delete it.
# The run of record (2026-11-17, 1289 s) wrote the text receipt and then failed at the JSON step on a Sage real
# (cast to float since); its JSON was written from the text receipt, as its own note says.
# slice_data, spectrum, S_small, wht_cols are copied from scratch_small_torus/doubling_defect_2026_11_17.sage.
import sys, os, json, itertools, time
HERE = os.path.dirname(os.path.abspath(sys.argv[0])) if sys.argv[0] else os.getcwd()
sys.path.insert(0, os.path.join(HERE, "..", "scratch_small_torus"))
import numpy as np
import torus_core as tc

ok = True
out = []
def emit(s=""):
    print(s); out.append(s); sys.stdout.flush()
def check(name, cond):
    global ok
    ok = ok and bool(cond)
    emit(("PASS  " if cond else "FAIL  ") + name)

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
    return sl, good


def wht_cols(a):
    N, B = a.shape
    h = 1
    while h < N:
        a = a.reshape(N // (2 * h), 2, h, B)
        x = a[:, 0] + a[:, 1]
        y = a[:, 0] - a[:, 1]
        a = np.stack((x, y), axis=1).reshape(N, B)
        h *= 2
    return a


def traces_4_8(sl, beta, e, batch=1024):
    """Tr T_e^4 and Tr T_e^8 from columns: C = T^2 E, G = T^4 E; Tr T^4 = |C|^2, Tr T^8 = |G|^2 (T symmetric)."""
    N = sl.N
    D = np.exp(-float(beta) * sl.frustrated.astype(np.float64))
    lam = np.tanh(float(beta)) ** sl.weights(e).astype(np.float64)
    step = lambda X: D[:, None] * wht_cols(lam[:, None] * wht_cols(D[:, None] * X)) / N
    t4 = 0.0; t8 = 0.0
    for start in range(0, N, batch):
        B = min(batch, N - start)
        E = np.zeros((N, B)); E[start + np.arange(B), np.arange(B)] = 1.0
        C = step(step(E))
        G = step(step(C))
        t4 += (C * C).sum(); t8 += (G * G).sum()
    return t4, t8


def spectrum(sl, beta, e):
    D, mv = tc.sector_operator(sl, float(beta), float(beta), e)
    N = sl.N
    M = np.column_stack([mv(col) for col in np.eye(N)])
    return np.linalg.eigvalsh(0.5 * (M + M.T))


def all_sectors(sl):
    return list(itertools.product([0, 1], repeat=sl.d))


SPEC = {}
def spectra(name, sl, beta):
    key = (name, float(beta))
    if key not in SPEC:
        SPEC[key] = [spectrum(sl, beta, e) for e in all_sectors(sl)]
    return SPEC[key]

def logS(name, sl, beta, n):
    """log of the sum over flux sectors of Tr T^n, from dense spectra."""
    return float(np.log(sum(float((np.abs(w) ** n * np.sign(w) ** n).sum()) for w in spectra(name, sl, beta))))

ladder = lambda p: 2.0 / (1.0 - np.exp(-p))
fmt = lambda v: ("%9.3f" % v) if v < 1e5 else ("%9.2e" % v)

t0 = time.time()
SL = {}
good = True
for dims in ((2, 2), (2, 3), (2, 4), (3, 3), (3, 4), (2, 6), (4, 4)):
    sl, g = slice_data(dims)
    SL[dims] = sl; good = good and g
check("(C) cycle bases of the slices 2x2, 2x3, 2x4, 3x3, 3x4, 2x6, 4x4 are good", good)
L = lambda dims, beta, n: logS(str(dims), SL[dims], beta, n)

# (B) columns against spectra on the 3x3 slice
beta = 0.5
col4 = sum(traces_4_8(SL[(3, 3)], beta, e, batch=64)[0] for e in all_sectors(SL[(3, 3)]))
col8 = sum(traces_4_8(SL[(3, 3)], beta, e, batch=64)[1] for e in all_sectors(SL[(3, 3)]))
check("(B) 3x3, beta = 0.5: Tr T^4 and Tr T^8 from columns = from spectra",
      abs(np.log(col4) - L((3, 3), beta, 4)) < 1e-9 and abs(np.log(col8) - L((3, 3), beta, 8)) < 1e-9)

# (1) the turned torus is the same theory
emit("")
emit("(1) exchanging the time period with a space period: log S(slice, n), largest difference within each torus")
sym = [(((2, 2), 3), ((2, 3), 2)),
       (((2, 2), 4), ((2, 4), 2)),
       (((2, 2), 6), ((2, 6), 2)),
       (((3, 3), 2), ((2, 3), 3)),
       (((2, 3), 4), ((2, 4), 3), ((3, 4), 2)),
       (((3, 3), 4), ((3, 4), 3)),
       (((2, 4), 6), ((2, 6), 4))]
worst = 0.0
for beta in (0.25, 0.50, 0.76, 1.00):
    for group in sym:
        vals = [L(d, beta, n) for d, n in group]
        worst = max(worst, max(vals) - min(vals))
check("(1) the partition function is unchanged when time is exchanged with a space direction "
      "(7 tori, 4 couplings; largest difference of log S: %.2e)" % worst, worst < 1e-8)

# (2) tall boxes: slice 2x2, time period N; the defect in time and the defect in space
emit("")
emit("(2) tall boxes (N; 2, 2): ladder value s = 2/(1 - exp(-p)) of the time defect p_t = 2 log S(2x2, N) - log S(2x2, 2N)")
emit("    and of the space defect p_x = 2 log S(2x2, N) - log S(2x4, N). Past the cusp: s > 4.")
emit("    beta |  N |      p_t       s_t |      p_x       s_x")
tall = []
for beta in (0.25, 0.50, 0.76, 1.00):
    for N in (2, 4, 8, 16, 32):
        pt = 2 * L((2, 2), beta, N) - L((2, 2), beta, 2 * N)
        px = 2 * L((2, 2), beta, N) - L((2, 4), beta, N)
        tall.append(dict(beta=float(beta), N=int(N), p_t=float(pt), p_x=float(px), s_t=float(ladder(pt)), s_x=float(ladder(px))))
        emit("    %.2f | %2d | %9.3e %s | %9.3e %s" % (beta, N, pt, fmt(ladder(pt)), px, fmt(ladder(px))))

# (3) cubic boxes
emit("")
emit("(3) cubic boxes: the defect d(L) of doubling one period of the L^3 torus (the same in the three directions)")
emit("    d(2) = 2 log S(2x2, 2) - log S(2x2, 4), also = 2 log S(2x2, 2) - log S(2x4, 2) (space; a control);")
emit("    d(3) = 2 log S(3x3, 3) - log S(3x3, 6);  d(4) = 2 log S(4x4, 4) - log S(4x4, 8) (columns).")
emit("    beta |     d(2)     s(2) |     d(3)     s(3) |     d(4)     s(4) | d(2) by space")
cubic = []
worst3 = 0.0
for beta in (0.25, 0.40, 0.50, 0.76, 1.00):
    d2 = 2 * L((2, 2), beta, 2) - L((2, 2), beta, 4)
    d2x = 2 * L((2, 2), beta, 2) - L((2, 4), beta, 2)
    worst3 = max(worst3, abs(d2 - d2x))
    d3 = 2 * L((3, 3), beta, 3) - L((3, 3), beta, 6)
    t4 = 0.0; t8 = 0.0
    for e in all_sectors(SL[(4, 4)]):
        a, b = traces_4_8(SL[(4, 4)], beta, e)
        t4 += a; t8 += b
    d4 = 2 * np.log(t4) - np.log(t8)
    cubic.append(dict(beta=float(beta), d2=float(d2), d3=float(d3), d4=float(d4), logS44_4=float(np.log(t4)),
                      logS44_8=float(np.log(t8))))
    emit("    %.2f | %9.3e %s | %9.3e %s | %9.3e %s | %9.3e"
         % (beta, d2, fmt(ladder(d2)), d3, fmt(ladder(d3)), d4, fmt(ladder(d4)), d2x))
check("(3) d(2) is the same by time and by space (largest difference %.2e)" % worst3, worst3 < 1e-8)

emit("")
emit("all checks pass: %s; wall time %.0f s" % (ok, time.time() - t0))
with open(os.path.join(HERE, "_out_turned_direction.txt"), "w") as f:
    f.write("\n".join(out) + "\n")
with open(os.path.join(HERE, "_out_turned_direction.json"), "w") as f:
    json.dump(dict(tall=tall, cubic=cubic, checks_pass=bool(ok)), f, indent=1)
