# Input (b) of the time-defect route at a tall box, and input (a) at that aspect ratio (ym_gap, 2026-11-17).
#
# QUESTION (registered before the run). YMGap/OpeningSize.lean proves, on the submission's kernel, that the time
# defect p(N) = 2 log Z(N) - log Z(2N) at a fixed spatial side decays like r^(N-1), so input (b),
# 4c p(N0) <= rho, holds at every coupling once N0 is large ("a tall box"). On the exact Z2 gauge tori of
# scratch_small_torus (the 3D theory, 2D slices; c = 4 is the extensive value in three directions):
#   1. what time period N0 makes p(N0) <= 1/32 (rho = 1/2) and p(N0) < 1/16 (rho -> 1), at sides 2, 3, 4?
#   2. at that aspect ratio, what is the first step of input (a), q(N0) = p(2 N0; side 4) / p(2 N0; side 2),
#      against c = 4?
#   3. how far is the proved period (OpeningSize.timeDefectSmall_of_period, the Lean formula evaluated with the
#      Z2 counts: floor e^{-2 beta L}, E = 2P + 2L) from the true one? Illustration only: the Z2 theory is not shown
#      here to be an instance of the submission's `Gauge`.
#
# METHOD. S(slice, N) = sum over flux sectors e of Tr T_e^N (the power of linkZ cancels in p). Sides 2, 3: dense
# spectra of every sector. Side 4 (sector dimension 2^15): the top K = 60 eigenvalues of each sector by Lanczos, and a
# bound on the rest: sum_{i > K} lam_i^N <= lam_K^(N-1) (Tr T_e - sum_{i <= K} lam_i), with Tr T_e exact
# (Tr T_e = (sum_c D_c^2)(sum_t lam_t) / N). Printed: the side-4 values from the top K and the relative size of the
# tail bound; a value is used only where that bound is below 1e-6 of S.
#
# Run: sage tall_box_2026_11_17.sage  (from this folder). Output: _out/tall_box_z2.txt, .json.
import sys, os, json, itertools, time
HERE = os.path.dirname(os.path.abspath(sys.argv[0])) if sys.argv[0] else os.getcwd()
sys.path.insert(0, os.path.join(HERE, "..", "scratch_small_torus"))
import numpy as np
import torus_core as tc
from scipy.sparse.linalg import LinearOperator, eigsh

F2 = GF(2)
# slice_data, verbatim from the receipt of 2026-11-17 (its check (C) on the cycle bases is repeated below)
_src = open(os.path.join(HERE, "..", "scratch_small_torus", "doubling_defect_2026_11_17.sage")).read()
exec(preparse(_src[_src.index("def slice_data(dims):"):_src.index("def wht_cols")]))

out = []
def emit(s=""):
    print(s); out.append(s); sys.stdout.flush()

def sectors(sl):
    return list(itertools.product([0, 1], repeat=sl.d))

def dense_spec(sl, beta, e):
    D, mv = tc.sector_operator(sl, float(beta), float(beta), e)
    M = np.column_stack([mv(col) for col in np.eye(sl.N)])
    return np.sort(np.linalg.eigvalsh(0.5 * (M + M.T)))[::-1]

def top_spec(sl, beta, e, K):
    D, mv = tc.sector_operator(sl, float(beta), float(beta), e)
    op = LinearOperator((sl.N, sl.N), matvec=mv, dtype=np.float64)
    w = eigsh(op, k=K, which='LA', tol=1e-13, maxiter=100000, return_eigenvectors=False)
    w = np.sort(w)[::-1]
    lam = np.tanh(float(beta)) ** sl.weights(e).astype(np.float64)
    trT = float((D * D).sum() * lam.sum() / sl.N)
    return w, trT

def excited(specs, N, tails=None):
    """x(N) = S(N) / top^N - 1, the excited trace relative to the overall top (computed without cancellation),
    and the tail bound relative to S / top^N."""
    allw = np.sort(np.concatenate(specs))[::-1]
    top = float(allw[0])
    x = float(((allw[1:] / top) ** N).sum())
    tb = 0.0
    if tails is not None:
        for w, trT in zip(specs, tails):
            rest = max(trT - float(w.sum()), 0.0)
            tb += (float(w[-1]) / top) ** (N - 1) * rest / top
    return x, tb / (1.0 + x)

def p_of(specs, N, tails=None):
    """p(N) = 2 log(1 + x(N)) - log(1 + x(2N)); the top^N factors cancel exactly."""
    xa, ta = excited(specs, N, tails); xb, tb = excited(specs, 2 * N, tails)
    return 2 * np.log1p(xa) - np.log1p(xb), max(ta, tb)

t0 = time.time()
s22, g22, L22, _, P22 = slice_data((2, 2))
s33, g33, L33, _, P33 = slice_data((3, 3))
s44, g44, L44, _, P44 = slice_data((4, 4))
emit("check (C) cycle bases good: %s" % (g22 and g33 and g44))
emit("slices: 2x2 L=%d P=%d dim=%d; 3x3 L=%d P=%d dim=%d; 4x4 L=%d P=%d dim=%d"
     % (L22, P22, s22.N, L33, P33, s33.N, L44, P44, s44.N))
K = 60
Ns = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096]
rows = []
for beta in (0.10, 0.25, 0.50, 0.76, 1.00, 1.50):
    sp2 = [dense_spec(s22, beta, e) for e in sectors(s22)]
    sp3 = [dense_spec(s33, beta, e) for e in sectors(s33)]
    tt4 = [top_spec(s44, beta, e, K) for e in sectors(s44)]
    sp4 = [w for w, _ in tt4]; tr4 = [t for _, t in tt4]
    # check: dense and Lanczos agree on the 3x3 top eigenvalues
    chk = max(abs(float(top_spec(s33, beta, e, 10)[0][0]) - float(dense_spec(s33, beta, e)[0])) for e in sectors(s33))
    top_all = lambda sp: max(float(w[0]) for w in sp)
    def ratios(sp):
        t = top_all(sp); allw = np.sort(np.concatenate(sp))[::-1]
        return float(allw[1] / t)
    r2, r3, r4 = ratios(sp2), ratios(sp3), ratios(sp4)
    emit("")
    emit("beta = %.2f  (3x3 Lanczos vs dense top: %.1e)  all-sector ratio lam2/lam1: side2 %.6f, side3 %.6f, side4 %.6f"
         % (beta, chk, r2, r3, r4))
    emit("%6s %12s %12s %12s %10s" % ("N", "p(N;2)", "p(N;3)", "p(N;4)", "tail4"))
    row = dict(beta=float(beta), r2=r2, r3=r3, r4=r4, N=[], p2=[], p3=[], p4=[], tail4=[])
    for N in Ns:
        a = p_of(sp2, N)[0]; b = p_of(sp3, N)[0]; c4, tl = p_of(sp4, N, tr4)
        row["N"].append(N); row["p2"].append(float(a)); row["p3"].append(float(b)); row["p4"].append(float(c4)); row["tail4"].append(float(tl))
        emit("%6d %12.4e %12.4e %12.4e %10.1e" % (N, a, b, c4, tl))
    def first_N(sp, thr, tails=None):
        for N in range(1, 200001):
            v, tl = p_of(sp, N, tails)
            if v <= thr:
                return N, tl
        return None, None
    res = {}
    for name, sp, tl in (("2", sp2, None), ("3", sp3, None), ("4", sp4, tr4)):
        n32, _ = first_N(sp, 1.0 / 32, tl); n16, _ = first_N(sp, 1.0 / 16, tl)
        res[name] = (n32, n16)
    emit("smallest N0 with p(N0) <= 1/32 (rho = 1/2): side2 %s, side3 %s, side4 %s;  with p(N0) < 1/16: %s, %s, %s"
         % (res["2"][0], res["3"][0], res["4"][0], res["2"][1], res["3"][1], res["4"][1]))
    row["N0_32"] = {k: v[0] for k, v in res.items()}; row["N0_16"] = {k: v[1] for k, v in res.items()}
    # input (a), first step k = 0 of the diagonal at (N0, 2): q = p(2 N0; 4) / p(2 N0; 2)
    qs = []
    for N0 in sorted(set([x for x in (res["2"][0], res["2"][1], 1, 2, 4, 8, 16, 32, 64, 128, 256) if x])):
        v4, tl = p_of(sp4, 2 * N0, tr4); v2 = p_of(sp2, 2 * N0)[0]
        qs.append((N0, float(v4 / v2) if v2 > 0 else float('nan'), float(tl)))
    emit("input (a), first step at (N0, 2): q(N0) = p(2N0; 4) / p(2N0; 2) against c = 4:")
    emit("   " + ";  ".join("N0=%d: q=%.3g%s" % (N0, q, "" if tl < 1e-6 else " (tail %.0e)" % tl) for N0, q, tl in qs))
    row["q"] = qs
    # both at once at the first step: N0 in 1..2000 with 16 p(N0; 2) <= 1/2 (b) and q(N0) <= 4 (a, k = 0)
    both = []
    for N0 in range(1, 2001):
        if 16 * p_of(sp2, N0)[0] <= 0.5:
            v4, tl = p_of(sp4, 2 * N0, tr4); v2 = p_of(sp2, 2 * N0)[0]
            if v2 > 0 and v4 <= 4 * v2 and tl < 1e-6:
                both.append(N0)
    emit("N0 in 1..2000 with (b) [16 p(N0;2) <= 1/2] and the first step of (a) [q <= 4] both: %s"
         % (("%d of them, smallest %d" % (len(both), both[0])) if both else "none"))
    row["both_first_step"] = both[:5]
    # the Lean formula, with Z2 counts on the 2x2 slice: (N0-1) e^{-2 beta L} >= 2 beta E + log(8c/rho), c=4, rho=1/2
    E = 2 * P22 + 2 * L22; f = float(np.exp(-2 * beta * L22))
    Nproved = 1 + int(np.ceil((2 * beta * E + np.log(8 * 4 / 0.5)) / f))
    emit("proved-formula period at side 2 (Z2 counts L=%d, E=%d; c=4, rho=1/2): N0 >= %d  [true: %s]"
         % (L22, E, Nproved, res["2"][0]))
    row["N0_proved_side2"] = Nproved
    rows.append(row)

emit("")
emit("wall time %.0f s" % (time.time() - t0))
os.makedirs(os.path.join(HERE, "_out"), exist_ok=True)
with open(os.path.join(HERE, "_out", "tall_box_z2.txt"), "w") as fh:
    fh.write("\n".join(out) + "\n")
with open(os.path.join(HERE, "_out", "tall_box_z2.json"), "w") as fh:
    json.dump(rows, fh, indent=1, default=str)
