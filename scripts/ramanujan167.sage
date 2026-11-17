# scripts/ramanujan167.sage — writes a Lean module with the bound of Ramanujan at level 167 for given norms.
#
#   sage scripts/ramanujan167.sage Ramanujan167a 5 7 11 13 17 19 23 29 31 37 41 43     # writes YMGap/Ramanujan167a.lean
#   sage scripts/ramanujan167.sage Ramanujan167b 47 53 59 61 67 71 73 79 83 89 97      # writes YMGap/Ramanujan167b.lean
# (two modules so that each check stays near 3.5 GB; the 23 norms in one module took 5.9 GB)
#
# For each prime q it puts into the module: the table B_q(167) of the fifteen classes (Sage's Brandt module, in
# the ordering of YMGap/LatticeClasses.lean), the family `level167q<q>`, and the certificate of
# `HalfStepFamily.ramanujan_of_certificate`:  N * G = sum_k a_k v_k v_k^T with a_k >= 0, where
# G = T (4q M - B^T M B) + (q - 1)^2 m m^T, T = sum(m) = 83 (the method of scripts/cert167.sage).
# Lean then checks every entry with the kernel. Sage leaves scripts/ramanujan167.sage.py behind; delete it.
import sys

name = sys.argv[1]
qs = [int(x) for x in sys.argv[2:]]
p = 167
B = BrandtModule(p); w = B.monodromy_weights()
m = vector(ZZ, [6 // x for x in w]); M = diagonal_matrix(m); Tot = sum(m)
h = B.dimension()
assert list(m) == [3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 2, 6, 6, 6] and Tot == 83      # mass167 of LatticeClasses.lean

def certificate(q):
    T = B.hecke_matrix(q)
    assert all(sum(r) == q + 1 for r in T.rows())
    assert all(m[i] * T[i, j] == m[j] * T[j, i] for i in range(h) for j in range(h))
    G = Tot * (4 * q * M - T.transpose() * M * T) + (q - 1)**2 * m.column() * m.row()
    assert G * vector([1] * h) == 0
    S = G.change_ring(QQ); ds = []; ls = []
    for k in range(h - 1):
        d = S[k, k]; assert d > 0
        l = S.column(k) / d; ds.append(d); ls.append(l); S = S - d * l.column() * l.row()
    assert S == 0
    vs = []; coefs = []
    for d, l in zip(ds, ls):
        c = lcm([x.denominator() for x in l]); v = (c * l).change_ring(ZZ); vs.append(v); coefs.append(d / c**2)
    N = lcm([x.denominator() for x in coefs]); a = [ZZ(N * x) for x in coefs]
    assert all(x >= 0 for x in a)
    assert N * G == sum(a[k] * vs[k].column() * vs[k].row() for k in range(h - 1))
    ev = sorted(abs(x) for x in T.change_ring(RDF).eigenvalues())
    return T, N, a, vs, ev[-2]

def rows(mat, indent="    "):
    return ("![" + (",\n" + indent).join("![" + ", ".join(str(x) for x in r) + "]" for r in mat) + "]")

def block(q):
    T, N, a, vs, lam = certificate(q)
    s = []
    s.append("/-! ### Norm %d -/\n" % q)
    s.append("/-- The table `B_%d(167)` of the fifteen classes (largest eigenvalue off the constants %.4f; `2√%d = %.4f`). -/"
             % (q, lam, q, float(2 * sqrt(q))))
    s.append("def brandt167q%d : Fin 15 → Fin 15 → ℕ :=\n  %s\n" % (q, rows(T.rows())))
    s.append("theorem brandt167q%d_ward : ∀ i, ∑ j, brandt167q%d i j = %d + 1 := by decide +kernel\n" % (q, q, q))
    s.append("theorem brandt167q%d_balance :\n    ∀ i j, mass167 i * brandt167q%d i j = mass167 j * brandt167q%d j i := by\n  decide +kernel\n" % (q, q, q))
    s.append("/-- **Level 167, half-steps of norm %d: the fifteen classes.** -/" % q)
    s.append("def level167q%d : HalfStepFamily (Fin 15) where\n  q := %d\n  count := brandt167q%d\n  mass := fun i => (mass167 i : ℝ)\n"
             "  mass_pos := fun i => by exact_mod_cast mass167_pos i\n  ward := brandt167q%d_ward\n"
             "  balance := fun i j => by exact_mod_cast brandt167q%d_balance i j\n" % (q, q, q, q, q))
    s.append("/-- The certificate at `(167, %d)`: `N · G = Σ a_k v_k v_kᵀ`. -/" % q)
    s.append("def cert167N%d : ℤ := %s\n" % (q, N))
    s.append("def cert167a%d : Fin 14 → ℤ :=\n    ![%s]\n" % (q, ",\n      ".join(str(x) for x in a)))
    s.append("def cert167V%d : Fin 14 → Fin 15 → ℤ :=\n  %s\n" % (q, rows(vs)))
    s.append("theorem cert167N%d_pos : 0 < cert167N%d := by decide +kernel\n" % (q, q))
    s.append("theorem cert167a%d_nonneg : ∀ k, 0 ≤ cert167a%d k := by decide +kernel\n" % (q, q))
    s.append("/-- The certificate at `(167, %d)`, entry by entry. -/" % q)
    s.append("theorem cert167q%d_entry : ∀ i j : Fin 15,\n"
             "    cert167N%d * (83 * (4 * (level167q%d.q : ℤ) * (if i = j then (mass167 i : ℤ) else 0)\n"
             "          - ∑ k, (mass167 k : ℤ) * (level167q%d.count k i : ℤ) * (level167q%d.count k j : ℤ))\n"
             "        + ((level167q%d.q : ℤ) - 1) ^ 2 * ((mass167 i : ℤ) * (mass167 j : ℤ)))\n"
             "      = ∑ k, cert167a%d k * cert167V%d k i * cert167V%d k j := by\n  decide +kernel\n" % ((q,) * 9))
    s.append("/-- **The bound holds at level 167 for the half-steps of norm %d**: every eigenvalue of `B_%d(167)` off the\n"
             "constants is at most `2√%d` in absolute value. -/" % (q, q, q))
    s.append("theorem level167q%d_ramanujan : level167q%d.Ramanujan :=\n"
             "  level167q%d.ramanujan_of_certificate mass167 (fun _ => rfl) 83 cert167N%d (by norm_num)\n"
             "    cert167N%d_pos cert167a%d cert167a%d_nonneg cert167V%d cert167q%d_entry\n" % ((q,) * 9))
    stats = (q, lam, float(2 * sqrt(q)), len(str(N)), max(len(str(x)) for x in a),
             max(len(str(abs(x))) for v in vs for x in v))
    return "\n".join(s), stats

blocks = []; stats = []
for q in qs:
    b, st = block(q); blocks.append(b); stats.append(st)

header = '''import Mathlib
import YMGap.LatticeClasses

/-!
# The bound of Ramanujan at level 167 for the half-steps of norm %s (generated, 2026-11-17)

Tom, 2026-11-17: "Ramanujan at more primes".

Written by `sage scripts/ramanujan167.sage %s %s`. `YMGap/LatticeClasses.lean` proves the bound at level 167
for the norms 2 and 3 from exact certificates; this file does the same for more norms, with the same theorem
(`HalfStepFamily.ramanujan_of_certificate`) and the same method (`scripts/cert167.sage`): for each norm `q` the
table `B_q(167)` of the fifteen classes, and nonnegative integers `a_k` and integer vectors `v_k` with
`N · (83 (4q M − Bᵀ M B) + (q − 1)² m mᵀ) = Σ a_k v_k v_kᵀ`, checked entry by entry by the kernel.

| norm | largest eigenvalue off the constants | `2√q` | digits of `N` | of the `a_k` | of the entries of the `v_k` |
|---|---|---|---|---|---|
%s

For each norm: `brandt167q<q>` (the table), `level167q<q>` (the family), **`level167q<q>_ramanujan`** (the bound).
By `HalfStepFamily.sqLoss_step_le` the loss of every class observable then contracts by `4q/(q + 1)²` at every
half-step of that norm, and by `HalfStepFamily.dissipation_ge` the entropy is dissipated at the rate
`(√q − 1)²/(q + 1)`.

## What is not here

* The tables are tables: nothing in Lean says they are the Brandt matrices of the maximal order at 167. They are
  Sage's (`BrandtModule(167).hecke_matrix(q)`), and with LMFDB taken as given their characteristic polynomials
  are those of `T_q` on the newforms `167.2.a.a`, `167.2.a.b` (`scratch_lmfdb/model.sage`); that comparison is
  not in Lean.
* The bound for all primes at once is Deligne's theorem with Jacquet–Langlands; it is not in Mathlib and not
  here. Each norm has its own certificate.
* A gauge field, the gap, `WordLossContraction`.
-/

namespace YangMills.Ramanujan167

open Finset

''' % (", ".join(str(q) for q in qs), name, " ".join(str(q) for q in qs),
       "\n".join("| %d | %.4f | %.4f | %d | %d | %d |" % st for st in stats))

summary = ("/-! ### All of them -/\n\n/-- **The bound of Ramanujan at level 167 for the half-steps of every norm in this file.** -/\n"
           "theorem ramanujan_%d_to_%d :\n    " % (qs[0], qs[-1]) + "\n      ∧ ".join("level167q%d.Ramanujan" % q for q in qs) + " :=\n  ⟨"
           + ",\n    ".join("level167q%d_ramanujan" % q for q in qs) + "⟩\n")
open("YMGap/%s.lean" % name, "w").write(header + "\n".join(blocks) + "\n" + summary + "\nend YangMills.Ramanujan167\n")
for st in stats:
    print("norm %3d: largest %.4f of %.4f; N has %d digits, a_k up to %d, entries of v_k up to %d" % st)
print("wrote YMGap/%s.lean" % name)
