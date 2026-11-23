"""lift_certificate.py SRC OUT: lift the quadratic-form certificate engine of the navier-stokes repository
(ad53419, lean/Breakdown) into one Lean file that imports Mathlib only.

Pieces: the finite definitions of FracCell/StatementDefs.lean (lines 119-193) and CertCell/StatementDefs.lean
(lines 1239-1448), FracCell/FiniteDefs.lean, CertCell/CertificateStatements.lean, the seven proof files and their
assembly CertCell/Certificate.lean. Each file's imports are dropped; namespaces and sections a file leaves open at
its end are closed after it."""
import re, sys
src, out = sys.argv[1], sys.argv[2]

def closers(text):
    stack = []
    for line in text.splitlines():
        m = re.match(r'^namespace (\S+)', line)
        if m: stack.append(('ns', m.group(1))); continue
        if re.match(r'^(noncomputable )?section\b', line): stack.append(('sec', None)); continue
        m = re.match(r'^end(?: (\S+))?\s*$', line)
        if m and stack: stack.pop()
    return ''.join(f'end {n}\n' if k == 'ns' else 'end\n' for k, n in reversed(stack))

def body(path, lines=None):
    text = open(f'{src}/{path}').read()
    if lines: text = '\n'.join(text.splitlines()[lines[0]-1:lines[1]]) + '\n'
    text = ''.join(l + '\n' for l in text.splitlines() if not l.startswith('import '))
    return text + closers(text)

parts = [('FracCell/StatementDefs.lean', (119, 193)), ('CertCell/StatementDefs.lean', (1239, 1448)),
         ('FracCell/FiniteDefs.lean', None), ('CertCell/CertificateStatements.lean', None)] + \
        [(f'CertCell/{m}.lean', None) for m in ['CertTerminalTest', 'CertTreeLowerBound', 'CertPivotCount',
         'CertSlackBound', 'CertComplexSlackBound', 'CertRealRestriction', 'CertCoordinateSlack', 'Certificate']]
with open(out, 'w') as f:
    f.write('import Mathlib\n\n')
    for p, r in parts:
        f.write(f'-- ===== {p}' + (f' lines {r[0]}-{r[1]}' if r else '') + '\n' + body(p, r) + '\n')
    for t in ['stateCertificateNonneg', 'signedCertificateTerminal', 'pivotCountPositive', 'signedSlackBound',
              'complexNodeRealBound', 'tree_terminal_of_signed']:
        f.write(f'#print axioms Breakdown.CertCell.Certificate.{t}\n')
