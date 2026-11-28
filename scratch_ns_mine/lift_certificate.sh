#!/bin/sh
# lift_certificate.sh SRC OUT : lift the quadratic-form certificate engine of the navier-stokes repository
# (ad53419, lean/Breakdown) into one file importing Mathlib only: the finite definitions of
# FracCell/StatementDefs.lean (lines 119-193) and CertCell/StatementDefs.lean (lines 1239-1448), then
# CertificateStatements and the seven proof files and their assembly.
src=$1; out=$2
{ echo "import Mathlib"; echo
  echo "-- ===== FracCell/StatementDefs.lean lines 119-193"; sed -n '119,193p' "$src/FracCell/StatementDefs.lean"; echo
  echo "-- ===== CertCell/StatementDefs.lean lines 1239-1448"; sed -n '1239,1448p' "$src/CertCell/StatementDefs.lean"; echo
} > "$out"
for f in CertCell/CertificateStatements CertCell/CertTerminalTest CertCell/CertTreeLowerBound CertCell/CertPivotCount \
         CertCell/CertSlackBound CertCell/CertComplexSlackBound CertCell/CertRealRestriction CertCell/CertCoordinateSlack \
         CertCell/Certificate; do
  echo "-- ===== $f" >> "$out"; grep -v '^import ' "$src/$f.lean" >> "$out"
  if grep -q '^noncomputable section' "$src/$f.lean"; then echo end >> "$out"; fi; echo >> "$out"
done
printf '\n#print axioms Breakdown.CertCell.Certificate.stateCertificateNonneg\n#print axioms Breakdown.CertCell.Certificate.signedCertificateTerminal\n#print axioms Breakdown.CertCell.Certificate.pivotCountPositive\n#print axioms Breakdown.CertCell.Certificate.signedSlackBound\n#print axioms Breakdown.CertCell.Certificate.complexNodeRealBound\n' >> "$out"
