import YMGap.IcosianEveryLevel

/-! Receipt: axioms of IcosianBaseChange (no sorry) and IcosianEveryLevel (the two open inputs as sorry).
Run from ym_gap/: `scripts/lean_check.sh scratch_icosian_basechange/axioms.lean > scratch_icosian_basechange/axioms.out` -/

open YangMills YangMills.IcosianBaseChange YangMills.IcosianEveryLevel

#print axioms rung_two
#print axioms eigen_rung_two
#print axioms weil_level23
#print axioms weil_level167
#print axioms icosian_rung_of_weil
#print axioms icosian_rung_level23
#print axioms icosian_rung_level167
#print axioms shadow23
#print axioms shadow167
#print axioms classTimeInput_of_everyLevel
#print axioms jointExistenceWithGap_of_classTimeEveryLevel
#print axioms icosian_rung_every_level
#print axioms jointExistenceWithGap_of_classTime_every_level
#print axioms phiTwo_diag
#print axioms loop_cm
#print axioms icoTrace_closed
#print axioms bc23_poly
#print axioms shadow_level23
#print axioms shadow_level167
#print axioms icoTrace_every_level
