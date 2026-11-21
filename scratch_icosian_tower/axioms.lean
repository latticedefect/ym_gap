import YMGap.IcosianEveryLevel

/-! Receipt: axioms of IcosianTower (no sorry) and of the tower's every-layer consequences in IcosianEveryLevel.
Run from ym_gap/: `scripts/lean_check.sh scratch_icosian_tower/axioms.lean > scratch_icosian_tower/axioms.out` -/

open YangMills.IcosianTower YangMills.IcosianEveryLevel

#print axioms icosian_definite
#print axioms two_order
#print axioms two_inert
#print axioms dk_comp
#print axioms dk_sq_le
#print axioms towerRung_zero
#print axioms towerRung_succ
#print axioms towerRung_sq_le
#print axioms tower_of_family
#print axioms tower_of_weil
#print axioms iwasawa_invariants_zero
#print axioms tower_every_level
#print axioms iwasawa_invariants_every_layer
#print axioms card_galLayer
#print axioms resDeg_dvd
#print axioms resDeg_mul_numPrimes
#print axioms resDeg_two
#print axioms restrict_frob
#print axioms resDeg_dvd_succ
#print axioms towerRungAt_succ
#print axioms towerRungAt_sq_le
#print axioms towerRungAt_split
#print axioms tower_of_family_at
#print axioms kappa_le_four_div
#print axioms rate_eq_floor
#print axioms exists_layer_rate_eq_floor
#print axioms classTimeInput_of_tower
#print axioms jointExistenceWithGap_of_classTimeTower
