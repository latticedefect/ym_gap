import YMGap.IcosianLadder

open YangMills.IcosianLadder

-- 1. The ladder as a rung sequence, and against the tower
#print axioms braid_eq_dk
#print axioms braid_cast_eq_dk
#print axioms braid_mul
#print axioms braid_double_of_mul
#print axioms braid_triple_of_mul
#print axioms braid_five
#print axioms braid_pow_mul
#print axioms braid_five_pow
#print axioms layer_step
#print axioms towerRung_succ_of_layer
#print axioms braid_layer
#print axioms braid_layer_zero
#print axioms braid_layer_succ
#print axioms dk_cosh
#print axioms braid_cosh
#print axioms braid_sq_gt
-- 2. Monotone on [2, ∞)
#print axioms dk_one_mono
#print axioms dk_five_mono
#print axioms two_lt_dk_one
#print axioms dk_one_two_mul
-- 3. A pair
#print axioms pair_rung_pow
#print axioms pair_rung_five
#print axioms pair_rung_mul
#print axioms pair_rung_double_of_mul
#print axioms pair_rung_five_iterate
-- 4. The tick of period k on their kernel
#print axioms periodTick_two
#print axioms oddTr_mul_le
#print axioms wilsonOdd_mul_le
#print axioms wilsonOdd_pos_of_mul
#print axioms periodTick_mul
#print axioms periodTick_two_pow
#print axioms periodTick_two_pow_five_pow
#print axioms periodTick_of_finite
#print axioms finiteTick_pair
#print axioms not_tick_five_below_edge
#print axioms not_tick_four_below_edge
-- 5. The door
#print axioms wilson_rung_tower
#print axioms wilson_defect_tower
#print axioms soRungTowerAt_of_braidRung
#print axioms soBraidRungAt_of_tower
#print axioms soBraidRungAt_of_dyadic
#print axioms soBraidRungAt_of_quinary
#print axioms jointExistenceWithGapAt₂_of_quinary
#print axioms jointExistenceWithGapAt₂_of_dyadic
