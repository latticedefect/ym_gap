import YMGap.ProofPath
open YangMills.ProofPath
#print axioms pair_one_doubling
#print axioms iteratesFrom_of_oneDoubling
#print axioms referenceIterationAt_connected
#print axioms jointExistenceWithGapConnected_of_path
#print axioms jointExistenceWithGap_of_path
-- Part II: the squeeze
#print axioms gravity_squeeze
#print axioms perfect_iff
#print axioms weak_floor
#print axioms cusp_add_weak
#print axioms cusp_add_weak_iterate
#print axioms weakAboveCusp_iff_readsE8
#print axioms a1gRung_of_squeeze
#print axioms cubeTransferGapAt_of_squeeze
#print axioms jointExistenceWithGapConnected_of_squeeze
#print axioms jointExistenceWithGap_of_squeeze
-- the two depth readings
#print axioms rootRate_mono
#print axioms gravityRoots_of_allRoots
#print axioms weakAboveCusp_of_rootRate
#print axioms cubeTransferGapAt_of_weak
#print axioms jointExistenceWithGapConnected_of_allRoots
#print axioms jointExistenceWithGapConnected_of_gravityRoots
#print axioms log_phi_lt_half
#print axioms depth_gt
-- the Planck cell
#print axioms flow_planckTime
#print axioms planck_depth
#print axioms planckTime_gt
#print axioms planck_gap_eq
-- Part III: the mapped corners
#print axioms linkTerm_of_corner
#print axioms cos_sq_corner_le
#print axioms cos_sq_hexagon
#print axioms three_quarters_lt_cos_sq_heptagon
#print axioms kappa_of_three
#print axioms areaClassInput_of_corner
#print axioms jointExistenceWithGap_of_corner
#print axioms jointExistenceWithGap_of_cornerPath
-- the corners and the sheet swap
#print axioms cornerPasses_iff_le_six
#print axioms cornerPasses_iff_closes
#print axioms linkAngle_zero
#print axioms corner_cells
#print axioms odd_vanishes_at_corners
-- the Miller planes in their cube group
#print axioms colourSwap_mem
#print axioms colourSwap_sq
#print axioms colourSwap_comm
#print axioms colourCycle_mem
#print axioms colourCycle_apply
#print axioms colourCycle_order
#print axioms quarterTurn_mem
#print axioms quarterTurn_sq
#print axioms quarterTurn_order
#print axioms cube_eq_perm_mul_swaps
#print axioms cube_factors_mem
-- the pair outpacing a linear flow
#print axioms pair_drop_le
#print axioms pair_double_le_sq
#print axioms pair_collapse
#print axioms pair_iterate_collapse
-- the jitterbugging cell
#print axioms jitterA_sheet
#print axioms face_equilateral
#print axioms cycle_jitterA
#print axioms flip_jitterA
#print axioms quarter_jitterA
#print axioms jitter_one
-- P2 as the Ricci flow's step
#print axioms flow_doubling_step
#print axioms oneDoubling_of_followsFlow
#print axioms flowStep_pos
#print axioms oneDoubling_of_flow
#print axioms jointExistenceWithGapConnected_of_flow
-- the time half of the contraction on their kernel
#print axioms ladderStiff_nonneg
#print axioms pair_law_ladderStiff
#print axioms ladderStiff_anti
#print axioms wilson_stiff_double
#print axioms wilson_stiff_collapse
-- keep applying the flow, then the core
#print axioms flow_then_core
-- the start at d = 1 and the dot
#print axioms kerr_hole_start
#print axioms dot_stiff
#print axioms kerr_hole_to_dot
-- the triangles give pi
#print axioms archimedes
#print axioms cusp_distance_pi
-- Part IV: the centre cut
#print axioms jointExistenceWithGapAt_of_sectorDefects
#print axioms components
#print axioms deficit_le_stiff
#print axioms phiAt_le_centreStiff
#print axioms phiAt_le_of_centreStiff
#print axioms vortexArea_of_centreStiff
#print axioms centreHalves_of_centreStiff
#print axioms jointExistenceWithGap_of_centreStiff
#print axioms centre_pair_two
#print axioms twisted_two
#print axioms centreStiff_two
-- Part V: the light cone
#print axioms tanh_mono
#print axioms squeeze_speed
#print axioms squeeze_boost
#print axioms matter_minus_light
#print axioms velocity_lt_one
#print axioms velocity_sq_E8
#print axioms weak_speed_floor
#print axioms familySliceVelocity_of_readsBoost
#print axioms sliceVelocityInput_of_readsBoost
#print axioms jointExistenceWithGap_of_readsBoost
-- Part VI: the thermal side
#print axioms velocity_gibbs
#print axioms pair_defect_lorentz
#print axioms tanh_pos'
#print axioms hagedorn_tanh
#print axioms below_hagedorn_iff
#print axioms hagedorn_at_magic_angle
#print axioms unit_defect_beats_hagedorn
#print axioms spectrum_p_le_thermal
#print axioms defect_le_thermal
#print axioms familyPeriodDefect_of_thermo
#print axioms sliceTransferBridge_of_thermo
#print axioms jointExistenceWithGap_of_lightThermo
#print axioms jointExistenceWithGap_of_boostThermo
-- Part VII: quantum gravity's rungs, driven by the flow
#print axioms flows_of_followsFlow
#print axioms rung_step
#print axioms rung_descent
#print axioms iteratesFrom_of_rungs
#print axioms goldenLadder_strictMono
#print axioms goldenLadder_unbounded
#print axioms e8_odds_golden
#print axioms referenceIterationAt_of_rungs
#print axioms jointExistenceWithGapConnected_of_rungs
#print axioms jointExistenceWithGap_of_rungs
-- Part VIII: what the attempts found
#print axioms not_onRungs_of_continuous
#print axioms tendsto_sub_log
#print axioms belowHagedornLog_of_belowHagedorn
#print axioms familyPeriodDefect_of_thermoLog
#print axioms jointExistenceWithGap_of_lightThermoLog
