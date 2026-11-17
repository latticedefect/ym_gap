import YMGap.PlaquetteTree
import YMGap.HalfBlockKernel
import YMGap.WilsonBessel
import YMGap.CenterSymmetry
import YMGap.TwistedTrace
import YMGap.TraceDoubling
import YMGap.TraceConcentration
import YMGap.WilsonPencil
import YMGap.HeckeStep
import YMGap.ReplicaArea
import YMGap.WalkEntropy
import YMGap.LevelEntropy
import YMGap.E8Block
import YMGap.LatticeClasses
import YMGap.ClassField
import YMGap.LetterCoupling
import YMGap.ClassSplit
import YMGap.HalfStep
import YMGap.HalfStepNoise
import YMGap.HalfStepHaar

/-! Scratch: axioms behind the main statements of the side files. -/

#print axioms YangMills.GoldenTree.greens_function
#print axioms YangMills.GoldenTree.reflection_positive
#print axioms YangMills.GoldenTree.golden_fold
#print axioms YangMills.GoldenTree.exists_golden_transfer
#print axioms YangMills.GoldenTree.cell_transfer
#print axioms YangMills.GoldenTree.log_two_three_five_independent
#print axioms YangMills.GoldenTree.golden_residue_eq_LFunction
#print axioms YangMills.GoldenTree.ihara_form
#print axioms YangMills.golden_plaquette_gap
#print axioms YangMills.golden_plaquette_gap_regulator
#print axioms YangMills.HalfBlock.count_seven
#print axioms YangMills.HalfBlock.conj_mul_mul
#print axioms YangMills.HalfBlock.two_halfBlocks_loop
#print axioms YangMills.WilsonBessel.besselI_two_le_hecke
#print axioms YangMills.integral_polyakovLine_eq_zero
#print axioms YangMills.twistedPartition_ratio_bounds
#print axioms YangMills.twistedLoop_add_coboundary
#print axioms YangMills.TraceDoubling.gap_of_delta
#print axioms YangMills.exists_isHeckeStep_iff
#print axioms YangMills.contractsAt_iff_area
#print axioms YangMills.Walk.sum_rate_eq_dissipation
#print axioms YangMills.Walk.hasDerivAt_R
#print axioms YangMills.Walk.R_step_le
#print axioms YangMills.Walk.loss_eq
#print axioms YangMills.Walk.loss_log_le_dissipation
#print axioms YM.RG.History.levelR_step
#print axioms YM.RG.History.levelR_descent
#print axioms YM.RG.History.levelLoss_eq_walk
#print axioms YM.RG.History.integral_mul_levelWalk
#print axioms YM.RG.History.levelWalk_const
#print axioms YangMills.E8Block.Oct.conj_mul_mul
#print axioms YangMills.E8Block.Ico.N_up
#print axioms YangMills.E8Block.Ico.three_term
#print axioms YangMills.E8Block.Ico.A_up_mul_A_down
#print axioms YangMills.E8Block.Ico.par_up
#print axioms YangMills.E8Block.Ico.conj_mul_mul
#print axioms YangMills.Walk.sqLoss_step_le
#print axioms YangMills.Walk.dissipation_ge
#print axioms YangMills.HalfStepFamily.contracts
#print axioms YangMills.cert167_entry
#print axioms YangMills.level167_two_ramanujan
#print axioms YangMills.level167_two_sqLoss
#print axioms YangMills.level11_two_sqLoss
#print axioms YangMills.FieldFamily.classMean_step
#print axioms YangMills.FieldFamily.classProfile_contracts
#print axioms YangMills.FieldFamily.sqNorm_of_agree
#print axioms YangMills.level167_classProfile
#print axioms YangMills.HalfStepFamily.ramanujan_of_certificate
#print axioms YangMills.level167_three_ramanujan
#print axioms YangMills.level167_three_sqLoss
#print axioms YangMills.level167_three_classProfile
#print axioms YangMills.LetterCoupling.num_mul_linkZ_le
#print axioms YangMills.LetterCoupling.exists_letter_ge
#print axioms YangMills.LetterCoupling.letter_zero_su
#print axioms YangMills.LetterCoupling.letter_zero_unitary
#print axioms YangMills.LetterCoupling.exists_letter_su
#print axioms YangMills.LetterCoupling.plaquette_decay_flip_su
#print axioms YangMills.LetterCoupling.plaquette_decay_flip_unitary
#print axioms YangMills.LetterCoupling.plaqLoss_succ
#print axioms YangMills.LetterCoupling.plaqLoss_su
#print axioms YangMills.FieldFamily.totalVar_eq
#print axioms YangMills.FieldFamily.between_step_le
#print axioms YangMills.FieldFamily.within_step_le
#print axioms YangMills.FieldFamily.totalVar_step_le
#print axioms YangMills.FieldFamily.within_of_agree
#print axioms YangMills.level167_totalVar_step_le
#print axioms YangMills.level167_three_totalVar_step_le
#print axioms YangMills.HalfBlock.transport_congr
#print axioms YangMills.HalfBlock.halfStep_gauge
#print axioms YangMills.HalfBlock.two_halfSteps
#print axioms YangMills.HalfBlock.halfBlock_eq_halfStep
#print axioms YangMills.HalfBlock.halfStep_periodic
#print axioms YangMills.HalfBlock.coarsePeriod_mul
#print axioms YangMills.HalfBlock.coarsePeriod_not_cubic
#print axioms YangMills.HalfBlock.halfBlock_α₃_indicator
#print axioms YangMills.HalfBlock.straight_not_determined
#print axioms YangMills.HalfBlock.straight_not_determined_two
#print axioms YangMills.HalfBlock.integral_noise
#print axioms YangMills.HalfBlock.noise_conj
#print axioms YangMills.HalfBlock.measurable_transport
#print axioms YangMills.HalfBlock.halfStepDensity_total
#print axioms YangMills.HalfBlock.measurable_halfStepDensity
#print axioms YangMills.HalfBlock.halfStepDensity_gauge
#print axioms YangMills.HalfBlock.map_eq_pi_of_private
#print axioms YangMills.HalfBlock.map_halfStepF
#print axioms YangMills.HalfBlock.cert3
#print axioms YangMills.HalfBlock.map_halfStep_three
#print axioms YangMills.haarField
#print axioms YangMills.haarField_gauge
#print axioms YangMills.LatticeLetter.letter_mem
#print axioms YangMills.LatticeLetter.abs_letter_sub_le
#print axioms YangMills.LatticeLetter.kinetic_entry
#print axioms YangMills.PlaquetteLetter.kinetic_loop
#print axioms YangMills.PlaquetteLetter.kinetic_plaquette
#print axioms YangMills.PlaquetteLetter.kin_plaquette
#print axioms YangMills.UnitaryCommutant.scalar_of_commute_unitary
#print axioms YangMills.UnitaryCommutant.kin_plaquette_unitary
#print axioms YangMills.SpecialUnitary.scalarCommutant_suGauge
#print axioms YangMills.SpecialUnitary.kin_plaquette_su
#print axioms YangMills.PlaquetteDecay.plaquette_decay
#print axioms YangMills.PlaquetteDecay.plaquette_decay_su
