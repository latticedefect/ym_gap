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
