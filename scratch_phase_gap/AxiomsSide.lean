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
import YMGap.ClassHolonomy
import YMGap.WordHolonomy
import YMGap.WordHalfStep
import YMGap.SpatialFirstOrder
import YMGap.SpatialCluster
import YMGap.SpatialClosedSet
import YMGap.CoarseLoopPairs
import YMGap.HalfStepPairs
import YMGap.ProjectedAreas
import YMGap.Flip167
import YMGap.Ramanujan167a
import YMGap.Ramanujan167b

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
#print axioms YangMills.ClassHolonomy.graph_partition
#print axioms YangMills.ClassHolonomy.integral_edgeKernel
#print axioms YangMills.ClassHolonomy.integral_edgeKernel_mul
#print axioms YangMills.ClassHolonomy.holonomyStep_character
#print axioms YangMills.ClassHolonomy.holonomyStep_eq_edge
#print axioms YangMills.ClassHolonomy.holonomyStep_sq_le
#print axioms YangMills.ClassHolonomy.holonomyStep_contracts
#print axioms YangMills.ClassHolonomy.level167_two_holonomy
#print axioms YangMills.ClassHolonomy.level167_three_holonomy
#print axioms YangMills.ClassHolonomy.pair_holonomyStep
#print axioms YangMills.ClassHolonomy.holonomyStep_loss_le
#print axioms YangMills.ClassHolonomy.level167_two_holonomy_loss
#print axioms YangMills.ClassHolonomy.level167_three_holonomy_loss
#print axioms YangMills.WordHolonomy.prodStep_word
#print axioms YangMills.WordHolonomy.integral_word
#print axioms YangMills.WordHolonomy.word_sq_le
#print axioms YangMills.WordHolonomy.kinR_plaquette_word
#print axioms YangMills.WordHalfStep.hol_block
#print axioms YangMills.WordHalfStep.hol_halfStepF
#print axioms YangMills.WordHalfStep.plaquette_α₃
#print axioms YangMills.WordHalfStep.plaquette_α₃_12
#print axioms YangMills.WordHalfStep.plaquette_α₃_23
#print axioms YangMills.WordHalfStep.prodStep_block_word
#print axioms YangMills.WordHalfStep.block_word_sq_le
#print axioms YangMills.WordHalfStep.avg_words_sq_le
#print axioms YangMills.WordHalfStep.WordFamily.fieldStep_word
#print axioms YangMills.WordHalfStep.WordFamily.integral_fieldStep_word
#print axioms YangMills.WordHalfStep.WordFamily.fieldStep_word_sq_le
#print axioms YangMills.WordHalfStep.WordFamily.fieldStep_word_contracts
#print axioms YangMills.WordHalfStep.oneLink_fieldStep
#print axioms YangMills.WordHalfStep.level167_two_word
#print axioms YangMills.WordHalfStep.level167_three_word
#print axioms YangMills.SpatialFirstOrder.prodStep_mul
#print axioms YangMills.SpatialFirstOrder.prodStep_two_words
#print axioms YangMills.SpatialFirstOrder.kinCov_potential
#print axioms YangMills.SpatialFirstOrder.abs_kinCov_potential_le
#print axioms YangMills.SpatialFirstOrder.hasDerivAt_tilt
#print axioms YangMills.SpatialFirstOrder.hasDerivAt_tilt_potential
#print axioms YangMills.SpatialFirstOrder.hasDerivAt_tilt_words
#print axioms YangMills.SpatialFirstOrder.weight2_ratio
#print axioms YangMills.SpatialFirstOrder.hasDerivAt_tilt_slice
#print axioms YangMills.SpatialFirstOrder.kinR_two_plaquettes
#print axioms YangMills.SpatialCluster.integral_word_mul
#print axioms YangMills.SpatialCluster.kinCov_zero_word
#print axioms YangMills.SpatialCluster.hasDerivAt_tilt_haar
#print axioms YangMills.SpatialCluster.hasDerivAt_tilt_haar_block
#print axioms YangMills.SpatialCluster.hasDerivAt_tilt_haar_block_word
#print axioms YangMills.SpatialCluster.hasDerivAt_tilt_haar_block_word_zero
#print axioms YangMills.SpatialCluster.no_inner_plaquette_α₃
#print axioms YangMills.SpatialCluster.tilt_add_far
#print axioms YangMills.SpatialCluster.tilt_cluster
#print axioms YangMills.SpatialCluster.tilt_cluster_couplings
#print axioms YangMills.SpatialCluster.tilt_cluster_congr
#print axioms YangMills.SpatialCluster.tilt_haar_free_link
#print axioms YangMills.SpatialCluster.tilt_haar_drop
#print axioms YangMills.SpatialClosedSet.integral_prod_mul_sub
#print axioms YangMills.SpatialClosedSet.tilt_haar_of_no_closed
#print axioms YangMills.SpatialClosedSet.tilt_haar_of_card_lt
#print axioms YangMills.SpatialClosedSet.abs_tilt_haar_sub_le
#print axioms YangMills.SpatialClosedSet.noClosed_sound
#print axioms YangMills.SpatialClosedSet.coarseLoop_nodup
#print axioms YangMills.SpatialClosedSet.coarseLoop_length
#print axioms YangMills.SpatialClosedSet.hol_coarseLoop
#print axioms YangMills.SpatialClosedSet.seven_le_card
#print axioms YangMills.SpatialClosedSet.exists_closed_seven
#print axioms YangMills.SpatialClosedSet.closedOn_region
#print axioms YangMills.SpatialClosedSet.seven_le_card_region
#print axioms YangMills.SpatialClosedSet.tilt_coarseLoop_of_card_lt
#print axioms YangMills.SpatialClosedSet.abs_tilt_coarseLoop_sub_le
#print axioms YangMills.CoarseLoopPairs.steps_length
#print axioms YangMills.CoarseLoopPairs.parallel_card
#print axioms YangMills.CoarseLoopPairs.blocked_card
#print axioms YangMills.CoarseLoopPairs.not_blocked_card
#print axioms YangMills.CoarseLoopPairs.surface_spec
#print axioms YangMills.CoarseLoopPairs.closedOn_surface
#print axioms YangMills.CoarseLoopPairs.surface_smallest
#print axioms YangMills.CoarseLoopPairs.mem_surface_iff
#print axioms YangMills.CoarseLoopPairs.pairFace_injOn
#print axioms YangMills.CoarseLoopPairs.pairs_area
#print axioms YangMills.CoarseLoopPairs.area_seven
#print axioms YangMills.CoarseLoopPairs.area_all_planes
#print axioms YangMills.CoarseLoopPairs.surface_all_planes
#print axioms YangMills.HalfStepPairs.hol_cancel
#print axioms YangMills.HalfStepPairs.hol_trim_class
#print axioms YangMills.HalfStepPairs.hol_reduce_class
#print axioms YangMills.HalfStepPairs.hol_loopOf
#print axioms YangMills.HalfStepPairs.loopOf_three
#print axioms YangMills.HalfStepPairs.smallest_of
#print axioms YangMills.HalfStepPairs.counted_two
#print axioms YangMills.HalfStepPairs.smallest_two
#print axioms YangMills.HalfStepPairs.counted_five
#print axioms YangMills.HalfStepPairs.smallest_five
#print axioms YangMills.HalfStepPairs.counted_three
#print axioms YangMills.HalfStepPairs.smallest_three
#print axioms YangMills.ProjectedAreas.seven_is_six_and_one
#print axioms YangMills.ProjectedAreas.seven_by_pairs
#print axioms YangMills.ProjectedAreas.root_two_pairs
#print axioms YangMills.ProjectedAreas.root_area
#print axioms YangMills.ProjectedAreas.rootOK_iff
#print axioms YangMills.ProjectedAreas.root_kinds
#print axioms YangMills.ProjectedAreas.kinds_occur
#print axioms YangMills.ProjectedAreas.roots_norm
#print axioms YangMills.ProjectedAreas.roots_length
#print axioms YangMills.Flip167.flip167_involutive
#print axioms YangMills.Flip167.flip167_fixed
#print axioms YangMills.Flip167.brandt167_flip
#print axioms YangMills.Flip167.brandt167_three_flip
#print axioms YangMills.Flip167.step_two_flip
#print axioms YangMills.Flip167.step_three_flip
#print axioms YangMills.Flip167.flipOdd_wsum
#print axioms YangMills.Flip167.golden_two
#print axioms YangMills.Flip167.golden_three
#print axioms YangMills.Flip167.two_three_conjugate
#print axioms YangMills.Flip167.odd_two_contracts
#print axioms YangMills.Flip167.odd_three_contracts
#print axioms YangMills.Flip167.rate_three_eq
#print axioms YangMills.Ramanujan167.ramanujan_5_to_43
#print axioms YangMills.Ramanujan167.ramanujan_47_to_97
