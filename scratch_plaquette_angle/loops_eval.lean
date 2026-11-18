import YMGap.PlaquetteAngle
open YangMills YangMills.PlaquetteAngle
#eval (List.finRange 6).map fun k => (coarseWalk HalfBlock.α₃ 1 k).map fun s => ((s.dir : ℕ), s.neg)
