import YMGap.DoorWiring

namespace YangMills.StartWireTest

open YangMills.ConnectedStart YangMills.PeriodRateConnected YangMills.DoorWiring

/-- Line A's start at one group gives the own-period rate at that group. -/
theorem periodRateAt_of_startAt (g : GaugeGroup) (h : StartAt g) : PeriodRateAt g :=
  fun C hm hpen o S F =>
    PenaltyOne.periodRateAt_of_ownStartAt C hm o
      (PenaltyOne.ownStartAt_of_torusStartAt C o
        ((CentrelessDoors.torusStartAt_iff_const C o).mpr (h C hm hpen o S F)))

theorem periodDefectAt_of_startAt (g : GaugeGroup) (h : StartAt g) : PeriodDefectAt g :=
  periodDefectAt_of_periodRateAt g (periodRateAt_of_startAt g h)

theorem sliceGapAt_of_startAt (g : GaugeGroup) (h : StartAt g) : SliceGapAt g :=
  sliceGapAt_of_periodRateAt g (periodRateAt_of_startAt g h)

end YangMills.StartWireTest

#print axioms YangMills.StartWireTest.periodDefectAt_of_startAt
#print axioms YangMills.StartWireTest.sliceGapAt_of_startAt
