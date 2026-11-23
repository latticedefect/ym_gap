import YMGap.E8SquaresKernel1

/-!
# The common neighbours of `E₈`, by the kernel, roots 80–159 (2026-11-23)

Part 2 of three of the kernel check of `E8Squares` (`rootOK_i`: every orthogonal partner of root `i` leaves 12 common
neighbours, paired by `t ↦ r + s − t`). Split in three so that no module needs more than about sixteen gigabytes:
one module of 240 roots peaked at 26 GB, against Lean's limit of 30.
-/

set_option autoImplicit false

namespace YangMills.LatticePlaquettes

theorem rootOK_80 : rootOK (E8.getD 80 []) = true := by decide +kernel
theorem rootOK_81 : rootOK (E8.getD 81 []) = true := by decide +kernel
theorem rootOK_82 : rootOK (E8.getD 82 []) = true := by decide +kernel
theorem rootOK_83 : rootOK (E8.getD 83 []) = true := by decide +kernel
theorem rootOK_84 : rootOK (E8.getD 84 []) = true := by decide +kernel
theorem rootOK_85 : rootOK (E8.getD 85 []) = true := by decide +kernel
theorem rootOK_86 : rootOK (E8.getD 86 []) = true := by decide +kernel
theorem rootOK_87 : rootOK (E8.getD 87 []) = true := by decide +kernel
theorem rootOK_88 : rootOK (E8.getD 88 []) = true := by decide +kernel
theorem rootOK_89 : rootOK (E8.getD 89 []) = true := by decide +kernel
theorem rootOK_90 : rootOK (E8.getD 90 []) = true := by decide +kernel
theorem rootOK_91 : rootOK (E8.getD 91 []) = true := by decide +kernel
theorem rootOK_92 : rootOK (E8.getD 92 []) = true := by decide +kernel
theorem rootOK_93 : rootOK (E8.getD 93 []) = true := by decide +kernel
theorem rootOK_94 : rootOK (E8.getD 94 []) = true := by decide +kernel
theorem rootOK_95 : rootOK (E8.getD 95 []) = true := by decide +kernel
theorem rootOK_96 : rootOK (E8.getD 96 []) = true := by decide +kernel
theorem rootOK_97 : rootOK (E8.getD 97 []) = true := by decide +kernel
theorem rootOK_98 : rootOK (E8.getD 98 []) = true := by decide +kernel
theorem rootOK_99 : rootOK (E8.getD 99 []) = true := by decide +kernel
theorem rootOK_100 : rootOK (E8.getD 100 []) = true := by decide +kernel
theorem rootOK_101 : rootOK (E8.getD 101 []) = true := by decide +kernel
theorem rootOK_102 : rootOK (E8.getD 102 []) = true := by decide +kernel
theorem rootOK_103 : rootOK (E8.getD 103 []) = true := by decide +kernel
theorem rootOK_104 : rootOK (E8.getD 104 []) = true := by decide +kernel
theorem rootOK_105 : rootOK (E8.getD 105 []) = true := by decide +kernel
theorem rootOK_106 : rootOK (E8.getD 106 []) = true := by decide +kernel
theorem rootOK_107 : rootOK (E8.getD 107 []) = true := by decide +kernel
theorem rootOK_108 : rootOK (E8.getD 108 []) = true := by decide +kernel
theorem rootOK_109 : rootOK (E8.getD 109 []) = true := by decide +kernel
theorem rootOK_110 : rootOK (E8.getD 110 []) = true := by decide +kernel
theorem rootOK_111 : rootOK (E8.getD 111 []) = true := by decide +kernel
theorem rootOK_112 : rootOK (E8.getD 112 []) = true := by decide +kernel
theorem rootOK_113 : rootOK (E8.getD 113 []) = true := by decide +kernel
theorem rootOK_114 : rootOK (E8.getD 114 []) = true := by decide +kernel
theorem rootOK_115 : rootOK (E8.getD 115 []) = true := by decide +kernel
theorem rootOK_116 : rootOK (E8.getD 116 []) = true := by decide +kernel
theorem rootOK_117 : rootOK (E8.getD 117 []) = true := by decide +kernel
theorem rootOK_118 : rootOK (E8.getD 118 []) = true := by decide +kernel
theorem rootOK_119 : rootOK (E8.getD 119 []) = true := by decide +kernel
theorem rootOK_120 : rootOK (E8.getD 120 []) = true := by decide +kernel
theorem rootOK_121 : rootOK (E8.getD 121 []) = true := by decide +kernel
theorem rootOK_122 : rootOK (E8.getD 122 []) = true := by decide +kernel
theorem rootOK_123 : rootOK (E8.getD 123 []) = true := by decide +kernel
theorem rootOK_124 : rootOK (E8.getD 124 []) = true := by decide +kernel
theorem rootOK_125 : rootOK (E8.getD 125 []) = true := by decide +kernel
theorem rootOK_126 : rootOK (E8.getD 126 []) = true := by decide +kernel
theorem rootOK_127 : rootOK (E8.getD 127 []) = true := by decide +kernel
theorem rootOK_128 : rootOK (E8.getD 128 []) = true := by decide +kernel
theorem rootOK_129 : rootOK (E8.getD 129 []) = true := by decide +kernel
theorem rootOK_130 : rootOK (E8.getD 130 []) = true := by decide +kernel
theorem rootOK_131 : rootOK (E8.getD 131 []) = true := by decide +kernel
theorem rootOK_132 : rootOK (E8.getD 132 []) = true := by decide +kernel
theorem rootOK_133 : rootOK (E8.getD 133 []) = true := by decide +kernel
theorem rootOK_134 : rootOK (E8.getD 134 []) = true := by decide +kernel
theorem rootOK_135 : rootOK (E8.getD 135 []) = true := by decide +kernel
theorem rootOK_136 : rootOK (E8.getD 136 []) = true := by decide +kernel
theorem rootOK_137 : rootOK (E8.getD 137 []) = true := by decide +kernel
theorem rootOK_138 : rootOK (E8.getD 138 []) = true := by decide +kernel
theorem rootOK_139 : rootOK (E8.getD 139 []) = true := by decide +kernel
theorem rootOK_140 : rootOK (E8.getD 140 []) = true := by decide +kernel
theorem rootOK_141 : rootOK (E8.getD 141 []) = true := by decide +kernel
theorem rootOK_142 : rootOK (E8.getD 142 []) = true := by decide +kernel
theorem rootOK_143 : rootOK (E8.getD 143 []) = true := by decide +kernel
theorem rootOK_144 : rootOK (E8.getD 144 []) = true := by decide +kernel
theorem rootOK_145 : rootOK (E8.getD 145 []) = true := by decide +kernel
theorem rootOK_146 : rootOK (E8.getD 146 []) = true := by decide +kernel
theorem rootOK_147 : rootOK (E8.getD 147 []) = true := by decide +kernel
theorem rootOK_148 : rootOK (E8.getD 148 []) = true := by decide +kernel
theorem rootOK_149 : rootOK (E8.getD 149 []) = true := by decide +kernel
theorem rootOK_150 : rootOK (E8.getD 150 []) = true := by decide +kernel
theorem rootOK_151 : rootOK (E8.getD 151 []) = true := by decide +kernel
theorem rootOK_152 : rootOK (E8.getD 152 []) = true := by decide +kernel
theorem rootOK_153 : rootOK (E8.getD 153 []) = true := by decide +kernel
theorem rootOK_154 : rootOK (E8.getD 154 []) = true := by decide +kernel
theorem rootOK_155 : rootOK (E8.getD 155 []) = true := by decide +kernel
theorem rootOK_156 : rootOK (E8.getD 156 []) = true := by decide +kernel
theorem rootOK_157 : rootOK (E8.getD 157 []) = true := by decide +kernel
theorem rootOK_158 : rootOK (E8.getD 158 []) = true := by decide +kernel
theorem rootOK_159 : rootOK (E8.getD 159 []) = true := by decide +kernel

end YangMills.LatticePlaquettes
