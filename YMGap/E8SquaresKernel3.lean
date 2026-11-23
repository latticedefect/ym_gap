import YMGap.E8SquaresKernel2

/-!
# The common neighbours of `E₈`, by the kernel, roots 160–239 (2026-11-23)

Part 3 of three of the kernel check of `E8Squares` (`rootOK_i`: every orthogonal partner of root `i` leaves 12 common
neighbours, paired by `t ↦ r + s − t`). Split in three so that no module needs more than about sixteen gigabytes:
one module of 240 roots peaked at 26 GB, against Lean's limit of 30.
-/

set_option autoImplicit false

namespace YangMills.LatticePlaquettes

theorem rootOK_160 : rootOK (E8.getD 160 []) = true := by decide +kernel
theorem rootOK_161 : rootOK (E8.getD 161 []) = true := by decide +kernel
theorem rootOK_162 : rootOK (E8.getD 162 []) = true := by decide +kernel
theorem rootOK_163 : rootOK (E8.getD 163 []) = true := by decide +kernel
theorem rootOK_164 : rootOK (E8.getD 164 []) = true := by decide +kernel
theorem rootOK_165 : rootOK (E8.getD 165 []) = true := by decide +kernel
theorem rootOK_166 : rootOK (E8.getD 166 []) = true := by decide +kernel
theorem rootOK_167 : rootOK (E8.getD 167 []) = true := by decide +kernel
theorem rootOK_168 : rootOK (E8.getD 168 []) = true := by decide +kernel
theorem rootOK_169 : rootOK (E8.getD 169 []) = true := by decide +kernel
theorem rootOK_170 : rootOK (E8.getD 170 []) = true := by decide +kernel
theorem rootOK_171 : rootOK (E8.getD 171 []) = true := by decide +kernel
theorem rootOK_172 : rootOK (E8.getD 172 []) = true := by decide +kernel
theorem rootOK_173 : rootOK (E8.getD 173 []) = true := by decide +kernel
theorem rootOK_174 : rootOK (E8.getD 174 []) = true := by decide +kernel
theorem rootOK_175 : rootOK (E8.getD 175 []) = true := by decide +kernel
theorem rootOK_176 : rootOK (E8.getD 176 []) = true := by decide +kernel
theorem rootOK_177 : rootOK (E8.getD 177 []) = true := by decide +kernel
theorem rootOK_178 : rootOK (E8.getD 178 []) = true := by decide +kernel
theorem rootOK_179 : rootOK (E8.getD 179 []) = true := by decide +kernel
theorem rootOK_180 : rootOK (E8.getD 180 []) = true := by decide +kernel
theorem rootOK_181 : rootOK (E8.getD 181 []) = true := by decide +kernel
theorem rootOK_182 : rootOK (E8.getD 182 []) = true := by decide +kernel
theorem rootOK_183 : rootOK (E8.getD 183 []) = true := by decide +kernel
theorem rootOK_184 : rootOK (E8.getD 184 []) = true := by decide +kernel
theorem rootOK_185 : rootOK (E8.getD 185 []) = true := by decide +kernel
theorem rootOK_186 : rootOK (E8.getD 186 []) = true := by decide +kernel
theorem rootOK_187 : rootOK (E8.getD 187 []) = true := by decide +kernel
theorem rootOK_188 : rootOK (E8.getD 188 []) = true := by decide +kernel
theorem rootOK_189 : rootOK (E8.getD 189 []) = true := by decide +kernel
theorem rootOK_190 : rootOK (E8.getD 190 []) = true := by decide +kernel
theorem rootOK_191 : rootOK (E8.getD 191 []) = true := by decide +kernel
theorem rootOK_192 : rootOK (E8.getD 192 []) = true := by decide +kernel
theorem rootOK_193 : rootOK (E8.getD 193 []) = true := by decide +kernel
theorem rootOK_194 : rootOK (E8.getD 194 []) = true := by decide +kernel
theorem rootOK_195 : rootOK (E8.getD 195 []) = true := by decide +kernel
theorem rootOK_196 : rootOK (E8.getD 196 []) = true := by decide +kernel
theorem rootOK_197 : rootOK (E8.getD 197 []) = true := by decide +kernel
theorem rootOK_198 : rootOK (E8.getD 198 []) = true := by decide +kernel
theorem rootOK_199 : rootOK (E8.getD 199 []) = true := by decide +kernel
theorem rootOK_200 : rootOK (E8.getD 200 []) = true := by decide +kernel
theorem rootOK_201 : rootOK (E8.getD 201 []) = true := by decide +kernel
theorem rootOK_202 : rootOK (E8.getD 202 []) = true := by decide +kernel
theorem rootOK_203 : rootOK (E8.getD 203 []) = true := by decide +kernel
theorem rootOK_204 : rootOK (E8.getD 204 []) = true := by decide +kernel
theorem rootOK_205 : rootOK (E8.getD 205 []) = true := by decide +kernel
theorem rootOK_206 : rootOK (E8.getD 206 []) = true := by decide +kernel
theorem rootOK_207 : rootOK (E8.getD 207 []) = true := by decide +kernel
theorem rootOK_208 : rootOK (E8.getD 208 []) = true := by decide +kernel
theorem rootOK_209 : rootOK (E8.getD 209 []) = true := by decide +kernel
theorem rootOK_210 : rootOK (E8.getD 210 []) = true := by decide +kernel
theorem rootOK_211 : rootOK (E8.getD 211 []) = true := by decide +kernel
theorem rootOK_212 : rootOK (E8.getD 212 []) = true := by decide +kernel
theorem rootOK_213 : rootOK (E8.getD 213 []) = true := by decide +kernel
theorem rootOK_214 : rootOK (E8.getD 214 []) = true := by decide +kernel
theorem rootOK_215 : rootOK (E8.getD 215 []) = true := by decide +kernel
theorem rootOK_216 : rootOK (E8.getD 216 []) = true := by decide +kernel
theorem rootOK_217 : rootOK (E8.getD 217 []) = true := by decide +kernel
theorem rootOK_218 : rootOK (E8.getD 218 []) = true := by decide +kernel
theorem rootOK_219 : rootOK (E8.getD 219 []) = true := by decide +kernel
theorem rootOK_220 : rootOK (E8.getD 220 []) = true := by decide +kernel
theorem rootOK_221 : rootOK (E8.getD 221 []) = true := by decide +kernel
theorem rootOK_222 : rootOK (E8.getD 222 []) = true := by decide +kernel
theorem rootOK_223 : rootOK (E8.getD 223 []) = true := by decide +kernel
theorem rootOK_224 : rootOK (E8.getD 224 []) = true := by decide +kernel
theorem rootOK_225 : rootOK (E8.getD 225 []) = true := by decide +kernel
theorem rootOK_226 : rootOK (E8.getD 226 []) = true := by decide +kernel
theorem rootOK_227 : rootOK (E8.getD 227 []) = true := by decide +kernel
theorem rootOK_228 : rootOK (E8.getD 228 []) = true := by decide +kernel
theorem rootOK_229 : rootOK (E8.getD 229 []) = true := by decide +kernel
theorem rootOK_230 : rootOK (E8.getD 230 []) = true := by decide +kernel
theorem rootOK_231 : rootOK (E8.getD 231 []) = true := by decide +kernel
theorem rootOK_232 : rootOK (E8.getD 232 []) = true := by decide +kernel
theorem rootOK_233 : rootOK (E8.getD 233 []) = true := by decide +kernel
theorem rootOK_234 : rootOK (E8.getD 234 []) = true := by decide +kernel
theorem rootOK_235 : rootOK (E8.getD 235 []) = true := by decide +kernel
theorem rootOK_236 : rootOK (E8.getD 236 []) = true := by decide +kernel
theorem rootOK_237 : rootOK (E8.getD 237 []) = true := by decide +kernel
theorem rootOK_238 : rootOK (E8.getD 238 []) = true := by decide +kernel
theorem rootOK_239 : rootOK (E8.getD 239 []) = true := by decide +kernel

end YangMills.LatticePlaquettes
