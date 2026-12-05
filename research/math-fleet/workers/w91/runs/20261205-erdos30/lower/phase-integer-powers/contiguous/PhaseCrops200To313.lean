import PhaseCrop200To207
import PhaseCrop208To215
import PhaseCrop216To223
import PhaseCrop224To231
import PhaseCrop232To239
import PhaseCrop240To247
import PhaseCrop248To255
import PhaseCrop256To263
import PhaseCrop264To271
import PhaseCrop272To279
import PhaseCrop280To287
import PhaseCrop288To295
import PhaseCrop296To303
import PhaseCrop304To311
import PhaseCrop312To313

namespace W91.PhaseArchive.Crops

/-- Explicit integer Sidon rulers cover every size in this range. -/
theorem every_size (m : ℕ) (hl : 200 ≤ m) (hh : m ≤ 313) :
    m ≤ (Finset.Icc 1 ((m-1)^2-5) : Finset ℕ).maxSidonSubsetCard := by
  by_cases h207 : m ≤ 207
  · exact block200_207 m (by omega) h207
  by_cases h215 : m ≤ 215
  · exact block208_215 m (by omega) h215
  by_cases h223 : m ≤ 223
  · exact block216_223 m (by omega) h223
  by_cases h231 : m ≤ 231
  · exact block224_231 m (by omega) h231
  by_cases h239 : m ≤ 239
  · exact block232_239 m (by omega) h239
  by_cases h247 : m ≤ 247
  · exact block240_247 m (by omega) h247
  by_cases h255 : m ≤ 255
  · exact block248_255 m (by omega) h255
  by_cases h263 : m ≤ 263
  · exact block256_263 m (by omega) h263
  by_cases h271 : m ≤ 271
  · exact block264_271 m (by omega) h271
  by_cases h279 : m ≤ 279
  · exact block272_279 m (by omega) h279
  by_cases h287 : m ≤ 287
  · exact block280_287 m (by omega) h287
  by_cases h295 : m ≤ 295
  · exact block288_295 m (by omega) h295
  by_cases h303 : m ≤ 303
  · exact block296_303 m (by omega) h303
  by_cases h311 : m ≤ 311
  · exact block304_311 m (by omega) h311
  exact block312_313 m (by omega) hh

end W91.PhaseArchive.Crops
