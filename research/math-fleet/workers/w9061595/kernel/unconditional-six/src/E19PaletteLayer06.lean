import E19Palette06_000
import E19Palette06_001
import E19Palette06_002
import E19Palette06_003
import E19Palette06_004

namespace E19Data

theorem words06_all_ok : words06.toList.all (wordOK 6) = true := by
  simp only [words06, wordArray, blocks06, List.toList_toArray,
    List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil,
    words06_000_ok, words06_001_ok, words06_002_ok, words06_003_ok, words06_004_ok] <;> rfl

end E19Data
