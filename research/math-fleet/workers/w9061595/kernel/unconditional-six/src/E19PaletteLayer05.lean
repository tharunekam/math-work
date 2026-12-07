import E19Palette05_000
import E19Palette05_001

namespace E19Data

theorem words05_all_ok : words05.toList.all (wordOK 5) = true := by
  simp only [words05, wordArray, blocks05, List.toList_toArray,
    List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil,
    words05_000_ok, words05_001_ok] <;> rfl

end E19Data
