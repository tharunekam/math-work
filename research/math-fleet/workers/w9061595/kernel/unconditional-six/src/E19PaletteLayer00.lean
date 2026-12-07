import E19Palette00_000

namespace E19Data

theorem words00_all_ok : words00.toList.all (wordOK 0) = true := by
  simp only [words00, wordArray, blocks00, List.toList_toArray,
    List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil,
    words00_000_ok] <;> rfl

end E19Data
