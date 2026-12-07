import E19Palette04_000

namespace E19Data

theorem words04_all_ok : words04.toList.all (wordOK 4) = true := by
  simp only [words04, wordArray, blocks04, List.toList_toArray,
    List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil,
    words04_000_ok] <;> rfl

end E19Data
