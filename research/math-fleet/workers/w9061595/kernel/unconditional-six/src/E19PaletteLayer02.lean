import E19Palette02_000

namespace E19Data

theorem words02_all_ok : words02.toList.all (wordOK 2) = true := by
  simp only [words02, wordArray, blocks02, List.toList_toArray,
    List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil,
    words02_000_ok] <;> rfl

end E19Data
