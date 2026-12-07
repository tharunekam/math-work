import E19Palette01_000

namespace E19Data

theorem words01_all_ok : words01.toList.all (wordOK 1) = true := by
  simp only [words01, wordArray, blocks01, List.toList_toArray,
    List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil,
    words01_000_ok] <;> rfl

end E19Data
