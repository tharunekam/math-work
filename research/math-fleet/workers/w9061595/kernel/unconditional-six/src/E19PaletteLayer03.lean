import E19Palette03_000

namespace E19Data

theorem words03_all_ok : words03.toList.all (wordOK 3) = true := by
  simp only [words03, wordArray, blocks03, List.toList_toArray,
    List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil,
    words03_000_ok] <;> rfl

end E19Data
