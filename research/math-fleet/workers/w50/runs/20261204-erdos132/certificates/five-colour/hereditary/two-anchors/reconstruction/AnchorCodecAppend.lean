import AnchorNumericLaws

namespace Erdos132.AnchorFields

theorem grouped_append (old u v : List Nat) :
    groupedTest old (u ++ v) = (groupedTest old u && groupedTest old v) := by
  unfold groupedTest
  rw [List.all_append]

end Erdos132.AnchorFields
