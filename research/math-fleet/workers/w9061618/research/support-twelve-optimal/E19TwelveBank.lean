import E19FastPacked

namespace E19TwelveBank
def Sound (rows : List (List Nat × Nat)) : Prop :=
  ∀ entry ∈ rows, E19Packed.good 12 entry = true

theorem append {left right : List (List Nat × Nat)} (first : Sound left) (second : Sound right) :
    Sound (left ++ right) := by
  intro entry member
  rcases List.mem_append.mp member with a | b
  · exact first entry a
  · exact second entry b
end E19TwelveBank

#print axioms E19TwelveBank.append
