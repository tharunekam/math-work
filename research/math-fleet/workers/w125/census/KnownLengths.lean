import CheckedWords

namespace A087597.W125.Lengths
open A087597.W125.CheckedWords

/-- One explicit witness of each digit length 1 through 23. The 23-digit minimum
was already in Sean A. Irvine's OEIS A087599 table. The kernel checks existence. -/
def representatives : List Row := [
  ⟨1, 0, [1]⟩,
  ⟨4, 1, [0, 1]⟩,
  ⟨14, 5, [5, 0, 1]⟩,
  ⟨66, 4, [1, 1, 2, 2]⟩,
  ⟨183, 102, [6, 3, 8, 6, 1]⟩,
  ⟨458, 175, [1, 1, 1, 5, 0, 1]⟩,
  ⟨2107, 73, [8, 7, 7, 0, 2, 2, 2]⟩,
  ⟨5351, 2501, [6, 7, 2, 9, 1, 3, 4, 1]⟩,
  ⟨21028, 1543, [6, 0, 9, 8, 9, 0, 1, 2, 2]⟩,
  ⟨46627, 19066, [8, 7, 8, 1, 6, 0, 7, 8, 0, 1]⟩,
  ⟨151014, 26169, [5, 0, 6, 9, 8, 6, 2, 0, 4, 1, 1]⟩,
  ⟨668696, 49401, [6, 5, 5, 4, 0, 5, 7, 7, 5, 3, 2, 2]⟩,
  ⟨1590424, 533579, [0, 0, 1, 5, 4, 0, 5, 2, 7, 4, 6, 2, 1]⟩,
  ⟨10086597, 3412697, [3, 0, 5, 3, 6, 5, 4, 2, 7, 9, 6, 8, 0, 5]⟩,
  ⟨14922197, 636257, [3, 0, 5, 4, 1, 1, 9, 8, 9, 5, 3, 3, 1, 1, 1]⟩,
  ⟨69279085, 17901080, [5, 5, 1, 8, 5, 8, 3, 4, 8, 5, 9, 7, 9, 9, 3, 2]⟩,
  ⟨149273100, 8137289, [0, 5, 5, 1, 4, 4, 6, 6, 2, 9, 2, 2, 1, 4, 1, 1, 1]⟩,
  ⟨505876343, 174585877, [6, 9, 9, 4, 6, 4, 6, 5, 4, 7, 3, 4, 5, 5, 9, 7, 2, 1]⟩,
  ⟨1462958671, 595167933, [6, 5, 4, 2, 2, 5, 8, 5, 2, 7, 3, 0, 4, 2, 1, 0, 7, 0, 1]⟩,
  ⟨4714797473, 80151966, [1, 0, 6, 1, 9, 9, 0, 6, 0, 8, 0, 6, 7, 5, 6, 4, 1, 1, 1, 1]⟩,
  ⟨15066149576, 2076059933, [6, 7, 6, 4, 6, 5, 5, 3, 7, 0, 3, 5, 1, 3, 4, 4, 9, 4, 3, 1, 1]⟩,
  ⟨66935936095, 6961207863, [0, 6, 5, 2, 9, 8, 9, 2, 4, 0, 9, 4, 0, 7, 7, 9, 0, 2, 0, 4, 2, 2]⟩,
  ⟨153373459223, 35090685453, [6, 7, 4, 1, 1, 6, 8, 0, 3, 1, 9, 0, 7, 9, 9, 8, 0, 7, 1, 6, 7, 1, 1]⟩]

def representative (i : Fin 23) : Row := representatives.getD i.val ⟨0,0,[]⟩

set_option maxRecDepth 12000 in
theorem all_positive_lengths : ∀ i : Fin 23,
    valid (representative i) = true ∧
    (representative i).digits.length = i.val + 1 ∧
    0 < (representative i).input := by decide

theorem exists_at_length (d : Nat) (lo : 1≤d) (hi : d≤23) :
    ∃ r : Row, valid r = true ∧ r.digits.length = d ∧ 0<r.input := by
  let i : Fin 23 := ⟨d-1, by omega⟩
  have h := all_positive_lengths i
  have he : i.val+1=d := by dsimp [i]; omega
  rw [he] at h
  exact ⟨representative i, h⟩

#print axioms A087597.W125.Lengths.all_positive_lengths
#print axioms A087597.W125.Lengths.exists_at_length
end A087597.W125.Lengths
