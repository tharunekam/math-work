import Sparse33Logic

namespace Erdos142Interval90.SparseMidpoint

/-- Forty occupied positions are attainable when exactly three of sites 45 through 56 are occupied. -/
def sharpWords : List Nat := [1061501869463461210026885998, 1146621956070528378192921015, 1148569944063371589756050459, 1149704703333611655983382893]

def sharpCheck (w : Nat) : Bool :=
  ((clean 90 w && decide ((List.range 90).countP w.testBit = 40)) &&
    decide ((List.range 45).countP (fun i => w.testBit (45+i)) = 21)) &&
    decide ((List.range 12).countP (fun i => w.testBit (45+i)) = 3)

set_option maxHeartbeats 0 in
private theorem all_sharp : sharpWords.all sharpCheck = true := by decide +kernel

theorem four_distinct : sharpWords.Nodup ∧ sharpWords.length = 4 := by decide +kernel

theorem sharp_examples {w : Nat} (listed : w ∈ sharpWords) :
    Free w.testBit 90 ∧ (List.range 90).countP w.testBit = 40 ∧
      (List.range 45).countP (fun i => w.testBit (45+i)) = 21 ∧
      (List.range 12).countP (fun i => w.testBit (45+i)) = 3 := by
  have ok := List.all_eq_true.mp all_sharp w listed
  change (((clean 90 w && _) && _) && _) = true at ok
  rcases Bool.and_eq_true.mp ok with ⟨first, three⟩
  rcases Bool.and_eq_true.mp first with ⟨base, half⟩
  rcases Bool.and_eq_true.mp base with ⟨safe, whole⟩
  exact ⟨free_of_clean safe,of_decide_eq_true whole,of_decide_eq_true half,of_decide_eq_true three⟩

#print axioms four_distinct
#print axioms sharp_examples
end Erdos142Interval90.SparseMidpoint
