import RegularChordFibers
import RegularFoldWeights

namespace Erdos132.RegularChordOrder

open Finset Erdos132.RegularFoldWeights
open scoped Classical

/-- Number of angular sectors with the same squared length as one aligned
cross-ring row. There is one sector at an attained symmetry axis and two
at every other row. -/
theorem cross_square_weight {n p : ℕ} {r s : ℝ}
    (hn : 2 ≤ n) (hp : p ≤ 1) (hr : 0 < r) (hs : 0 < s) (i : Fin (count n p)) :
    ((univ : Finset (Fin n)).filter (fun k => sqChord n p r s k.val = sqChord n p r s i.val)).card =
      if (i.val=0 ∧ p=0) ∨ 2*i.val+p=n then 1 else 2 := by
  calc
    _ = (rowFiber n p i.val).card := by
      apply congrArg Finset.card
      ext k
      simp only [rowFiber,foldIndex,mem_filter,mem_univ,true_and]
      exact square_eq_representative_iff hn hp hr hs k.isLt i
    _ = _ := cross_row_card hn hp i

/-- Number of nonidentity sectors producing a specified internal chord.
Only a diameter in an even polygon has one oriented sector. -/
theorem internal_square_weight {n : ℕ} {r : ℝ}
    (hn : 2 ≤ n) (hr : 0 < r) (i : Fin (n/2)) :
    ((univ : Finset (Fin n)).filter (fun k => k.val ≠ 0 ∧
      sqChord n 0 r r k.val = sqChord n 0 r r (i.val+1))).card =
      if 2*(i.val+1)=n then 1 else 2 := by
  let j : Fin (count n 0) := ⟨i.val+1,by rw [count_zero]; have hi := i.isLt; omega⟩
  calc
    _ = (internalRowFiber n (i.val+1)).card := by
      apply congrArg Finset.card
      ext k
      simp only [internalRowFiber,foldIndex,mem_filter,mem_univ,true_and]
      exact and_congr_right (fun _ => square_eq_representative_iff hn (by decide) hr hr k.isLt j)
    _ = _ := internal_row_card hn i

end Erdos132.RegularChordOrder

#print axioms Erdos132.RegularChordOrder.cross_square_weight
#print axioms Erdos132.RegularChordOrder.internal_square_weight
