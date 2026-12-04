import PatternPrefixAReview

/-!
Conditional, uncompiled proof route for the exact saved transpose table.

The imported A prefix actually passed in hosted run 47269846582. This new
module has not run. It is not included in the live C/D/E diagnostic request
and does not change the frozen full Pattern module.

One closed table equality describes the adjacent swaps. All subsequent
boundedness, involution and no-fixed-point reasoning is symbolic. The three
original theorem statements and the intervening transposeIndex definition
are reproduced under the accepted A prefix's namespace. If this route is
ever adopted, the two additional helper theorems need explicit audit reports.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

namespace Packing35.PatternPrefixAReview

theorem transposeRows_parity :
    transposeRows = Array.ofFn (fun i : PatternIndex =>
      if i.val % 2 = 0 then i.val + 1 else i.val - 1) := by
  decide +kernel

#check transposeRows_parity

theorem transposeRaw_parity (i : PatternIndex) :
    transposeRaw i =
      if i.val % 2 = 0 then i.val + 1 else i.val - 1 := by
  let f : PatternIndex → ℕ := fun j =>
    if j.val % 2 = 0 then j.val + 1 else j.val - 1
  have rows_eq : transposeRows = Array.ofFn f := transposeRows_parity
  have hi : i.val < (Array.ofFn f).size := by
    simpa only [Array.size_ofFn] using i.isLt
  calc
    transposeRaw i = (Array.ofFn f)[i.val]! :=
      congrArg (fun rows : Array ℕ => rows[i.val]!) rows_eq
    _ = (Array.ofFn f)[i.val]'hi := getElem!_pos _ _ hi
    _ = if i.val % 2 = 0 then i.val + 1 else i.val - 1 :=
      Array.getElem_ofFn hi

#check transposeRaw_parity

theorem transposeRaw_bounded : ∀ i : PatternIndex, transposeRaw i < 658 := by
  intro i
  rw [transposeRaw_parity i]
  have hi := i.isLt
  split_ifs <;> omega

#check transposeRaw_bounded

def transposeIndex (i : PatternIndex) : PatternIndex :=
  ⟨transposeRaw i, transposeRaw_bounded i⟩

theorem transposeIndex_involutive :
    ∀ i : PatternIndex, transposeIndex (transposeIndex i) = i := by
  intro i
  apply Fin.ext
  change transposeRaw (transposeIndex i) = i.val
  rw [transposeRaw_parity (transposeIndex i)]
  change (if transposeRaw i % 2 = 0 then transposeRaw i + 1
    else transposeRaw i - 1) = i.val
  rw [transposeRaw_parity i]
  split_ifs <;> omega

#check transposeIndex_involutive

theorem transposeIndex_no_fixed :
    ∀ i : PatternIndex, transposeIndex i ≠ i := by
  intro i equal
  have values := congrArg Fin.val equal
  change transposeRaw i = i.val at values
  rw [transposeRaw_parity i] at values
  split_ifs at values <;> omega

#check transposeIndex_no_fixed

#print axioms transposeRows_parity
#print axioms transposeRaw_parity
#print axioms transposeRaw_bounded
#print axioms transposeIndex_involutive
#print axioms transposeIndex_no_fixed

end Packing35.PatternPrefixAReview
