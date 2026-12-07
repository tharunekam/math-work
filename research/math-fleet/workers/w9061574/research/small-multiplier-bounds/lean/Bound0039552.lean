import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0039552 (j : Fin 96) (h : (39552+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(39552+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 39552 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 237319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39554 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39555 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39556 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 237343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39558 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 474709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39560 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39561 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39562 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 237379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39564 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 158261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39566 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39567 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39568 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 79139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39570 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 712279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39572 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39573 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39574 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 79151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39576 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 949849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39578 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39579 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39580 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 237487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39582 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1424989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39584 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39585 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39586 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 316697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39588 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 158357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39590 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39591 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39592 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 79187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39594 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 237571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39596 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39597 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39598 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 316793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39600 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 237607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39602 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39603 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39604 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 237631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39606 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 158429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39608 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39609 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39610 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 475333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39612 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2535233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39614 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39615 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39616 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 316937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39618 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 475429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39620 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39621 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39622 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 950953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39624 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 951001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39626 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39627 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39628 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 79259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39630 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 634097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39632 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39633 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39634 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 475621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39636 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 713467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39638 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39639 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39640 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 79283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39642 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 158573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 39644 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39645 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 39646 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 237883)⟩
end Erdos203Work.SmallBound
