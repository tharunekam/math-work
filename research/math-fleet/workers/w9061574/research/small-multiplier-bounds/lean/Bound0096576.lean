import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0096576 (j : Fin 96) (h : (96576+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(96576+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 96576 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1545233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96578 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96579 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96580 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 193163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96582 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 386333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96584 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96585 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96586 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 772697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96588 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1738603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96590 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96591 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96592 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6954697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96594 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 386381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96596 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96597 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96598 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1159189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96600 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1545617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96602 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96603 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96604 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3477781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96606 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 386429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96608 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96609 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96610 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 27823969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96612 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1545809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96614 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96615 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96616 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2318809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96618 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1159429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96620 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96621 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96622 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 193247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96624 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 386501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96626 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96627 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96628 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 12368513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96630 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1739359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96632 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96633 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96634 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 773081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96636 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 386549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96638 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96639 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96640 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 193283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96642 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2319433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96644 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96645 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96646 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 579883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96648 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1159789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96650 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96651 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96652 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 15657787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96654 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 386621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96656 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96657 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96658 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 773273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96660 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 579967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96662 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96663 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96664 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1159981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96666 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3480013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96668 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96669 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96670 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6960313)⟩
end Erdos203Work.SmallBound
