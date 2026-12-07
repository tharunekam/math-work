import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0086592 (j : Fin 96) (h : (86592+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(86592+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 86592 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 346373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86594 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86595 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86596 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3117493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86598 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 346397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86600 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86601 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86602 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 173207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86604 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 346421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86606 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86607 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86608 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 173219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86610 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 519667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86612 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86613 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86614 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 519691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86616 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 346469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86618 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86619 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86620 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 692969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86622 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1039477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86624 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86625 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86626 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4677859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86628 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 16632769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86630 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86631 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86632 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 173267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86634 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1559431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86636 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86637 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86638 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4158673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86640 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 18714457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86642 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86643 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86644 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 173291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86646 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 346589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86648 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86649 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86650 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 519907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86652 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 519919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86654 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86655 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86656 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 519943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86658 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2079817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86660 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86661 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86662 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3119869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86664 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4679911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86666 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86667 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86668 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 693353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86670 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9360469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86672 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86673 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86674 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 693401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86676 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 520063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86678 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86679 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86680 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6241033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86682 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1386929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86684 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86685 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86686 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 520123)⟩
end Erdos203Work.SmallBound
