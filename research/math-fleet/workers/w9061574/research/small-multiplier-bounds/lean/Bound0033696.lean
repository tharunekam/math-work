import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0033696 (j : Fin 96) (h : (33696+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(33696+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 33696 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 134789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33698 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33699 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33700 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 5459563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33702 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 202219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33704 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33705 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33706 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 202243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33708 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 134837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33710 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33711 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33712 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 67427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33714 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 202291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33716 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33717 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33718 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 606943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33720 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 202327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33722 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33723 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33724 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 809401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33726 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 134909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33728 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33729 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33730 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 202387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33732 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 539729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33734 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33735 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33736 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 269897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33738 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 607303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33740 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33741 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33742 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 809833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33744 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 202471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33746 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33747 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33748 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 67499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33750 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2430073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33752 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33753 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33754 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 67511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33756 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 135029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33758 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33759 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33760 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 67523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33762 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 405157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33764 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33765 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33766 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 810409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33768 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 135077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33770 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33771 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33772 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 67547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33774 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 135101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33776 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33777 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33778 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 67559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33780 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 405373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33782 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33783 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33784 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 608131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33786 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1824499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33788 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33789 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33790 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 202747)⟩
end Erdos203Work.SmallBound
