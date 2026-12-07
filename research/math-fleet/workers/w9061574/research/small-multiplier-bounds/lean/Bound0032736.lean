import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0032736 (j : Fin 96) (h : (32736+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(32736+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 32736 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 523793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32738 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32739 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32740 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 392893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32742 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 130973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32744 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32745 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32746 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 261977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32748 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1571953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32750 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32751 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32752 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 196519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32754 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 524081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32756 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32757 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32758 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 65519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32760 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3145057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32762 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32763 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32764 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 262121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32766 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 589807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32768 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32769 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32770 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 65543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32772 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 524369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32774 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32775 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32776 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 196663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32778 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 786697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32780 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32781 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32782 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 196699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32784 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 590131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32786 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32787 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32788 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 65579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32790 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1180477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32792 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32793 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32794 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 196771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32796 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1180693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32798 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32799 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32800 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3148897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32802 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 131213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32804 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32805 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32806 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1181053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32808 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 393709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32810 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32811 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32812 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 196879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32814 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1772011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32816 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32817 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32818 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 262553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32820 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 196927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32822 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32823 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32824 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 65651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32826 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1181773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32828 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32829 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32830 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 262649)⟩
end Erdos203Work.SmallBound
