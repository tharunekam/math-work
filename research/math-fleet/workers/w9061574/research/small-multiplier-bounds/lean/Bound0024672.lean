import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0024672 (j : Fin 96) (h : (24672+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(24672+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 24672 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1332343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24674 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24675 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24676 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 148063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24678 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 98717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24680 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24681 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24682 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 49367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24684 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 296221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24686 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24687 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24688 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 296269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24690 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 148147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24692 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24693 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24694 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 49391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24696 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 444547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24698 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24699 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24700 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 148207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24702 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 296437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24704 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24705 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24706 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 148243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24708 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 98837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24710 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24711 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24712 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 148279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24714 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 296581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24716 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24717 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24718 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 197753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24720 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 395537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24722 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24723 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24724 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 49451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24726 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 98909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24728 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24729 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24730 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 49463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24732 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 148399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24734 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24735 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24736 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 593689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24738 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1335907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24740 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24741 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24742 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 8016733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24744 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 98981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24746 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24747 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24748 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 49499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24750 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1188049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24752 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24753 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24754 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 148531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24756 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 8021269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24758 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24759 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24760 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 49523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24762 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 99053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24764 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24765 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24766 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 445807)⟩
end Erdos203Work.SmallBound
