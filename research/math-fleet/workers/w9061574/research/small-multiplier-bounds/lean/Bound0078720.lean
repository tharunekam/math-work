import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0078720 (j : Fin 96) (h : (78720+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(78720+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 78720 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1259537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78722 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78723 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78724 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 944701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78726 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3778897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78728 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78729 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78730 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 944773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78732 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 314933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78734 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78735 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78736 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 629897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78738 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 314957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78740 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78741 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78742 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2834749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78744 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3779761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78746 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78747 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78748 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2519969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78750 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2835037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78752 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78753 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78754 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1890121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78756 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 472543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78758 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78759 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78760 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 157523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78762 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1890313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78764 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78765 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78766 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1417807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78768 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8507053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78770 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78771 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78772 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 472639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78774 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1260401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78776 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78777 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78778 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 157559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78780 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 472687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78782 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78783 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78784 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 157571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78786 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1418167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78788 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78789 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78790 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1418239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78792 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2836549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78794 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78795 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78796 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3782257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78798 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 945589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78800 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78801 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78802 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1891273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78804 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 472831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78806 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78807 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78808 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 630473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78810 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 945733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78812 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78813 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78814 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 630521)⟩
end Erdos203Work.SmallBound
