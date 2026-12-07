import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0099744 (j : Fin 96) (h : (99744+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(99744+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 99744 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1795411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99746 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99747 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99748 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 199499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99750 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1197013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99752 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99753 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99754 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2394121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99756 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1795627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99758 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99759 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99760 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 199523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99762 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2394313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99764 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99765 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99766 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3591613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99768 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 10775053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99770 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99771 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99772 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1197277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99774 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 399101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99776 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99777 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99778 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 199559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99780 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 598687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99782 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99783 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99784 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 598711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99786 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 399149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99788 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99789 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99790 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 199583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99792 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 399173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99794 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99795 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99796 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 598783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99798 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 399197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99800 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99801 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99802 6) h)
  · exact ⟨9,0,(by norm_num1 : Nat.Prime 51099137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99804 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 399221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99806 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99807 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99808 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1197709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99810 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 598867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99812 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99813 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99814 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 598891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99816 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 598903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99818 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99819 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99820 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 798569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99822 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5390443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99824 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99825 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99826 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 598963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99828 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 14375377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99830 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99831 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99832 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 598999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99834 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1597361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 99836 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99837 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 99838 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 199679)⟩
end Erdos203Work.SmallBound
