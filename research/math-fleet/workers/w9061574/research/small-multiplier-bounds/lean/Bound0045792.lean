import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0045792 (j : Fin 96) (h : (45792+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(45792+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 45792 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 549517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45794 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45795 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45796 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 274783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45798 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 549589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45800 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45801 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45802 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1648909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45804 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 274831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45806 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45807 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45808 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 824563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45810 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 274867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45812 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45813 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45814 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 91631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45816 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2199217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45818 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45819 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45820 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 824779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45822 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 549877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45824 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45825 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45826 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1649773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45828 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 183317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45830 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45831 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45832 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1466657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45834 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1100041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45836 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45837 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45838 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 366713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45840 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 275047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45842 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45843 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45844 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 91691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45846 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 183389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45848 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45849 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45850 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 91703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45852 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 6602833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45854 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45855 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45856 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1100569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45858 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 183437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45860 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45861 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45862 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3302137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45864 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 183461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45866 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45867 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45868 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 366953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45870 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 275227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45872 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45873 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45874 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 275251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45876 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 183509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45878 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45879 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45880 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 367049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45882 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 275299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45884 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45885 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45886 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 275323)⟩
end Erdos203Work.SmallBound
