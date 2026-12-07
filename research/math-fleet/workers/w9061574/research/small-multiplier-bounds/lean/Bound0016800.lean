import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0016800 (j : Fin 96) (h : (16800+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(16800+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 16800 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 268817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16802 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16803 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16804 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 201661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16806 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 268913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16808 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16809 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16810 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 33623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16812 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 201757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16814 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16815 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16816 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 605413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16818 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 201829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16820 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16821 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16822 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 33647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16824 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 269201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16826 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16827 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16828 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 538529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16830 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 100987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16832 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16833 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16834 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 134681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16836 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 67349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16838 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16839 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16840 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 303139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16842 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1212697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16844 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16845 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16846 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 134777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16848 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 303283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16850 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16851 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16852 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 101119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16854 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 67421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16856 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16857 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16858 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 134873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16860 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 606997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16862 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16863 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16864 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 134921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16866 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 101203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16868 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16869 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16870 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 303679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16872 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 67493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16874 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16875 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16876 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 135017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16878 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 202549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16880 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16881 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16882 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 33767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16884 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 202621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16886 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16887 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16888 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 912007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16890 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 101347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16892 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16893 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16894 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 33791)⟩
end Erdos203Work.SmallBound
