import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0049824 (j : Fin 96) (h : (49824+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(49824+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 49824 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 597901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49826 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49827 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49828 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1195897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49830 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2391889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49832 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49833 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49834 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 299011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49836 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 897067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49838 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49839 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49840 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 398729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49842 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 199373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49844 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49845 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49846 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1196329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49848 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 598189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49850 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49851 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49852 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 99707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49854 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 598261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49856 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49857 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49858 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 99719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49860 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 598333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49862 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49863 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49864 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 299191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49866 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 897607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49868 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49869 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49870 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 398969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49872 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 299239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49874 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49875 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49876 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2394097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49878 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2394193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49880 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49881 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49882 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 99767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49884 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 299311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49886 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49887 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49888 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 598669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49890 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 798257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49892 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49893 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49894 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 299371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49896 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 898147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49898 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49899 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49900 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1796437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49902 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 299419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49904 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49905 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49906 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 898327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49908 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 199637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49910 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49911 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49912 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 299479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49914 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 598981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49916 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49917 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49918 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 99839)⟩
end Erdos203Work.SmallBound
