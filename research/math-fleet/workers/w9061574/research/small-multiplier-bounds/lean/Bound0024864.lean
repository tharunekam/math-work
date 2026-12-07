import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0024864 (j : Fin 96) (h : (24864+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(24864+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 24864 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 447571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24866 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24867 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24868 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 49739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24870 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 895357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24872 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24873 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24874 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 149251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24876 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 398033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24878 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24879 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24880 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 149287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24882 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 398129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24884 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24885 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24886 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 149323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24888 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 448003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24890 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24891 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24892 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 49787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24894 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 99581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24896 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24897 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24898 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 199193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24900 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 398417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24902 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24903 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24904 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 49811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24906 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 597769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24908 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24909 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24910 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 49823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24912 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 398609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24914 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24915 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24916 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 149503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24918 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 299029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24920 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24921 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24922 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 897229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24924 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 149551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24926 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24927 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24928 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 797729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24930 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 897517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24932 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24933 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24934 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 49871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24936 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 149623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24938 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24939 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24940 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 448939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24942 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 299317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24944 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24945 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24946 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 598729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24948 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 299389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24950 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24951 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24952 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1796617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24954 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 149731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24956 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24957 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24958 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 49919)⟩
end Erdos203Work.SmallBound
