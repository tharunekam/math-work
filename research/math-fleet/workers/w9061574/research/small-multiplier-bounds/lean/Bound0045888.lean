import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0045888 (j : Fin 96) (h : (45888+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(45888+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 45888 6) h)
  · exact ⟨3,4,(by norm_num1 : Nat.Prime 29736073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45890 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45891 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45892 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 550717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45894 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 183581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45896 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45897 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45898 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 550789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45900 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 550813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45902 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45903 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45904 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 91811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45906 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 6610609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45908 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45909 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45910 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 91823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45912 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1652869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45914 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45915 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45916 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 275503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45918 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2479627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45920 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45921 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45922 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 6612913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45924 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1102201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45926 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45927 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45928 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 826723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45930 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 734897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45932 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45933 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45934 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 826831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45936 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 275623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45938 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45939 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45940 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 826939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45942 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 7442767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45944 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45945 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45946 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1102729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45948 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 183797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45950 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45951 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45952 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 275719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45954 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 551461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45956 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45957 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45958 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 367673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45960 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 275767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45962 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45963 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45964 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 367721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45966 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 735473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45968 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45969 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45970 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 91943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45972 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1103353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45974 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45975 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45976 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1103449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45978 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 183917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45980 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45981 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45982 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 91967)⟩
end Erdos203Work.SmallBound
