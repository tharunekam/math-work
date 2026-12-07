import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0057888 (j : Fin 96) (h : (57888+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(57888+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 57888 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2778673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57890 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57891 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57892 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 347359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57894 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1389481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57896 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57897 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57898 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 694789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57900 6) h)
  · exact ⟨1,6,(by norm_num1 : Nat.Prime 84419659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57902 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57903 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57904 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 115811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57906 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 347443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57908 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57909 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57910 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 115823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57912 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 694957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57914 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57915 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57916 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 8340049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57918 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 231677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57920 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57921 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57922 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 347539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57924 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 231701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57926 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57927 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57928 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 115859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57930 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 347587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57932 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57933 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57934 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 6256981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57936 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1390489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57938 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57939 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57940 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 115883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57942 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 927089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57944 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57945 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57946 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1043047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57948 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 695389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57950 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57951 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57952 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1854497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57954 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 231821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57956 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57957 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57958 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 695509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57960 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1043299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57962 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57963 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57964 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 115931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57966 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5564833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57968 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57969 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57970 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1043479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57972 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 231893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57974 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57975 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57976 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1043587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57978 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 695749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57980 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57981 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57982 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 347899)⟩
end Erdos203Work.SmallBound
