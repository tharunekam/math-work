import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0054912 (j : Fin 96) (h : (54912+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(54912+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 54912 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 878609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54914 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54915 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54916 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 329503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54918 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 219677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54920 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54921 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54922 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 109847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54924 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 329551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54926 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54927 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54928 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 109859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54930 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 329587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54932 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54933 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54934 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 659221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54936 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 219749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54938 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54939 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54940 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 109883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54942 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 659317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54944 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54945 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54946 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 329683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54948 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 219797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54950 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54951 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54952 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 659437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54954 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3517121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54956 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54957 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54958 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 109919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54960 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1978597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54962 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54963 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54964 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1978741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54966 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 329803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54968 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54969 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54970 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 109943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54972 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 11874169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54974 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54975 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54976 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 329863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54978 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 219917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54980 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54981 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54982 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 329899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54984 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 219941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54986 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54987 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54988 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 989803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54990 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 329947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54992 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54993 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54994 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 439961)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54996 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 879953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54998 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54999 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55000 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 440009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55002 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 220013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55004 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55005 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55006 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 7040897)⟩
end Erdos203Work.SmallBound
