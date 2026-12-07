import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0018912 (j : Fin 96) (h : (18912+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(18912+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 18912 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 75653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18914 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18915 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18916 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 151337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18918 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 908113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18920 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18921 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18922 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 37847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18924 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 302801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18926 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18927 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18928 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 151433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18930 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 3066823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18932 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18933 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18934 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 37871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18936 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 113623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18938 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18939 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18940 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 113647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18942 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 75773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18944 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18945 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18946 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 113683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18948 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 75797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18950 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18951 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18952 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 37907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18954 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 75821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18956 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18957 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18958 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 151673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18960 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 227533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18962 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18963 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18964 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 227581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18966 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 75869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18968 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18969 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18970 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 151769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18972 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 455353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18974 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18975 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18976 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 151817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18978 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 341623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18980 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18981 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18982 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 37967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18984 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 75941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18986 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18987 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18988 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 227869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18990 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 113947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18992 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18993 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18994 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 37991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18996 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 75989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 18998 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 18999 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19000 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 228013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19002 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 304049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19004 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19005 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19006 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 114043)⟩
end Erdos203Work.SmallBound
