import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0095904 (j : Fin 96) (h : (95904+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(95904+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 95904 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 575431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95906 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95907 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95908 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1150909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95910 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3452797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95912 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95913 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95914 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 191831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95916 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 575503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95918 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95919 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95920 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6906313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95922 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 383693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95924 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95925 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95926 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4604497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95928 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 18418369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95930 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95931 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95932 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3453589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95934 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 575611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95936 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95937 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95938 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 767513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95940 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 575647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95942 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95943 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95944 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2302681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95946 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1535153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95948 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95949 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95950 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 191903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95952 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 383813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95954 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95955 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95956 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2302969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95958 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 383837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95960 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95961 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95962 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3070817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95964 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 575791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95966 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95967 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95968 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1151629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95970 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1151653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95972 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95973 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95974 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1151701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95976 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 383909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95978 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95979 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95980 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3455317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95982 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2303593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95984 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95985 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95986 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 575923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95988 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 41467249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95990 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95991 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95992 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 575959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95994 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1727911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95996 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95997 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95998 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 191999)⟩
end Erdos203Work.SmallBound
