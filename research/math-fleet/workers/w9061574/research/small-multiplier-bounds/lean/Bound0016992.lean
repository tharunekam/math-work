import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0016992 (j : Fin 96) (h : (16992+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(16992+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 16992 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 407833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16994 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16995 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 16996 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 135977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 16998 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 203989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17000 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17001 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17002 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 102019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17004 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 102031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17006 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17007 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17008 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 34019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17010 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 204133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17012 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17013 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17014 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 34031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17016 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 102103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17018 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17019 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17020 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 4902049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17022 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 102139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17024 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17025 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17026 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 136217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17028 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 1839133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17030 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17031 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17032 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 102199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17034 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 68141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17036 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17037 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17038 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 306703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17040 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 306739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17042 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17043 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17044 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 136361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17046 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 306847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17048 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17049 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17050 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 204613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17052 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 68213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17054 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17055 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17056 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 409369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17058 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1091777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17060 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17061 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17062 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 34127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17064 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 68261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17066 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17067 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17068 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 307243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17070 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 819409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17072 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17073 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17074 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 102451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17076 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 273233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17078 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17079 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17080 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 136649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17082 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 102499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17084 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17085 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17086 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 102523)⟩
end Erdos203Work.SmallBound
