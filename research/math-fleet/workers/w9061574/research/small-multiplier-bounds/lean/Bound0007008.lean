import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0007008 (j : Fin 96) (h : (7008+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(7008+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 7008 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 2018593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7010 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7011 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7012 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 504937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7014 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 84181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7016 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7017 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7018 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 84229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7020 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 112337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7022 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7023 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7024 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 14051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7026 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 28109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7028 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7029 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7030 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 42187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7032 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 450113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7034 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7035 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7036 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 42223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7038 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 126703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7040 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7041 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7042 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 14087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7044 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 28181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7046 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7047 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7048 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 56393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7050 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 42307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7052 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7053 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7054 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 42331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7056 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 28229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7058 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7059 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7060 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 56489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7062 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 42379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7064 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7065 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7066 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 42403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7068 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 28277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7070 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7071 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7072 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 169753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7074 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 42451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7076 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7077 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7078 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 14159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7080 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 42487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7082 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7083 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7084 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 56681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7086 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 28349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7088 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7089 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7090 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 85093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7092 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 113489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7094 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7095 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7096 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 127747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7098 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 383347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7100 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7101 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7102 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 14207)⟩
end Erdos203Work.SmallBound
