import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0075072 (j : Fin 96) (h : (75072+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(75072+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 75072 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7207009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75074 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75075 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75076 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1351387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75078 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 300317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75080 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75081 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75082 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 900997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75084 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4054591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75086 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75087 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75088 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1802137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75090 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 901093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75092 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75093 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75094 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 901141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75096 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1201553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75098 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75099 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75100 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 150203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75102 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 300413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75104 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75105 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75106 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 450643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75108 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 901309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75110 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75111 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75112 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 12168307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75114 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 450691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75116 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75117 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75118 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 150239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75120 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 450727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75122 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75123 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75124 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 901501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75126 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4056859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75128 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75129 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75130 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 450787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75132 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 450799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75134 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75135 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75136 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 16229593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75138 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 300557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75140 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75141 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75142 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 150287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75144 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 300581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75146 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75147 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75148 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 150299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75150 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3607249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75152 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75153 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75154 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 601241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75156 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 450943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75158 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75159 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75160 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 150323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75162 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1202609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 75164 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75165 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 75166 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1353007)⟩
end Erdos203Work.SmallBound
