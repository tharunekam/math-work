import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0053088 (j : Fin 96) (h : (53088+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(53088+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 53088 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1274137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53090 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53091 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53092 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 106187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53094 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 955711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53096 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53097 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53098 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2548753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53100 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 955819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53102 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53103 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53104 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 424841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53106 6) h)
  · exact ⟨6,2,(by norm_num1 : Nat.Prime 30589633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53108 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53109 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53110 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 424889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53112 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 212453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53114 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53115 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53116 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 956107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53118 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 956143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53120 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53121 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53122 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1699937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53124 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 212501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53126 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53127 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53128 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1700129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53130 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 637573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53132 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53133 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53134 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 318811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53136 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 318823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53138 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53139 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53140 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1700513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53142 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 212573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53144 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53145 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53146 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 318883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53148 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2870047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53150 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53151 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53152 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 106307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53154 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 850481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53156 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53157 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53158 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 106319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53160 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 637933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53162 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53163 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53164 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 106331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53166 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 212669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53168 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53169 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53170 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 319027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53172 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3403073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53174 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53175 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53176 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 425417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53178 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3403457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53180 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53181 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53182 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 106367)⟩
end Erdos203Work.SmallBound
