import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0017088 (j : Fin 96) (h : (17088+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(17088+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 17088 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 205069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17090 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17091 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17092 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 102559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17094 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 205141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17096 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17097 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17098 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 820753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17100 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 102607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17102 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17103 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17104 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 34211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17106 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 102643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17108 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17109 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17110 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 102667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17112 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 102679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17114 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17115 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17116 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 308107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17118 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 68477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17120 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17121 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17122 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 205477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17124 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 68501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17126 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17127 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17128 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 34259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17130 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 308359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17132 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17133 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17134 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 102811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17136 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 308467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17138 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17139 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17140 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 34283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17142 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 102859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17144 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17145 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17146 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 137177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17148 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 68597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17150 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17151 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17152 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 205837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17154 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 102931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17156 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17157 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17158 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 34319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17160 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 102967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17162 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17163 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17164 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 137321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17166 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 68669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17168 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17169 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17170 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 137369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17172 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 206077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17174 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17175 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17176 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 412249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17178 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 309223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 17180 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17181 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 17182 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 34367)⟩
end Erdos203Work.SmallBound
