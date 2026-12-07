import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0029088 (j : Fin 96) (h : (29088+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(29088+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 29088 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 523603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29090 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29091 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29092 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 930977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29094 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 116381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29096 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29097 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29098 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 58199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29100 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1396849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29102 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29103 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29104 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 58211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29106 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 523927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29108 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29109 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29110 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1047997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29112 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 174679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29114 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29115 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29116 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 174703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29118 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1572427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29120 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29121 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29122 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 349477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29124 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 699001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29126 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29127 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29128 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2097289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29130 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1048717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29132 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29133 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29134 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 58271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29136 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 116549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29138 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29139 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29140 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 932513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29142 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 174859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29144 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29145 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29146 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 699529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29148 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 524683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29150 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29151 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29152 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 349837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29154 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 174931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29156 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29157 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29158 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 524863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29160 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 349933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29162 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29163 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29164 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 174991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29166 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 175003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29168 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29169 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29170 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2100313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29172 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 175039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29174 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29175 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29176 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 233417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29178 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 3151333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 29180 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29181 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 29182 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 58367)⟩
end Erdos203Work.SmallBound
