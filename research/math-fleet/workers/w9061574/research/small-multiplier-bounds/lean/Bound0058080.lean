import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0058080 (j : Fin 96) (h : (58080+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(58080+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 58080 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 348487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58082 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58083 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58084 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1858721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58086 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 929393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58088 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58089 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58090 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 348547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58092 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 348559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58094 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58095 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58096 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 348583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58098 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 8366257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58100 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58101 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58102 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2091709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58104 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 697261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58106 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58107 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58108 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1045963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58110 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 929777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58112 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58113 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58114 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 697381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58116 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2789617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58118 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58119 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58120 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 116243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58122 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 348739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58124 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58125 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58126 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 348763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58128 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 6277933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58130 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58131 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58132 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5580769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58134 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 348811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58136 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58137 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58138 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 116279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58140 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 697693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58142 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58143 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58144 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 465161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58146 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 348883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58148 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58149 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58150 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 465209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58152 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 348919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58154 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58155 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58156 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1046827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58158 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 697909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58160 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58161 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58162 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2093869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58164 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 348991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58166 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58167 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58168 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1047043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58170 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 698053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58172 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58173 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58174 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 116351)⟩
end Erdos203Work.SmallBound
