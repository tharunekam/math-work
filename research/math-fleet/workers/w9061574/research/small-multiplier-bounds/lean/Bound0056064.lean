import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0056064 (j : Fin 96) (h : (56064+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(56064+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 56064 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 224261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56066 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56067 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56068 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 112139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56070 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 897137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56072 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56073 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56074 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 672901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56076 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 224309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56078 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56079 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56080 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 112163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56082 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 336499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56084 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56085 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56086 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 448697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56088 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 673069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56090 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56091 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56092 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 673117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56094 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 336571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56096 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56097 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56098 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 112199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56100 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1009819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56102 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56103 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56104 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 336631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56106 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 224429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56108 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56109 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56110 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 112223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56112 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 8080273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56114 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56115 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56116 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 336703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56118 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 673429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56120 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56121 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56122 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 112247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56124 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 224501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56126 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56127 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56128 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 673549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56130 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 673573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56132 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56133 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56134 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1010431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56136 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 336823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56138 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56139 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56140 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 449129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56142 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1347433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56144 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56145 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56146 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 6063877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56148 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1010683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56150 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56151 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56152 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 673837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56154 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 898481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56156 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56157 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56158 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1347817)⟩
end Erdos203Work.SmallBound
