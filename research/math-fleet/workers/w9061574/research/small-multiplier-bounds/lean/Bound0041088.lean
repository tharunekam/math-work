import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0041088 (j : Fin 96) (h : (41088+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(41088+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 41088 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 164357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41090 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41091 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41092 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2219023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41094 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 986281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41096 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41097 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41098 6) h)
  · exact ⟨9,0,(by norm_num1 : Nat.Prime 21042689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41100 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 246607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41102 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41103 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41104 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1479781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41106 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 164429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41108 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41109 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41110 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 82223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41112 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 657809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41114 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41115 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41116 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3947233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41118 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 164477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41120 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41121 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41122 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 246739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41124 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 658001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41126 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41127 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41128 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 740323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41130 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 246787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41132 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41133 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41134 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 246811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41136 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1480933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41138 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41139 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41140 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 493693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41142 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 987433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41144 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41145 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41146 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 329177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41148 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1975153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41150 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41151 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41152 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 82307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41154 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 164621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41156 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41157 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41158 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 17780689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41160 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1481797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41162 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41163 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41164 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 329321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41166 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 741007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41168 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41169 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41170 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 741079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41172 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 494077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41174 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41175 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41176 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 741187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41178 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 988297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41180 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41181 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41182 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 247099)⟩
end Erdos203Work.SmallBound
