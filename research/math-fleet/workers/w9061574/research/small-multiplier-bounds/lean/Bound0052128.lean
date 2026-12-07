import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0052128 (j : Fin 96) (h : (52128+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(52128+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 52128 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 938323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52130 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52131 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52132 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 312799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52134 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 625621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52136 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52137 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52138 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 417113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52140 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 834257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52142 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52143 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52144 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 417161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52146 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 208589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52148 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52149 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52150 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1668833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52152 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 625837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52154 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52155 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52156 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 312943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52158 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 625909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52160 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52161 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52162 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 104327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52164 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 834641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52166 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52167 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52168 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1252057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52170 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5008417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52172 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52173 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52174 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1252201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52176 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 20035969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52178 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52179 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52180 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 313087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52182 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3757177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52184 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52185 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52186 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1878733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52188 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2505073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52190 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52191 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52192 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 626317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52194 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 626341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52196 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52197 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52198 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 104399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52200 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 313207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52202 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52203 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52204 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1252921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52206 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 835313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52208 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52209 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52210 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 313267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52212 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 8458507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52214 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52215 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52216 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 417737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52218 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 208877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52220 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52221 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52222 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2820043)⟩
end Erdos203Work.SmallBound
