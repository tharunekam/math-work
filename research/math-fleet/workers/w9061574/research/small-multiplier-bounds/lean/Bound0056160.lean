import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0056160 (j : Fin 96) (h : (56160+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(56160+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 56160 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1010899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56162 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56163 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56164 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 112331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56166 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 224669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56168 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56169 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56170 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1011079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56172 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 337039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56174 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56175 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56176 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 449417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56178 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 224717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56180 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56181 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56182 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1348393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56184 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1011331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56186 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56187 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56188 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 674269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56190 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 899057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56192 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56193 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56194 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1798241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56196 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 899153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56198 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56199 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56200 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 112403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56202 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 224813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56204 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56205 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56206 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2023453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56208 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1011763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56210 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56211 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56212 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 337279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56214 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 337291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56216 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56217 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56218 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1011943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56220 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 337327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56222 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56223 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56224 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 674701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56226 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 224909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56228 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56229 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56230 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1012159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56232 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5398369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56234 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56235 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56236 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1012267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56238 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1349737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56240 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56241 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56242 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4049497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56244 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 674941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56246 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56247 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56248 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1349977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56250 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1012519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 56252 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56253 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 56254 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1012591)⟩
end Erdos203Work.SmallBound
