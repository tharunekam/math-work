import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0068160 (j : Fin 96) (h : (68160+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(68160+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 68160 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 817933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68162 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68163 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68164 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 7361821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68166 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1636009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68168 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68169 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68170 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 136343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68172 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 272693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68174 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68175 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68176 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 409063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68178 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 272717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68180 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68181 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68182 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 409099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68184 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3272881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68186 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68187 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68188 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 136379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68190 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2454877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68192 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68193 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68194 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 818341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68196 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1227547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68198 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68199 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68200 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 136403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68202 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 272813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68204 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68205 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68206 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1636969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68208 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 818509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68210 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68211 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68212 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3683503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68214 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 409291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68216 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68217 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68218 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1227943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68220 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 409327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68222 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68223 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68224 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 409351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68226 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1091633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68228 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68229 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68230 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 136463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68232 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 272933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68234 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68235 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68236 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 33163183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68238 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1228303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68240 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68241 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68242 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2456749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68244 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 272981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68246 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68247 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68248 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2183969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68250 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1228519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68252 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68253 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68254 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 136511)⟩
end Erdos203Work.SmallBound
