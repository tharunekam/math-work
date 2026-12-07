import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0070176 (j : Fin 96) (h : (70176+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(70176+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 70176 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1263187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70178 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70179 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70180 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 140363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70182 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3789883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70184 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70185 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70186 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 421123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70188 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1263403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70190 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70191 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70192 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 421159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70194 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 842341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70196 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70197 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70198 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1263583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70200 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 421207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70202 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70203 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70204 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 140411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70206 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2527453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70208 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70209 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70210 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 140423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70212 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 421279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70214 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70215 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70216 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 421303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70218 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1263943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70220 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70221 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70222 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 421339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70224 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 842701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70226 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70227 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70228 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3370993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70230 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3371089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70232 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70233 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70234 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1264231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70236 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 280949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70238 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70239 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70240 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 34137127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70242 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 421459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70244 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70245 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70246 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 421483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70248 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 280997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70250 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70251 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70252 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5058217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70254 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2529181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70256 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70257 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70258 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1264663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70260 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1264699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70262 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70263 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70264 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 843181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70266 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 281069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 70268 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70269 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 70270 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 562169)⟩
end Erdos203Work.SmallBound
