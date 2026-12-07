import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0050208 (j : Fin 96) (h : (50208+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(50208+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 50208 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2711287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50210 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50211 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50212 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1606817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50214 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 200861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50216 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50217 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50218 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1205257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50220 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 903979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50222 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50223 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50224 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1607201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50226 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 200909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50228 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50229 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50230 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 602773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50232 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 803729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50234 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50235 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50236 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 301423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50238 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 904303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50240 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50241 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50242 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 301459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50244 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 301471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50246 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50247 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50248 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 401993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50250 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 603013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50252 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50253 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50254 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 100511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50256 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 804113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50258 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50259 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50260 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 100523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50262 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 301579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50264 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50265 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50266 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 402137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50268 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 16287157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50270 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50271 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50272 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 100547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50274 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 201101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50276 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50277 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50278 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 100559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50280 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 804497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50282 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50283 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50284 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 301711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50286 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 905167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50288 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50289 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50290 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 301747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50292 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 301759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50294 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50295 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50296 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 905347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50298 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2414353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50300 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50301 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50302 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4829089)⟩
end Erdos203Work.SmallBound
