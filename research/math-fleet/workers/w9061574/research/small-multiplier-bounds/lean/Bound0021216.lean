import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0021216 (j : Fin 96) (h : (21216+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(21216+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 21216 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 84869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21218 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21219 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21220 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 42443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21222 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1146043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21224 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21225 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21226 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 127363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21228 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1018993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21230 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21231 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21232 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 42467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21234 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 339761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21236 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21237 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21238 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 169913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21240 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 127447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21242 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21243 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21244 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 42491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21246 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 764893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21248 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21249 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21250 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 127507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21252 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 340049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21254 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21255 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21256 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 170057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21258 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 85037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21260 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21261 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21262 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 127579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21264 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 85061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21266 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21267 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21268 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 382843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21270 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 255253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21272 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21273 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21274 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2042401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21276 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 85109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21278 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21279 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21280 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 170249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21282 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 85133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21284 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21285 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21286 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 510889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21288 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 255469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21290 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21291 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21292 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 255517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21294 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2044321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21296 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21297 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21298 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 170393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21300 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 127807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21302 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21303 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21304 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 42611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21306 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 85229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21308 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21309 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21310 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 127867)⟩
end Erdos203Work.SmallBound
