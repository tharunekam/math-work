import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0023232 (j : Fin 96) (h : (23232+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(23232+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 23232 6) h)
  · exact ⟨4,4,(by norm_num1 : Nat.Prime 30109969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23234 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23235 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23236 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 139423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23238 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 92957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23240 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23241 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23242 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 139459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23244 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 836821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23246 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23247 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23248 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 46499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23250 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1674073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23252 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23253 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23254 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 46511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23256 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1116337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23258 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23259 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23260 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 46523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23262 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 93053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23264 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23265 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23266 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 2512837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23268 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 93077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23270 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23271 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23272 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2234209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23274 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 372401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23276 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23277 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23278 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 46559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23280 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 372497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23282 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23283 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23284 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 279421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23286 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1257499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23288 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23289 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23290 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 139747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23292 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 139759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23294 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23295 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23296 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 186377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23298 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 419383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23300 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23301 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23302 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 279637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23304 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 139831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23306 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23307 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23308 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 46619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23310 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 419599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23312 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23313 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23314 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 139891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23316 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 373073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23318 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23319 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23320 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 46643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23322 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 139939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23324 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23325 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23326 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 559849)⟩
end Erdos203Work.SmallBound
