import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0063264 (j : Fin 96) (h : (63264+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(63264+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 63264 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 759181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63266 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63267 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63268 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 759229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63270 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3037009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63272 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63273 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63274 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 126551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63276 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 253109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63278 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63279 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63280 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1139059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63282 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 253133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63284 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63285 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63286 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 379723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63288 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 253157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63290 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63291 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63292 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2025377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63294 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1012721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63296 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63297 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63298 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 506393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63300 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4557673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63302 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63303 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63304 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 126611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63306 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 253229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63308 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63309 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63310 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 13675177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63312 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 759757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63314 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63315 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63316 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 379903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63318 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1519657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63320 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63321 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63322 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3419443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63324 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1139851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63326 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63327 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63328 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 9119377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63330 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 759973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63332 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63333 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63334 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2026721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63336 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 253349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63338 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63339 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63340 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 126683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63342 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 380059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63344 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63345 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63346 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1520329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63348 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3040753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63350 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63351 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63352 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 760237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63354 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 380131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 63356 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63357 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 63358 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 126719)⟩
end Erdos203Work.SmallBound
