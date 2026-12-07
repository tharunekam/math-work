import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0081312 (j : Fin 96) (h : (81312+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(81312+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 81312 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7806049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81314 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81315 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81316 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 650537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81318 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1951657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81320 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81321 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81322 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2602337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81324 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 325301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81326 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81327 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81328 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4391767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81330 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1301297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81332 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81333 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81334 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 162671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81336 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 325349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81338 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81339 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81340 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 162683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81342 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 976117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81344 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81345 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81346 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3904657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81348 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1464283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81350 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81351 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81352 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 488119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81354 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 325421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81356 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81357 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81358 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 650873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81360 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2928997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81362 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81363 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81364 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 162731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81366 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 488203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81368 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81369 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81370 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 488227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81372 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 488239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81374 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81375 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81376 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 488263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81378 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 325517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81380 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81381 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81382 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2604257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81384 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 325541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81386 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81387 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81388 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 162779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81390 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 488347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81392 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81393 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81394 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 162791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81396 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1953529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81398 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81399 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81400 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 488407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81402 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 488419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81404 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81405 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81406 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 651257)⟩
end Erdos203Work.SmallBound
