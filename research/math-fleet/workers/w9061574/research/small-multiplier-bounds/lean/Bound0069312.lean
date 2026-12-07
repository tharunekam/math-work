import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0069312 (j : Fin 96) (h : (69312+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(69312+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 69312 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 415879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69314 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69315 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69316 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1663609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69318 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 831829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69320 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69321 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69322 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 138647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69324 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 277301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69326 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69327 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69328 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 554633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69330 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1247959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69332 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69333 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69334 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 416011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69336 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 416023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69338 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69339 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69340 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 138683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69342 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 277373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69344 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69345 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69346 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2496493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69348 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 832189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69350 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69351 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69352 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 14980249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69354 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 277421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69356 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69357 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69358 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 832309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69360 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 416167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69362 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69363 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69364 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 138731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69366 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2497213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69368 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69369 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69370 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 554969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69372 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 277493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69374 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69375 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69376 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 416263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69378 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4440257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69380 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69381 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69382 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 832597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69384 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 832621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69386 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69387 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69388 6) h)
  · exact ⟨8,1,(by norm_num1 : Nat.Prime 53290753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69390 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 832693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69392 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69393 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69394 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1249111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69396 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1110353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69398 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69399 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69400 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 416407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69402 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 416419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69404 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69405 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69406 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 416443)⟩
end Erdos203Work.SmallBound
