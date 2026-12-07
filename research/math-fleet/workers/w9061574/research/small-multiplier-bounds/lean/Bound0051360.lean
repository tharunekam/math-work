import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0051360 (j : Fin 96) (h : (51360+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(51360+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 51360 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 924499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51362 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51363 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51364 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 22189681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51366 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1232809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51368 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51369 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51370 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1849357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51372 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 205493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51374 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51375 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51376 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 308263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51378 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1233097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51380 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51381 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51382 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 616597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51384 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 308311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51386 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51387 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51388 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 411113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51390 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 925039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51392 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51393 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51394 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 616741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51396 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 205589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51398 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51399 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51400 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 8326963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51402 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1850509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51404 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51405 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51406 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 5551957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51408 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 616909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51410 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51411 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51412 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2776303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51414 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 205661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51416 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51417 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51418 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1645409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51420 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 308527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51422 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51423 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51424 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 308551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51426 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1851373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51428 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51429 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51430 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 308587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51432 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1234393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51434 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51435 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51436 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4937953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51438 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 617269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51440 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51441 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51442 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4938529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51444 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 617341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51446 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51447 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51448 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1234777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51450 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 5556709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51452 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51453 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51454 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 102911)⟩
end Erdos203Work.SmallBound
