import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0065376 (j : Fin 96) (h : (65376+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(65376+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 65376 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 261509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65378 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65379 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65380 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 523049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65382 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 392299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65384 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65385 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65386 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 523097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65388 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 261557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65390 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65391 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65392 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 130787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65394 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 261581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65396 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65397 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65398 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 784789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65400 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1177219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65402 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65403 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65404 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 130811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65406 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 392443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65408 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65409 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65410 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 392467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65412 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 784957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65414 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65415 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65416 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 392503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65418 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1177543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65420 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65421 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65422 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2093537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65424 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 785101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65426 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65427 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65428 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 130859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65430 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1046897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65432 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65433 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65434 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 392611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65436 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1046993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65438 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65439 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65440 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 392647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65442 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 261773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65444 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65445 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65446 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 523577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65448 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3141553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65450 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65451 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65452 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1570873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65454 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 785461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65456 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65457 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65458 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 523673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65460 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 392767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65462 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65463 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65464 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1178371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65466 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 392803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 65468 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65469 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 65470 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 392827)⟩
end Erdos203Work.SmallBound
