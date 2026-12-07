import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0062400 (j : Fin 96) (h : (62400+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(62400+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 62400 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1123219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62402 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62403 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62404 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 748861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62406 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 374443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62408 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62409 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62410 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 124823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62412 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2246869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62414 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62415 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62416 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1498009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62418 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 249677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62420 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62421 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62422 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 124847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62424 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1123651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62426 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62427 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62428 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 749149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62430 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 374587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62432 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62433 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62434 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 499481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62436 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 249749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62438 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62439 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62440 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5994337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62442 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3996353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62444 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62445 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62446 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 374683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62448 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 249797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62450 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62451 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62452 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 124907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62454 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 749461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62456 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62457 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62458 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 124919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62460 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 999377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62462 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62463 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62464 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1499161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62466 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2998417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62468 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62469 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62470 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 749653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62472 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 374839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62474 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62475 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62476 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 7997057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62478 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1499497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62480 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62481 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62482 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1499593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62484 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 6748381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62486 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62487 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62488 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 124979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62490 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 749893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62492 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62493 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62494 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 124991)⟩
end Erdos203Work.SmallBound
