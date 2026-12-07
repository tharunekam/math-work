import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0072480 (j : Fin 96) (h : (72480+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(72480+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 72480 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 869773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72482 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72483 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72484 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 579881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72486 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 434923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72488 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72489 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72490 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 144983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72492 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 289973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72494 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72495 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72496 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3479857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72498 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 869989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72500 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72501 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72502 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 145007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72504 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 290021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72506 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72507 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72508 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 870109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72510 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 20883169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72512 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72513 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72514 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 145031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72516 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 435103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72518 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72519 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72520 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 145043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72522 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 435139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72524 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72525 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72526 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1740649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72528 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 10444177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72530 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72531 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72532 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1740793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72534 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 290141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72536 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72537 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72538 6) h)
  · exact ⟨2,5,(by norm_num1 : Nat.Prime 70507909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72540 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 435247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72542 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72543 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72544 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 145091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72546 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 290189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72548 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72549 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72550 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 435307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72552 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1741273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72554 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72555 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72556 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 435343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72558 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 7836373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72560 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72561 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72562 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 6966049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72564 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2612341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72566 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72567 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72568 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 145139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72570 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 435427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 72572 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72573 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 72574 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 435451)⟩
end Erdos203Work.SmallBound
