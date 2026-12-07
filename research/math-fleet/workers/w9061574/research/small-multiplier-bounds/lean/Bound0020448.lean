import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0020448 (j : Fin 96) (h : (20448+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(20448+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 20448 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 245389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20450 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20451 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20452 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 122719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20454 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 490921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20456 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20457 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20458 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 163673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20460 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 245533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20462 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20463 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20464 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 736741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20466 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 81869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20468 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20469 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20470 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 122827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20472 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 122839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20474 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20475 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20476 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1105759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20478 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 491497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20480 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20481 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20482 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 491593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20484 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 245821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20486 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20487 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20488 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 368803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20490 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 1967137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20492 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20493 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20494 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 122971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20496 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 327953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20498 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20499 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20500 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 123007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20502 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 82013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20504 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20505 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20506 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 164057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20508 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 82037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20510 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20511 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20512 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 738469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20514 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 123091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20516 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20517 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20518 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 41039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20520 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 123127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20522 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20523 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20524 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 41051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20526 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 369487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20528 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20529 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20530 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 164249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20532 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1314113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20534 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20535 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20536 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1108999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20538 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 246469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20540 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20541 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20542 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 123259)⟩
end Erdos203Work.SmallBound
