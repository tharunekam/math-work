import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0024480 (j : Fin 96) (h : (24480+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(24480+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 24480 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 293773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24482 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24483 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24484 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 440731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24486 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 881533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24488 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24489 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24490 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 195929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24492 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 97973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24494 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24495 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24496 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 146983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24498 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 293989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24500 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24501 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24502 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 588073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24504 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 147031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24506 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24507 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24508 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 49019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24510 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 392177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24512 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24513 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24514 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 49031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24516 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 441307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24518 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24519 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24520 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 49043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24522 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 147139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24524 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24525 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24526 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 147163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24528 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 441523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24530 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24531 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24532 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 294397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24534 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 147211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24536 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24537 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24538 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 441703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24540 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 2650429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24542 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24543 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24544 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 441811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24546 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 147283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24548 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24549 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24550 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 49103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24552 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 98213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24554 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24555 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24556 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 442027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24558 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1178833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24560 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24561 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24562 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 294757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24564 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 147391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24566 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24567 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24568 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 49139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24570 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 393137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 24572 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24573 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 24574 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 147451)⟩
end Erdos203Work.SmallBound
