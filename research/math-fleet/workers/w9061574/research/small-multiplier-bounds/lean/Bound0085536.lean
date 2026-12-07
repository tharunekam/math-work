import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0085536 (j : Fin 96) (h : (85536+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(85536+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 85536 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2052889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85538 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85539 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85540 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 684329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85542 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 12318193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85544 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85545 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85546 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 513283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85548 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 342197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85550 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85551 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85552 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 513319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85554 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1026661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85556 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85557 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85558 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 684473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85560 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 513367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85562 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85563 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85564 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 171131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85566 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1540207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85568 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85569 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85570 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 513427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85572 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 513439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85574 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85575 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85576 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 684617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85578 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1540423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85580 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85581 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85582 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 171167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85584 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 342341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85586 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85587 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85588 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 171179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85590 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1369457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85592 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85593 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85594 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1540711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85596 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 342389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85598 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85599 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85600 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 171203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85602 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 342413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85604 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85605 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85606 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 684857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85608 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1540963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85610 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85611 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85612 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 513679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85614 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 513691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85616 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85617 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85618 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1541143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85620 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 513727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85622 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85623 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85624 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 171251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85626 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5480129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 85628 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85629 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 85630 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 171263)⟩
end Erdos203Work.SmallBound
