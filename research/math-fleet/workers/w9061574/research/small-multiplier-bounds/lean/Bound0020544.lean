import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0020544 (j : Fin 96) (h : (20544+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(20544+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 20544 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 328721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20546 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20547 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20548 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 493177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20550 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 123307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20552 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20553 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20554 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 246661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20556 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 493369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20558 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20559 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20560 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 986929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20562 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 123379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20564 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20565 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20566 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 370207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20568 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 493657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20570 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20571 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20572 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 123439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20574 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 82301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20576 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20577 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20578 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 370423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20580 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 329297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20582 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20583 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20584 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 494041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20586 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 82349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20588 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20589 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20590 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 41183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20592 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 82373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20594 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20595 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20596 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 123583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20598 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 3955009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20600 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20601 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20602 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 123619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20604 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 82421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20606 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20607 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20608 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 247309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20610 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 123667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20612 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20613 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20614 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 41231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20616 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 82469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20618 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20619 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20620 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 41243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20622 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 82493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20624 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20625 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20626 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1113859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20628 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 3960769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20630 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20631 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20632 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 742789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20634 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 495241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 20636 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20637 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 20638 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 495337)⟩
end Erdos203Work.SmallBound
