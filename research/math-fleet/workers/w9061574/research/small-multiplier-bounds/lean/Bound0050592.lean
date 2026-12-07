import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0050592 (j : Fin 96) (h : (50592+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(50592+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 50592 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3642697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50594 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50595 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50596 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 910747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50598 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2428753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50600 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50601 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50602 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 101207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50604 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 607261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50606 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50607 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50608 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 607309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50610 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1821997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50612 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50613 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50614 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 303691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50616 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 303703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50618 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50619 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50620 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 303727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50622 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 202493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50624 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50625 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50626 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 5467717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50628 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 607549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50630 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50631 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50632 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 101267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50634 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 5468581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50636 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50637 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50638 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 101279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50640 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1823077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50642 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50643 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50644 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 303871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50646 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 810353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50648 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50649 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50650 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 303907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50652 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 202613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50654 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50655 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50656 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1215769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50658 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 202637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50660 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50661 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50662 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 7295473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50664 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 202661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50666 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50667 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50668 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 608029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50670 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 810737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50672 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50673 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50674 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 405401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50676 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 304063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50678 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50679 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50680 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 101363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50682 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 202733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50684 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50685 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50686 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 405497)⟩
end Erdos203Work.SmallBound
