import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0046560 (j : Fin 96) (h : (46560+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(46560+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 46560 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 744977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46562 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46563 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46564 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 93131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46566 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 838207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46568 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46569 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46570 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1490273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46572 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1676629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46574 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46575 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46576 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2515159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46578 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 186317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46580 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46581 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46582 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 558997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46584 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 279511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46586 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46587 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46588 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 93179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46590 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 559093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46592 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46593 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46594 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 279571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46596 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 279583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46598 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46599 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46600 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 279607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46602 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 279619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46604 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46605 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46606 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 838927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46608 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 186437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46610 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46611 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46612 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 279679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46614 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 839071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46616 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46617 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46618 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 93239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46620 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4475617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46622 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46623 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46624 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 93251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46626 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 746033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46628 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46629 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46630 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 93263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46632 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 559597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46634 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46635 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46636 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 279823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46638 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2238673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46640 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46641 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46642 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 93287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46644 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 186581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46646 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46647 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46648 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 373193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46650 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 559813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46652 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46653 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46654 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 839791)⟩
end Erdos203Work.SmallBound
