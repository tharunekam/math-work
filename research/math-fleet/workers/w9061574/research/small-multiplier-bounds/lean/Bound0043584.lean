import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0043584 (j : Fin 96) (h : (43584+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(43584+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 43584 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 523021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43586 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43587 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43588 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 87179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43590 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 523093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43592 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43593 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43594 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2092561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43596 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 174389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43598 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43599 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43600 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 523213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43602 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 174413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43604 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43605 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43606 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 261643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43608 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 14129317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43610 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43611 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43612 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 523357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43614 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2355211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43616 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43617 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43618 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 785143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43620 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 697937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43622 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43623 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43624 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 87251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43626 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 785287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43628 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43629 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43630 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 261787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43632 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 174533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43634 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43635 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43636 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 261823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43638 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 523669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43640 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43641 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43642 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 523717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43644 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 523741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43646 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43647 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43648 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 87299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43650 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 698417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43652 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43653 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43654 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 349241)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43656 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4191073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43658 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43659 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43660 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 87323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43662 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 174653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43664 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43665 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43666 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 349337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43668 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2358127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43670 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43671 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43672 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3144457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43674 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 262051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43676 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43677 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43678 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 87359)⟩
end Erdos203Work.SmallBound
