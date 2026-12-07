import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0100608 (j : Fin 96) (h : (100608+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(100608+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 100608 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1207309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100610 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100611 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100612 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 603679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100614 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1811071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100616 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100617 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100618 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1207429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100620 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1811179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100622 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100623 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100624 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 201251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100626 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1811287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100628 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100629 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100630 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3220193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100632 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1207597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100634 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100635 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100636 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 805097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100638 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 14492017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100640 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100641 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100642 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 201287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100644 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 402581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100646 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100647 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100648 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1811683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100650 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 603907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100652 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100653 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100654 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 603931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100656 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1610513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100658 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100659 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100660 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 805289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100662 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1207957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100664 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100665 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100666 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2416009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100668 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5436127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100670 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100671 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100672 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2416153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100674 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3624301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100676 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100677 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100678 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 201359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100680 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4832689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100682 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100683 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100684 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2416441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100686 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1610993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100688 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100689 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100690 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1812439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100692 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1611089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100694 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100695 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100696 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3625093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100698 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 402797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 100700 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100701 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 100702 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3625309)⟩
end Erdos203Work.SmallBound
