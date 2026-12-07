import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0031584 (j : Fin 96) (h : (31584+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(31584+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 31584 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 126341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31586 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31587 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31588 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 63179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31590 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 189547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31592 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31593 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31594 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 252761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31596 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 189583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31598 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31599 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31600 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1011233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31602 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 189619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31604 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31605 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31606 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 189643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31608 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 568963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31610 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31611 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31612 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 758713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31614 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 126461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31616 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31617 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31618 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1517713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31620 6) h)
  · exact ⟨8,1,(by norm_num1 : Nat.Prime 24284929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31622 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31623 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31624 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 379501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31626 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3036193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31628 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31629 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31630 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 253049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31632 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 189799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31634 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31635 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31636 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 189823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31638 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1708507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31640 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31641 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31642 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 189859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31644 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2025281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31646 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31647 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31648 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 63299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31650 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 506417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31652 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31653 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31654 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 63311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31656 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1709479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31658 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31659 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31660 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 189967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31662 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 126653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31664 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31665 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31666 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 6840073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31668 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 570043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31670 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31671 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31672 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 63347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31674 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 190051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31676 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31677 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31678 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 253433)⟩
end Erdos203Work.SmallBound
