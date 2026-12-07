import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0076608 (j : Fin 96) (h : (76608+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(76608+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 76608 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 306437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76610 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76611 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76612 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2758069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76614 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 459691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76616 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76617 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76618 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2451809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76620 6) h)
  · exact ⟨6,2,(by norm_num1 : Nat.Prime 44133697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76622 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76623 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76624 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1379251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76626 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 459763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76628 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76629 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76630 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 613049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76632 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 306533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76634 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76635 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76636 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 613097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76638 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1379503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76640 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76641 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76642 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 153287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76644 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1226321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76646 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76647 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76648 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3679153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76650 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1226417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76652 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76653 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76654 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7358881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76656 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1839769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76658 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76659 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76660 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 613289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76662 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 306653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76664 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76665 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76666 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 613337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76668 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1840057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76670 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76671 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76672 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 460039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76674 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 306701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76676 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76677 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76678 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 153359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76680 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 460087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76682 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76683 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76684 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 153371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76686 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 306749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76688 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76689 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76690 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 460147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76692 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1840633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76694 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76695 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76696 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 613577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76698 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3681553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76700 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76701 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76702 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 153407)⟩
end Erdos203Work.SmallBound
