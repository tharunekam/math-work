import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0061632 (j : Fin 96) (h : (61632+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(61632+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 61632 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1479193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61634 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61635 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61636 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2218933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61638 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 246557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61640 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61641 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61642 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3328723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61644 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1109611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61646 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61647 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61648 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 493193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61650 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 739813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61652 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61653 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61654 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 123311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61656 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 8878609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61658 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61659 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61660 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 123323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61662 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 369979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61664 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61665 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61666 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 370003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61668 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4440169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61670 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61671 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61672 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1480153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61674 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 986801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61676 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61677 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61678 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 493433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61680 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2960689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61682 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61683 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61684 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 493481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61686 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1110367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61688 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61689 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61690 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 370147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61692 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 246773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61694 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61695 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61696 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1110547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61698 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1110583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61700 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61701 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61702 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 123407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61704 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 740461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61706 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61707 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61708 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 123419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61710 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 740533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61712 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61713 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61714 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 493721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61716 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 987473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61718 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61719 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61720 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 740653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61722 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1481353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61724 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61725 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61726 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 493817)⟩
end Erdos203Work.SmallBound
