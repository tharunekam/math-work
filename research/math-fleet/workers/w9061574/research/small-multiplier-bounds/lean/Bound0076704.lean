import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0076704 (j : Fin 96) (h : (76704+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(76704+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 76704 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 306821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76706 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76707 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76708 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 613673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76710 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 460267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76712 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76713 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76714 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2761741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76716 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 24856309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76718 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76719 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76720 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 153443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76722 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 306893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76724 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76725 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76726 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 613817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76728 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5524489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76730 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76731 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76732 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5524777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76734 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 306941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76736 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76737 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76738 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 920869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76740 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3683569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76742 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76743 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76744 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1381411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76746 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1841929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76748 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76749 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76750 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 921013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76752 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1842073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76754 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76755 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76756 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 460543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76758 6) h)
  · exact ⟨2,5,(by norm_num1 : Nat.Prime 74609749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76760 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76761 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76762 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 921157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76764 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3684721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76766 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76767 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76768 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 614153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76770 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 460627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76772 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76773 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76774 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2456801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76776 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4145959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76778 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76779 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76780 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 153563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76782 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1842793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76784 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76785 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76786 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 614297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76788 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 11057617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76790 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76791 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76792 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 921517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76794 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 460771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76796 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76797 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76798 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 921589)⟩
end Erdos203Work.SmallBound
