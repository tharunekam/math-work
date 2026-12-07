import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0006720 (j : Fin 96) (h : (6720+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(6720+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 6720 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 1290433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6722 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6723 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6724 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 13451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6726 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 242173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6728 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6729 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6730 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 13463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6732 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 484777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6734 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6735 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6736 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 40423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6738 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 323473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6740 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6741 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6742 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 13487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6744 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 26981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6746 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6747 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6748 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 13499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6750 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 40507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6752 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6753 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6754 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 40531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6756 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 40543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6758 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6759 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6760 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 13523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6762 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 81157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6764 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6765 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6766 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 243613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6768 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 27077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6770 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6771 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6772 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 40639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6774 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 108401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6776 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6777 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6778 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 81349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6780 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 81373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6782 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6783 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6784 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 81421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6786 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 122167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6788 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6789 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6790 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 217313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6792 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 40759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6794 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6795 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6796 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 54377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6798 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 27197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6800 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6801 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6802 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 40819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6804 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 108881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6806 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6807 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6808 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 13619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6810 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 40867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6812 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6813 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6814 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 54521)⟩
end Erdos203Work.SmallBound
