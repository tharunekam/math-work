import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0090720 (j : Fin 96) (h : (90720+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(90720+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 90720 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1632979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90722 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90723 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90724 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 725801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90726 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1451633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90728 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90729 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90730 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 14698423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90732 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 544399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90734 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90735 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90736 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 725897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90738 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2177737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90740 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90741 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90742 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1088917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90744 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 544471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90746 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90747 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90748 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 181499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90750 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3267037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90752 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90753 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90754 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6534361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90756 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 544543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90758 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90759 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90760 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 181523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90762 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2178313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90764 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90765 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90766 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 726137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90768 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1633843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90770 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90771 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90772 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 29410453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90774 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 544651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90776 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90777 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90778 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 17429569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90780 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 17429953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90782 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90783 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90784 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1089421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90786 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 363149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90788 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90789 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90790 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1634239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90792 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 363173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90794 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90795 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90796 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 726377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90798 6) h)
  · exact ⟨8,1,(by norm_num1 : Nat.Prime 69733633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90800 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90801 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90802 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 181607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90804 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1089661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90806 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90807 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90808 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 181619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90810 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1452977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90812 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90813 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90814 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 726521)⟩
end Erdos203Work.SmallBound
