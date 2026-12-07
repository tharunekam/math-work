import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0012768 (j : Fin 96) (h : (12768+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(12768+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 12768 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 306457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12770 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12771 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12772 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 153277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12774 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 76651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12776 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12777 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12778 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 102233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12780 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 230059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12782 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12783 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12784 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 153421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12786 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 1380997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12788 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12789 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12790 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 25583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12792 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 307033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12794 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12795 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12796 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 307129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12798 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 51197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12800 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12801 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12802 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 76819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12804 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 76831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12806 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12807 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12808 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 230563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12810 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 153733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12812 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12813 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12814 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 922681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12816 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 307609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12818 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12819 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12820 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 25643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12822 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 153877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12824 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12825 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12826 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 76963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12828 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 153949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12830 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12831 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12832 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 25667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12834 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 51341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12836 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12837 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12838 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 25679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12840 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 77047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12842 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12843 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12844 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 102761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12846 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 205553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12848 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12849 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12850 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 25703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12852 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 51413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12854 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12855 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12856 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 308569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12858 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 51437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12860 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12861 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12862 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 308713)⟩
end Erdos203Work.SmallBound
