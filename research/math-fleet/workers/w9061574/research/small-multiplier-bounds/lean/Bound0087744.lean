import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0087744 (j : Fin 96) (h : (87744+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(87744+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 87744 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 350981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87746 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87747 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87748 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 175499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87750 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6318073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87752 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87753 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87754 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 526531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87756 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 526543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87758 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87759 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87760 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 175523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87762 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 351053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87764 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87765 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87766 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 702137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87768 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 351077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87770 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87771 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87772 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4739743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87774 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 526651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87776 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87777 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87778 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1580023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87780 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1404497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87782 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87783 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87784 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 702281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87786 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4740499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87788 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87789 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87790 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 702329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87792 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 526759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87794 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87795 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87796 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4741039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87798 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1053589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87800 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87801 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87802 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3160909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87804 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 526831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87806 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87807 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87808 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2809889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87810 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9483589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87812 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87813 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87814 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 175631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87816 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 351269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87818 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87819 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87820 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 37938673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87822 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 351293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87824 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87825 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87826 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 526963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87828 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1580923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87830 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87831 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87832 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2810657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87834 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 351341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87836 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87837 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87838 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2108137)⟩
end Erdos203Work.SmallBound
