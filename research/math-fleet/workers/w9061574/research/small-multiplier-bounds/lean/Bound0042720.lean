import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0042720 (j : Fin 96) (h : (42720+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(42720+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 42720 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 768979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42722 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42723 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42724 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 85451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42726 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 256363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42728 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42729 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42730 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 769159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42732 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 512797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42734 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42735 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42736 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 256423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42738 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 170957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42740 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42741 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42742 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 85487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42744 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 256471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42746 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42747 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42748 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 341993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42750 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 513013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42752 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42753 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42754 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 769591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42756 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 171029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42758 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42759 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42760 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 85523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42762 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 171053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42764 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42765 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42766 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 256603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42768 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 171077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42770 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42771 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42772 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 256639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42774 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 256651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42776 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42777 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42778 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 342233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42780 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 256687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42782 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42783 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42784 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 85571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42786 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 256723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42788 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42789 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42790 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 770239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42792 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2310823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42794 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42795 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42796 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1027129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42798 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2311147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42800 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42801 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42802 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 85607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42804 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 256831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42806 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42807 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42808 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 85619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42810 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 684977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42812 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42813 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42814 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 342521)⟩
end Erdos203Work.SmallBound
