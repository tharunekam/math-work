import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0082752 (j : Fin 96) (h : (82752+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(82752+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 82752 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 331013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82754 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82755 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82756 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1489627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82758 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1986217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82760 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82761 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82762 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 165527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82764 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2979541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82766 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82767 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82768 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8939053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82770 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 993253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82772 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82773 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82774 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 165551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82776 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3973297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82778 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82779 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82780 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 496687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82782 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 993397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82784 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82785 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82786 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1986889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82788 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5298497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82790 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82791 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82792 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 165587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82794 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 993541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82796 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82797 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82798 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 993589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82800 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8942509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82802 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82803 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82804 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 165611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82806 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1324913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82808 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82809 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82810 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 23849569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82812 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5300033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82814 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82815 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82816 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 662537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82818 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 331277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82820 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82821 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82822 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2650337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82824 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 331301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82826 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82827 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82828 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 10602113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82830 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1490959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82832 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82833 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82834 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 497011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82836 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 331349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82838 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82839 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82840 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 497047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82842 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5301953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82844 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82845 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82846 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1491247)⟩
end Erdos203Work.SmallBound
