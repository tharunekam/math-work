import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0060768 (j : Fin 96) (h : (60768+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(60768+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 60768 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 243077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60770 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60771 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60772 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 121547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60774 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 243101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60776 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60777 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60778 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 121559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60780 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 364687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60782 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60783 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60784 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 121571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60786 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 243149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60788 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60789 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60790 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 364747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60792 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 364759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60794 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60795 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60796 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 486377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60798 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 243197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60800 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60801 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60802 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 121607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60804 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 729661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60806 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60807 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60808 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 17512993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60810 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 972977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60812 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60813 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60814 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 121631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60816 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 973073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60818 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60819 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60820 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 486569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60822 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 729877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60824 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60825 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60826 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 486617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60828 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1094923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60830 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60831 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60832 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1459993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60834 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 730021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60836 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60837 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60838 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 486713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60840 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2190277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60842 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60843 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60844 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1460281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60846 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1095247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60848 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60849 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60850 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 365107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60852 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 365119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60854 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60855 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60856 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1095427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60858 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 243437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 60860 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60861 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 60862 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 121727)⟩
end Erdos203Work.SmallBound
