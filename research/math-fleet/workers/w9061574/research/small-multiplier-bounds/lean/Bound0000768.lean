import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0000768 (j : Fin 96) (h : (768+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(768+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 768 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 18457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 770 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 771 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 772 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 4639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 774 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 4651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 776 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 777 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 778 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 1559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 780 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 12497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 782 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 783 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 784 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 1571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 786 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 4723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 788 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 789 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 790 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 1583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 792 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 4759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 794 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 795 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 796 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 4783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 798 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 51137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 800 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 801 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 802 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 1607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 804 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 3221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 806 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 807 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 808 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 1619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 810 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 9733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 812 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 813 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 814 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 6521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 816 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 4903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 818 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 819 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 820 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 6569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 822 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 19753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 824 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 825 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 826 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 14887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 828 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 9949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 830 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 831 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 832 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 1667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 834 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 5011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 836 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 837 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 838 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 10069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 840 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 10093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 842 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 843 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 844 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 6761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 846 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 3389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 848 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 849 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 850 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 5107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 852 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 3413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 854 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 855 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 856 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 6857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 858 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 41233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 860 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 861 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 862 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 5179)⟩
end Erdos203Work.SmallBound
