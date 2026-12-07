import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0005760 (j : Fin 96) (h : (5760+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(5760+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 5760 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 92177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5762 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5763 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5764 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 34591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5766 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 34603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5768 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5769 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5770 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 554017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5772 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 92369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5774 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5775 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5776 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 207973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5778 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 23117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5780 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5781 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5782 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 138793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5784 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 138841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5786 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5787 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5788 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 11579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5790 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 34747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5792 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5793 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5794 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 104311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5796 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 23189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5798 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5799 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5800 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 34807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5802 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 34819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5804 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5805 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5806 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 34843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5808 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 69709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5810 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5811 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5812 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 209269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5814 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 279121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5816 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5817 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5818 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 69829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5820 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 104779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5822 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5823 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5824 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 46601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5826 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 34963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5828 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5829 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5830 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 46649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5832 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 23333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5834 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5835 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5836 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 35023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5838 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 23357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5840 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5841 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5842 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 35059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5844 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 70141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5846 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5847 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5848 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 11699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5850 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 35107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5852 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5853 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5854 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 140521)⟩
end Erdos203Work.SmallBound
