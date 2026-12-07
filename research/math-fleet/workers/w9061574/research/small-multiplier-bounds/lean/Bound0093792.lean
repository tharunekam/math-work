import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0093792 (j : Fin 96) (h : (93792+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(93792+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 93792 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 562759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93794 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93795 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93796 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2251129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93798 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6753529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93800 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93801 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93802 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3001697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93804 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 562831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93806 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93807 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93808 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 750473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93810 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6754393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93812 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93813 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93814 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 187631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93816 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4503217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93818 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93819 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93820 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3002273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93822 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1501169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93824 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93825 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93826 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 562963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93828 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1688923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93830 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93831 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93832 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2251993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93834 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 375341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93836 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93837 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93838 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 750713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93840 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 563047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93842 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93843 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93844 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1689211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93846 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5067739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93848 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93849 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93850 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 750809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93852 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 375413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93854 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93855 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93856 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 750857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93858 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4505233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93860 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93861 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93862 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1126357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93864 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1126381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93866 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93867 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93868 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4505713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93870 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1501937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93872 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93873 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93874 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 187751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93876 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 375509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93878 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93879 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93880 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 187763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93882 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 375533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93884 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93885 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93886 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1689967)⟩
end Erdos203Work.SmallBound
