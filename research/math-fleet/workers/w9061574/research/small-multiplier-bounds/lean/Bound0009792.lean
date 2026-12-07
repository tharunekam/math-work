import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0009792 (j : Fin 96) (h : (9792+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(9792+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 9792 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 117517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9794 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9795 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9796 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 176347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9798 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 176383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9800 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9801 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9802 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 235273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9804 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 58831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9806 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9807 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9808 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 117709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9810 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 176599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9812 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9813 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9814 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 353341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9816 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 471217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9818 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9819 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9820 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 78569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9822 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 39293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9824 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9825 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9826 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 58963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9828 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 39317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9830 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9831 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9832 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 530983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9834 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 39341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9836 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9837 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9838 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 78713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9840 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 118093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9842 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9843 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9844 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 177211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9846 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 59083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9848 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9849 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9850 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 59107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9852 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 59119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9854 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9855 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9856 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 78857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9858 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 1419697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9860 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9861 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9862 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 19727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9864 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 39461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9866 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9867 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9868 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 19739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9870 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 118453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9872 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9873 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9874 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 19751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9876 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 39509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9878 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9879 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9880 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 19763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9882 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 158129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9884 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9885 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9886 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 177967)⟩
end Erdos203Work.SmallBound
