import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0074784 (j : Fin 96) (h : (74784+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(74784+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 74784 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1794841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74786 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74787 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74788 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 149579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74790 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7179937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74792 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74793 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74794 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1346311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74796 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7180513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74798 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74799 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74800 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 149603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74802 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 299213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74804 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74805 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74806 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 448843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74808 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 897709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74810 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74811 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74812 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 149627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74814 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 299261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74816 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74817 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74818 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 897829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74820 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 448927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74822 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74823 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74824 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7183201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74826 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4788929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74828 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74829 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74830 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 598649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74832 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 299333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74834 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74835 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74836 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4041199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74838 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 299357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74840 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74841 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74842 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 14369857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74844 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1347211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74846 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74847 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74848 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 898189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74850 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 449107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74852 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74853 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74854 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 149711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74856 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 16169113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74858 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74859 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74860 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7186657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74862 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4042603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74864 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74865 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74866 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 449203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74868 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 299477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74870 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74871 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74872 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 898477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74874 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 299501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 74876 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74877 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 74878 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 149759)⟩
end Erdos203Work.SmallBound
