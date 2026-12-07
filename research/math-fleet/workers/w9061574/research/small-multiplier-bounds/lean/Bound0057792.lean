import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0057792 (j : Fin 96) (h : (57792+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(57792+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 57792 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3698753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57794 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57795 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57796 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 462377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57798 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 231197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57800 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57801 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57802 6) h)
  · exact ⟨2,5,(by norm_num1 : Nat.Prime 56184517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57804 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 346831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57806 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57807 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57808 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1040563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57810 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 346867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57812 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57813 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57814 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 115631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57816 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 231269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57818 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57819 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57820 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 462569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57822 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 231293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57824 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57825 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57826 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 346963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57828 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 231317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57830 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57831 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57832 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3122983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57834 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1388041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57836 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57837 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57838 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 115679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57840 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5552737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57842 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57843 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57844 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 347071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57846 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5553313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57848 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57849 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57850 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2776849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57852 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 925649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57854 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57855 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57856 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 347143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57858 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2777233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57860 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57861 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57862 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 115727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57864 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 231461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57866 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57867 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57868 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 462953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57870 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 347227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57872 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57873 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57874 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 115751)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57876 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 926033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57878 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57879 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57880 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 115763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57882 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 231533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57884 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57885 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57886 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 6251797)⟩
end Erdos203Work.SmallBound
