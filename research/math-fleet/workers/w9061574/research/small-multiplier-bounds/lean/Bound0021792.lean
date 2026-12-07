import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0021792 (j : Fin 96) (h : (21792+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(21792+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 21792 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1394753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21794 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21795 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21796 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 130783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21798 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 392383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21800 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21801 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21802 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 43607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21804 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 87221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21806 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21807 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21808 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 523417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21810 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 392599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21812 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21813 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21814 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 785341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21816 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 785413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21818 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21819 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21820 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 130927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21822 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 87293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21824 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21825 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21826 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 174617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21828 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 87317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21830 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21831 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21832 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2095969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21834 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 131011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21836 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21837 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21838 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 262069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21840 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 2096737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21842 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21843 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21844 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 43691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21846 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 349553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21848 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21849 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21850 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 2796929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21852 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 262237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21854 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21855 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21856 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 131143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21858 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1398977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21860 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21861 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21862 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 699617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21864 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 349841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21866 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21867 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21868 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 524857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21870 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 787357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21872 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21873 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21874 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 131251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21876 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 87509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21878 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21879 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21880 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 393859)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21882 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 262597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21884 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21885 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21886 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 2363797)⟩
end Erdos203Work.SmallBound
