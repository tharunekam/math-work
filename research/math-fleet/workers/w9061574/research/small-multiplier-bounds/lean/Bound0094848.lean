import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0094848 (j : Fin 96) (h : (94848+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(94848+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 94848 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 379397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94850 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94851 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94852 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1138237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94854 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 9106081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94856 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94857 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94858 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4553233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94860 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1707499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94862 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94863 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94864 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 10245421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94866 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2276809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94868 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94869 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94870 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 189743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94872 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3415429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94874 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94875 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94876 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 569263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94878 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2277097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94880 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94881 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94882 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 189767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94884 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 379541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94886 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94887 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94888 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 759113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94890 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1708039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94892 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94893 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94894 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1138741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94896 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 10248877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94898 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94899 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94900 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1708219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94902 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 569419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94904 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94905 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94906 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 10249957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94908 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1708363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94910 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94911 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94912 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 569479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94914 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5125411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94916 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94917 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94918 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1708543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94920 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1708579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94922 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94923 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94924 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 189851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94926 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2278249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94928 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94929 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94930 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4556689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94932 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 569599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94934 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94935 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94936 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 569623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94938 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1139269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94940 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94941 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94942 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 189887)⟩
end Erdos203Work.SmallBound
