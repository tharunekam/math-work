import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0080832 (j : Fin 96) (h : (80832+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(80832+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 80832 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 323333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80834 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80835 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80836 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1455067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80838 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 970069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80840 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80841 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80842 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 485059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80844 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 323381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80846 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80847 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80848 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1940377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80850 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 970213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80852 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80853 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80854 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 485131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80856 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5174849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80858 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80859 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80860 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 485167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80862 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1940713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80864 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80865 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80866 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 646937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80868 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4366927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80870 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80871 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80872 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2911429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80874 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5823001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80876 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80877 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80878 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 647033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80880 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 970573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80882 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80883 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80884 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 161771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80886 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 323549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80888 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80889 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80890 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 161783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80892 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5824297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80894 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80895 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80896 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 485383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80898 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 323597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80900 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80901 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80902 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 161807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80904 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 970861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80906 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80907 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80908 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 970909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80910 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5825593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80912 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80913 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80914 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 161831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80916 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5178689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80918 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80919 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80920 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 971053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80922 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 971077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80924 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80925 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80926 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 647417)⟩
end Erdos203Work.SmallBound
