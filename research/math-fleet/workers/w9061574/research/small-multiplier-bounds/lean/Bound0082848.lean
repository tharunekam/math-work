import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0082848 (j : Fin 96) (h : (82848+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(82848+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 82848 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 13421539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82850 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82851 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82852 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 165707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82854 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5302721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82856 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82857 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82858 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 165719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82860 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2982997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82862 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82863 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82864 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1491571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82866 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1325873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82868 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82869 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82870 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 994453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82872 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 497239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82874 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82875 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82876 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1989049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82878 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 994549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82880 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82881 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82882 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1989193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82884 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 994621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82886 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82887 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82888 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 165779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82890 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 17904457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82892 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82893 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82894 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 663161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82896 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 331589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82898 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82899 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82900 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 663209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82902 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 331613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82904 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82905 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82906 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1989769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82908 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5969449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82910 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82911 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82912 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 497479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82914 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 497491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82916 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82917 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82918 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3980113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82920 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 995053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82922 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82923 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82924 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 497551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82926 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1990249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82928 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82929 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82930 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 497587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82932 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1326929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82934 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82935 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82936 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2985733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82938 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4478707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 82940 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82941 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 82942 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 165887)⟩
end Erdos203Work.SmallBound
