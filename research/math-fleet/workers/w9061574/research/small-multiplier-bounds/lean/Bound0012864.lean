import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0012864 (j : Fin 96) (h : (12864+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(12864+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 12864 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 51461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12866 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12867 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12868 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 102953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12870 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 205937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12872 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12873 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12874 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 103001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12876 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 77263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12878 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12879 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12880 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 25763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12882 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 309193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12884 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12885 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12886 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 77323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12888 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 154669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12890 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12891 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12892 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 77359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12894 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 51581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12896 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12897 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12898 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 25799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12900 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 464437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12902 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12903 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12904 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 77431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12906 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 309769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12908 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12909 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12910 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 103289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12912 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 77479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12914 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12915 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12916 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 465013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12918 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 1860337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12920 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12921 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12922 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 25847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12924 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 77551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12926 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12927 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12928 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 930889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12930 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 77587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12932 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12933 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12934 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 77611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12936 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 51749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12938 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12939 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12940 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 77647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12942 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 77659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12944 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12945 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12946 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 103577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12948 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 51797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12950 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12951 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12952 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 77719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12954 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 77731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 12956 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12957 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 12958 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 25919)⟩
end Erdos203Work.SmallBound
