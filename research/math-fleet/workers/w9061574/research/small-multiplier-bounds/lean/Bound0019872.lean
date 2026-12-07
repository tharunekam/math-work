import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0019872 (j : Fin 96) (h : (19872+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(19872+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 19872 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 79493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19874 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19875 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19876 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 159017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19878 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 357823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19880 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19881 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19882 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 119299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19884 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 119311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19886 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19887 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19888 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 39779)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19890 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 3819073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19892 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19893 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19894 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 39791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19896 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 79589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19898 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19899 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19900 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 159209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19902 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 79613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19904 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19905 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19906 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 358327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19908 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 3225259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19910 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19911 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19912 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 39827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19914 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 318641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19916 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19917 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19918 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 39839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19920 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 239053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19922 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19923 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19924 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 119551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19926 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 119563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19928 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19929 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19930 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 39863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19932 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 717589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19934 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19935 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19936 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 358867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19938 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 79757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19940 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19941 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19942 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 39887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19944 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 119671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19946 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19947 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19948 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 239389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19950 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 3232063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19952 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19953 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19954 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 239461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19956 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 79829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19958 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19959 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19960 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 359299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19962 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 239557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19964 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19965 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19966 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 159737)⟩
end Erdos203Work.SmallBound
