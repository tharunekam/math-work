import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0028896 (j : Fin 96) (h : (28896+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(28896+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 28896 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 115589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28898 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28899 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28900 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 57803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28902 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 115613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28904 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28905 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28906 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 3700097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28908 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 115637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28910 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28911 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28912 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 925217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28914 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 173491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28916 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28917 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28918 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 57839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28920 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 4685203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28922 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28923 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28924 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 694201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28926 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1041373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28928 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28929 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28930 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 347173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28932 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 115733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28934 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28935 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28936 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 520867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28938 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 115757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28940 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28941 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28942 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 173659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28944 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 115781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28946 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28947 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28948 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 57899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28950 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 173707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28952 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28953 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28954 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 926561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28956 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 173743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28958 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28959 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28960 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 57923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28962 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 115853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28964 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28965 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28966 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 3707777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28968 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 115877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28970 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28971 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28972 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 57947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28974 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 115901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28976 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28977 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28978 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1390993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28980 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 347773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28982 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28983 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28984 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 347821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28986 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 173923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28988 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28989 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28990 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2087353)⟩
end Erdos203Work.SmallBound
