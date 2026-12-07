import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0062880 (j : Fin 96) (h : (62880+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(62880+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 62880 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 377287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62882 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62883 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62884 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2263861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62886 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1006193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62888 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62889 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62890 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 377347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62892 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 754717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62894 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62895 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62896 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2264293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62898 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3019153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62900 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62901 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62902 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 9058033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62904 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 251621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62906 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62907 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62908 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3019633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62910 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2264797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62912 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62913 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62914 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 377491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62916 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1132507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62918 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62919 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62920 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 377527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62922 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 755077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62924 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62925 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62926 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 377563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62928 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 20388997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62930 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62931 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62932 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 377599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62934 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3398491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62936 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62937 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62938 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2014049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62940 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2265877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62942 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62943 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62944 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1510681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62946 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 251789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62948 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62949 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62950 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 503609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62952 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 755437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62954 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62955 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62956 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1133227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62958 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 755509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62960 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62961 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62962 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 125927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62964 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 251861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62966 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62967 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62968 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 503753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62970 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 377827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62972 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62973 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62974 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 377851)⟩
end Erdos203Work.SmallBound
