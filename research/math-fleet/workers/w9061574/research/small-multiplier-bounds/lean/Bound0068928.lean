import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0068928 (j : Fin 96) (h : (68928+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(68928+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 68928 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3308593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68930 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68931 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68932 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 137867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68934 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 275741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68936 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68937 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68938 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 827269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68940 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 827293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68942 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68943 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68944 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4964041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68946 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 413683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68948 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68949 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68950 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2482237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68952 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 275813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68954 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68955 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68956 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3723679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68958 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 275837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68960 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68961 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68962 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 137927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68964 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 827581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68966 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68967 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68968 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 551753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68970 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 413827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68972 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68973 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68974 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 551801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68976 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 413863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68978 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68979 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68980 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 413887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68982 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1655593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68984 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68985 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68986 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 413923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68988 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4415297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68990 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68991 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68992 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2483749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68994 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 275981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 68996 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68997 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 68998 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 137999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69000 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 828013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69002 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69003 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69004 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 414031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69006 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1104113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69008 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69009 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69010 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 552089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69012 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1104209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69014 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69015 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69016 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 552137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69018 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3727027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 69020 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69021 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 69022 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 828277)⟩
end Erdos203Work.SmallBound
