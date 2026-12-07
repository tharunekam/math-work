import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0013920 (j : Fin 96) (h : (13920+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(13920+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 13920 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 501157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13922 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13923 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13924 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 27851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13926 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 83563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13928 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13929 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13930 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 167173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13932 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 55733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13934 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13935 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13936 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 111497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13938 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 167269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13940 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13941 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13942 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 167317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13944 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 167341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13946 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13947 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13948 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 111593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13950 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 167413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13952 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13953 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13954 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 111641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13956 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 55829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13958 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13959 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13960 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 446753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13962 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 335113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13964 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13965 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13966 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 4525309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13968 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 251443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13970 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13971 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13972 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 27947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13974 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 55901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13976 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13977 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13978 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 111833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13980 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 223697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13982 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13983 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13984 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 83911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13986 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 55949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13988 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13989 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13990 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 27983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13992 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 167917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13994 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13995 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 13996 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 83983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 13998 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 55997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14000 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14001 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14002 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 168037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14004 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 336121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14006 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14007 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14008 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 28019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14010 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 84067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 14012 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14013 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 14014 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 28031)⟩
end Erdos203Work.SmallBound
