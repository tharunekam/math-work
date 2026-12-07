import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0032928 (j : Fin 96) (h : (32928+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(32928+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 32928 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 592723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32930 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32931 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32932 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 65867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32934 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1185661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32936 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32937 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32938 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 263513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32940 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 197647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32942 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32943 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32944 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 263561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32946 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 197683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32948 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32949 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32950 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 263609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32952 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2108993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32954 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32955 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32956 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 263657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32958 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 131837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32960 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32961 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32962 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 65927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32964 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 131861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32966 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32967 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32968 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 791257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32970 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 593479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32972 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32973 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32974 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 65951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32976 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 131909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32978 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32979 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32980 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 65963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32982 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 131933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32984 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32985 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32986 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 593767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32988 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1781407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32990 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32991 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32992 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 197959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32994 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 197971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32996 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32997 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32998 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1055969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33000 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1188037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33002 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33003 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33004 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 198031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33006 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 198043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33008 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33009 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33010 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1056353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33012 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 396157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33014 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33015 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33016 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 264137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33018 6) h)
  · exact ⟨7,2,(by norm_num1 : Nat.Prime 38037889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33020 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33021 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33022 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 66047)⟩
end Erdos203Work.SmallBound
