import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0042912 (j : Fin 96) (h : (42912+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(42912+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 42912 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 171653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42914 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42915 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42916 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 257503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42918 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 13905757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42920 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42921 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42922 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 85847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42924 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 686801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42926 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42927 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42928 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 343433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42930 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 515173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42932 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42933 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42934 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 257611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42936 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 686993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42938 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42939 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42940 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 343529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42942 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1545949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42944 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42945 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42946 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1546093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42948 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 773083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42950 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42951 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42952 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1030873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42954 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 257731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42956 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42957 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42958 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2062033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42960 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 773299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42962 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42963 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42964 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 85931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42966 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 171869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42968 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42969 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42970 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 343769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42972 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 515677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42974 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42975 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42976 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 257863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42978 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 171917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42980 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42981 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42982 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1031593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42984 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2751041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42986 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42987 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42988 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 343913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42990 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 257947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42992 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42993 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42994 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 85991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42996 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1547893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 42998 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 42999 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43000 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1376033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43002 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 258019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43004 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43005 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43006 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 774127)⟩
end Erdos203Work.SmallBound
