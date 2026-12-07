import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0061920 (j : Fin 96) (h : (61920+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(61920+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 61920 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4458313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61922 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61923 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61924 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 495401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61926 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1486249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61928 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61929 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61930 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 123863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61932 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2229589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61934 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61935 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61936 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 7927937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61938 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 743269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61940 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61941 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61942 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 123887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61944 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 247781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61946 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61947 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61948 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1486777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61950 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 991217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61952 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61953 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61954 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 123911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61956 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 247829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61958 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61959 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61960 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 123923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61962 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 247853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61964 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61965 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61966 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1115407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61968 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2974513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61970 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61971 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61972 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 26772337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61974 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 247901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61976 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61977 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61978 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3346867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61980 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5950177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61982 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61983 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61984 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1115731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61986 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1115767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61988 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61989 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61990 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 123983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61992 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 743917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61994 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61995 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 61996 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2975857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 61998 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 247997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62000 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62001 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62002 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1488073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62004 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 248021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62006 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62007 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62008 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 496073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62010 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 372067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62012 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62013 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62014 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3348811)⟩
end Erdos203Work.SmallBound
