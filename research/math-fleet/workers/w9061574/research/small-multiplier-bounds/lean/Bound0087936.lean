import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0087936 (j : Fin 96) (h : (87936+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(87936+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 87936 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 351749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87938 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87939 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87940 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4221169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87942 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 351773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87944 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87945 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87946 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1583047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87948 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 351797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87950 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87951 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87952 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1055437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87954 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1407281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87956 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87957 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87958 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 175919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87960 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1583299)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87962 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87963 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87964 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 703721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87966 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 527803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87968 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87969 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87970 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2815073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87972 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1407569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87974 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87975 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87976 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9501517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87978 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2111497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87980 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87981 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87982 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2815457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87984 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1583731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87986 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87987 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87988 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 175979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87990 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1055893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87992 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87993 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87994 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 175991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87996 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 527983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 87998 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 87999 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88000 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 704009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88002 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6336217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88004 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88005 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88006 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 528043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88008 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1056109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88010 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88011 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88012 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8449249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88014 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 528091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88016 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88017 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88018 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 704153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88020 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 528127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88022 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88023 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88024 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 176051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88026 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 352109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88028 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88029 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88030 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 176063)⟩
end Erdos203Work.SmallBound
