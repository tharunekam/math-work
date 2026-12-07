import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0005952 (j : Fin 96) (h : (5952+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(5952+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 5952 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 23813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5954 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5955 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5956 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 47657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5958 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 381377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5960 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5961 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5962 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 11927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5964 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 95441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5966 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5967 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5968 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 11939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5970 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 286609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5972 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5973 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5974 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 35851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5976 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 23909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5978 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5979 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5980 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 215317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5982 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 35899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5984 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5985 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5986 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 35923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5988 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 23957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5990 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5991 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5992 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 11987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5994 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 23981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 5996 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5997 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 5998 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 143977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6000 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 36007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6002 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6003 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6004 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 12011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6006 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 24029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6008 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6009 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6010 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 36067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6012 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 577249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6014 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6015 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6016 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 144409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6018 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 24077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6020 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6021 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6022 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 72277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6024 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 36151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6026 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6027 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6028 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 868177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6030 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 36187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6032 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6033 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6034 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 12071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6036 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 144889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6038 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6039 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6040 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 72493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6042 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 326323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 6044 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6045 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 6046 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 326539)⟩
end Erdos203Work.SmallBound
