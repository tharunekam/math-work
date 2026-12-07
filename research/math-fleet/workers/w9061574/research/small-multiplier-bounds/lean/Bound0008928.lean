import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0008928 (j : Fin 96) (h : (8928+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(8928+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 8928 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 160723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8930 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8931 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8932 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 107197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8934 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 53611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8936 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8937 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8938 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 107269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8940 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 1448443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8942 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8943 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8944 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 17891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8946 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 161047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8948 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8949 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8950 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 17903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8952 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 53719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8954 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8955 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8956 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 429937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8958 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 35837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8960 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8961 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8962 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 322669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8964 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 53791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8966 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8967 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8968 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 17939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8970 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 143537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8972 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8973 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8974 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 323101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8976 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 430897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8978 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8979 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8980 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 53887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8982 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 35933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8984 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8985 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8986 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 53923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8988 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 215737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8990 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8991 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8992 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 17987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8994 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 107941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 8996 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8997 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 8998 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 71993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9000 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 108013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9002 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9003 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9004 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 108061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9006 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 432337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9008 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9009 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9010 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 72089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9012 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 324469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9014 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9015 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9016 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 973837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9018 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 162343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 9020 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9021 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 9022 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 18047)⟩
end Erdos203Work.SmallBound
