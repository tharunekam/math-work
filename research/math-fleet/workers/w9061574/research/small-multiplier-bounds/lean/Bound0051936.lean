import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0051936 (j : Fin 96) (h : (51936+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(51936+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 51936 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1246489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51938 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51939 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51940 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 934939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51942 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 311659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51944 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51945 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51946 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 311683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51948 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 207797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51950 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51951 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51952 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 623437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51954 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 207821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51956 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51957 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51958 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 103919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51960 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1870597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51962 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51963 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51964 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 311791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51966 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 207869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51968 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51969 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51970 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 311827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51972 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 623677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51974 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51975 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51976 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 935587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51978 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2494993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51980 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51981 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51982 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 103967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51984 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 207941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51986 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51987 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51988 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 103979)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51990 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 623893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51992 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51993 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51994 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 103991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51996 6) h)
  · exact ⟨5,3,(by norm_num1 : Nat.Prime 44925409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 51998 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 51999 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52000 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 104003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52002 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 624037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52004 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52005 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52006 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 312043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52008 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 208037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52010 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52011 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52012 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1664417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52014 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2496721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52016 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52017 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52018 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 416153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52020 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 936379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52022 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52023 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52024 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 416201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52026 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 936487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52028 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52029 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52030 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 416249)⟩
end Erdos203Work.SmallBound
