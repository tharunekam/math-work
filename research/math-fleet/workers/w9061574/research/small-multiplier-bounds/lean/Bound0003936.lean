import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0003936 (j : Fin 96) (h : (3936+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(3936+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 3936 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 15749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3938 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3939 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3940 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 7883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3942 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 15773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3944 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3945 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3946 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 213139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3948 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 15797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3950 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3951 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3952 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 7907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3954 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 63281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3956 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3957 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3958 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 7919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3960 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 23767)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3962 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3963 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3964 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 31721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3966 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 63473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3968 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3969 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3970 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 23827)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3972 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 1525633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3974 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3975 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3976 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 31817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3978 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 214867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3980 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3981 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3982 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 23899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3984 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 23911)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3986 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3987 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3988 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 47869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3990 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 63857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3992 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3993 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3994 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 23971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3996 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 71947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 3998 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 3999 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4000 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 24007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4002 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 24019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4004 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4005 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4006 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 24043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4008 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 48109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4010 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4011 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4012 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 48157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4014 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 16061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4016 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4017 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4018 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 8039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4020 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 72379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4022 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4023 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4024 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 24151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4026 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 64433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4028 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4029 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4030 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 72559)⟩
end Erdos203Work.SmallBound
