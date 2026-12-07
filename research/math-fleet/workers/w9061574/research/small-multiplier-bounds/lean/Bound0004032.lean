import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0004032 (j : Fin 96) (h : (4032+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(4032+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 4032 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 48397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4034 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4035 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4036 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 24223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4038 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 193873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4040 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4041 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4042 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 8087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4044 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 48541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4046 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4047 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4048 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 48589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4050 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 64817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4052 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4053 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4054 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 8111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4056 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 16229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4058 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4059 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4060 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 8123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4062 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 16253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4064 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4065 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4066 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 32537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4068 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 73243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4070 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4071 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4072 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 8147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4074 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 16301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4076 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4077 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4078 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 32633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4080 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 48973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4082 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4083 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4084 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 8171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4086 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 16349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4088 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4089 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4090 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 24547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4092 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 49117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4094 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4095 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4096 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 196657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4098 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 73783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4100 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4101 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4102 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 98473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4104 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 16421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4106 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4107 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4108 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 8219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4110 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 49333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4112 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4113 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4114 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 8231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4116 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 98809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4118 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4119 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4120 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 8243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4122 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 16493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 4124 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4125 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 4126 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 24763)⟩
end Erdos203Work.SmallBound
