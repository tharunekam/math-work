import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0076032 (j : Fin 96) (h : (76032+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(76032+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 76032 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 912397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76034 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76035 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76036 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 456223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76038 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 912469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76040 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76041 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76042 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 12318967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76044 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1368811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76046 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76047 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76048 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 608393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76050 6) h)
  · exact ⟨8,0,(by norm_num1 : Nat.Prime 19469057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76052 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76053 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76054 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 152111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76056 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1216913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76058 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76059 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76060 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 152123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76062 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 304253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76064 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76065 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76066 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 456403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76068 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 912829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76070 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76071 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76072 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 152147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76074 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 304301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76076 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76077 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76078 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 608633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76080 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 912973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76082 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76083 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76084 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1369531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76086 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 304349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76088 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76089 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76090 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 152183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76092 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 304373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76094 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76095 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76096 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1369747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76098 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1369783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76100 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76101 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76102 6) h)
  · exact ⟨5,3,(by norm_num1 : Nat.Prime 65752993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76104 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1826521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76106 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76107 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76108 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 152219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76110 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3653329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76112 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76113 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76114 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 152231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76116 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4110319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76118 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76119 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76120 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 456727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76122 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4871873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 76124 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76125 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 76126 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 456763)⟩
end Erdos203Work.SmallBound
