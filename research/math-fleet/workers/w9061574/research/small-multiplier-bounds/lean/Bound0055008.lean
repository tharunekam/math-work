import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0055008 (j : Fin 96) (h : (55008+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(55008+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 55008 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 990163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55010 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55011 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55012 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 660157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55014 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 660181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55016 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55017 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55018 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 110039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55020 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 880337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55022 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55023 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55024 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 110051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55026 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 990487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55028 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55029 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55030 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 110063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55032 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 330199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55034 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55035 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55036 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1320889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55038 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2972107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55040 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55041 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55042 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2972323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55044 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 330271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55046 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55047 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55048 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 440393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55050 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2642449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55052 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55053 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55054 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 330331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55056 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 991027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55058 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55059 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55060 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 660733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55062 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 660757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55064 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55065 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55066 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 440537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55068 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1321657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55070 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55071 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55072 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 330439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55074 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 220301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55076 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55077 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55078 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 660949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55080 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 660973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55082 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55083 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55084 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 440681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55086 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 881393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55088 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55089 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55090 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 110183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55092 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 220373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55094 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55095 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55096 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1322329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55098 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 661189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55100 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55101 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55102 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 661237)⟩
end Erdos203Work.SmallBound
