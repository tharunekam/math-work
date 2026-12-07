import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0062016 (j : Fin 96) (h : (62016+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(62016+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 62016 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2232613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62018 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62019 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62020 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 744253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62022 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 8931313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62024 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62025 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62026 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5954593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62028 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 248117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62030 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62031 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62032 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 124067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62034 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 248141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62036 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62037 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62038 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 496313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62040 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 744493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62042 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62043 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62044 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 372271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62046 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 248189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62048 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62049 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62050 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 30156787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62052 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 744637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62054 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62055 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62056 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1117027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62058 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 11915329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62060 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62061 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62062 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1489513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62064 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1489561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62066 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62067 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62068 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 124139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62070 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 993137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62072 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62073 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62074 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 372451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62076 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 248309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62078 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62079 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62080 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4469833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62082 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3352483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62084 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62085 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62086 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 372523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62088 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 248357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62090 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62091 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62092 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 745117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62094 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 745141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62096 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62097 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62098 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 124199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62100 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 372607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62102 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62103 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62104 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 496841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62106 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3974849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 62108 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62109 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 62110 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 372667)⟩
end Erdos203Work.SmallBound
