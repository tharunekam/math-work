import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0019008 (j : Fin 96) (h : (19008+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(19008+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 19008 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1216577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19010 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19011 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19012 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 684469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19014 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 228181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19016 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19017 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19018 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 38039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19020 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 342379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19022 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19023 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19024 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 228301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19026 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 304433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19028 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19029 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19030 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 152249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19032 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 114199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19034 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19035 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19036 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 152297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19038 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 76157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19040 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19041 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19042 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 114259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19044 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 685621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19046 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19047 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19048 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 152393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19050 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 914449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19052 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19053 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19054 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 152441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19056 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 114343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19058 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19059 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19060 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 228733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19062 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 76253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19064 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19065 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19066 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 457609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19068 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 228829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19070 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19071 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19072 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1029943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19074 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 114451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19076 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19077 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19078 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 343423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19080 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 114487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19082 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19083 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19084 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 152681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19086 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 916177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19088 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19089 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19090 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 38183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19092 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 305489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19094 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19095 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19096 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 152777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19098 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 229189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 19100 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19101 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 19102 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 229237)⟩
end Erdos203Work.SmallBound
