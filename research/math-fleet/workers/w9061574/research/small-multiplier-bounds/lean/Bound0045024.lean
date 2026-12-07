import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0045024 (j : Fin 96) (h : (45024+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(45024+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 45024 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 540301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45026 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45027 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45028 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 90059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45030 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 540373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45032 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45033 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45034 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 90071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45036 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 270223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45038 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45039 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45040 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1441313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45042 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 540517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45044 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45045 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45046 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 5766017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45048 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2162353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45050 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45051 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45052 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 90107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45054 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 180221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45056 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45057 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45058 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1081417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45060 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 811099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45062 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45063 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45064 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 540781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45066 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 811207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45068 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45069 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45070 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1622557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45072 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 540877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45074 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45075 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45076 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 270463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45078 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 180317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45080 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45081 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45082 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1442657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45084 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 4869181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45086 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45087 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45088 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1442849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45090 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 270547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45092 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45093 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45094 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 90191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45096 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 270583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45098 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45099 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45100 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 90203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45102 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 180413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45104 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45105 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45106 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 6495409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45108 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 180437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45110 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45111 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45112 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 90227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45114 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 541381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 45116 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45117 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 45118 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 90239)⟩
end Erdos203Work.SmallBound
