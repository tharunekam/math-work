import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0081024 (j : Fin 96) (h : (81024+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(81024+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 81024 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 324101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81026 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81027 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81028 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 162059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81030 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 972373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81032 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81033 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81034 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1458631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81036 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 486223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81038 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81039 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81040 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 486247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81042 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1296689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81044 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81045 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81046 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 648377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81048 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1458883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81050 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81051 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81052 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 972637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81054 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 486331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81056 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81057 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81058 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 162119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81060 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1459099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81062 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81063 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81064 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 486391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81066 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1459207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81068 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81069 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81070 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 162143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81072 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 324293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81074 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81075 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81076 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 648617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81078 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8756533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81080 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81081 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81082 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5837977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81084 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 324341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81086 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81087 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81088 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 973069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81090 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 8757829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81092 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81093 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81094 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1946281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81096 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 486583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81098 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81099 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81100 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 973213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81102 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1297649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81104 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81105 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81106 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 486643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81108 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 324437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81110 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81111 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81112 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 486679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81114 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1297841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81116 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81117 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81118 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 648953)⟩
end Erdos203Work.SmallBound
