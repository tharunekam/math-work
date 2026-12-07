import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0067008 (j : Fin 96) (h : (67008+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(67008+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 67008 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 4288577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67010 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67011 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67012 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 804157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67014 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 402091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67016 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67017 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67018 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 134039)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67020 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 7238269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67022 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67023 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67024 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2144801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67026 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1072433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67028 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67029 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67030 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2144993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67032 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 268133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67034 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67035 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67036 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 402223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67038 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1206703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67040 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67041 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67042 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 134087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67044 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 804541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67046 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67047 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67048 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 804589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67050 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 402307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67052 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67053 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67054 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 402331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67056 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 402343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67058 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67059 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67060 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2145953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67062 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 268253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67064 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67065 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67066 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 402403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67068 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 804829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67070 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67071 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67072 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 804877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67074 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 804901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67076 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67077 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67078 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 536633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67080 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 402487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67082 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67083 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67084 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 134171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67086 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1073393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67088 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67089 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67090 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 536729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67092 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 402559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67094 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67095 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67096 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 402583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67098 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1610377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67100 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67101 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67102 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 134207)⟩
end Erdos203Work.SmallBound
