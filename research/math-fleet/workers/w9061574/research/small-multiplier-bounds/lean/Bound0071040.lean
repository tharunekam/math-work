import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0071040 (j : Fin 96) (h : (71040+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(71040+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 71040 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 7672429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71042 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71043 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71044 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1278811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71046 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1705129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71048 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71049 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71050 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 852613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71052 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 426319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71054 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71055 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71056 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1279027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71058 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 284237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71060 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71061 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71062 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 852757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71064 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 284261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71066 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71067 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71068 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 852829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71070 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 426427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71072 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71073 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71074 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 142151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71076 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1137233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71078 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71079 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71080 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 426487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71082 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 852997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71084 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71085 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71086 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 9099137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71088 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 284357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71090 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71091 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71092 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1706233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71094 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1706281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71096 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71097 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71098 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 853189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71100 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1279819)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71102 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71103 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71104 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 142211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71106 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 284429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71108 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71109 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71110 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 142223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71112 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 853357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71114 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71115 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71116 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1280107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71118 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 284477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71120 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71121 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71122 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 426739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71124 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3414001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71126 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71127 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71128 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5121289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71130 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 426787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 71132 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71133 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 71134 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 142271)⟩
end Erdos203Work.SmallBound
