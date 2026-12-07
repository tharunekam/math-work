import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0093024 (j : Fin 96) (h : (93024+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(93024+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 93024 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1116301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93026 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93027 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93028 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1674523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93030 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1674559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93032 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93033 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93034 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 186071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93036 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 372149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93038 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93039 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93040 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2977313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93042 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 372173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93044 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93045 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93046 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 744377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93048 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5024647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93050 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93051 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93052 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 186107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93054 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1674991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93056 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93057 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93058 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 186119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93060 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 15075883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93062 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93063 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93064 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 10051021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93066 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 372269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93068 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93069 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93070 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 558427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93072 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 372293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93074 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93075 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93076 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5026159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93078 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 10052533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93080 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93081 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93082 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 558499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93084 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1117021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93086 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93087 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93088 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1117069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93090 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4468369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93092 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93093 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93094 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 186191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93096 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 558583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93098 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93099 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93100 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3351637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93102 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 372413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93104 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93105 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93106 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 558643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93108 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1117309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93110 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93111 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93112 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 186227)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93114 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 372461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93116 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93117 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93118 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 186239)⟩
end Erdos203Work.SmallBound
