import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0091008 (j : Fin 96) (h : (91008+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(91008+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 91008 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4914487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91010 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91011 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91012 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 182027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91014 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1092181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91016 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91017 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91018 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1092229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91020 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 14745403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91022 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91023 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91024 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 546151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91026 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1638487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91028 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91029 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91030 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1092373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91032 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1092397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91034 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91035 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91036 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4369777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91038 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5826497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91040 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91041 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91042 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2185033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91044 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1092541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91046 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91047 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91048 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 182099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91050 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4370449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91052 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91053 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91054 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 182111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91056 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2185369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91058 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91059 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91060 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 182123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91062 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1092757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91064 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91065 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91066 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 728537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91068 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1092829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91070 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91071 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91072 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3278629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91074 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1092901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91076 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91077 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91078 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 182159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91080 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1639459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91082 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91083 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91084 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 728681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91086 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 364349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91088 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91089 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91090 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 546547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91092 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 364373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91094 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91095 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91096 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 546583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91098 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9838693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91100 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91101 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91102 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 546619)⟩
end Erdos203Work.SmallBound
