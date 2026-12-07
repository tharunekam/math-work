import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0028032 (j : Fin 96) (h : (28032+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(28032+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 28032 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 336397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28034 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28035 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28036 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 504667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28038 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 672937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28040 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28041 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28042 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 56087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28044 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 112181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28046 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28047 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28048 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 56099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28050 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 336613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28052 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28053 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28054 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 168331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28056 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 505027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28058 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28059 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28060 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 56123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28062 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 112253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28064 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28065 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28066 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 673609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28068 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 336829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28070 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28071 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28072 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 5390017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28074 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 168451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28076 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28077 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28078 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 224633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28080 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 505459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28082 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28083 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28084 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 56171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28086 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 112349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28088 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28089 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28090 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 224729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28092 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 168559)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28094 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28095 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28096 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1517239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28098 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 112397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28100 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28101 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28102 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 56207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28104 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 168631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28106 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28107 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28108 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1349233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28110 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2023993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28112 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28113 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28114 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 224921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28116 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1012213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28118 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28119 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28120 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 224969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28122 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 674953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28124 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28125 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28126 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1012573)⟩
end Erdos203Work.SmallBound
