import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0033024 (j : Fin 96) (h : (33024+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(33024+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 33024 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 396301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33026 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33027 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33028 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 396349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33030 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 396373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33032 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33033 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33034 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 66071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33036 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 198223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33038 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33039 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33040 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 66083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33042 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 132173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33044 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33045 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33046 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 793129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33048 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1784647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33050 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33051 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33052 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 66107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33054 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 528881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33056 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33057 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33058 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 396709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33060 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 396733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33062 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33063 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33064 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 198391)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33066 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 595207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33068 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33069 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33070 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 198427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33072 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 198439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33074 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33075 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33076 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 198463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33078 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2381689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33080 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33081 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33082 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 396997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33084 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 794041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33086 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33087 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33088 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 66179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33090 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 397093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33092 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33093 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33094 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 66191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33096 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2118209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33098 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33099 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33100 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1191637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33102 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 397237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33104 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33105 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33106 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 595927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33108 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 132437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33110 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33111 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33112 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 397357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33114 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1192141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33116 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33117 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33118 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 66239)⟩
end Erdos203Work.SmallBound
