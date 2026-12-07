import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0093984 (j : Fin 96) (h : (93984+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(93984+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 93984 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4511281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93986 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93987 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93988 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 751913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93990 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 563947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93992 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93993 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93994 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 563971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93996 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3383893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 93998 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 93999 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94000 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 752009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94002 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1128037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94004 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94005 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94006 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2256169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94008 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1128109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94010 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94011 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94012 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2256313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94014 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1128181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94016 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94017 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94018 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 12034433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94020 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 564127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94022 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94023 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94024 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 752201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94026 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 564163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94028 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94029 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94030 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1128373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94032 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 376133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94034 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94035 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94036 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1692667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94038 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 18055489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94040 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94041 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94042 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6771097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94044 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 564271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94046 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94047 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94048 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1692883)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94050 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 564307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94052 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94053 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94054 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1128661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94056 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5079079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94058 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94059 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94060 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 564367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94062 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6772537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94064 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94065 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94066 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2257609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94068 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 10159453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94070 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94071 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94072 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 188147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94074 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1128901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94076 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94077 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94078 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 188159)⟩
end Erdos203Work.SmallBound
