import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0052032 (j : Fin 96) (h : (52032+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(52032+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 52032 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 312199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52034 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52035 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52036 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 936667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52038 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 624469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52040 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52041 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52042 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 104087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52044 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 624541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52046 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52047 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52048 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 416393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52050 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 936919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52052 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52053 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52054 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 312331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52056 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 312343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52058 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52059 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52060 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 104123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52062 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 208253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52064 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52065 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52066 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 937207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52068 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 208277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52070 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52071 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52072 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 104147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52074 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 312451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52076 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52077 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52078 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2499793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52080 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 624973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52082 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52083 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52084 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1875061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52086 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 15001057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52088 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52089 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52090 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 104183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52092 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3750697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52094 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52095 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52096 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 312583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52098 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2500753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52100 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52101 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52102 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 104207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52104 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 937891)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52106 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52107 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52108 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 416873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52110 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1875997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52112 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52113 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52114 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 104231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52116 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 208469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52118 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52119 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52120 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 104243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52122 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 208493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 52124 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52125 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 52126 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 417017)⟩
end Erdos203Work.SmallBound
