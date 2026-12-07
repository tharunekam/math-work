import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0054048 (j : Fin 96) (h : (54048+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(54048+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 54048 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 7783057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54050 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54051 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54052 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 108107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54054 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 972991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54056 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54057 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54058 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 648709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54060 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 973099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54062 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54063 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54064 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 108131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54066 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 324403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54068 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54069 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54070 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 324427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54072 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 324439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54074 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54075 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54076 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 973387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54078 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 216317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54080 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54081 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54082 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 648997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54084 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2920591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54086 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54087 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54088 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 108179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54090 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 649093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54092 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54093 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54094 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 108191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54096 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1298329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54098 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54099 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54100 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 108203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54102 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 324619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54104 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54105 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54106 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 432857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54108 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1298617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54110 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54111 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54112 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1731617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54114 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 649381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54116 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54117 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54118 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 974143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54120 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 865937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54122 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54123 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54124 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 649501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54126 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 216509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54128 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54129 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54130 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 108263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54132 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 324799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54134 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54135 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54136 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1299289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54138 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 7796017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 54140 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54141 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 54142 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 108287)⟩
end Erdos203Work.SmallBound
