import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0043104 (j : Fin 96) (h : (43104+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(43104+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 43104 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 172421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43106 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43107 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43108 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 344873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43110 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1551997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43112 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43113 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43114 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 258691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43116 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 258703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43118 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43119 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43120 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 86243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43122 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1034953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43124 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43125 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43126 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 258763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43128 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 172517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43130 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43131 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43132 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 517597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43134 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 172541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43136 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43137 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43138 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2329507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43140 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 258847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43142 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43143 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43144 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 86291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43146 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 172589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43148 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43149 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43150 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 776719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43152 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 258919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43154 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43155 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43156 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1553653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43158 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3107449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43160 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43161 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43162 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1381217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43164 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 258991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43166 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43167 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43168 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1381409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43170 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2072209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43172 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43173 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43174 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 86351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43176 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 172709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43178 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43179 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43180 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 18654193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43182 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 259099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43184 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43185 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43186 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 259123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43188 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1036537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43190 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43191 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43192 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 259159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43194 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 518341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43196 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43197 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43198 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 86399)⟩
end Erdos203Work.SmallBound
