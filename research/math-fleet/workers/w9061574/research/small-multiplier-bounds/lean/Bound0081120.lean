import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0081120 (j : Fin 96) (h : (81120+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(81120+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 81120 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5840713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81122 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81123 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81124 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 162251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81126 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5192129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81128 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81129 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81130 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 162263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81132 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 973597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81134 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81135 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81136 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1460467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81138 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 324557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81140 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81141 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81142 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 162287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81144 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2921221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81146 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81147 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81148 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 973789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81150 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 486907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81152 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81153 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81154 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5843161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81156 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 486943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81158 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81159 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81160 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3895729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81162 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 973957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81164 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81165 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81166 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3896017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81168 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5194817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81170 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81171 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81172 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2597537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81174 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 487051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81176 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81177 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81178 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 162359)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81180 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 17535097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81182 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81183 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81184 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 487111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81186 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1461367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81188 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81189 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81190 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 649529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81192 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 324773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81194 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81195 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81196 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 487183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81198 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1461583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81200 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81201 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81202 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 487219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81204 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3897841)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81206 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81207 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81208 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 162419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81210 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1299377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 81212 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81213 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 81214 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 974581)⟩
end Erdos203Work.SmallBound
