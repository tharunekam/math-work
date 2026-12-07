import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0047136 (j : Fin 96) (h : (47136+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(47136+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 47136 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 848467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47138 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47139 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47140 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 282847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47142 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 754289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47144 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47145 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47146 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 848647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47148 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 9052609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47150 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47151 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47152 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 94307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47154 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 188621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47156 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47157 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47158 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 565909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47160 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 754577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47162 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47163 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47164 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 94331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47166 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1132009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47168 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47169 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47170 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 94343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47172 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 188693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47174 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47175 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47176 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1132249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47178 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 566149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47180 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47181 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47182 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 283099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47184 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 283111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47186 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47187 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47188 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 94379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47190 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 755057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47192 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47193 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47194 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 377561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47196 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 283183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47198 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47199 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47200 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 283207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47202 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 566437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47204 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47205 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47206 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 849727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47208 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 849763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47210 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47211 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47212 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 94427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47214 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 188861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47216 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47217 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47218 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 94439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47220 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 566653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47222 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47223 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47224 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 377801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47226 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1700173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 47228 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47229 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 47230 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 94463)⟩
end Erdos203Work.SmallBound
