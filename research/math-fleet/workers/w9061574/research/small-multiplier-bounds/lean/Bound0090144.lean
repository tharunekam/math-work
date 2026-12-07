import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0090144 (j : Fin 96) (h : (90144+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(90144+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 90144 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 540871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90146 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90147 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90148 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1081789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90150 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 540907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90152 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90153 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90154 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 180311)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90156 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1442513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90158 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90159 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90160 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3245797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90162 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 360653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90164 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90165 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90166 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 721337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90168 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 14607379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90170 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90171 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90172 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 180347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90174 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3246301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90176 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90177 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90178 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1082149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90180 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 541087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90182 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90183 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90184 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 180371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90186 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 360749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90188 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90189 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90190 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 721529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90192 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1082317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90194 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90195 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90196 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 721577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90198 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 17318209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90200 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90201 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90202 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 12989233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90204 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 360821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90206 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90207 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90208 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 180419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90210 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 541267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90212 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90213 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90214 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1082581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90216 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 360869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90218 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90219 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90220 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8661217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90222 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 541339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90224 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90225 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90226 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 541363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90228 6) h)
  · exact ⟨3,4,(by norm_num1 : Nat.Prime 58468393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90230 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90231 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90232 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2165593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90234 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3248461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 90236 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90237 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 90238 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2887649)⟩
end Erdos203Work.SmallBound
