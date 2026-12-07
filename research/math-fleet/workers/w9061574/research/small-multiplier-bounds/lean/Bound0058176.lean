import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0058176 (j : Fin 96) (h : (58176+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(58176+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 58176 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 232709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58178 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58179 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58180 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 28275967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58182 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 349099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58184 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58185 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58186 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1047367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58188 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2793073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58190 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58191 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58192 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 116387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58194 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 349171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58196 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58197 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58198 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3142747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58200 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 349207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58202 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58203 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58204 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 116411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58206 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 931313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58208 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58209 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58210 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 116423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58212 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 232853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58214 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58215 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58216 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 349303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58218 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 232877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58220 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58221 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58222 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 116447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58224 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 232901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58226 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58227 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58228 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 465833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58230 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 349387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58232 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58233 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58234 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 116471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58236 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 349423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58238 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58239 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58240 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 116483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58242 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1397833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58244 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58245 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58246 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 349483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58248 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3145447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58250 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58251 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58252 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 116507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58254 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 233021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58256 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58257 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58258 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 466073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58260 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 349567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58262 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58263 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58264 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 116531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58266 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 233069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 58268 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58269 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 58270 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 699253)⟩
end Erdos203Work.SmallBound
