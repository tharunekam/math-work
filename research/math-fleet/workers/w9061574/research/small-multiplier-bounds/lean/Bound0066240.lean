import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0066240 (j : Fin 96) (h : (66240+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(66240+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 66240 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1059857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66242 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66243 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66244 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 132491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66246 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 14309353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66248 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66249 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66250 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 28620433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66252 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 397519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66254 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66255 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66256 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 397543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66258 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 265037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66260 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66261 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66262 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 132527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66264 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 397591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66266 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66267 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66268 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 12723649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66270 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 795253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66272 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66273 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66274 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1192951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66276 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 6362593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66278 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66279 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66280 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 397687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66282 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1060529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66284 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66285 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66286 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 397723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66288 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 265157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66290 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66291 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66292 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 397759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66294 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1060721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66296 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66297 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66298 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 530393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66300 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 397807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66302 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66303 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66304 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 132611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66306 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2387053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66308 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66309 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66310 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 132623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66312 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2387269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66314 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66315 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66316 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1193707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66318 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 265277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66320 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66321 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66322 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 132647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66324 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 397951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66326 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66327 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66328 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4775689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66330 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1061297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 66332 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66333 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 66334 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 398011)⟩
end Erdos203Work.SmallBound
