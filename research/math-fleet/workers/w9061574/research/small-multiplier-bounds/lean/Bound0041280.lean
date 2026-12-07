import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0041280 (j : Fin 96) (h : (41280+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(41280+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 41280 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 743059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41282 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41283 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41284 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 82571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41286 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 660593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41288 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41289 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41290 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 330329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41292 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 165173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41294 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41295 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41296 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 991129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41298 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 495589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41300 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41301 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41302 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 495637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41304 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1982641)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41306 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41307 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41308 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 82619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41310 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1487197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41312 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41313 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41314 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 743671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41316 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3966433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41318 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41319 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41320 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 330569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41322 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 165293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41324 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41325 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41326 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1983697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41328 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 165317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41330 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41331 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41332 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 247999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41334 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 661361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41336 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41337 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41338 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2976409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41340 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2976553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41342 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41343 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41344 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 248071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41346 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 661553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41348 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41349 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41350 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1323233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41352 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 248119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41354 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41355 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41356 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 330857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41358 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 165437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41360 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41361 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41362 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 82727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41364 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 496381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41366 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41367 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41368 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 992857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41370 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 496453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 41372 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41373 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 41374 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 993001)⟩
end Erdos203Work.SmallBound
