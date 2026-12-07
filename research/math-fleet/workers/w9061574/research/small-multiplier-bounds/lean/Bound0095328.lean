import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0095328 (j : Fin 96) (h : (95328+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(95328+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 95328 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1143949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95330 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95331 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95332 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 190667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95334 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3432061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95336 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95337 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95338 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1716103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95340 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1716139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95342 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95343 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95344 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 762761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95346 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 381389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95348 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95349 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95350 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 572107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95352 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 381413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95354 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95355 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95356 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1716427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95358 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 6102977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95360 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95361 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95362 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 572179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95364 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 381461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95366 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95367 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95368 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5149927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95370 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1144453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95372 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95373 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95374 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 572251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95376 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 381509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95378 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95379 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95380 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 190763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95382 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 381533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95384 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95385 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95386 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 572323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95388 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5151007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95390 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95391 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95392 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 190787)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95394 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1526321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95396 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95397 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95398 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3052769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95400 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3434437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95402 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95403 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95404 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 190811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95406 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 381629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95408 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95409 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95410 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 190823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95412 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 572479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95414 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95415 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95416 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5152519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95418 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 41221009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95420 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95421 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95422 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1145077)⟩
end Erdos203Work.SmallBound
