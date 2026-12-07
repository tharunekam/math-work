import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0032352 (j : Fin 96) (h : (32352+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(32352+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 32352 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 194119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32354 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32355 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32356 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 582427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32358 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1747387)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32360 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32361 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32362 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 194179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32364 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 129461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32366 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32367 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32368 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 582643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32370 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1165357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32372 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32373 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32374 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 259001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32376 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 129509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32378 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32379 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32380 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 64763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32382 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 129533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32384 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32385 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32386 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 194323)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32388 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2072897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32390 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32391 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32392 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 777433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32394 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 129581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32396 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32397 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32398 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 388789)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32400 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 388813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32402 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32403 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32404 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 64811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32406 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 129629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32408 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32409 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32410 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 388933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32412 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 194479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32414 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32415 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32416 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1167013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32418 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 389029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32420 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32421 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32422 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 778153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32424 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 518801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32426 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32427 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32428 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 389149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32430 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 389173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32432 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32433 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32434 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 64871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32436 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 129749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32438 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32439 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32440 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 194647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32442 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 194659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 32444 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32445 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 32446 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 194683)⟩
end Erdos203Work.SmallBound
