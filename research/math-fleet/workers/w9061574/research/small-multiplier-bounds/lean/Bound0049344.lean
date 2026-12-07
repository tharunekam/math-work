import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0049344 (j : Fin 96) (h : (49344+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(49344+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 49344 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 197381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49346 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49347 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49348 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1184377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49350 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 888319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49352 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49353 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49354 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 98711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49356 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 789713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49358 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49359 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49360 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 888499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49362 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 197453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49364 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49365 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49366 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1777213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49368 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 592429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49370 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49371 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49372 6) h)
  · exact ⟨9,0,(by norm_num1 : Nat.Prime 25278977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49374 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 296251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49376 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49377 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49378 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 5332933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49380 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 296287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49382 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49383 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49384 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 592621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49386 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 888967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49388 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49389 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49390 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 296347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49392 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 197573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49394 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49395 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49396 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2667439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49398 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 197597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49400 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49401 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49402 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 98807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49404 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 197621)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49406 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49407 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49408 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 395273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49410 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2371729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49412 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49413 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49414 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 395321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49416 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 296503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49418 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49419 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49420 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 889579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49422 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4744609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49424 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49425 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49426 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 296563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49428 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 593149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49430 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49431 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49432 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 98867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49434 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 197741)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 49436 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49437 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 49438 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 395513)⟩
end Erdos203Work.SmallBound
