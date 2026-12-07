import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0084384 (j : Fin 96) (h : (84384+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(84384+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 84384 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 337541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84386 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84387 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84388 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 675113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84390 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 506347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84392 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84393 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84394 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 675161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84396 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3038293)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84398 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84399 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84400 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 168803)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84402 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1350449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84404 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84405 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84406 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3038653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84408 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1519363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84410 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84411 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84412 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 506479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84414 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 337661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84416 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84417 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84418 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1013029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84420 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1013053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84422 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84423 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84424 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 168851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84426 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 506563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84428 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84429 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84430 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 168863)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84432 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 506599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84434 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84435 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84436 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4052977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84438 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2026537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84440 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84441 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84442 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 168887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84444 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 337781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84446 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84447 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84448 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 168899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84450 6) h)
  · exact ⟨2,5,(by norm_num1 : Nat.Prime 82086373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84452 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84453 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84454 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 506731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84456 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 506743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84458 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84459 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84460 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1013533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84462 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 337853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84464 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84465 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84466 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2027209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84468 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1013629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84470 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84471 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84472 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2703137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84474 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 337901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84476 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84477 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84478 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2027497)⟩
end Erdos203Work.SmallBound
