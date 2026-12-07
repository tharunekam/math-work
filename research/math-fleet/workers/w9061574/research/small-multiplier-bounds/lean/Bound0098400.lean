import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0098400 (j : Fin 96) (h : (98400+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(98400+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 98400 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 590407)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98402 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98403 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98404 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 590431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98406 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 393629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98408 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98409 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98410 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 787289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98412 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1180957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98414 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98415 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98416 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 787337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98418 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 393677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98420 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98421 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98422 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2362153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98424 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3543301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98426 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98427 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98428 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 787433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98430 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4724689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98432 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98433 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98434 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 196871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98436 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 393749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98438 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98439 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98440 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 590647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98442 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 590659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98444 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98445 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98446 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1772047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98448 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 393797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98450 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98451 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98452 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 196907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98454 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1181461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98456 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98457 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98458 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 196919)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98460 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 7089193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98462 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98463 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98464 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1181581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98466 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1575473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98468 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98469 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98470 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 787769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98472 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 590839)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98474 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98475 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98476 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 787817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98478 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1772623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98480 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98481 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98482 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 590899)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98484 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3545461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98486 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98487 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98488 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3151649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98490 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1181893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 98492 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98493 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 98494 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 196991)⟩
end Erdos203Work.SmallBound
