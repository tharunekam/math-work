import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0036480 (j : Fin 96) (h : (36480+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(36480+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 36480 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 218887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36482 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36483 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36484 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 3940381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36486 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 145949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36488 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36489 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36490 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 218947)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36492 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3503329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36494 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36495 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36496 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 875929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36498 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2627929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36500 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36501 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36502 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 219019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36504 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 146021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36506 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36507 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36508 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 73019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36510 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 438133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36512 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36513 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36514 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 219091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36516 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 219103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36518 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36519 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36520 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 73043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36522 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 146093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36524 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36525 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36526 6) h)
  · exact ⟨3,5,(by norm_num1 : Nat.Prime 71008489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36528 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 146117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36530 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36531 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36532 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2630377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36534 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 146141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36536 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36537 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36538 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 73079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36540 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 3946429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36542 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36543 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36544 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 73091)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36546 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1973539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36548 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36549 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36550 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1169633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36552 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 146213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36554 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36555 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36556 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1974079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36558 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2632249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36560 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36561 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36562 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 73127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36564 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 585041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36566 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36567 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36568 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 438829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36570 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 438853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 36572 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36573 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 36574 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 219451)⟩
end Erdos203Work.SmallBound
