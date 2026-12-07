import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0043488 (j : Fin 96) (h : (43488+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(43488+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 43488 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 521869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43490 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43491 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43492 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 260959)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43494 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 173981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43496 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43497 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43498 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 347993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43500 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 783019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43502 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43503 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43504 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 87011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43506 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 261043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43508 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43509 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43510 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1392353)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43512 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 522157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43514 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43515 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43516 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1044409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43518 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 174077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43520 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43521 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43522 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 8356417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43524 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 174101)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43526 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43527 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43528 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1044697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43530 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 522373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43532 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43533 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43534 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 87071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43536 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 174149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43538 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43539 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43540 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 87083)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43542 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 522517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43544 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43545 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43546 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1045129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43548 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 174197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43550 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43551 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43552 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 87107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43554 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 174221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43556 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43557 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43558 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 87119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43560 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 4181857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43562 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43563 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43564 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 784171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43566 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2352619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43568 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43569 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43570 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 261427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43572 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 261439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43574 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43575 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43576 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 261463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43578 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 784423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 43580 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43581 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 43582 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3137977)⟩
end Erdos203Work.SmallBound
