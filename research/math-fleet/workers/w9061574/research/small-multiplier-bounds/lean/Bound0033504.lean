import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0033504 (j : Fin 96) (h : (33504+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(33504+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 33504 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 201031)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33506 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33507 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33508 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1608433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33510 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 402133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33512 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33513 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33514 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 4289921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33516 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 536273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33518 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33519 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33520 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 67043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33522 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 134093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33524 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33525 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33526 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 201163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33528 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 603523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33530 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33531 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33532 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 7243129)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33534 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 201211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33536 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33537 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33538 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 67079)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33540 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 201247)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33542 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33543 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33544 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 402541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33546 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 603847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33548 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33549 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33550 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 67103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33552 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 134213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33554 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33555 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33556 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 805369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33558 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 604063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33560 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33561 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33562 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 402757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33564 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 537041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33566 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33567 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33568 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 67139)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33570 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 3625669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33572 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33573 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33574 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 201451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33576 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 537233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33578 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33579 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33580 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 14506993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33582 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 134333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33584 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33585 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33586 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1813699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33588 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 604603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33590 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33591 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33592 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 67187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33594 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 403141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 33596 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33597 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 33598 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1075169)⟩
end Erdos203Work.SmallBound
