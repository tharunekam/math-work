import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0050496 (j : Fin 96) (h : (50496+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(50496+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 50496 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 302983)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50498 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50499 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50500 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 303007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50502 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 303019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50504 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50505 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50506 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2727379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50508 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 5454973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50510 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50511 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50512 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 101027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50514 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 202061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50516 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50517 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50518 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 909343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50520 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 909379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50522 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50523 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50524 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 101051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50526 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 202109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50528 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50529 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50530 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 101063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50532 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1212793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50534 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50535 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50536 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1212889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50538 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2729107)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50540 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50541 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50542 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1213033)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50544 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 303271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50546 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50547 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50548 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 606589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50550 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 303307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50552 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50553 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50554 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 101111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50556 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3235649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50558 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50559 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50560 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 303367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50562 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 303379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50564 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50565 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50566 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 910207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50568 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 202277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50570 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50571 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50572 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1820629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50574 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 809201)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50576 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50577 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50578 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 101159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50580 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 809297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50582 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50583 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50584 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2731591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50586 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2731699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 50588 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50589 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 50590 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 101183)⟩
end Erdos203Work.SmallBound
