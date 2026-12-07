import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0078528 (j : Fin 96) (h : (78528+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(78528+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 78528 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 314117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78530 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78531 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78532 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1884793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78534 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5654521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78536 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78537 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78538 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2513249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78540 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5654953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78542 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78543 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78544 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 942541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78546 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 314189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78548 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78549 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78550 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 157103)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78552 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 314213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78554 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78555 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78556 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1414027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78558 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 942709)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78560 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78561 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78562 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 157127)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78564 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 314261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78566 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78567 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78568 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5656969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78570 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 942853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78572 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78573 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78574 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 471451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78576 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1257233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78578 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78579 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78580 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 157163)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78582 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1885993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78584 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78585 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78586 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2829133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78588 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 314357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78590 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78591 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78592 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1886233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78594 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 471571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78596 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78597 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78598 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2515169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78600 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 471607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78602 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78603 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78604 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 157211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78606 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1257713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78608 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78609 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78610 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1414999)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78612 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 314453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78614 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78615 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78616 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 471703)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78618 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 943429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78620 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78621 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78622 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 157247)⟩
end Erdos203Work.SmallBound
