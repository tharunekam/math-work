import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0023520 (j : Fin 96) (h : (23520+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(23520+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 23520 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 282253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23522 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23523 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23524 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 47051)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23526 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 94109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23528 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23529 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23530 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 188249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23532 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 141199)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23534 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23535 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23536 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 141223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23538 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 564937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23540 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23541 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23542 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 47087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23544 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 376721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23546 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23547 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23548 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 282589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23550 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 141307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23552 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23553 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23554 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 47111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23556 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 94229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23558 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23559 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23560 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 47123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23562 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 94253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23564 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23565 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23566 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 141403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23568 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 424243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23570 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23571 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23572 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 47147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23574 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 424351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23576 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23577 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23578 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 188633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23580 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 282973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23582 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23583 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23584 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 141511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23586 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 94349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23588 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23589 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23590 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 188729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23592 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 283117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23594 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23595 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23596 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 2548477)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23598 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 94397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23600 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23601 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23602 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 47207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23604 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 94421)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23606 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23607 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23608 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 566617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23610 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 141667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23612 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23613 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23614 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 425071)⟩
end Erdos203Work.SmallBound
