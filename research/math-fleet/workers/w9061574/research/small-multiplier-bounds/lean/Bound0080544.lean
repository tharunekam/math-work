import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0080544 (j : Fin 96) (h : (80544+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(80544+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 80544 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 7732321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80546 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80547 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80548 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1933177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80550 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 966613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80552 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80553 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80554 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 966661)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80556 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 322229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80558 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80559 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80560 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 161123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80562 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1289009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80564 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80565 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80566 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2900413)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80568 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1450243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80570 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80571 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80572 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2900629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80574 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3867601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80576 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80577 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80578 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 161159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80580 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3867889)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80582 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80583 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80584 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1450531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80586 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 322349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80588 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80589 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80590 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 644729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80592 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 17408089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80594 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80595 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80596 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1450747)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80598 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 322397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80600 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80601 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80602 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 483619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80604 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 967261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80606 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80607 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80608 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1450963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80610 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 967333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80612 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80613 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80614 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1934761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80616 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2902213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80618 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80619 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80620 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 483727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80622 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1289969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80624 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80625 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80626 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1935049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80628 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3870193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80630 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80631 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80632 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 161267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80634 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 483811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 80636 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80637 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 80638 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 26127037)⟩
end Erdos203Work.SmallBound
