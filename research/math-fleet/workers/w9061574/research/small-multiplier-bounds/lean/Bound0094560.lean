import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0094560 (j : Fin 96) (h : (94560+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(94560+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 94560 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 567367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94562 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94563 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94564 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1134781)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94566 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 378269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94568 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94569 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94570 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 10213669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94572 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 567439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94574 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94575 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94576 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2269849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94578 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 378317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94580 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94581 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94582 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 567499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94584 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1135021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94586 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94587 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94588 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2270137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94590 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1135093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94592 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94593 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94594 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1702711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94596 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1513553)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94598 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94599 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94600 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 567607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94602 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1135237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94604 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94605 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94606 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1702927)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94608 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1702963)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94610 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94611 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94612 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2270713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94614 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1703071)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94616 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94617 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94618 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 189239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94620 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1513937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94622 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94623 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94624 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 189251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94626 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 378509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94628 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94629 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94630 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 12112769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94632 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 378533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94634 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94635 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94636 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1703467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94638 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2271337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94640 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94641 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94642 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2271433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94644 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 567871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94646 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94647 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94648 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1703683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94650 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1703719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 94652 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94653 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 94654 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 189311)⟩
end Erdos203Work.SmallBound
