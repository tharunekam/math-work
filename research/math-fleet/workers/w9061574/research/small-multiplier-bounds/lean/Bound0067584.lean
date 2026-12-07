import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0067584 (j : Fin 96) (h : (67584+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(67584+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 67584 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1081361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67586 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67587 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67588 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 540713)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67590 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3244369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67592 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67593 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67594 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1216711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67596 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2433493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67598 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67599 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67600 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 405607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67602 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1622473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67604 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67605 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67606 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2433853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67608 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 270437)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67610 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67611 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67612 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 405679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67614 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 270461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67616 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67617 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67618 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 811429)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67620 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1081937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67622 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67623 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67624 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 541001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67626 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 270509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67628 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67629 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67630 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 541049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67632 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 405799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67634 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67635 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67636 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 541097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67638 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3246673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67640 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67641 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67642 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2435149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67644 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 405871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67646 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67647 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67648 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 541193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67650 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1217719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67652 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67653 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67654 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 811861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67656 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 14613913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67658 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67659 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67660 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 405967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67662 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 270653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67664 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67665 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67666 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1624009)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67668 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1218043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67670 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67671 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67672 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 135347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67674 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 270701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 67676 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67677 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 67678 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 25988737)⟩
end Erdos203Work.SmallBound
