import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0057600 (j : Fin 96) (h : (57600+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(57600+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 57600 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 345607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57602 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57603 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57604 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 115211)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57606 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 345643)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57608 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57609 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57610 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 115223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57612 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 230453)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57614 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57615 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57616 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 460937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57618 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1037143)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57620 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57621 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57622 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 345739)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57624 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 230501)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57626 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57627 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57628 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 115259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57630 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 691573)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57632 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57633 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57634 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 345811)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57636 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 345823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57638 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57639 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57640 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 691693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57642 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 922289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57644 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57645 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57646 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 8301169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57648 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 230597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57650 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57651 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57652 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 691837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57654 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1037791)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57656 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57657 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57658 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 115319)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57660 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2767729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57662 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57663 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57664 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 115331)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57666 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3114019)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57668 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57669 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57670 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 115343)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57672 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 230693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57674 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57675 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57676 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1038187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57678 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 692149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57680 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57681 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57682 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 11075137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57684 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 346111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57686 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57687 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57688 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 692269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57690 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 346147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57692 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57693 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57694 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 461561)⟩
end Erdos203Work.SmallBound
