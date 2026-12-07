import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0028608 (j : Fin 96) (h : (28608+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(28608+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 28608 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 343309)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28610 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28611 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28612 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 171679)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28614 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 343381)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28616 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28617 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28618 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 228953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28620 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1030357)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28622 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28623 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28624 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 57251)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28626 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 171763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28628 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28629 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28630 6) h)
  · exact ⟨9,1,(by norm_num1 : Nat.Prime 43977217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28632 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 171799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28634 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28635 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28636 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 171823)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28638 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1374673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28640 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28641 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28642 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 57287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28644 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 515611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28646 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28647 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28648 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 3667073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28650 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 343813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28652 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28653 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28654 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 687721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28656 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1547479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28658 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28659 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28660 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 343933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28662 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1031869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28664 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28665 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28666 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1376017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28668 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2064169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28670 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28671 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28672 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 57347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28674 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 516151)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28676 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28677 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28678 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 229433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28680 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 344173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28682 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28683 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28684 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 344221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28686 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 114749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28688 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28689 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28690 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 57383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28692 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 114773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28694 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28695 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28696 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 688729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28698 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 114797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 28700 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28701 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 28702 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 172219)⟩
end Erdos203Work.SmallBound
