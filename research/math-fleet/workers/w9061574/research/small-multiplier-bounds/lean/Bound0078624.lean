import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0078624 (j : Fin 96) (h : (78624+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(78624+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 78624 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1258001)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78626 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78627 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78628 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 157259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78630 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1258097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78632 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78633 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78634 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 157271)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78636 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 314549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78638 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78639 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78640 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 471847)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78642 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1887433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78644 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78645 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78646 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 629177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78648 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 314597)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78650 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78651 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78652 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 157307)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78654 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 471931)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78656 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78657 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78658 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 943909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78660 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3775729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78662 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78663 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78664 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1415971)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78666 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1416007)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78668 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78669 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78670 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 472027)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78672 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 314693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78674 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78675 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78676 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 472063)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78678 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 944149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78680 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78681 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78682 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2832589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78684 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 472111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78686 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78687 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78688 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 629513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78690 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1259057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78692 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78693 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78694 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1416511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78696 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2833093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78698 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78699 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78700 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 629609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78702 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 314813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78704 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78705 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78706 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4250179)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78708 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4250287)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78710 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78711 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78712 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 157427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78714 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1416871)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 78716 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78717 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 78718 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 5667769)⟩
end Erdos203Work.SmallBound
