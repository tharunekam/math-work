import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0053664 (j : Fin 96) (h : (53664+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(53664+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 53664 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 321991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53666 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53667 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53668 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 107339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53670 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 644053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53672 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53673 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53674 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 107351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53676 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 858833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53678 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53679 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53680 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 429449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53682 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 214733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53684 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53685 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53686 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 429497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53688 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2577073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53690 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53691 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53692 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1718177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53694 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 322171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53696 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53697 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53698 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 966583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53700 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 966619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53702 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53703 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53704 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1288921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53706 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 322243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53708 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53709 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53710 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 10312513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53712 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 214853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53714 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53715 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53716 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 966907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53718 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 644629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53720 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53721 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53722 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 322339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53724 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 322351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53726 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53727 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53728 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2578993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53730 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 859697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53732 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53733 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53734 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 429881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53736 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2579377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53738 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53739 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53740 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 429929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53742 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 322459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53744 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53745 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53746 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 5804677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53748 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2902447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53750 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53751 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53752 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 107507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53754 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1935181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 53756 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53757 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 53758 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 967663)⟩
end Erdos203Work.SmallBound
