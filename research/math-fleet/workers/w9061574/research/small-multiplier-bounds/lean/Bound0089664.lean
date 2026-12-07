import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0089664 (j : Fin 96) (h : (89664+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(89664+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 89664 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 537991)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89666 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89667 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89668 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1076029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89670 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1434737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89672 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89673 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89674 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 179351)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89676 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1614187)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89678 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89679 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89680 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 717449)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89682 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 358733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89684 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89685 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89686 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 538123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89688 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4305073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89690 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89691 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89692 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 538159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89694 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1435121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89696 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89697 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89698 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 717593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89700 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1614619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89702 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89703 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89704 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 179411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89706 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 358829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89708 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89709 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89710 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 538267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89712 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1076557)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89714 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89715 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89716 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 538303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89718 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 358877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89720 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89721 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89722 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2871137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89724 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 358901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89726 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89727 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89728 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4845367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89730 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1076773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89732 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89733 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89734 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 179471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89736 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 538423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89738 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89739 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89740 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 179483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89742 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 358973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89744 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89745 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89746 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1615447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89748 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1615483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89750 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89751 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89752 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 538519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89754 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1615591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 89756 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89757 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 89758 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 179519)⟩
end Erdos203Work.SmallBound
