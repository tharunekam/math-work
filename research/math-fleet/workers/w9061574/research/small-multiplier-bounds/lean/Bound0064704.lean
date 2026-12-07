import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0064704 (j : Fin 96) (h : (64704+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(64704+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 64704 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 388231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64706 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64707 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64708 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 129419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64710 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1164799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64712 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64713 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64714 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 517721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64716 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1035473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64718 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64719 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64720 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 129443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64722 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3495043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64724 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64725 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64726 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 388363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64728 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 258917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64730 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64731 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64732 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2071457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64734 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1035761)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64736 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64737 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64738 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 776869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64740 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3107569)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64742 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64743 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64744 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 129491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64746 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 388483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64748 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64749 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64750 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 777013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64752 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 388519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64754 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64755 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64756 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 518057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64758 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 777109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64760 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64761 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64762 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 129527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64764 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 777181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64766 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64767 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64768 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 129539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64770 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4663513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64772 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64773 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64774 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 388651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64776 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 3109297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64778 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64779 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64780 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 518249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64782 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 388699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64784 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64785 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64786 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 2332333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64788 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 259157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64790 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64791 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64792 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 129587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64794 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 777541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 64796 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64797 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 64798 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 777589)⟩
end Erdos203Work.SmallBound
