import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0021696 (j : Fin 96) (h : (21696+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(21696+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 21696 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 130183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21698 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21699 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21700 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 43403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21702 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 86813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21704 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21705 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21706 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 390727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21708 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 86837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21710 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21711 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21712 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 43427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21714 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 86861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21716 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21717 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21718 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 260629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21720 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1042609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21722 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21723 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21724 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 43451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21726 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 130363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21728 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21729 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21730 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 260773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21732 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 130399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21734 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21735 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21736 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 130423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21738 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 1565209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21740 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21741 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21742 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 43487)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21744 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 86981)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21746 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21747 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21748 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 43499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21750 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 261013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21752 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21753 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21754 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 130531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21756 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 391627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21758 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21759 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21760 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1044529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21762 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 130579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21764 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21765 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21766 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 174137)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21768 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 261229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21770 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21771 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21772 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 130639)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21774 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 130651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21776 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21777 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21778 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 696929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21780 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 130687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21782 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21783 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21784 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 174281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21786 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 87149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 21788 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21789 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 21790 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 174329)⟩
end Erdos203Work.SmallBound
