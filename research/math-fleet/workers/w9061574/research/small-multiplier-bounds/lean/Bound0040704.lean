import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0040704 (j : Fin 96) (h : (40704+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(40704+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 40704 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 162821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40706 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40707 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40708 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 325673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40710 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 732799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40712 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40713 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40714 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 244291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40716 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 244303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40718 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40719 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40720 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 325769)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40722 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 244339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40724 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40725 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40726 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 5213057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40728 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 162917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40730 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40731 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40732 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 244399)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40734 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 244411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40736 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40737 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40738 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2199907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40740 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 488893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40742 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40743 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40744 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 244471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40746 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 162989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40748 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40749 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40750 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 244507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40752 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 978073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40754 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40755 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40756 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 326057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40758 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 489109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40760 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40761 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40762 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 81527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40764 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 163061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40766 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40767 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40768 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 326153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40770 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 733879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40772 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40773 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40774 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 81551)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40776 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 163109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40778 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40779 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40780 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 81563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40782 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1468189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40784 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40785 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40786 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1957777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40788 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 734203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40790 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40791 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40792 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 244759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40794 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 163181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 40796 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40797 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 40798 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 979177)⟩
end Erdos203Work.SmallBound
