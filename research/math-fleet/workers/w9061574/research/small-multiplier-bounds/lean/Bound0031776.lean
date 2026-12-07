import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0031776 (j : Fin 96) (h : (31776+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(31776+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 31776 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 508433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31778 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31779 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31780 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 254249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31782 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 127133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31784 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31785 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31786 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1144333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31788 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 127157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31790 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31791 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31792 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 63587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31794 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 381541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31796 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31797 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31798 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 63599)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31800 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 190807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31802 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31803 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31804 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 63611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31806 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 190843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31808 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31809 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31810 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 254489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31812 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 381757)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31814 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31815 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31816 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 254537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31818 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 127277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31820 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31821 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31822 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 63647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31824 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 127301)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31826 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31827 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31828 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 63659)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31830 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 509297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31832 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31833 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31834 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 63671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31836 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 509393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31838 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31839 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31840 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 191047)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31842 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 127373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31844 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31845 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31846 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 254777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31848 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 382189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31850 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31851 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31852 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 191119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31854 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 509681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31856 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31857 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31858 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 63719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31860 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 6881977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31862 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31863 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31864 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 573571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31866 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 764809)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31868 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31869 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31870 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 63743)⟩
end Erdos203Work.SmallBound
