import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0023712 (j : Fin 96) (h : (23712+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(23712+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 23712 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 853669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23714 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23715 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23716 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 569209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23718 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 2561653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23720 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23721 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23722 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1281043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23724 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 284701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23726 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23727 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23728 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 47459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23730 6) h)
  · exact ⟨8,1,(by norm_num1 : Nat.Prime 18225409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23732 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23733 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23734 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 189881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23736 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 94949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23738 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23739 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23740 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 189929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23742 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 284917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23744 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23745 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23746 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 189977)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23748 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 284989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23750 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23751 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23752 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 47507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23754 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 95021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23756 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23757 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23758 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 570217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23760 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 142567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23762 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23763 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23764 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 142591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23766 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 1521089)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23768 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23769 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23770 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 47543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23772 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 95093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23774 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23775 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23776 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 570649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23778 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 428023)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23780 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23781 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23782 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 142699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23784 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 142711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23786 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23787 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23788 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 190313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23790 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 380657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23792 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23793 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23794 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 47591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23796 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 95189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23798 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23799 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23800 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 190409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23802 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 95213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 23804 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23805 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 23806 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 571369)⟩
end Erdos203Work.SmallBound
