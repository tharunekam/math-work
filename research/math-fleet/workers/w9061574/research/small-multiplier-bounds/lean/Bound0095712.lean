import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0095712 (j : Fin 96) (h : (95712+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(95712+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 95712 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 574279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95714 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95715 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95716 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 13783249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95718 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1148629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95720 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95721 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95722 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 191447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95724 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1148701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95726 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95727 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95728 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 191459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95730 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1148773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95732 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95733 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95734 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 765881)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95736 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 574423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95738 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95739 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95740 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1723339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95742 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 15510367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95744 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95745 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95746 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 5170339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95748 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1148989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95750 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95751 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95752 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 191507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95754 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1149061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95756 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95757 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95758 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 191519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95760 6) h)
  · exact ⟨4,3,(by norm_num1 : Nat.Prime 41368753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95762 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95763 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95764 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 191531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95766 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 383069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95768 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95769 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95770 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 574627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95772 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6895657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95774 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95775 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95776 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 9194593)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95778 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1149349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95780 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95781 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95782 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 574699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95784 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 574711)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95786 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95787 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95788 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 191579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95790 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1149493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95792 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95793 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95794 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 766361)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95796 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1724347)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95798 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95799 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95800 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 3065633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95802 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1149637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 95804 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95805 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 95806 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 766457)⟩
end Erdos203Work.SmallBound
