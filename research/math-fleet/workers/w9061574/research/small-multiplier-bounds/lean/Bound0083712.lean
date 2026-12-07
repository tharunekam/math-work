import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0083712 (j : Fin 96) (h : (83712+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(83712+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 83712 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1339409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83714 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83715 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83716 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1506907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83718 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 334877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83720 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83721 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83722 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 502339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83724 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1339601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83726 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83727 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83728 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1004749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83730 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9042949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83732 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83733 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83734 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 167471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83736 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4019377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83738 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83739 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83740 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 167483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83742 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 334973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83744 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83745 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83746 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4522339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83748 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1507483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83750 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83751 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83752 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3015109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83754 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 335021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83756 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83757 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83758 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4020433)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83760 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1005133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83762 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83763 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83764 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 502591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83766 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9046837)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83768 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83769 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83770 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 167543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83772 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1340369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83774 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83775 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83776 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 670217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83778 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 335117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83780 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83781 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83782 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 502699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83784 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1340561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83786 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83787 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83788 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2681249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83790 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1005493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83792 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83793 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83794 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 502771)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83796 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1340753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83798 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83799 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83800 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 502807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83802 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 335213)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 83804 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83805 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 83806 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 670457)⟩
end Erdos203Work.SmallBound
