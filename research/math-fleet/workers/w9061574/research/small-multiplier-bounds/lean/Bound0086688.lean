import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0086688 (j : Fin 96) (h : (86688+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(86688+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 86688 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 12483217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86690 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86691 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86692 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4681423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86694 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1387121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86696 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86697 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86698 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2080777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86700 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6242473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86702 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86703 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86704 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2080921)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86706 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1387313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86708 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86709 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86710 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 693689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86712 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 520279)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86714 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86715 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86716 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4682719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86718 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 346877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86720 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86721 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86722 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 520339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86724 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1387601)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86726 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86727 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86728 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1040749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86730 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1561159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86732 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86733 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86734 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 520411)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86736 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 520423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86738 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86739 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86740 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 173483)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86742 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4684123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86744 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86745 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86746 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3122893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86748 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1040989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86750 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86751 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86752 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 18738649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86754 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1388081)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86756 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86757 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86758 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1041109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86760 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 520567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86762 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86763 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86764 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 173531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86766 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 347069)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86768 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86769 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86770 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 173543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86772 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1388369)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86774 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86775 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86776 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2082649)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86778 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1041349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 86780 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86781 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 86782 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 520699)⟩
end Erdos203Work.SmallBound
