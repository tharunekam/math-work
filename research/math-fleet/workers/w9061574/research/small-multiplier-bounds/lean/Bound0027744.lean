import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0027744 (j : Fin 96) (h : (27744+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(27744+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 27744 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 166471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27746 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27747 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27748 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 332989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27750 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 499519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27752 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27753 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27754 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 55511)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27756 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 111029)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27758 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27759 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27760 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 166567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27762 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 111053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27764 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27765 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27766 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 166603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27768 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1332913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27770 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27771 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27772 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 55547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27774 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 444401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27776 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27777 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27778 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 333349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27780 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1000117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27782 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27783 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27784 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2000521)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27786 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 111149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27788 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27789 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27790 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 222329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27792 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 333517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27794 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27795 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27796 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 166783)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27798 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 333589)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27800 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27801 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27802 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 667273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27804 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 667321)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27806 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27807 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27808 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 55619)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27810 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 166867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27812 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27813 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27814 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 55631)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27816 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 111269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27818 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27819 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27820 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1335409)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27822 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 445169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27824 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27825 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27826 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 500887)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27828 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 111317)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27830 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27831 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27832 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 55667)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27834 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 111341)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 27836 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27837 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 27838 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 222713)⟩
end Erdos203Work.SmallBound
