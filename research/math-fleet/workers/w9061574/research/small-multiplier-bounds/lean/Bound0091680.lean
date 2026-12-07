import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0091680 (j : Fin 96) (h : (91680+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(91680+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 91680 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1466897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91682 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91683 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91684 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 550111)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91686 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2200489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91688 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91689 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91690 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 183383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91692 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3300949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91694 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91695 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91696 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2200729)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91698 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2200777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91700 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91701 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91702 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2200873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91704 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1467281)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91706 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91707 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91708 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1100509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91710 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 550267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91712 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91713 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91714 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1100581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91716 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 366869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91718 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91719 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91720 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1100653)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91722 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4953043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91724 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91725 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91726 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4402897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91728 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 366917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91730 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91731 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91732 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1100797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91734 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 366941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91736 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91737 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91738 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 183479)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91740 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 550447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91742 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91743 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91744 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 550471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91746 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1467953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91748 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91749 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91750 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 183503)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91752 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 550519)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91754 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91755 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91756 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 734057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91758 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1101109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91760 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91761 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91762 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 183527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91764 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3303541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91766 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91767 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91768 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1101229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91770 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1101253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91772 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91773 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91774 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 550651)⟩
end Erdos203Work.SmallBound
