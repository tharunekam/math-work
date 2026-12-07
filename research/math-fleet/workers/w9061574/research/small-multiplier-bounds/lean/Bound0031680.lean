import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0031680 (j : Fin 96) (h : (31680+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(31680+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 31680 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1520689)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31682 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31683 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31684 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 253481)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31686 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 506993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31688 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31689 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31690 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 190147)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31692 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 190159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31694 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31695 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31696 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 570547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31698 6) h)
  · exact ⟨6,1,(by norm_num1 : Nat.Prime 6086209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31700 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31701 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31702 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2282617)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31704 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 380461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31706 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31707 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31708 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 63419)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31710 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 380533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31712 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31713 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31714 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 761161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31716 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1141813)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31718 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31719 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31720 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 63443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31722 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 190339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31724 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31725 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31726 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 1522897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31728 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 2030657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31730 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31731 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31732 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 63467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31734 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 571231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31736 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31737 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31738 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 380869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31740 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 571339)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31742 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31743 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31744 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 190471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31746 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 126989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31748 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31749 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31750 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 190507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31752 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 381037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31754 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31755 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31756 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 190543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31758 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 127037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31760 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31761 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31762 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 63527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31764 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 190591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31766 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31767 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31768 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 3431053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31770 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 381253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 31772 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31773 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 31774 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 381301)⟩
end Erdos203Work.SmallBound
