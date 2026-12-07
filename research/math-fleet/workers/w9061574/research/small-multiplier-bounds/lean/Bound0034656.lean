import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0034656 (j : Fin 96) (h : (34656+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(34656+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 34656 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 138629)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34658 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34659 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34660 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 207967)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34662 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 415957)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34664 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34665 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34666 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 208003)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34668 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 3744253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34670 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34671 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34672 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 416077)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34674 6) h)
  · exact ⟨8,0,(by norm_num1 : Nat.Prime 8876801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34676 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34677 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34678 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 416149)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34680 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 624259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34682 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34683 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34684 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 69371)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34686 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 1873099)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34688 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34689 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34690 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 69383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34692 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 832633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34694 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34695 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34696 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 277577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34698 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 138797)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34700 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34701 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34702 6) h)
  · exact ⟨3,3,(by norm_num1 : Nat.Prime 7495849)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34704 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 138821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34706 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34707 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34708 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 624763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34710 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 2499193)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34712 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34713 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34714 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 69431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34716 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 138869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34718 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34719 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34720 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 3333217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34722 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 138893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34724 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34725 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34726 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 625087)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34728 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 138917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34730 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34731 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34732 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 69467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34734 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 416821)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34736 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34737 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34738 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 833737)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34740 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 555857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34742 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34743 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34744 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 69491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34746 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 555953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 34748 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34749 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 34750 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1251037)⟩
end Erdos203Work.SmallBound
