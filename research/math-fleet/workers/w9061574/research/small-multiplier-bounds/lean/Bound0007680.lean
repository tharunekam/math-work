import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0007680 (j : Fin 96) (h : (7680+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(7680+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 7680 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 92173)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7682 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7683 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7684 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 92221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7686 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 184489)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7688 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7689 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7690 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 15383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7692 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 30773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7694 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7695 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7696 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 46183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7698 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 184777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7700 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7701 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7702 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 46219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7704 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 92461)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7706 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7707 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7708 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 61673)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7710 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 123377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7712 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7713 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7714 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 92581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7716 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 30869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7718 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7719 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7720 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 15443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7722 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 30893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7724 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7725 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7726 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 370897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7728 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 139123)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7730 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7731 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7732 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 15467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7734 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 30941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7736 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7737 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7738 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 139303)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7740 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 46447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7742 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7743 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7744 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 46471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7746 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 123953)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7748 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7749 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7750 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 46507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7752 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 31013)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7754 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7755 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7756 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 62057)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7758 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 139663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7760 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7761 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7762 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 15527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7764 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 46591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7766 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7767 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7768 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 93229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7770 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 93253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7772 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7773 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7774 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 15551)⟩
end Erdos203Work.SmallBound
