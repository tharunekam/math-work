import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0055680 (j : Fin 96) (h : (55680+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(55680+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 55680 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1002259)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55682 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55683 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55684 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 668221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55686 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 890993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55688 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55689 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55690 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1782113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55692 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 222773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55694 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55695 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55696 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 334183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55698 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1002583)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55700 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55701 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55702 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1336873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55704 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 334231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55706 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55707 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55708 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 668509)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55710 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 668533)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55712 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55713 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55714 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 111431)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55716 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1337209)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55718 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55719 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55720 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 111443)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55722 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 668677)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55724 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55725 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55726 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 334363)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55728 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 18056197)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55730 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55731 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55732 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 111467)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55734 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 222941)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55736 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55737 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55738 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 668869)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55740 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 334447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55742 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55743 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55744 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 111491)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55746 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2675857)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55748 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55749 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55750 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 334507)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55752 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 892049)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55754 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55755 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55756 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1003627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55758 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 223037)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55760 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55761 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55762 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4014937)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55764 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 223061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55766 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55767 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55768 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 111539)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55770 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1003879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 55772 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55773 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 55774 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 334651)⟩
end Erdos203Work.SmallBound
