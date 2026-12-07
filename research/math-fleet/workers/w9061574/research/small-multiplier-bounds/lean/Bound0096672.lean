import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0096672 (j : Fin 96) (h : (96672+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(96672+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 96672 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 386693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96674 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96675 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96676 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 773417)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96678 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1740223)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96680 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96681 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96682 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 193367)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96684 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1160221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96686 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96687 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96688 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 193379)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96690 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1740439)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96692 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96693 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96694 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 773561)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96696 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 580183)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96698 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96699 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96700 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 773609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96702 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 580219)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96704 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96705 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96706 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 773657)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96708 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1740763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96710 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96711 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96712 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6963337)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96714 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 580291)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96716 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96717 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96718 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1740943)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96720 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1547537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96722 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96723 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96724 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 193451)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96726 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 31339549)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96728 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96729 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96730 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 193463)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96732 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3482389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96734 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96735 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96736 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 773897)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96738 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 4643473)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96740 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96741 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96742 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 9287329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96744 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 580471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96746 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96747 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96748 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1160989)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96750 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 15673663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96752 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96753 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96754 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2322121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96756 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2322169)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96758 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96759 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96760 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1741699)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96762 6) h)
  · exact ⟨7,1,(by norm_num1 : Nat.Prime 37156993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 96764 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96765 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 96766 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1741807)⟩
end Erdos203Work.SmallBound
