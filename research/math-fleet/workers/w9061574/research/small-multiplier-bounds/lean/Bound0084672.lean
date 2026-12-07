import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0084672 (j : Fin 96) (h : (84672+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(84672+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 84672 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2032153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84674 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84675 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84676 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9145117)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84678 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 338717)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84680 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84681 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84682 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6097177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84684 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1016221)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84686 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84687 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84688 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1524403)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84690 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6097753)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84692 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84693 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84694 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 508171)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84696 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1355153)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84698 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84699 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84700 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 13721563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84702 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2032873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84704 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84705 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84706 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 508243)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84708 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1524763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84710 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84711 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84712 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 169427)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84714 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1016581)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84716 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84717 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84718 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2033257)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84720 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 508327)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84722 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84723 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84724 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2033401)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84726 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 338909)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84728 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84729 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84730 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1016773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84732 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3050389)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84734 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84735 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84736 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1525267)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84738 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 13727719)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84740 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84741 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84742 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2033833)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84744 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 508471)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84746 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84747 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84748 6) h)
  · exact ⟨1,6,(by norm_num1 : Nat.Prime 123564043)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84750 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6102073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84752 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84753 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84754 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 508531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84756 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3051253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84758 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84759 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84760 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 169523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84762 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 508579)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 84764 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84765 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 84766 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3051613)⟩
end Erdos203Work.SmallBound
