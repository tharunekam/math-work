import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0057696 (j : Fin 96) (h : (57696+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(57696+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 57696 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2769457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57698 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57699 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57700 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 346207)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57702 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 923249)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57704 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57705 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57706 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1038727)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57708 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1385017)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57710 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57711 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57712 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1385113)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57714 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 230861)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57716 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57717 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57718 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 2770513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57720 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4155913)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57722 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57723 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57724 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 461801)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57726 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 5541793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57728 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57729 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57730 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1847393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57732 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 230933)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57734 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57735 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57736 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 3117799)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57738 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 3695297)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57740 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57741 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57742 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 692917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57744 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 9354691)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57746 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57747 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57748 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 115499)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57750 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 4158073)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57752 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57753 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57754 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 462041)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57756 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 346543)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57758 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57759 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57760 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 115523)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57762 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 231053)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57764 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57765 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57766 6) h)
  · exact ⟨1,5,(by norm_num1 : Nat.Prime 28074763)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57768 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 1386457)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57770 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57771 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57772 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 115547)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57774 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 346651)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57776 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57777 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57778 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 1848929)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57780 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 693373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57782 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57783 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57784 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 115571)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57786 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1040167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 57788 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57789 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 57790 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 693493)⟩
end Erdos203Work.SmallBound
