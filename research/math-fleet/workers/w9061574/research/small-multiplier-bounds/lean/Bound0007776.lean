import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0007776 (j : Fin 96) (h : (7776+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(7776+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 7776 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 46663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7778 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7779 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7780 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 46687)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7782 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 124529)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7784 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7785 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7786 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 46723)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7788 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 498497)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7790 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7791 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7792 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 249377)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7794 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 31181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7796 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7797 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7798 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 187177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7800 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 46807)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7802 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7803 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7804 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 46831)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7806 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 140527)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7808 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7809 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7810 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 46867)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7812 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 31253)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7814 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7815 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7816 6) h)
  · exact ⟨7,0,(by norm_num1 : Nat.Prime 1000577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7818 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 31277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7820 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7821 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7822 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 15647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7824 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 93901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7826 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7827 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7828 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 62633)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7830 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 845749)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7832 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7833 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7834 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 15671)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7836 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 141067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7838 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7839 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7840 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 15683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7842 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 47059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7844 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7845 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7846 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 282493)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7848 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 31397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7850 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7851 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7852 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 47119)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7854 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 94261)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7856 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7857 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7858 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 62873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7860 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 125777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7862 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7863 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7864 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 15731)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7866 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 31469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 7868 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7869 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 7870 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 62969)⟩
end Erdos203Work.SmallBound
