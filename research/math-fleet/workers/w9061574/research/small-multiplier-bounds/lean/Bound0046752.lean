import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0046752 (j : Fin 96) (h : (46752+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(46752+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 46752 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 3366217)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46754 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46755 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46756 6) h)
  · exact ⟨2,4,(by norm_num1 : Nat.Prime 15149269)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46758 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 561109)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46760 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46761 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46762 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1683469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46764 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 280591)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46766 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46767 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46768 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 561229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46770 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 280627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46772 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46773 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46774 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 2525851)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46776 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 841987)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46778 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46779 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46780 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 93563)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46782 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 187133)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46784 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46785 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46786 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 842167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46788 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 842203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46790 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46791 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46792 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 280759)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46794 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 187181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46796 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46797 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46798 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 842383)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46800 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 748817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46802 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46803 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46804 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 374441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46806 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 280843)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46808 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46809 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46810 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 561733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46812 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 280879)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46814 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46815 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46816 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 374537)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46818 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 187277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46820 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46821 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46822 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 280939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46824 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 1685701)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46826 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46827 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46828 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 842923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46830 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 561973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46832 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46833 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46834 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 374681)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46836 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 187349)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46838 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46839 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46840 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 93683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46842 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 187373)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 46844 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46845 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 46846 6) h)
  · exact ⟨5,2,(by norm_num1 : Nat.Prime 13491937)⟩
end Erdos203Work.SmallBound
