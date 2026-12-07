import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0091776 (j : Fin 96) (h : (91776+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(91776+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 91776 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 550663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91778 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91779 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91780 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 2936993)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91782 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2202793)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91784 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91785 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91786 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 13217329)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91788 6) h)
  · exact ⟨1,3,(by norm_num1 : Nat.Prime 4956607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91790 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91791 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91792 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 183587)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91794 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 367181)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91796 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91797 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91798 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2203177)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91800 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1101613)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91802 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91803 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91804 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 183611)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91806 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 367229)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91808 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91809 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91810 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1101733)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91812 6) h)
  · exact ⟨6,2,(by norm_num1 : Nat.Prime 52884289)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91814 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91815 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91816 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 550903)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91818 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 367277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91820 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91821 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91822 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 550939)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91824 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 550951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91826 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91827 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91828 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1652923)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91830 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3305917)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91832 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91833 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91834 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1102021)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91836 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1469393)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91838 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91839 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91840 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 183683)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91842 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 551059)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91844 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91845 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91846 6) h)
  · exact ⟨5,1,(by norm_num1 : Nat.Prime 8817313)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91848 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 367397)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91850 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91851 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91852 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 183707)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91854 6) h)
  · exact ⟨6,0,(by norm_num1 : Nat.Prime 5878721)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91856 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91857 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91858 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 14881159)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91860 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1102333)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91862 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91863 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91864 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3307141)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91866 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 367469)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 91868 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91869 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 91870 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1653679)⟩
end Erdos203Work.SmallBound
