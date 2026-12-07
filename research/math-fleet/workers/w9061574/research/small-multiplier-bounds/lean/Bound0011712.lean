import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0011712 (j : Fin 96) (h : (11712+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(11712+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 11712 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 46853)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11714 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11715 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11716 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 210907)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11718 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 46877)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11720 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11721 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11722 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 23447)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11724 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 46901)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11726 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11727 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11728 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 23459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11730 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 140773)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11732 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11733 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11734 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 211231)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11736 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 70423)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11738 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11739 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11740 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 140893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11742 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 70459)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11744 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11745 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11746 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 422893)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11748 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 46997)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11750 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11751 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11752 6) h)
  · exact ⟨5,0,(by norm_num1 : Nat.Prime 376097)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11754 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 141061)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11756 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11757 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11758 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 211663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11760 6) h)
  · exact ⟨1,4,(by norm_num1 : Nat.Prime 1905283)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11762 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11763 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11764 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 23531)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11766 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 188273)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11768 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11769 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11770 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 70627)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11772 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 47093)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11774 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11775 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11776 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 70663)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11778 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 282697)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11780 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11781 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11782 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 23567)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11784 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 212131)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11786 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11787 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11788 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 212203)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11790 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 212239)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11792 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11793 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11794 6) h)
  · exact ⟨4,1,(by norm_num1 : Nat.Prime 566161)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11796 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 47189)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11798 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11799 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11800 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 23603)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11802 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 141637)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 11804 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11805 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 11806 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 70843)⟩
end Erdos203Work.SmallBound
