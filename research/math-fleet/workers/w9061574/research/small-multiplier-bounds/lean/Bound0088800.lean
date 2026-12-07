import Mathlib
namespace Erdos203Work.SmallBound
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem block0088800 (j : Fin 96) (h : (88800+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(88800+j.val)+1).Prime := by
  fin_cases j
  · exact False.elim ((by decide : ¬ Nat.Coprime 88800 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1420817)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88802 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88803 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88804 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 710441)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88806 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9591157)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88808 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88809 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88810 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 177623)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88812 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2131513)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88814 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88815 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88816 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2131609)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88818 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1065829)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88820 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88821 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88822 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 177647)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88824 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 532951)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88826 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88827 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88828 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1065949)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88830 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1065973)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88832 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88833 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88834 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 533011)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88836 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1599067)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88838 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88839 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88840 6) h)
  · exact ⟨2,2,(by norm_num1 : Nat.Prime 3198277)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88842 6) h)
  · exact ⟨3,1,(by norm_num1 : Nat.Prime 2132233)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88844 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88845 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88846 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 710777)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88848 6) h)
  · exact ⟨2,3,(by norm_num1 : Nat.Prime 9595693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88850 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88851 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88852 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1066237)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88854 6) h)
  · exact ⟨4,2,(by norm_num1 : Nat.Prime 12795121)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88856 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88857 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88858 6) h)
  · exact ⟨3,0,(by norm_num1 : Nat.Prime 710873)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88860 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 533167)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88862 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88863 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88864 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 533191)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88866 6) h)
  · exact ⟨1,2,(by norm_num1 : Nat.Prime 1599607)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88868 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88869 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88870 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 177743)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88872 6) h)
  · exact ⟨4,0,(by norm_num1 : Nat.Prime 1421969)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88874 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88875 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88876 6) h)
  · exact ⟨1,1,(by norm_num1 : Nat.Prime 533263)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88878 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 355517)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88880 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88881 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88882 6) h)
  · exact ⟨3,2,(by norm_num1 : Nat.Prime 6399577)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88884 6) h)
  · exact ⟨2,0,(by norm_num1 : Nat.Prime 355541)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88886 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88887 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88888 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1066669)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88890 6) h)
  · exact ⟨2,1,(by norm_num1 : Nat.Prime 1066693)⟩
  · exact False.elim ((by decide : ¬ Nat.Coprime 88892 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88893 6) h)
  · exact False.elim ((by decide : ¬ Nat.Coprime 88894 6) h)
  · exact ⟨1,0,(by norm_num1 : Nat.Prime 177791)⟩
end Erdos203Work.SmallBound
